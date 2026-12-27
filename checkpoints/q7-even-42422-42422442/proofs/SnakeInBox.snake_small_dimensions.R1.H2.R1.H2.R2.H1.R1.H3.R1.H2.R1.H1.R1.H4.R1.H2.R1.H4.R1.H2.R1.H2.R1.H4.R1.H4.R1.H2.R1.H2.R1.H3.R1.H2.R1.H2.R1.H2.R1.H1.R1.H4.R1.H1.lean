import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s34058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 8560226075896518934540) (lf 57349)) (node (lf 15772016811) (lf 13691805772) (lf 15772016811) (lf 15772016811)) (node (lf 7047094345) (lf 9298113870836938735660) (lf 7047094345) (lf 7047094345)) (node (lf 7449927751) (lf 1130517865209397262) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033287691) (lf 3178857) (lf 140748494503958) (lf 5033287691)) (node (lf 106114751733905) (lf 7527046280379342618640) (lf 106114751733905) (lf 106114751733905)) (node (lf 12322920488879407022094) (lf 8265105214304626065460) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7449960495) (lf 140748495478820) (lf 7449960495) (lf 7449960495))) (node (node (lf 114910844559503) (lf 1144003925214478352) (lf 882802295128490022) (lf 114910844559503)) (node (lf 11585104751533025017898) (lf 7379472335485979164702) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8120885333) (lf 1144019866925072448) (lf 8120885333) (lf 8120885333)) (node (lf 135805995245751) (lf 140750777180230) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88253503491431971867082756) (lf 954862087988478004) (lf 1153051260938453072) (lf 88253503491431971867082756)) (node (lf 17248559295) (lf 7822230227550390878248) (lf 17248559295) (lf 17248559295)) (node (lf 17114587351) (lf 137998104625160) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 1062939679260966920) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3506497) (lf 1107963581577740302) (lf 1204363)) (node (lf 103915728511141) (lf 1135023667417153620) (lf 103915728511141) (lf 103915728511141)) (node (lf 876619) (lf 9297969756748374245422) (lf 876619) (lf 876619)) (node (lf 66527500738633) (lf 138001997414420) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5167489029) (lf 3309941) (lf 130853695766550) (lf 5167489029)) (node (lf 8929043885775664726162) (lf 9371756716550672252944) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1008921229187940496) (lf 9371810780636921724982) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577896691) (lf 1098969578946330662) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645083369476) (lf 963859941058854942) (lf 1153052357631524902) (lf 10182981059645083369476)) (node (lf 9224227824150015983770) (lf 7896017198347805163550) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778315) (lf 1135017065582624840) (lf 778315) (lf 778315)) (node (lf 2056315) (lf 1130537662458789992) (lf 2056315) (lf 2056315))) (node (node (lf 30239724216359) (lf 12215148598) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 9371846801737359360040) (lf 1728707) (lf 1728707)) (node (lf 827427) (lf 108862053597192) (lf 827427) (lf 827427)) (node (lf 3178761) (lf 130853695766536) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 7674737325460087685134) (lf 11074117765)) (node (lf 25841409253391) (lf 123156242038880) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 116559910174766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108407095464) (lf 107762541953046) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1171471) (lf 3359103) (lf 140753863868438) (lf 1171471)) (node (lf 30239992635415) (lf 9298059812248247402512) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933397) (lf 139650191573046) (lf 5704933397) (lf 5704933397)) (node (lf 68727329169461) (lf 138004682637422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 156136825651212) (lf 918826693899681832) (lf 1098992670099800144) (lf 156136825651212)) (node (lf 16980091053) (lf 9371810767442782191646) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 9372081008709192351820) (lf 1663131) (lf 1663131)) (node (lf 141304224653501) (lf 1130538762373087342) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8486285992611741450374) (lf 12886237248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 95669054717996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 698136016963354636) (lf 1925315) (lf 1925315)) (node (lf 3162391) (lf 1107999865461932040) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 108863462883348) (lf 13356032135)) (node (lf 131404458745999) (lf 1144052854756982908) (lf 131404458745999) (lf 131404458745999)) (node (lf 8117504253868195217548) (lf 8265006135112823734324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 138000521789476) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206245908618) (lf 864780748316999696) (lf 7674728330355460833316) (lf 783713206245908618)) (node (lf 1107989974220161190) (lf 138548129792016) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7986667591) (lf 116561118134336) (lf 7986667591) (lf 7986667591)) (node (lf 69827109511283) (lf 1130534361507938372) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1843345) (lf 13087637548) (lf 8707800059272789360708) (lf 1843345)) (node (lf 12819292335) (lf 123155906297886) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 14362280022) (lf 16980353237) (lf 16980353237)) (node (lf 140204310388959) (lf 1044913185854963720) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15637749927) (lf 13423108168) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 105564659515436) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1130534357749841932) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 96766418649100) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 1153049057351761932) (lf 548871)) (node (lf 59926403964965) (lf 1135019264605519939) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 123156845821996) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 1130534357884059662) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3342697) (lf 936839987327189014) (lf 13624270987)) (node (lf 864788446912544912) (lf 9297933711458680799248) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436448785) (lf 1008905280631341108) (lf 5436448785) (lf 5436448785)) (node (lf 140203773485231) (lf 882796796832153638) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14027202705) (lf 810737553727979550) (lf 1062946280223637542) (lf 14027202705)) (node (lf 1548443) (lf 774706005379743774) (lf 1548443) (lf 1548443)) (node (lf 6510256201) (lf 918844283200045128) (lf 6510256201) (lf 6510256201)) (node (lf 135805189939383) (lf 1062963871671484496) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99517413531813) (lf 12080144436) (lf 1153056758496673872) (lf 99517413531813)) (node (lf 1581245) (lf 7379562412976084877352) (lf 1581245) (lf 1581245)) (node (lf 6510338129) (lf 16844488712) (lf 6510338129) (lf 6510338129)) (node (lf 3252619) (lf 96768163627016) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7674584203072756809742) (lf 7158066364012550996100)) (node (lf 130304812916909) (lf 14362632278) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772246155) (lf 8265006131814288850990) (lf 15772246155) (lf 15772246155)) (node (lf 13282196222757368004648) (lf 129752774836244) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 112709673787531) (lf 3277175) (lf 891820483057057814) (lf 112709673787531)) (node (lf 33538661720085) (lf 9371765723749927010320) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008921229187940496) (lf 9371846809433940754486) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880243) (lf 140754334040102) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327047) (lf 10603749406) (lf 1062957276011003972) (lf 30238650327047)) (node (lf 532541) (lf 9371756724247253647390) (lf 532541) (lf 532541)) (node (lf 1810643) (lf 116561923440716) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 140754334580840) (lf 2089211) (lf 2089211))) (node (node (lf 88859811084653856798556166) (lf 900825483422752832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 8265096200508301541416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942147) (lf 127553751547912) (lf 942147) (lf 942147)) (node (lf 3293449) (lf 891820483057057800) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3440975) (lf 9076734911060837531662) (lf 1105927)) (node (lf 11142112669538808283150) (lf 1135030264486920288) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871749) (lf 1008901982096457774) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 138004279394326) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080497675) (lf 3473791) (lf 8707610890496253411364) (lf 2080497675)) (node (lf 65424633159703) (lf 918813496874467344) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852433429) (lf 109964048269376) (lf 7852433429) (lf 7852433429)) (node (lf 134706483601589) (lf 138005219508342) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1288063580368977934) (lf 810742501865848876) (lf 1099005864239333480) (lf 1288063580368977934)) (node (lf 4362592303) (lf 112160789856286) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 123159530176596) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513899808129212) (lf 140754334679156) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 22542605918217) (lf 1135012670153392192) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 9297969755648862617644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 738675560435449868) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326231) (lf 1099005860212703240) (lf 3326231) (lf 3326231)))) (node (node (node (lf 22541129293829) (lf 3375457) (lf 1107999865461932052) (lf 22541129293829)) (node (lf 8781505959783715651726) (lf 9297870661063897497616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 9371810779537410097204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 936838892849070116) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9346855575561) (lf 918813493921603600) (lf 8707800041680603316260) (lf 9346855575561)) (node (lf 1581239) (lf 9372080975723843518480) (lf 1581239) (lf 1581239)) (node (lf 65426781003799) (lf 8265105220901695832128) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440279095) (lf 1130538759554515012) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1335331) (lf 864786790262095907) (lf 9076861041537218084932) (lf 1335331)) (node (lf 17114325167) (lf 138549069316126) (lf 17114325167) (lf 17114325167)) (node (lf 794719) (lf 15033368672) (lf 794719) (lf 794719)) (node (lf 9445881521099197104318) (lf 114354578161672) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15637815465) (lf 1135017065582231619) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 109962706092076) (lf 5436416071) (lf 5436416071)) (node (lf 16443613413) (lf 1130538755796418572) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 140746883776524) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 738668406630432782) (lf 1138821)) (node (lf 11068316684945203691532) (lf 1008922875703066708) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249747652) (lf 138550008840236) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257831) (lf 140747891392526) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140957195) (lf 3260781) (lf 1098969576328445974) (lf 1140957195)) (node (lf 3691421747) (lf 9297942718657935556624) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1135006070466347060) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407344877742) (lf 936839992360697894) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3422724115) (lf 900809546275553310) (lf 1153030367398641702) (lf 3422724115)) (node (lf 1564827) (lf 8264925058224903012382) (lf 1564827) (lf 1564827)) (node (lf 1549291054145634376) (lf 954873080219074632) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1112522164304265398) (lf 1130538760359821392) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125906229502117) (lf 1144013272338382900) (lf 1153056760107286632) (lf 125906229502117)) (node (lf 17248559281) (lf 864783495485456424) (lf 17248559281) (lf 17248559281)) (node (lf 15101305041) (lf 137999715434504) (lf 15101305041) (lf 15101305041)) (node (lf 3326211) (lf 1098969576328445960) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 8560036925811680657422) (lf 2483101701)) (node (lf 130304812884109) (lf 1135024764781297750) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 9371810776238875213870) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757233557544) (lf 134150821412884) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 112711552868493) (lf 3187075) (lf 140750776483862) (lf 112711552868493)) (node (lf 12148170917) (lf 105562780467216) (lf 12148170917) (lf 12148170917)) (node (lf 14430150867) (lf 8265096208204882935862) (lf 14430150867) (lf 14430150867)) (node (lf 68727597867123) (lf 138001998282822) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10256777044238822162438) (lf 1134993975838007326) (lf 140750643134532) (lf 10256777044238822162438)) (node (lf 8389107765) (lf 100066161770526) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 123158993305676) (lf 1827027) (lf 1827027)) (node (lf 68727329366077) (lf 1130537662727225452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 96218610196615) (lf 954868685058244672) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840344261) (lf 963862687287787560) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 130852286480392) (lf 1990885) (lf 1990885)) (node (lf 3162383) (lf 140750642249736) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 1153055654555844622) (lf 4764803079)) (node (lf 97318524510351) (lf 16912449603) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 138550143057966) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 134150821412886) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387275) (lf 734173610343907344) (lf 891809494249029668) (lf 96216999387275)) (node (lf 11437512780695877238806) (lf 954842293893496848) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269653364932) (lf 7896125303430559924288) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134705544077493) (lf 1130512371275055172) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12819095695) (lf 918828887084392492) (lf 140753461706862) (lf 12819095695)) (node (lf 4228309023) (lf 116558836432926) (lf 4228309023) (lf 4228309023)) (node (lf 761941) (lf 14228062292) (lf 761941) (lf 761941)) (node (lf 69826975227967) (lf 96766418583560) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1333088032240467976) (lf 918844280247222307) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 127008023060679) (lf 7896026213243641315372) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 138000521592844) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 1099008059235991560) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 1108015258624950292) (lf 9740205138888510980100)) (node (lf 106114751783085) (lf 7527028265980833103888) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747471) (lf 9298059832039456702516) (lf 7449747471) (lf 7449747471)) (node (lf 1135037413930598572) (lf 1062939682415673380) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1224988445433233416) (lf 1008895936393117712) (lf 1153035864822644772) (lf 1224988445433233416)) (node (lf 1581225) (lf 7084306415907579953182) (lf 1581225) (lf 1581225)) (node (lf 135804653068487) (lf 123158187999296) (lf 135804653068487) (lf 135804653068487)) (node (lf 65428660084791) (lf 1130517868967493702) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 417827) (lf 1008913530592428078) (lf 1153049061244076102) (lf 417827)) (node (lf 175926223028284) (lf 9372080983420424912926) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523604055) (lf 1144037459111116896) (lf 8523604055) (lf 8523604055)) (node (lf 141304358772929) (lf 91262015422472) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3020251147) (lf 954875284275494988) (lf 3020251147) (lf 3020251147)) (node (lf 4899528713) (lf 7896125292435443646508) (lf 4899528713) (lf 4899528713)) (node (lf 16443547813) (lf 747682759824424974) (lf 16443547813) (lf 16443547813)) (node (lf 3260711) (lf 882802293383659532) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 891790796242731022) (lf 1138823)) (node (lf 97318390292621) (lf 14228676692) (lf 97318390292621) (lf 97318390292621)) (node (lf 127557309112518) (lf 9372080991117006307372) (lf 127557309112518) (lf 127557309112518)) (node (lf 16577781959) (lf 137999849668628) (lf 16577781959) (lf 16577781959))) (node (node (lf 3020038157) (lf 3285391) (lf 108863462883350) (lf 3020038157)) (node (lf 16308936883) (lf 7822230214356251344912) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 7896071254737473241142) (lf 123709085556937) (lf 123709085556937)) (node (lf 1990771) (lf 1062940781927301158) (lf 1990771) (lf 1990771))) (node (node (lf 5704425491) (lf 918821190502998046) (lf 9003056034351061729318) (lf 5704425491)) (node (lf 2056371) (lf 9371729702649489375262) (lf 2056371) (lf 2056371)) (node (lf 1549304248956256328) (lf 123158724870216) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121147509) (lf 1130533264412213352) (lf 8121147509) (lf 8121147509))) (node (node (lf 8412490009117514285188) (lf 954863187500105782) (lf 1153056760912593012) (lf 8412490009117514285188)) (node (lf 680003) (lf 7822320299542938452008) (lf 680003) (lf 680003)) (node (lf 843877) (lf 11812167688) (lf 843877) (lf 843877)) (node (lf 3482023) (lf 108863462883336) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 1062946278613024782) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 15033172003) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162573) (lf 8265060175009817395246) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108541542568) (lf 91269867290646) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 140753058463766) (lf 7527046280383705464964)) (node (lf 16443220149) (lf 7527172381168909221904) (lf 16443220149) (lf 16443220149)) (node (lf 14430134419) (lf 123157516910646) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867061) (lf 138004279984232) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6241296397) (lf 878297596123529256) (lf 1098987172541661254) (lf 6241296397)) (node (lf 12953559213) (lf 7379562407478526738462) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 13691191372) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 140753327317100) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100617059360903) (lf 1008911876090232867) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907571875973) (lf 138549740404776) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 135250333057032) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 140750776483848) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764917767) (lf 3277145) (lf 96768029392916) (lf 4764917767)) (node (lf 105015240155279) (lf 17046683715) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960629957) (lf 100067638165556) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845590572) (lf 17181925398) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 96217938911367) (lf 774698305241579536) (lf 1071953479344177188) (lf 96217938911367)) (node (lf 16577454263) (lf 963849493148254224) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269653364932) (lf 9298077853035035983936) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1103514964915290292) (lf 1130531062973005892) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1581215) (lf 963864884028997667) (lf 7674737355146901635140) (lf 1581215)) (node (lf 8523341855) (lf 8265105202209998159902) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 1144030862041350228) (lf 15101305045) (lf 15101305045)) (node (lf 141304358953183) (lf 738668406630367240) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11342766245) (lf 963880277192015939) (lf 11342766245) (lf 11342766245)) (node (lf 963880284776317062) (lf 7379562415175108132908) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 936833944040112140) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 140753863868424) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205152083120300036) (lf 3228003) (lf 891802890870751254) (lf 9740205152083120300036)) (node (lf 106114751783057) (lf 9371702673355143708688) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449665551) (lf 9371864822732938641460) (lf 7449665551) (lf 7449665551)) (node (lf 1135037413527748780) (lf 1130534359360454692) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 97316511015053) (lf 13087408144) (lf 1153049058962374692) (lf 97316511015053)) (node (lf 1007677) (lf 8264898036627138740254) (lf 1007677) (lf 1007677)) (node (lf 135254360342726) (lf 12885884992) (lf 135254360342726) (lf 135254360342726)) (node (lf 113039213253971786519593014) (lf 1130533262130511942) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1466531) (lf 95665565057059) (lf 8707908152260916215888) (lf 1466531)) (node (lf 21475369022) (lf 7379481348182792060968) (lf 21475369022) (lf 21475369022)) (node (lf 8523603999) (lf 1144052852273938552) (lf 8523603999) (lf 8523603999)) (node (lf 1157564759124213952) (lf 17180049416) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 11745468587) (lf 1008918477656555596) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 9371864818334892130348) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 882790748645785614) (lf 7986815079) (lf 7986815079)) (node (lf 3375405) (lf 1062946278478807052) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 9002947933666353479692) (lf 155653)) (node (lf 8633859947400709554314) (lf 112161125761100) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416009) (lf 117659287601196) (lf 5436416009) (lf 5436416009)) (node (lf 7449927719) (lf 1044920335231418382) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3211625) (lf 96768163627030) (lf 9597722763)) (node (lf 7084346957107568115856) (lf 7822194185559232315408) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12322920488879004368910) (lf 117659824472116) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 69826438291503) (lf 140754334023716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456909) (lf 1143993478645571600) (lf 891809494383247398) (lf 11879456909)) (node (lf 1564861) (lf 7527046288075924013086) (lf 1564861) (lf 1564861)) (node (lf 6510272585) (lf 9372081002112122585152) (lf 6510272585) (lf 6510272585)) (node (lf 140204310323415) (lf 140754334302278) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88255274378863047984037892) (lf 1008905283517022260) (lf 1153052360450097232) (lf 88255274378863047984037892)) (node (lf 12953575601) (lf 810740299956912168) (lf 12953575601) (lf 12953575601)) (node (lf 14967038111) (lf 85221680726024) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 1098968476816801800) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3522881) (lf 140747017994254) (lf 1335435)) (node (lf 97318390243469) (lf 1144030864524427348) (lf 97318390243469) (lf 97318390243469)) (node (lf 614411) (lf 7379517380278345973806) (lf 614411) (lf 614411)) (node (lf 57731139051561) (lf 138002668584980) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5167751181) (lf 3162487) (lf 134152230699030) (lf 5167751181)) (node (lf 1482805) (lf 7822239221555506102288) (lf 1482805) (lf 1482805)) (node (lf 114912656949392) (lf 7896107283534492270646) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443662547) (lf 1130537658029604902) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327059) (lf 963857187447791646) (lf 1153056755678101542) (lf 30238650327059)) (node (lf 1548349) (lf 98966650126366) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 1144024264971583560) (lf 680011) (lf 680011)) (node (lf 1024123) (lf 1108013062084804712) (lf 1024123) (lf 1024123))) (node (node (lf 30239724199943) (lf 100066497855542) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 7822338313941447966760) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 138001997414408) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 134152230699016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3539277) (lf 9076689875064563744782) (lf 13221601413)) (node (lf 61026049810447) (lf 123153356161091) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947084) (lf 8265105211006091182126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 138001863180310) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603766799) (lf 3383707) (lf 140753998102550) (lf 25840603766799)) (node (lf 65424633258023) (lf 9371846788543219826704) (lf 65424633258023) (lf 65424633258023)) (node (lf 46734814781461) (lf 1135007169977974838) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434528969722038816768052) (lf 134152231018612) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1302559) (lf 11275624488) (lf 1107999869354557520) (lf 1302559)) (node (lf 1135012671898681516) (lf 8265042151815214858270) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 9224371956932425629850) (lf 117661971955796) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131228) (lf 140754334629998) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8486322021408760414342) (lf 12885450816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 7084360466799689891884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 85221546557452) (lf 1925283) (lf 1925283)) (node (lf 3211543) (lf 140751447654408) (lf 3211543) (lf 3211543)))) (node (node (node (lf 108862792384647) (lf 3490139) (lf 114361021104148) (lf 108862792384647)) (node (lf 7010555477762724118670) (lf 6198817656675055681552) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 105565196386356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 882795697320525860) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206245908614) (lf 864770297789153296) (lf 7674737337554715590692) (lf 783713206245908614)) (node (lf 12953510069) (lf 139647641436176) (lf 12953510069) (lf 12953510069)) (node (lf 5839052823) (lf 954868682172563520) (lf 5839052823) (lf 5839052823)) (node (lf 66528440377399) (lf 1098986071620747332) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1843393) (lf 94568939716652) (lf 1153035866970128452) (lf 1843393)) (node (lf 12819292319) (lf 1008893186003435550) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 138552827412566) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106334) (lf 1062927584632881160) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11879653541) (lf 13422362691) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 864785694508711980) (lf 4899528773) (lf 4899528773)) (node (lf 16443580645) (lf 1098963530625744908) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 882782497342128140) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 9076861010750892507148) (lf 155659)) (node (lf 59926403964941) (lf 963886874261880867) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 1008900882584829996) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1098963530759962638) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3178861) (lf 1044926379994693654) (lf 13624500363)) (node (lf 864788446912512144) (lf 9371720687753653223440) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6510223433) (lf 9371954894725486215220) (lf 6510223433) (lf 6510223433)) (node (lf 140203773452463) (lf 1130511269750145062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 936845489248256140) (lf 819744752982736926) (lf 1098975077242667046) (lf 936845489248256140)) (node (lf 2056381) (lf 9297933719155262193694) (lf 2056381) (lf 2056381)) (node (lf 8120967253) (lf 9298077857433082495048) (lf 8120967253) (lf 8120967253)) (node (lf 1144050111280365782) (lf 1130533262801600592) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 95119098552453) (lf 98966986227764) (lf 8781713156148537688168) (lf 95119098552453)) (node (lf 1581233) (lf 7822284270745919422504) (lf 1581233) (lf 1581233)) (node (lf 1585320401457348688) (lf 10402054152) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260675) (lf 936839987327189000) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3227973) (lf 8560027918612425900046) (lf 1089541)) (node (lf 130304007577741) (lf 14362001475) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053954476615417994) (lf 105564793733166) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282128667113555558440) (lf 138004547862548) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552835723) (lf 3342711) (lf 140750642249750) (lf 112711552835723)) (node (lf 64324987297813) (lf 7379562399781945344016) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 8265060179407863906358) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 107763951951940) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 13087522846) (lf 1071964475265761348) (lf 47832447049751)) (node (lf 8389140541) (lf 7822239229252087496734) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 8265105227498765598796) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 1071986464089030764) (lf 2056435) (lf 2056435))) (node (node (lf 88859811120682653817520134) (lf 900827140743299136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 116559507521576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 138004279394312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 936856480001851400) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1153035863346249742) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 1335416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 112713566560397) (lf 9298167915131978907694) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 129752774836246) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080497671) (lf 3506559) (lf 9002758795676143108132) (lf 2080497671)) (node (lf 11437260579116744491030) (lf 9298077826646756917264) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 64327135043605) (lf 900825486644019264) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 17181311131) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1288081172555022350) (lf 819749701120606252) (lf 140753059053672) (lf 1288081172555022350)) (node (lf 4362592287) (lf 918821193455861790) (lf 4362592287) (lf 4362592287)) (node (lf 794717) (lf 1008922872817385556) (lf 794717) (lf 794717)) (node (lf 9335178535360133824700) (lf 140754334695542) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57727112241189) (lf 1135012667535679552) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 9371756731943835041836) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1130494775330652172) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 1108013059601661960) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134925950981) (lf 3408225) (lf 140751447654420) (lf 40134925950981)) (node (lf 8781505959783715618958) (lf 6420223621556246741008) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747531) (lf 7822320306140008218676) (lf 7449747531) (lf 7449747531)) (node (lf 130307497500845) (lf 1130517866685792292) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898509) (lf 954852740864573456) (lf 8781587017975575740452) (lf 44531361898509)) (node (lf 1499305) (lf 6346436652957855711262) (lf 1499305) (lf 1499305)) (node (lf 65426780905495) (lf 117660629778496) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440148023) (lf 140750642962500) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 303139) (lf 864786796906020910) (lf 8560226107782356140102) (lf 303139)) (node (lf 17114325151) (lf 139648580960286) (lf 17114325151) (lf 17114325151)) (node (lf 8523620447) (lf 138553498501216) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 129749619998728) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1044931881915957412) (lf 1135017070347386952) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729796874311) (lf 900814491527741484) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 140747891376140) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 792723703766220812) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 747675606019391502) (lf 1204357)) (node (lf 11068532865973856059428) (lf 14227767331) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114362699792580) (lf 139649520484396) (lf 114362699792580) (lf 114362699792580)) (node (lf 16577847527) (lf 10402054164) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020005387) (lf 3309933) (lf 1107976775717404694) (lf 3020005387)) (node (lf 92487031301390908245950482) (lf 7084360451406527102992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395921) (lf 9372080995515052818484) (lf 53331750395921) (lf 53331750395921)) (node (lf 139654017663150) (lf 1130517866820010022) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14161436819) (lf 900806791725080606) (lf 8560226090190170095654) (lf 14161436819)) (node (lf 2056383) (lf 95668115193886) (lf 2056383) (lf 2056383)) (node (lf 1549304248956272724) (lf 9371900862525073948744) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1144050110474928310) (lf 140754334384208) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 125906229436549) (lf 1144013269854871604) (lf 9076870070726705397868) (lf 125906229436549)) (node (lf 565315) (lf 9298023796645367906344) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 91269867290632) (lf 17248821469) (lf 17248821469)) (node (lf 3350935) (lf 1107976775717404680) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 882802293517877262) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 1135024762163740739) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140421) (lf 109962840309806) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108608430249) (lf 135250333057044) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552835717) (lf 3219847) (lf 1107999865461932054) (lf 112711552835717)) (node (lf 16443154611) (lf 864770301345923088) (lf 16443154611) (lf 16443154611)) (node (lf 16309199059) (lf 116560447045686) (lf 16309199059) (lf 16309199059)) (node (lf 66528306159669) (lf 114361021718608) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1302683) (lf 1144021518340046878) (lf 936857585956028486) (lf 1302683)) (node (lf 499757) (lf 819742001653530654) (lf 499757) (lf 499757)) (node (lf 1827019) (lf 1008918474770874444) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347516) (lf 1108015261108060268) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 127005338443943) (lf 954868679756505152) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 123156577386536) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 130850138996744) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 936857579513495560) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543626759) (lf 3490135) (lf 91262015422484) (lf 1543626759)) (node (lf 105015240155303) (lf 16913031292) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 139649654702126) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478765) (lf 135250333057046) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 87420906365063) (lf 711647910458277904) (lf 936845490522816548) (lf 87420906365063)) (node (lf 12282388647) (lf 9298113855443775946768) (lf 12282388647) (lf 12282388647)) (node (lf 120960574963908) (lf 8265060184905422045248) (lf 120960574963908) (lf 120960574963908)) (node (lf 1135041812513980628) (lf 936856485035114564) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14966579343) (lf 918841537910636588) (lf 1108019660563857524) (lf 14966579343)) (node (lf 8523341879) (lf 954849990474891294) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 138552693194836) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902398014) (lf 936825693675814920) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1333122667058085924) (lf 918844288233209928) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 118210990497927) (lf 8264961094718503436332) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 882790748511567884) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 1108015258624950280) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 140753998102548) (lf 79791760605864921497911300)) (node (lf 97318524526737) (lf 7822176171160722800656) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449698375) (lf 9371846808334429126708) (lf 7449698375) (lf 7449698375)) (node (lf 1067481769849749676) (lf 1130533259848810532) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1225023080250851340) (lf 9663963152) (lf 8707908128071660404772) (lf 1225023080250851340)) (node (lf 105565331554472) (lf 7379454321087469649950) (lf 105565331554472) (lf 105565331554472)) (node (lf 1108007568553951430) (lf 1008911877701107776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975031351) (lf 1044943975603830854) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 11677319203) (lf 9076861042636729712710) (lf 1351843)) (node (lf 175926223028284) (lf 7084324435803647606824) (lf 175926223028284) (lf 175926223028284)) (node (lf 6376054815) (lf 9372081019704308629600) (lf 6376054815) (lf 6376054815)) (node (lf 141304224555201) (lf 11811340296) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7181017131) (lf 963882481382768716) (lf 7181017131) (lf 7181017131)) (node (lf 57729259986953) (lf 8265060173910305767468) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1130494775464869902) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 891809492638416908) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 936826793187524622) (lf 1204359)) (node (lf 95119232770189) (lf 116559172272212) (lf 95119232770189) (lf 95119232770189)) (node (lf 127557309112516) (lf 7822230230848925761582) (lf 127557309112516) (lf 127557309112516)) (node (lf 16577781927) (lf 11812429844) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167521805) (lf 3482023) (lf 114361021104150) (lf 5167521805)) (node (lf 12282388627) (lf 98965710602256) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 8265006136212335362102) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986913395) (lf 1130533259983028262) (lf 7986913395) (lf 7986913395))) (node (node (lf 3556941829) (lf 954852741804097566) (lf 9076843010646034153510) (lf 3556941829)) (node (lf 1400987) (lf 7084360459103108497438) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 13422755912) (lf 778333) (lf 778333)) (node (lf 8121147497) (lf 1071984265065775208) (lf 8121147497) (lf 8121147497))) (node (node (lf 8412526037914533249156) (lf 963870386754863158) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 7896107275837910876200) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 16845766664) (lf 876645) (lf 876645)) (node (lf 3514795) (lf 114361021104136) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 1098975075632054286) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 15033720928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59929625468997) (lf 112161863598126) (lf 59929625468997) (lf 59929625468997)) (node (lf 1049465172316979368) (lf 137999849668630) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891648401546) (lf 3441021) (lf 1108015258624950294) (lf 918828891648401546)) (node (lf 16443154597) (lf 7822320286348798918672) (lf 16443154597) (lf 16443154597)) (node (lf 16309182611) (lf 1008906380142968886) (lf 16309182611) (lf 16309182611)) (node (lf 66528306044981) (lf 129754184507500) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 156134677839884) (lf 810740295393411107) (lf 1107994371796418630) (lf 156134677839884)) (node (lf 16980123837) (lf 7527136360068471586846) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 138552156323916) (lf 2056403) (lf 2056403)) (node (lf 141304224719085) (lf 1099009161364930670) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005875364007) (lf 1008911880586788928) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 139649252048936) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 138005219033096) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 1044949469739221000) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3342681) (lf 936838887815544852) (lf 4765048839)) (node (lf 131403519221903) (lf 138549404860536) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 7527136372163099492404) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429720636300764741676) (lf 747687708499165220) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6420178585566483398790) (lf 783705504496336912) (lf 1098975077108449316) (lf 6420178585566483398790)) (node (lf 16577388711) (lf 123154966773776) (lf 16577388711) (lf 16577388711)) (node (lf 134155184283844) (lf 9371864829330008408128) (lf 134155184283844) (lf 134155184283844)) (node (lf 9298262528114529304756) (lf 1062957274601717828) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1843359) (lf 963864889196724268) (lf 8560181070686570725444) (lf 1843359)) (node (lf 12953575599) (lf 117658348077086) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 9372081013107238862932) (lf 15101305037) (lf 15101305037)) (node (lf 141304358953151) (lf 747675606019325960) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 128104447402149) (lf 963880284506996808) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035937878814244998) (lf 7527136367765052981292) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 1130517865075179532) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 140753998102536) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1138699) (lf 3260771) (lf 936838887815544854) (lf 1138699)) (node (lf 106114751766697) (lf 6641602564839673528336) (lf 106114751766697) (lf 106114751766697)) (node (lf 12322920488879407054918) (lf 8265096207105371308084) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1957999) (lf 1130537657895387172) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 89619862323216) (lf 9076861023945032040484) (lf 114908697059469)) (node (lf 516147) (lf 756691606870229022) (lf 516147) (lf 516147)) (node (lf 135254830145734) (lf 138551351017536) (lf 135254830145734) (lf 135254830145734)) (node (lf 113038991888536552793096246) (lf 1130534361642156102) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1351717) (lf 819754099167117364) (lf 9076843033735778336848) (lf 1351717)) (node (lf 21475369020) (lf 95668786282536) (lf 21475369020) (lf 21475369020)) (node (lf 15101321431) (lf 11812429947) (lf 15101321431) (lf 15101321431)) (node (lf 1157564759124213952) (lf 96768029392904) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 11611234443) (lf 1008918479804039244) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 7896161321232462676012) (lf 7047028805) (lf 7047028805)) (node (lf 7047274567) (lf 1130511268139532302) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 1098975075497836556) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 9076734909961325903884) (lf 286725)) (node (lf 1417261) (lf 112163273244748) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 963864886311043116) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 1130531059349127182) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 3228009) (lf 882796790993436694) (lf 13624254603)) (node (lf 864788446912544936) (lf 94567664025616) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1712209) (lf 9298122882434240004148) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 96768164585510) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 756694358199435294) (lf 936845490657034278) (lf 14026940557)) (node (lf 1548467) (lf 7895981169550786134046) (lf 1548467) (lf 1548467)) (node (lf 8120967255) (lf 7822338331533634011208) (lf 8120967255) (lf 8120967255)) (node (lf 140204310323383) (lf 1044949473161969744) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274414891845003001860) (lf 1008913530995081268) (lf 9076897076931306881104) (lf 88255274414891845003001860)) (node (lf 17248559295) (lf 9297969753449839362088) (lf 17248559295) (lf 17248559295)) (node (lf 17114587295) (lf 137998238859272) (lf 17114587295) (lf 17114587295)) (node (lf 3195139) (lf 1107975676205760520) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3547567) (lf 6125057700878335901710) (lf 1597579)) (node (lf 130304007577765) (lf 1008923975214694486) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 8264961095818015064110) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 127553751547924) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000834017446539126980612) (lf 3228023) (lf 135251742343190) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 100065222246416) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734800) (lf 109963377180726) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662515) (lf 1130538757541249062) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371475) (lf 1008895937332641822) (lf 891820490170613828) (lf 47830836371475)) (node (lf 4362575925) (lf 810734802398773278) (lf 4362575925) (lf 4362575925)) (node (lf 12765696389844770111562) (lf 9372081006510169096264) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1040507) (lf 1130538761970434152) (lf 1040507) (lf 1040507))) (node (node (lf 56628540203047) (lf 1135007172595253302) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943860034904130) (lf 9371864816135868874792) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843843) (lf 114359611817992) (lf 843843) (lf 843843)) (node (lf 3227913) (lf 135251742343176) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 8560226076996030562318) (lf 13221798021)) (node (lf 34637770711055) (lf 1135030262339436640) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 117659421818926) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 108862053597206) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080514063) (lf 3408255) (lf 792724804888477732) (lf 2080514063)) (node (lf 65424633258007) (lf 7822338300747308433424) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852433477) (lf 7822320312737077985344) (lf 7852433477) (lf 7852433477)) (node (lf 139104664576213) (lf 138005085290612) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 34636696838159) (lf 11274838056) (lf 140751448440912) (lf 34636696838159)) (node (lf 1564735) (lf 109961766567966) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 963886876543598676) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131196) (lf 1130538762775740532) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8486322024707295297670) (lf 13087801408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 7896017206044386557996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 137998104690700) (lf 1990851) (lf 1990851)) (node (lf 3277079) (lf 1062977062656868360) (lf 3277079) (lf 3277079)))) (node (node (node (lf 22541129293831) (lf 3539291) (lf 135251742343188) (lf 22541129293831)) (node (lf 8781505959783715651750) (lf 86871082516496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 864790092555223092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 891802896575283236) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783713206178758790) (lf 900799095143686160) (lf 9076689887159191650340) (lf 783713206178758790)) (node (lf 1499317) (lf 1134986279257047056) (lf 1499317) (lf 1499317)) (node (lf 7986667543) (lf 9298113881832055013440) (lf 7986667543) (lf 7986667543)) (node (lf 69827109511255) (lf 1130537660042870852) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15101075601) (lf 1135001675037114412) (lf 8707908145663846449220) (lf 15101075601)) (node (lf 17114325175) (lf 9371954882630858309662) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 139652339056726) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 1098956382188716040) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128104984289445) (lf 13423370312) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259987013) (lf 9298023798844391161900) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1130537656284774412) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 936825693675880460) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 78066802130958) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 963886879429279828) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035271) (lf 9371954890327439704108) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1130537656418992142) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3195245) (lf 1062940778772611094) (lf 7453250302387237781643)) (node (lf 864788446778294416) (lf 95667175669776) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436416017) (lf 12080578612) (lf 5436416017) (lf 5436416017)) (node (lf 139654017663206) (lf 891803996086911014) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1204243) (lf 864780749256523806) (lf 140749300875302) (lf 1204243)) (node (lf 1564851) (lf 7084333437505344225310) (lf 1564851) (lf 1564851)) (node (lf 8120868937) (lf 9371864833728054919240) (lf 8120868937) (lf 8120868937)) (node (lf 1144050111280365750) (lf 1130534362313244752) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 125905692598437) (lf 1135006073083625524) (lf 9076861061328427384936) (lf 125905692598437)) (node (lf 17248559281) (lf 8265006128515753967656) (lf 17248559281) (lf 17248559281)) (node (lf 15101321425) (lf 16844505096) (lf 15101321425) (lf 15101321425)) (node (lf 3293443) (lf 1044926379994693640) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3260741) (lf 792724803412082702) (lf 872488965)) (node (lf 103915460010125) (lf 14362894422) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 864786794020339758) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 130852286480404) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 95117487743109) (lf 3424633) (lf 936857579513495574) (lf 95117487743109)) (node (lf 11363716799950764785700) (lf 7527136352371890192400) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5839167571) (lf 112162400469046) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 138001864065092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256632915856606773254) (lf 89620801847326) (lf 1098986073030033476) (lf 10256632915856606773254)) (node (lf 4094074925) (lf 7896026205547059920926) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 117661435084876) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 1071986461941547116) (lf 2056427) (lf 2056427))) (node (node (lf 88859811120685952352403462) (lf 918839882200670272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 954855488033030184) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 129752774836232) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 1044942872669356040) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 8707908115977032499214) (lf 1543577607)) (node (lf 11142328850567594819598) (lf 983107) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886871693) (lf 9371954891426951331886) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 138004547862550) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154370575) (lf 3539327) (lf 1153012775078117412) (lf 3154370575)) (node (lf 11437512784544503578662) (lf 9371864802941729341456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134704470319301) (lf 9371846814931498893376) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 17181925552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1288081174635470870) (lf 864785697394393132) (lf 1108015262517346412) (lf 1288081174635470870)) (node (lf 8523358271) (lf 9371864810638310735902) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 9298167936022699835476) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 738667307118723080) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241161) (lf 1144019869408149568) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839069255) (lf 7084369473998944649260) (lf 5839069255) (lf 5839069255)) (node (lf 7315726437) (lf 96767426265100) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 140753058463752) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 1062977062656868372) (lf 40134926016521)) (node (lf 8781505959233624260750) (lf 6715371526736136437776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747527) (lf 109963242962996) (lf 7449747527) (lf 7449747527)) (node (lf 139104127393965) (lf 1044925283906158628) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898505) (lf 963859940119330832) (lf 9002947946860493013028) (lf 44531361898505)) (node (lf 1581237) (lf 6420223629252828135454) (lf 1581237) (lf 1581237)) (node (lf 103367511432038389123694614) (lf 963875881427320896) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975260759) (lf 140754334285892) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 319523) (lf 918829986596020270) (lf 9076734941847163109446) (lf 319523)) (node (lf 9371810785588483047582) (lf 1134993975838441502) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338079) (lf 139653010145376) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002337) (lf 17180033032) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1400875) (lf 1144024264971190339) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 9371846803936382615596) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 85221680775182) (lf 15906676901) (lf 15906676901)) (node (lf 3162407) (lf 7674584201973245181964) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 96766552883214) (lf 1335429)) (node (lf 11068532865973856059404) (lf 14228414548) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747652) (lf 1135001672419835948) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911047) (lf 90170355646484) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167489035) (lf 3162479) (lf 140748628738070) (lf 5167489035)) (node (lf 12282405043) (lf 7379508356586416799760) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 7527136373262611120182) (lf 53331750363153) (lf 53331750363153)) (node (lf 139654017630382) (lf 1044926383417786406) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 115460667555987) (lf 900827138461597726) (lf 1153035864956862502) (lf 115460667555987)) (node (lf 1466539) (lf 783713204634501150) (lf 1466539) (lf 1466539)) (node (lf 1549304248285167688) (lf 117661166649416) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9372058511608756486326) (lf 1062977065811017832) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6641602578041397330052) (lf 864791188308672547) (lf 9076897092324469669996) (lf 6641602578041397330052)) (node (lf 581699) (lf 9371810772940340330536) (lf 581699) (lf 581699)) (node (lf 17248821457) (lf 137999849668616) (lf 17248821457) (lf 17248821457)) (node (lf 3416479) (lf 140748628738056) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 936845489046421518) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 1135024766928781398) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 9371846805035894243374) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 17181925396) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 774698310208405636) (lf 3375485) (lf 140751447654422) (lf 774698310208405636)) (node (lf 134702322573477) (lf 9298023783451228373008) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 954863184614424630) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415221) (lf 138002669371472) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269907) (lf 774711505823563816) (lf 1062958375522631750) (lf 1269907)) (node (lf 8389107757) (lf 9297978755151535980574) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 9298167931624653324364) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675216444) (lf 1108015258960576620) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100616656707719) (lf 963875879145439267) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377215173) (lf 1008898683561574440) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 138004682096648) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 1044943972181000200) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3178841) (lf 11811340308) (lf 2617368583)) (node (lf 97318524477583) (lf 17046683683) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301325) (lf 9372080992216517935150) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792233005) (lf 17181138966) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96216999387271) (lf 756694357259911184) (lf 1044931881579905060) (lf 96216999387271)) (node (lf 16577388723) (lf 9371900831738748370960) (lf 16577388723) (lf 16577388723)) (node (lf 134155184283858) (lf 112163071557696) (lf 134155184283858) (lf 134155184283858)) (node (lf 1135041812513980596) (lf 1130517868833275972) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 999903581552459918) (lf 954857689941966892) (lf 140753864360052) (lf 999903581552459918)) (node (lf 4228243487) (lf 9298113863140357341214) (lf 4228243487) (lf 4228243487)) (node (lf 761933) (lf 139652204838996) (lf 761933) (lf 761933)) (node (lf 14093884496544365527102) (lf 1044912086343319560) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1333122667058069512) (lf 954873085252239432) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 127007083520135) (lf 100067101294636) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852630117) (lf 1130511268005314572) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 140753326931976) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205152082650513412) (lf 3162467) (lf 747687700647411734) (lf 9740205152082650513412)) (node (lf 106114751783081) (lf 92368640737296) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449698319) (lf 8265060178308352278580) (lf 7449698319) (lf 7449698319)) (node (lf 1135037413930401964) (lf 1071946881670430756) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1225023080250851336) (lf 10939924496) (lf 9003056033251550101540) (lf 1225023080250851336)) (node (lf 516157) (lf 7527028273677414498334) (lf 516157) (lf 516157)) (node (lf 122060220809414) (lf 9298167925027583557696) (lf 122060220809414) (lf 122060220809414)) (node (lf 65427854778423) (lf 1130531063107223622) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1368227) (lf 11678277678) (lf 1153051260267364422) (lf 1368227)) (node (lf 175926223028284) (lf 7379472340983537303592) (lf 175926223028284) (lf 175926223028284)) (node (lf 1040479) (lf 16912449656) (lf 1040479) (lf 1040479)) (node (lf 141304291885280) (lf 127550328324104) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 3154468875) (lf 963882476215304259) (lf 3154468875) (lf 3154468875)) (node (lf 5436416069) (lf 112161729380396) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 96767426281486) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 936845488912203788) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1044913185855029262) (lf 1335431)) (node (lf 130303739125925) (lf 116556286296131) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 8264952088618760306734) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 16845766676) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 3228021) (lf 127555160834070) (lf 42334217707533)) (node (lf 16308953267) (lf 810727105817378832) (lf 16308953267) (lf 16308953267)) (node (lf 123709085524113) (lf 105565330604086) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986896979) (lf 1071947981182058534) (lf 7986896979) (lf 7986896979))) (node (node (lf 5704425477) (lf 954849988058832926) (lf 1153049059096592422) (lf 5704425477)) (node (lf 2056363) (lf 7527082316872943042590) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 138551887888456) (lf 761931) (lf 761931)) (node (lf 8121131113) (lf 1130534363923857512) (lf 8121131113) (lf 8121131113))) (node (node (lf 8412526040113556504708) (lf 963870381587324982) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 109962437656616) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 107762541953032) (lf 942181) (lf 942181)) (node (lf 3547567) (lf 127555160834056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 1107982274886811662) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 15033172035) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 9371864819434403758126) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 11812429846) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891447050372) (lf 3506557) (lf 140753326931990) (lf 918828891447050372)) (node (lf 1098981675319574692) (lf 109960827043856) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8929188018558074372242) (lf 12214796342) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305913909) (lf 138004548419692) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 156136825323532) (lf 819747494782369827) (lf 140750777352262) (lf 156136825323532)) (node (lf 12685058221) (lf 7822284265248361283614) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 139651667968076) (lf 1728667) (lf 1728667)) (node (lf 141304224719037) (lf 1130537662861443182) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6715398561535624495238) (lf 1008911876090257472) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747289221) (lf 1134999473396580392) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 17181138952) (lf 1892515) (lf 1892515)) (node (lf 3195157) (lf 1062963868517138440) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 96768163627028) (lf 11208351879)) (node (lf 131403384971407) (lf 138551552344184) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 7822284277342989189172) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845393964) (lf 1130494776941264932) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 711647915559436422) (lf 810737552788455440) (lf 1107982276363206692) (lf 711647915559436422)) (node (lf 135801968418983) (lf 1008885489422041104) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 7896161332227578953792) (lf 1761367) (lf 1761367)) (node (lf 1135041811574325428) (lf 1130533261996294212) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 15100797073) (lf 1008900885470511148) (lf 1153030369411907652) (lf 15100797073)) (node (lf 12953575583) (lf 963857189729648670) (lf 12953575583) (lf 12953575583)) (node (lf 16980386013) (lf 123159664394326) (lf 16980386013) (lf 16980386013)) (node (lf 141304358887647) (lf 96766552817672) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11879653543) (lf 1008916278633300040) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 7822284272944942678060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1044920335097200652) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 792711609138135052) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006739467) (lf 3309923) (lf 1044925280483049494) (lf 1006739467)) (node (lf 97318390276241) (lf 7084324422609508073488) (lf 97318390276241) (lf 97318390276241)) (node (lf 12322848423588385046542) (lf 116560312827956) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 8523735147) (lf 1107975678689460260) (lf 8523735147) (lf 8523735147))) (node (node (lf 11879456911) (lf 1134996725959720976) (lf 1153052357497307172) (lf 11879456911)) (node (lf 1007679) (lf 6715389548831227346974) (lf 1007679) (lf 1007679)) (node (lf 1108007568553951430) (lf 139650862661696) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310421719) (lf 1130537660177088582) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 29140078370853) (lf 864790095440904244) (lf 1153049061915164752) (lf 29140078370853)) (node (lf 12953575601) (lf 783718702192640040) (lf 12953575601) (lf 12953575601)) (node (lf 17114603743) (lf 129752774959212) (lf 17114603743) (lf 17114603743)) (node (lf 141304291655872) (lf 936838887815544840) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 15772000427) (lf 13691543628) (lf 15772000427) (lf 15772000427)) (node (lf 4899512329) (lf 116559775957036) (lf 4899512329) (lf 4899512329)) (node (lf 7047274535) (lf 1130512367651176462) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 1107982274752593932) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 286727) (lf 3424565) (lf 8707908114877520871436) (lf 286727)) (node (lf 24741897609229) (lf 1135019267223158860) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028745) (lf 9371909854331165917228) (lf 7047028745) (lf 7047028745)) (node (lf 7986798631) (lf 1062934733740933134) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 3309929) (lf 891803990382395414) (lf 11476787339)) (node (lf 797232803100295312) (lf 774698308798349328) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510223437) (lf 123157382692916) (lf 6510223437) (lf 6510223437)) (node (lf 13503584176538450182190) (lf 138000521805862) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 114910844559501) (lf 774708756708950046) (lf 1044931881714122790) (lf 114910844559501)) (node (lf 1548459) (lf 94568603549726) (lf 1548459) (lf 1548459)) (node (lf 8120885321) (lf 112163608428616) (lf 8120885321) (lf 8120885321)) (node (lf 140204310192311) (lf 1130531063778312272) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274414894044026257412) (lf 12080930868) (lf 1153055658985029712) (lf 88255274414894044026257412)) (node (lf 12953559217) (lf 819747499211669544) (lf 12953559217) (lf 12953559217)) (node (lf 1843297) (lf 10402037768) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 140748494503944) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3178821) (lf 792723703900438542) (lf 1597587)) (node (lf 103915728511117) (lf 14362001443) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 7379562416274619760686) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757368004680) (lf 138004279394324) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 95117487743115) (lf 3252619) (lf 17181310998) (lf 95117487743115)) (node (lf 64324987412501) (lf 819734305072136208) (lf 64324987412501) (lf 64324987412501)) (node (lf 123159329702032) (lf 900819989085880374) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880275) (lf 140748629696550) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832446984211) (lf 10940039198) (lf 936856486444400708) (lf 47832446984211)) (node (lf 4362575917) (lf 9297969747952281223198) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 8265096220299510841420) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 140753058881640) (lf 2072827) (lf 2072827))) (node (node (lf 88858040197222780681601030) (lf 1144014371850010678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 7896161319033439420456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843811) (lf 138002668584968) (lf 843811) (lf 843811)) (node (lf 3260681) (lf 17181310984) (lf 3260681) (lf 3260681)))) (node (node (node (lf 107763146522757) (lf 3408207) (lf 9002947934765865107470) (lf 107763146522757)) (node (lf 61026049777679) (lf 1135030259721961539) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 123156980039726) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 127553751547926) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154255887) (lf 3441023) (lf 7674593222366639472676) (lf 3154255887)) (node (lf 65425170161703) (lf 112159850332176) (lf 65425170161703) (lf 65425170161703)) (node (lf 5704818709) (lf 7896107289032050409536) (lf 5704818709) (lf 5704818709)) (node (lf 139104664576181) (lf 135251742646390) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 52228882882575) (lf 1144006672785104936) (lf 1062977067220303976) (lf 52228882882575)) (node (lf 4362592311) (lf 900806794946347038) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 9371909876321398472788) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345000124) (lf 140753864188020) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1384489) (lf 105564055994432) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 98967589650476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 85221546573836) (lf 1990819) (lf 1990819)) (node (lf 3293463) (lf 1071984262045827080) (lf 3293463) (lf 3293463)))) (node (node (node (lf 40133315338247) (lf 3318163) (lf 17181310996) (lf 40133315338247)) (node (lf 8781442908838841073806) (lf 711647914015047696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 9298023803242437673012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 1130512369127571492) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187857) (lf 918823943845543952) (lf 8560226089090658467876) (lf 1187857)) (node (lf 12953510057) (lf 1143993478646005776) (lf 12953510057) (lf 12953510057)) (node (lf 47834326425623) (lf 9371900858127027437632) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511223) (lf 1107993270875504708) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 123158188507280) (lf 1144008874291871788) (lf 1153049061109858372) (lf 123158188507280)) (node (lf 12819226783) (lf 10604183582) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 1144031961552978006) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099733975230) (lf 11811323912) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15637749925) (lf 109964249989192) (lf 15637749925) (lf 15637749925)) (node (lf 40136939708425) (lf 9371810775139363586092) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1107970729880502284) (lf 15638241445) (lf 15638241445)) (node (lf 3260709) (lf 96766418665484) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 96766552866830) (lf 1106053)) (node (lf 59926403915789) (lf 963886874261880899) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 11543707692) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 1130538755930636302) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3244397) (lf 1071947978161569814) (lf 1155085)) (node (lf 1466419) (lf 783705508053106704) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 139650057355316) (lf 6510223377) (lf 6510223377)) (node (lf 1144045712696983726) (lf 1130512369261789222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 864777994370547742) (lf 9076689888258703278118) (lf 1543675923)) (node (lf 1564843) (lf 7895990176750040891422) (lf 1564843) (lf 1564843)) (node (lf 8120967241) (lf 116561655005256) (lf 8120967241) (lf 8120967241)) (node (lf 1144050111280234678) (lf 1130537660848177232) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 99517413499013) (lf 1135006070465912884) (lf 1153055660595642472) (lf 99517413499013)) (node (lf 2105537) (lf 105564391079976) (lf 2105537) (lf 2105537)) (node (lf 17248821471) (lf 90170355646472) (lf 17248821471) (lf 17248821471)) (node (lf 3318163) (lf 1062940778772611080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 7674593210272011567118) (lf 1409359877)) (node (lf 130303739076749) (lf 117655797940291) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 9298023799943902789678) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282196222757367775272) (lf 138004682096660) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 112709673787525) (lf 3449251) (lf 1107994367903711254) (lf 112709673787525)) (node (lf 11363716799950764785684) (lf 7822284257551779889168) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102158438002440724053245970) (lf 918834387595395126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 108863463579718) (lf 2007157) (lf 2007157))) (node (node (lf 10256777031044682629126) (lf 86869472206878) (lf 1107993272284790852) (lf 10256777031044682629126)) (node (lf 499765) (lf 8264961087021922041886) (lf 499765) (lf 499765)) (node (lf 1810587) (lf 963882478497087564) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 1130534364192292972) (lf 2072701) (lf 2072701))) (node (node (lf 100617059377319) (lf 954868679756480547) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 9298113868637915480104) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 138004547862536) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 1062957271447273480) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 9076861011850404134926) (lf 2617319431)) (node (lf 97318524510375) (lf 16912769148) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301381) (lf 11677925422) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 130852286480406) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81604190059559036492267526) (lf 92369916026920) (lf 882802294994272292) (lf 81604190059559036492267526)) (node (lf 11437512784544503578646) (lf 116557896908816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134705007206597) (lf 7822338327135587500096) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 891820488761327684) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1288081174635470862) (lf 918828892922937388) (lf 1108016362028974190) (lf 1288081174635470862)) (node (lf 4228309039) (lf 7896161313535881281566) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 9371954912317672259668) (lf 8389369941) (lf 8389369941)) (node (lf 69826975227999) (lf 747674506507681800) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 57727112224777) (lf 1144019866924638272) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821732469624815622) (lf 7379517379178834346028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 96766419492876) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 1071986461069115400) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740061023700435124228) (lf 3490145) (lf 140753058463764) (lf 9740061023700435124228)) (node (lf 97318524526761) (lf 7084306408210998558736) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436399631) (lf 900818889574252596) (lf 5436399631) (lf 5436399631)) (node (lf 1135037413930598604) (lf 1130531060825522212) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44531361882121) (lf 963849490866397200) (lf 9076734923155465437220) (lf 44531361882121)) (node (lf 1482921) (lf 6641584558137745408030) (lf 1482921) (lf 1482921)) (node (lf 135804116164807) (lf 9298122889031309770816) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260727) (lf 936857584546742342) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 352291) (lf 1008901980485435427) (lf 1153035867104346182) (lf 352291)) (node (lf 1581121) (lf 1144001175227400222) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 1135030259722158176) (lf 778327) (lf 778327)) (node (lf 141304359002305) (lf 90162369576968) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 3154485291) (lf 1144024269602144328) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 7822338316140471222316) (lf 7047028807) (lf 7047028807)) (node (lf 16443547845) (lf 738675560569667598) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 792724803277864972) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 882783596853772302) (lf 1597573)) (node (lf 97318390292645) (lf 14227767363) (lf 97318390292645) (lf 97318390292645)) (node (lf 127556839325892) (lf 1144008871808794668) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040911015) (lf 91269867290644) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957189) (lf 3244399) (lf 107763951239190) (lf 1140957189)) (node (lf 12148170899) (lf 7527082309176361648144) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632368042000) (lf 7822284278442500816950) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1144045712696983726) (lf 1130531060959739942) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3556941843) (lf 918823944785068062) (lf 8707908129171172032550) (lf 3556941843)) (node (lf 1466523) (lf 9297942726354516951070) (lf 1466523) (lf 1466523)) (node (lf 1549304248956272712) (lf 963880279473832008) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 66528440393833) (lf 1062977063663534184) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8412526040113757855906) (lf 864791194952532022) (lf 1153056760375722092) (lf 8412526040113757855906)) (node (lf 614467) (lf 7527172394363048755240) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 11812429832) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3449251) (lf 107763951239176) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 1044931880103510030) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 1144031961552699427) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 7896125293534955274286) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 90170355646486) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918813498284261508) (lf 3391869) (lf 1062977062656868374) (lf 918813498284261508)) (node (lf 12685058213) (lf 9371810759746200797200) (lf 12685058213) (lf 12685058213)) (node (lf 16309215443) (lf 117659958689846) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867093) (lf 127555161251944) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269899) (lf 783718705078321192) (lf 1071965574777389126) (lf 1269899)) (node (lf 1024061) (lf 9371765731446508404766) (lf 1024061) (lf 1024061)) (node (lf 1826971) (lf 9371954907919625748556) (lf 1826971) (lf 1826971)) (node (lf 14020088513050138345532) (lf 1130538762238869612) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127004935774343) (lf 963875884313002048) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111478853765) (lf 11275272232) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 138005084798984) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 1107994367903711240) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617434119) (lf 3211609) (lf 17180049428) (lf 2617434119)) (node (lf 131403519221927) (lf 17046986878) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323533) (lf 7084369478396991160372) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788191944845590604) (lf 17180876822) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 96217938911371) (lf 774708755769425936) (lf 1062946280089419812) (lf 96217938911371)) (node (lf 12819292327) (lf 117657408552976) (lf 12819292327) (lf 12819292327)) (node (lf 134154714497220) (lf 918839885153534016) (lf 134154714497220) (lf 134154714497220)) (node (lf 1135041812513849524) (lf 1044942876092203076) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1302673) (lf 954857684640227372) (lf 140753998577782) (lf 1302673)) (node (lf 8523341871) (lf 9371900839435329765406) (lf 8523341871) (lf 8523341871)) (node (lf 1024093) (lf 1135023662652391508) (lf 1024093) (lf 1024093)) (node (lf 141304358953199) (lf 140746883694600) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 97318121824421) (lf 963880282359513160) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575462789314) (lf 819749698234925100) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 1130512367516958732) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 140753461166088) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205152083120300038) (lf 3195235) (lf 96768029392918) (lf 9740205152083120300038)) (node (lf 97318524493969) (lf 756683910288834576) (lf 97318524493969) (lf 97318524493969)) (node (lf 7449862215) (lf 112162266251316) (lf 7449862215) (lf 7449862215)) (node (lf 9298226494919463764140) (lf 1071946879522947108) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731956877) (lf 9664225296) (lf 9076843009546522525732) (lf 9731956877)) (node (lf 499763) (lf 7822176178857304195102) (lf 499763) (lf 499763)) (node (lf 135254830145746) (lf 9371954901322555981888) (lf 135254830145746) (lf 135254830145746)) (node (lf 113039213253971786519593046) (lf 1062958374113345606) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1400995) (lf 13087653934) (lf 1153056757825585222) (lf 1400995)) (node (lf 175926223028284) (lf 8264916056523206393896) (lf 175926223028284) (lf 175926223028284)) (node (lf 778271) (lf 17046683768) (lf 778271) (lf 778271)) (node (lf 141304291885248) (lf 129749620015112) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 7181033515) (lf 963882483530252364) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874309) (lf 918828890037256236) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 138000521609230) (lf 7449944167) (lf 7449944167)) (node (lf 3457321) (lf 1044931879969292300) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 1071934784021905422) (lf 1597575)) (node (lf 130303739125901) (lf 1135023665269669972) (lf 130303739125901) (lf 130303739125901)) (node (lf 630859) (lf 98967723868206) (lf 630859) (lf 630859)) (node (lf 1908841) (lf 107762541953044) (lf 1908841) (lf 1908841))) (node (node (lf 3020005381) (lf 3277173) (lf 129754184122390) (lf 3020005381)) (node (lf 16308920467) (lf 9297969740255699828752) (lf 16308920467) (lf 16308920467)) (node (lf 123159329734856) (lf 864791192066850870) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986896947) (lf 1130534359494672422) (lf 7986896947) (lf 7986896947))) (node (node (lf 5704687637) (lf 963857187447529502) (lf 9076861025044543668262) (lf 5704687637)) (node (lf 2056347) (lf 7822230222052832739358) (lf 2056347) (lf 2056347)) (node (lf 1007709) (lf 139651399532616) (lf 1007709) (lf 1007709)) (node (lf 1693419988264583272) (lf 1099005862830047336) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1368103) (lf 1008906383028650038) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 900812292504485928) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 138001863180296) (lf 827459) (lf 827459)) (node (lf 3383707) (lf 129754184122376) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 140749300678670) (lf 4630814725)) (node (lf 1433647) (lf 15033983072) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 8265096203806836424750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541313192) (lf 16845766678) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 918828891648401540) (lf 3539325) (lf 140753461166102) (lf 918828891648401540)) (node (lf 1499191) (lf 900799098364952592) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 138550679928886) (lf 1744981) (lf 1744981)) (node (lf 68727329300533) (lf 130853696135278) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 156136825651220) (lf 900812289283219496) (lf 1044949474571255888) (lf 156136825651220)) (node (lf 16980091061) (lf 105563719991326) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 1144026463994839116) (lf 2056395) (lf 2056395)) (node (lf 141304224653533) (lf 1108016360619688046) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8486322024707362447522) (lf 1008913531800387648) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125908377182341) (lf 9372080988917983051816) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990891) (lf 17181925384) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 1098992666072973320) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 107763951239188) (lf 13355835527)) (node (lf 131403384938639) (lf 139648916504696) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 7896071253637961613364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944442740780) (lf 96768030367780) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 783705509597364358) (lf 819744752043212816) (lf 140749300858916) (lf 783705509597364358)) (node (lf 135802505322663) (lf 9664659472) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054807) (lf 8265096213702441074752) (lf 6376054807) (lf 6376054807)) (node (lf 2023543) (lf 1071964473856475204) (lf 2023543) (lf 2023543))) (node (node (lf 1581201) (lf 11544059948) (lf 8560226106682844512324) (lf 1581201)) (node (lf 17114341567) (lf 9298122870339612098590) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 1008923972329013334) (lf 14832804045) (lf 14832804045)) (node (lf 141304358887615) (lf 936826793187459080) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128104984289447) (lf 13422362659) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035945575395639430) (lf 7896071249239915102252) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 1062934733606715404) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 9002650696090946486284) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2885804043) (lf 3342691) (lf 1107975676205760534) (lf 2885804043)) (node (lf 106114751766673) (lf 7379472327789397770256) (lf 106114751766673) (lf 106114751766673)) (node (lf 12322920488879407054862) (lf 954862085102796852) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 69826438324271) (lf 1130538757407031332) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14026940559) (lf 1134986279256612880) (lf 1153056755543883812) (lf 14026940559)) (node (lf 417835) (lf 7084324430306089467934) (lf 417835) (lf 417835)) (node (lf 6510272597) (lf 1135012667536113728) (lf 6510272597) (lf 6510272597)) (node (lf 140204310421687) (lf 1130538759688732742) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 55528894308389) (lf 864790088998453300) (lf 9076861048134287851600) (lf 55528894308389)) (node (lf 1581247) (lf 7084360464600666636328) (lf 1581247) (lf 1581247)) (node (lf 15101321375) (lf 85221546491912) (lf 15101321375) (lf 15101321375)) (node (lf 141304157438144) (lf 1044925280483049480) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 11745452171) (lf 13690830915) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 954857687056285740) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 936833944174329870) (lf 7986864231) (lf 7986864231)) (node (lf 3359023) (lf 140749300662284) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p34058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108424c92269097232442544ed8c8a1a32218c71b0bf248820c4c0ef00ca019c026804f00a201240c4843106a20d3c1a38353068a0afc2768b3915e22c3404c8aff04de48ba4b5c255202d13b604c8af91862309c4b5858509da48cc0e2c729038a185c30d876a89db421427690a895f32be484b922f073648d684c9083246318741ed4af995f216149188585246e09bc91a8b88a46f2f6491ac13302aa0954919d0890812421a918c13302aa0954842443186a20d3c0ac843105e22bb2218c09902b2023c04d83510dea425c218833923fa48c41788af4a463114484d443186a21bd42188b00a45f425c218d09b081242620c4c351069e0d1c077806500ce012c02483a30862062404c80e7011e026c0ad8b3915e22c3457f8b3b093209bc2109227a06a109c06e51f983f209bc1344189886206241a380ef00a2012c3cd8cf0972b230c4344af997ce09bc5ca443182c610c2575c6a90e2121162df86d48f3f07e413444318096014403280ef031205641a8879b08611e762af84d28f3715a42a5847d112e21123c4c6190def0e741ef46f584e209d457546e9873a18741ef452182ea13b630e81c488630bc457c44218ab6126423042d18bee48820c4c4210862148428e82fd05ea03bc033805100960624276879d244e1cdc1a7835305f60bd4026804f00a2012c0048001116a22f43cf879b101221143e982d1090204fc37484c70d0e0e9c8fc889489db1bdc218841d07460d1c1a982f501de019c047805100961e24276879d0dea2126698876d1a751bd637a8bbf18aa35aa39cc8c3108913b639c84ec8f13019c21886f70a4210741d1834706a603bc047804d009e014402588490f1148b6090922b905a48a644c87be911f229c4474d418d421b4a5dfcd6b0cda30223c4c7391a6e058c66d47399ada156c23084991a3d1bd62ca85238ab61182276cd371a821dcc66d418980ce10c437b86f5098e108429185210a3a0bf417d82f509da175c2ed81890e7222f43cd87d3027d062617d852108621bdc03386f5098e14741a38353068a0bd4077804d009e01440258189027e1f2c3cf8809108a0b4424086df0cf635dc39487890ed615f4678484986a221242be858516c1062617d85210a4610c421086f709da176c03386f5098e147420e83a306a20d3c1a38353068a0bd40778065011e0134027805100961e7409f87cb0f3e202442282d109021b7c33d876503122efa5d2c7270e911bd600480010a3230f41d346f1916620a2276c067009a013c028800900020ea4414878710ae145c27686f50de22e92452c61d03851bde025805101de229421084310a42147407786f6a44f002400085d70cb60ea444788a710551bde03388970ded48968f7886a914b000421880670012142c1d388270f06225491285210a3a0bec026804f1149489621085210a3a0d3c1a986e90b161a1c43684810f331e6442547fb91721fea452c2d11012225e3cf885390d2162a407c8c3116913b6168880f09d91bde1a7835305f6013402780510096202442282d10dee12023c4c76f1ae91bde00480010bfe1a1c44a88970f061e2441388a507520e9c2ce84ff0ded203e4298871101d2126394834505f61d9c3b486df0cf60b44240880d115e2122911c82f10ce1fa25dfcbbf18aa336c0ac8b4c98ab158c2334bbf9a0631545df8c1904ea46be19c91fc98f3002400083a70a2a30f641488b310ad1f3e40388af0f9d2e96004800700020ea43e6c5ab235e209a3cac7950f9a04fa0c4c13f0f3a1f3c3cb8807055e488c61e8bf9174a336c0c48c78a447488c681866d17cd488e911866d182d488e62a8bbf1832324c0c4c27503f206223b2c7290ec9488600480010ba20ea4316921f905222cc44147b9826604dc06e479d81321ecc079851b0a3a1ee43ce847ca43b0d341ab8c26a4371ae41988734a433201c45788baa42f07e413252158c1a18da909c1f90cd6063411a46418b5a1c3231fc63f0b5a1902908c5b90b7e1a32907c5ad0b5e1a32906d1a71179482e047865123f94826309870ca40f0ef426d5205916e47d619791f4a4070b84900c31504d947fe0bb817906411e763ce884ca3fb07e411c51fb8fda47e64588826a3ef1c9c1a0866d0e95473e39191cea3eb1c8c2ab86b90e6947461a391d0a3e71e643da80f2a3e3206c8f7c8b90f9947b68ea8372a3d7208407987b78f361eda0c4c189067a08ca8f4c81b100b22e440251e7873e0e842a151e5856247628f0ca7f160247848ed51e38d5e13528f0c0c51601477e14a91d8a3bb03148edc577237d47660fc833d0641475e2ab813ea3ab22dc40d51d386920d1c61151d185220b3a8e7c5570e6947360f4828aa39717bc1e351c98fc61a5645887ec8d271a4c2db869481c3038400c80e2a38f20641b948238f3a208a8e2c78310ea16aa464c89b1191470e1b4835b0eed1ffe46187fea38312c426a48b7917222da8dfc34b237b0ddc8ddc14f237320648dbc8c30fad46d60a791b391961f7e43887de9183230c46051b1867a08d28d7c8b110e946b61bb91ab9182230c40c51a986520ddc04c88210282469e3cd87d28f6702640a080f30f9a22e43d951a5a34a2fdc04d8a86a34b02640518ac886f715a42c5437986f60bd41bc51a38a960ca409f51a18ada0d2c0a6519f884a117a8cec4871a71466e327831b0a85) (ReplayFast.packedGroup 6 0x2256264813e8fd7158c3a447878e4e1d1c3a486a10bd217223c1c7a30d0f00343c387848bff192c215444f8b161d54218c8c110d10f7e1b4876a87b317941e042d190b21e9a033c5d30305001e026800700a2013c84390990096406412a80e700ce038c858425186ca1d92071c3910515019e026800700a2013c84381dd2131001e077804d009e012c0248007213642245ec896a800f0194033804d009e012c02483df2106404c910908b000e423c30a825b0d262e2434884090c8a4214846843d0862424c3ab9094800f013c1ef804d0092012c80992212116420c07382d104a2038c06f8151010e17fc026804f00960f7c809804901ce0944071815302a219ec003806707b22e2461186190d0a1dac65443d9809a013c1ef908305a2012c809804901ce0944071838b01be0224910908b011e102438e90952122056c3bf83d909490946168804f07be0134024804b20264884845908304b2094422785ff871638ec71c871b0e3a424c84a909105aa16543bf873d0641113e1ef82d1009a013c02492212116113c5c486190e36424a227c04d009e0f7c84182d10096404c1c580492442422c073808f0812421438e902f212a424424c8b390efe203c1ecc73b18a90b4602783df009a012402590132442422c71d90831c720e7407385ff01c6037c0a9801101120e2c16890850812113c5c483d90a8616b491d45ff809e0f7c02680492442422c2fb908300ca019c073823f07160b4484284092466423432185cd0c6222043c188950d0e1d3484a85950ef90b46026804f2106019403380e705a21fac21e9075211a078c57f43df87be17fc024804b009a40344b5c61d02ea25aa806c25504ae407a2ffc61d02ea01241ef85ff12d707740e045ff87be0134025804904aa17fc4b581af18f2407416d871b204131e6206863e92d718740ba81dd038517fe1ef825500ca019c026804b12d606bc16d9021201a2e7c2ff840d0812407480b84c7208125ae1ef861d02ea0194033804d009601244b581c303be075c80e87eb20210f7e30e839d009a013c028804923c248841ef8409213a137484b804d02ea0194033804918f21c6c85282db0386428c82a4c7998f24152267c59502cd133626684cf0a85491e2c38166a48b05d430881df0381167637d859d0c59490e2f18638a483008406e504180120004820523f853a0c8291ec55f08c9052e44b814aa46f0cac1bb522f898e1e1c41483aa8ed71ca43b5414986de059a003c2bf01de01340278051009601240a48007203242648438255245d001e15f804d009e012c0248007213642245ec8520800f0e7415f80e7009a013c025804912d6421471c90131c7610241ec844f171216b430a8619211e424c919908d000e038c06f81530022022491b523b89620f1a003c04f009a0124910908b00ca019c11f871b000d25ae026804b00921874290923112d6425a91cc39b02e601140145237878e12862588542889f164422784a0a46b102c8ed523388a2128a450c8b30f791e3e3c788a0a46310245c448758be601141e240078bfe002400385cd0c8618b4440878310ea22542d586ef0d0d414e433882e8293052415f80ef009a013c028804920a642b42909088a0a7052415f804d009e014402490532132421c917c17503ba06f2829c2bf02920134027804b0092148480980e701c2056402482bf0a420134027922121161744841806500ce039c00480070002414c26383ab105e1e3c3f48099030641d40f1828a98f3131c63c522d90ae489e45987e4a44310348edc60f1711428e2e88009000e000426383ab105e07643c790770fd202640c147eb8bee1744003800105a218b404e888903061e4e3c987ea811b04dc0464aff844a0a32129c253049e0c82464d22d0755052607388c915fe05240ad84a495ff03bc026804f00962f6457f50418ba218b490f83aa98f3026c63c414991920524817c04b009a039c2528595204601340278255212905260738149009a059c2ca90a690b3226442c480f811203723ebc80f0fad23260a482bf01de0134027804b11922ce45ec909aa0370e741ec4bd9a03609548444b3982b6039c253842d07460194033804d009e01440258049001200045ec8b392026421c12d840d211e422c2e885f70752309e4148787110618aa59cc367026609540aa8583167206cc0ef86f7082d2f660ad83a300ca019c026804f00a2012c0248009000e000484c9083202a103459c825f213a42842e882d107521c7441790a3214e1e3c0ec877f0fd241dc39d8183041e427a464c09911912e261ce83da95e71cec3bf48c982920afc077808f184e156c1d1806500ce039c0278051009601244648af308c20e7c21380dd208240bc0ba861d03860f6c0ef841a95e7039c24c8bd904de2e24579832923b523260248051009e013402583a31192478684c839d246942a630a861d04c92f665ec832923c1309e0a48b9581ce059a59cc175172906261ce923082930564047806501de062404c814895ff013484d414980960144026816302920afc027804916720ce40fc823302e62bfa5cac1c30c22187420b4aff85e22bfa59cc04b00a201340b18149057e013c02482f1126a2bfe84c88a521051bd65ca87d684eb19ec134414984e21bd413a8b770292152c2b6889695f311f4578c7990fb9225e44b87d69193)) (q (ReplayFast.packedGroup 6 0x4c12976d2ed21c549963069264a5db0144000859f0b324bb2978d0e725ea4bc2993c04d264d4cd63078638a667205c4555331835a08fc1239029071603f41454877916621dc2d5532f8c1a18e2992c17503851e3e3c7882e914722c44515235a46a438297ad2f50c1e071c99690e100664bec863804f0c72178c99290eca5f74bd430792faa65b183c994c40b0bca18f297dc175038e070486982552052012c97d85e50bc64384876932780664c96966925300e14bd687192f50c1a43bc0288605106622c43d092e500e14bd60e38051265e4c9c8638609264a014499683950f56205c41d932925ea0f3a992c2bf264a41ea997d0ef0c0a20cc45887a1265b01c401990e10bca18e2992c051072a138c99283cea657020c07c80dea65316c431c532780a20e540ba8611038641ec15f82db21de4ae42759325906620dc45888990f421f14038800302614c8e30780798bc24c4a03bc6450ce5000603b800100f14c862058636a63f0b6c0e1531d872600cc1d5531b8c8a1a4298cc7f325f14c5e3058690a6274c4c31c52cfa59e19ba986c6a10e761b4a978d0e725e24c34863804f00ee4c563d188b31052476c205931121c14c4e0f490d2a6230e4c019930f8756131c82d530d8c1e05d40f0907b0386013415f82db00ee43bc3d084e511621f04098810f20b54c2e8f787d8a61308041905307a1c24c1620583daa4a7494c414530380664b32980c03307564b3425f90ed0bc61c4a97fc16d0c0e0b240d552f1a5e2439a977d2ef25fb0954875847920514bee30881df0c714be60b6860903554bce30692f2a5ef0e540b6860903560f3c15f92f589ba1c42979c60902da0e543d187ab0f5222cc40b886710ee20ec3f983cf0352137411f92f30e214996871805121de499430252f1a1c64bc4863860900a20e549768076a5e716fc34c86910b56190c87552f1a1c6014403b87ab102e20ec83d839509c60f3c30090eb25de434a302c3950c0a13841e752ef84ae4912917d22f1ef91fb60b687eca45f48bc97781c7039a01b486990c700c2438c2fd839520f6187c024801d001e007c735841909c60f3c41c8867110e189c38d871d21de43b487886a10c360b6c2f79273037e4b141e2824f084a193a977c40700924bbc03090c70bfa416c01792e8a5df4b9487185fb072a012403a92ed8f56205c41d83cf09c641ea975c7a100e94b96017905aa45f43847be83ff00924b9403090c7039a48ba974c07525cf1eac40b88890c5548be019839300ea416c91787a28433089c10c8320a5cb438c2fd90e11efa0ffc019804920f64b8e1c9905b09c6131c1e783ab25c31bc441a52df8e1e1c443098afea5bb219c3f952db8a66117a96ac6130eae4b5493940b9845602e4216845d21c200cc1d452d9801e00642e690e90ba208ac870845d01714b5e2e6862ca5ab16fc34b52d388f243aa968c671259f16fc36952cd8726176c26283aaa597077c86952c98e1a1a242e444fb85461b6227cc4f90a6213ea0c4c06103114b1e25884f6a58b1a842f785c8a587131c1d551cb8736472a960c04d0262000c03a52bf85924aaa95ec031005a3fb295dc395079e04bc94f8836a573181427583cea56f4a4402892b5910e4ace03a92b190ce1ea2957c5e30c794ab6029807d00194aae0b692a6a553496403a52a78bfa015c0d552a58d421c421ebc39d07ad4a8e09892a18fe24a7e44c87c4a53b017c1ed529ba3660532452c06111494a662c184f6a52f103c2f2863695db2bb4633833517852bb61958325064e2f2237cc5f90b9e1a6c31388811162228c37c46dd82e601040ca46d7818a031c57646798dba16c436b46758cf216bc33a52958932156c23447fd91361ff2949c6b90d7a3392948c5fb0c591fb63f680c703514a3e2f9819ca51b020c05a528b8d421b52944c6a10bde1b52943c2d905aa0c82942c5c700514a0e2f5845d0cf14a0640b8888830705ac01b820f030549fe3509272a4fb020c05c527b8e521c9c3bc47138d421b62387c70f0b721c4a59cc35b167149e68a0871d227d49de06f81fb010608ea93ac39b0ab2156c1e4480d915e2032939c6130eae1c32938c4f50e1549be04180b6a4db04dc05b526b89661ab2934c08301b9499e0bb81fb00514996926807687031d7c1c0877ca4c700742e45261872a016c1e7525f8fce227e44c889e852b0a54190525d86120c6c119525b82ea185c2e452598d2a1e8292bc3090a852a7e92b8a9f0d6e2a6292bc6b90d7a2b4a92ac0730fcb1f94929c8b30f45494634a8880a49f01cc926c83311621e82920c01b24810fae20283eb1b45492e8e1924983f2098a91dc5c90e561a9c2a152378c1618e2919c00d0fc622c43c051e186920dca456c32906e91e5e3cb88aca1470e4c1d44fe3806e00fc7f1509d916220ca848c52f0a821182847c16b03051cce3918732a11b182c31b46a38e561a8a844c3930ba20fdc1d446a38d46150a843c5d107f618b2842c6cf0e8d41062c18154817f16141b58768817702ec00880bea05f157c1d78460a03f1ca42c087070ecd40761aa80cd029d405e1a49236a0271b2c36285c8a0230cd432a8736a01b0cac2a485671953162c611c37717b321bc43888208e931ca41af857d0ee21d9c309833b0aba1d24322878695ff15f457f4b3983f209c41344aff8e521dc44b5c35f0ed1) (q (ReplayFast.packedGroup 6 0x416a2cec833176213748698f7d03ba16723dec6a100ca00bc99d933f021e1e8c3d582bf1166205c93988290f7a222487585f72586438497990e90b9a18aa979c5ef261a1cec25f928905460482961c3930ba24b0a419cbb109ba3df403290e3072a17ec02883cf106622c43d092f2a50700cc03a5265a4ca4a0a5d8d07b1762431c9a68f7d009a4d2c979534fa3e20dc29a5c0650bfa1eac3d4881710ce22243f9862d257e173c877934b21d92ec686980650c3e07745d890e30832138c5cd534d9efa41ec032871b21de1c748769349218e013c979934b80ca4d2486385fd0f561ea440b886710761fcc95582bf254a18648719339872a4ce29a4c61b05b64a929a3c033256a421a941c22b25054d160b6824703514d0e26583ab87260eaa0d5c16d03554b663ab870aa45f03a403940b981ce434c7be806500324b6405c922ea68317a498652c181fa03822cec065080e05d445282bf0b3a41ec40b87ab0f924b022cec8ab1112019415f82db21de17e438d859ca67f013499d82d526794a462e7871d25212ec60328175114a0b6c877871b09ca2ec299dc02f00e94ce627183cea66705d416d88a4a64f017c37b531f8c364c7a991c6450eae1a3298cc6470a854c4e03086e8a60f1cec3375281a5021eaa032c0651ef94c06278930087b70e741ed50e78abe13521edc3e107b5019603290e7260e17941fe90e0a60f4c1c873860f00ca0f8431b444f8ad6113a446c8b311194c1e871806507e23df2965c5db09961b0a3d8c8b10f614a8e16484eb25464be2408c00b02590b76461881106010b563e288990f4d0196873806505ba017c8148f7d20f60184863860f0092434c0f4932d21c24c1c1e982d521de0b2427286390726172c3df905a85ab07a47358e690c7216c4965871101ce03a416a82d91fda0864988c38b05194c3e3079312a60b043c263803d02414bc6264851485bb439c16e8064a5df0cf415e52e38d421c2a16ed2e3218e012483d8f7d21c618241ca84e3079e20cc45887a125de20dc44c87c520b6043c09882c921de183416e52ef838e4bca971c1e125c5169e017810f00e21e8445887c10f56205c41d87a311661e141ca83cf025e169c064800ca5cb16fc34852e38c220b72965c5e50bc6438499390ec80cb01947be52658e7643c291ac1751149136e37d93330fe9135e26b852909b5232608784c7026214543e4881710b50f1e1cd83c6905f16bc34847ed862a098a3dfc03d098e043c1d58131104e093e45887c080cb439c932824f00ca4c8c87485d7246916861cd804325e1093e12785a1218e438c02887bf21de1814270883720b641ec44c810f05921f1409847bf838e4c1403245a1849e4bbc869424fa1c6434c972805100ca16842cf859901ce01d43d187ab0f521e84459881710ce22c43c2883b0fe60f3c98c90c70fda06ac81492cb00f60034093907a80f3184431c40699052131c45988570a3101960738079038e0194034824f1fda03a499d90d32052431c1c587bf265a438446482bf02da071c988882f10ce1fcc145823f04b606b430190ea8cb7190c32d47bf849e3fb403c933b218e05b4034806521c618241ca905b20f6138c08783cf106a22cc3c280910019093e03c806900ca071c073824f21a64b8c3df930e8f9b190c3e6530fa18e43bc303932d21c20e4c0b6838b11920afc145823f035a1fbc4598829261d23261c982f30546416c83d810f098e23223dfc079038e4b8c99690e10c1e434c03480e71cd639a4988882d11321efc1c58639051a178c87684c5267e0bcc151905b267241ea99fc2d505b20862971c079049e01a403290e3218e18241ca81c720b641ec08784e325c60f3c87088370bca22643e2813105924cbc877533d821e04c299cc10f0241093e03c81c701ce05d430881c103860d84869824f1cd639a41c582d30642089c14652ef8c2205d40e381c125de438a03cc0792643013483d530783d218fa03cd339218e4c84871807921de039c98390d32552181c0b681a9047e07a41c5828aa6734c848719339260f183c1ce9306a67703a4869933720514ce699090e321a601d40ef932d21c2183c3d188b310524b3492190eca66f095492253358b7616f4014532180a201e48779321218e4cc483d52cb82da1ea443387f325954cc61ca82c925724be496ed2dd10714c868699319a5de491216ec6390c7e179420940798c1a01e416e5315905222cc3d18074a5f70e742f0804308164bc622e83c4a57b013403a42dd85ba431c97890e325f60e743068e6b1cd200ac01992bd21c2179420583dd078a13bc278845b88b6112c2a152fb809e4bea989c5e526414c1e0199306a60313bc2a152fba62a01d2978c2dd218e013c87492f1009e4bce9728074a5e31ea49798867057e4c62965c1a9047e037a16ec60d1cd639a40ba92f121c64b2c0e081c3265a0b74870907b072600cc02680750f4622cc4149301259a0eac87684bf21a6178c35086d3067e094a978c1750c1a4b2c0e092ef21a5499687392f124ca071c2e593352626499497d90c721a6071c87190ef009e172c2d085990c72182c87586051072219c3f9933121de0b2483d5313a4ca071c982c5cb265d4bee97d9264a5eb014430252ed8e761dda932d2ed2646499216fc2dd05be0c82932d2650b964c4a976d0e90bae43841cd92ed0c1e) (ReplayFast.packedGroup 6 0x4dee9268070845b0adc11647ad8f5a02929bcc437172d4dde12787e2984f309c85153758be2066a9b9c52709ed4dc62d68b88a6df0cf48fe536d8bce0662408c0530f62093c40880cea6d7131c1d5422d845a06529b4c4e307d20f3a9b3c5df211e488c1d552c98e3a4b229b2c6110bce4d8e99281c103361fd40cc53618be6066a9afc30f04714d762f98198a6b7088c0cc5359821e01f401a80b9872a02e402c5357807a0e4c087901126094d5623c9172a6a7489c0c247e7a4521f9a9a8d14d269b096c99552d98bfa07340d4480b8f461e849138695030a423c0d481ab065a0a940f7834f0f16202c1674469809e073499d446388c614ac2344add807a4b6256ccad915ba13fc568502984be40a283fc4e320fd4ce644186f10912422202cc05926714d2e34d92cd0df6218c4165347885a19ba99bc29d21a54cc610085c8a643139437d531f9106189a872c5b70cdd41e68729078a61b487c313519b8c26466a97ed20f246d4be630592f78bc218e297ac43521114b762638514a5b3131c1d352d78bc64cba969c38d05194b462ae8742a593173c31352c58b9a189a961c6150ded01a60348824a577156426952b98d421ef295bc55b08bd473e01c91cea55b176c1d552a789ca4372951c30305c14a862f283c48c7b183431e507f89c241fa94ec29b02294a46269853908c1439627184e521c918c6427882a8c5f18c42cc862ea51f01f434352719a2e04ac653526b8b0a0552932c4270119486e7328e670a85480e1b09202a42710dc85152078bc218ea2ffc085089617fa8fbc5d10c55477e96e90eca39f10dc844519ba4221c2a842c2572053185c0e05011a45200321eec61d07b9230e30783dc9173016c97b48958a962252459c613259122c630d9270838707740e148af80b24aea455c3f3256d1ece19987b2813b0e4c04e48a980b64a8a37cc7170df107160ba81c4914f1cb48cd489b873640a244cc3ef252121fe1cd92c490fb016c998487b872a4ae2033c16b00cd21e6391901090e31c9c84247498e922bfa437c55f240d061e0b58186830305ac0c0418582d606121d2c39307490e9e1c983a6875b0e4c1d641ad82da06b20d3c16d034d0f3e1ca83ce835305b40d447538e4a1d4a433c26f24252196391921a8e6b1c8c39a47378e461cda3aac7250ea920961fd88aa8fc320943f047d5904a1f52409c8711025205e438886e8f23205c3c847ab902e1eaa3c6c8670f1920e643388388f8f219c3e34841913621023fbc89b0fed1ed644d87b4900f22bc40348039172200a3c5c8b90f1520fe45c883e902b230c40a480991862022149c8990525218e44c88a8909f229c42747af91661eba3c0c8b10f0116ae43f85aa90c321f42d5485f90f616aa42ec8790b551496432852490a32184292481590ba1492409c8630a49200e42f8524895f21442574301902a0c023c5c81306010a4e4018292801b1e2c00647818f0200323c6c78d00191e463c8800ca1e31cec2f492d0a1df18541eb50ed80b64be2874c3f125e9438e1ce929ca1c305cc94750d38e5649aa0c1c5d903053f8e01d8fe2a08304cc82045ff873e17fa3f5c7270fd540762bb901c92d71ca44b543d987360f6208ac13502291ab639586ac840705dc10147638e521d8a3b3c7290ecd1da63948768838305d40e041bf82ea06fa215c39f085506760b9819c833705cc0cd419782e6065a0ccc173033106f60ba81bc87870e6c1e143c987360f22327c72d0c9d1d1e39387468e8b1c9c3a247438e4e1d0a1eec39d07b90a860bc82a0897b0e8425e419582e606520aac13302a91d2e393874aa18f0cdc8e743c587360f121e0c39b078141ee02e9336a03f0d9480f40bf8e5202fa290c0610a4121d61cd8874a0b7158c8fb502988a60f127f6c0290b7607027bec25f0d2508f625884f2846f08dc183823c9cd7050c06e47c98a4a0c043e488629cd3015c0b6933d25424a9a5d8c3fb2585232630c8b88915700f496148a58c2a2e2215cc5f905724afa419c6450cdd16862f585a090530a2c8ec828c8feb0d848ef47d38fa60c043e4c87110291f1640b87f48f83109c23243a985a60c8204ec039013a0ea23dec61325b11ea6928862a8f0b008406f42b9a4a218b205cc687106901967be932100c901ee20d8b8880cb416c03d81c71efa01940e690c7017201842cf90ef0e3641ec272840721a605d430e85f9114a0afc7348e6b03864cf446487c921c2205c42d88ab25e2145437d90ed097e1a642f782b90db61cf487845a782ea0b6c30d81be817341ec05c905a838705d40e181c105a6094a05cc0651efa438c03d81cd218e05d40e390d30f0a017481480b921de0b6c30d81bf04ae4b4a05cc0651efa01ec0e690c700ba40a400783f3072a4ae427588350b4e22cc074882901723fb23c2cf7d021e019487183f3072a01ec0e690c702ea071c869859f21de4ae4275883711321f1409882bf038606f430b92fc8b3f05d498f407b9efa0194203807a8b3b01845c4407b9efa1674863804f20b641ec8698f7d176220cc2ce90c70f7a01942fe934721c24cec3d58817111218b426e885b25e243b496b90e924ca3fb40b687a910ce1fcc0d4823f0b3e1e8445887c10f4622cc3c2802f021e003409792ad00f6050c814805f21d703f406d47bd89ba019438d871d21de43b4878907b0f7a)))) (q (q (ReplayFast.packedGroup 6 0x4e1612392d8a6f3102444d412da32604b423c846d209e03ec8bf412d825a00ac02090fb20e2041c7e9805126f24ac499d5379810246348cb914d020e3f4c3f987e900ce08141c6828d0512077411f8477a5b2447a096d193025a11da116cf371e66075c116447788f2413a239c5d126f104b67e9812d006243ec9468223229904b6041847322d204b48bf8453016d11ce7e98051020e4c54040918d0ba23f4c028808f232617dc0838f3500ea1e8484e83cf08e611dc2369378810302048a653818bca103c44dc04311354de61d590a30a9a12b42219365908221429aad39122d1076e0ed9364a39b17949c54c799fa600bc8384a758bc618da040c1e9010110ce2ef90a28303183c9c7409d8c0600b407484328103041c040809d22fe4e040c085e5232611b49c24181a2fe402c7e9916908c60fe49bc409d9fa631e47e98081201600b48e68107013a45a42f2937d0bea183c9c49172813b3f4c040900b005a4734083931526aa43ec2ef93811fa60204805802d239a041c9668181232a1e8c2f192270c76423c307809d14ea45ca9c0d35521f64e049c6917ea7030f847e98081201600b48e68107232603bc03987a30de24e449c09168a723177c909538d87c24d5487d8fd30102402c01681072326103c206916922e6177c3008a7527261f8c413809d211d4d567e98081201600b40839355270617d43079173239a3f4c9c4d39325d529d68c9810708f2413c0808a74a707179c31c5381881611b48b9537d881e18ea9aac5e727194d0e212864ea55310dc07e8a7083033f4c016807500de0f841f380e922e6060482751cd9fa6013c025911f20f6413a735cfd318f34e341fe9244810341c485d8fd3005e02023f3c7e7024102067e9804d010207a4083919318f218fc8b983e10c02204603a81c3a49a0162040c1e90101060602f91da81030e2c8bf92a923263cdc7998081044e060488f861120f6070c9aa904e83033f4c8bf92a90102088c87d8031040a041c8c9804f0c0601d47e9804f00621e8c3d092270d2a06040d582a31cd50206040881126864e048e6911ea6873f4c0158031033243ea408d2a90102041c8c98fd31e6e3ccc2d685e721f600c409691730386204488f41c380c2070a954cfd307f24e34922c5e522d102067e98081272243ec01891cd2706447a8e6c10723263f4c408c04f0c06130c82780f9050608fc95481a88987180c02780ed0867091c129c07324b206a2040c323020e3f4c007802b008601048b490fb20e2177c09691730c1e020488f804f239a01d2040c5df02d60e4c7e98f3520f64914992904f047e0afc85d804b01da043c03a87a30f421bc49138687049e204485183ab030a020403f81310ae6051421984c3054a1f22096c46d2325041e8c98fd31e6e3ccc0e38253001e00ac9a1918d272a04b48058043008245a487d90710392177c88f914d0c2241ec0e1904f070e089c025810722fe03b403891cd8f461bc49b54107820e0a32096d14d26864634015800f0022071c7e9937d223e072430190fb008a45a4838938922e604b48e6846d22fd47369be911f0bce4e248b986031fa6013c23c8071209e1e8c3d081010de21a5496691950576037c0cb823f04e206b4735c2bf05e504b67e981c921f641c42f3804f001e004c00881c71e6e3ccc07380e9209e0e2c8e6828d047e09640fc818f04420c8431c85b905420afc0d690bb0fe2043c94f8e6b02594e4e84e805921754e267e9860f271203bc074917f209e4e3e20690e2a7133f4c02780710f461bc4910917f086e2b729bed07b209e11e49c79172a68700ac00780111fa607340e7911f229a43ec022804122d241c4805934322e611b423c917f209e095408080dea68717447e983ff039e43ec8a681cd223e071c79b8f332712187482781c3009603a411082b700e2065c3d185f10de20df69a1919484a7071c8c98fd31e6e3ccc9be900b06fa094c87d9395231a07341f9911f229a4e4c8b9539584a643ec2f381c7271b0f847e983f1270b45cc307863a84a73f4c1f081cf0392463488f825322e601848ed425387e23f4a0ded391038616b40cd81990562085c129832105ae06f21becfd3005a071c79b8f33270a45cc1be904f009603a403887a30f5e4e348c681cd039e447c8a690fb2727018430e81c32723088415b8194a71b3f4c074807d271a43ec0e4911f00c24e3e238922122fd4e363078fd3005a071c2f38199040a0294216938b22d210dc8bf840d0c754e2e20583c486fb3f4c01681c7271246341be914d22fe41ec077911f0392013c87d80710bce1e8c0cd86f10576465499692cd22d14e2602f81c71fa6073488f914d04aa4e1e30e81c0a70b071c7e98f371e6611b48bf8479209e0df48c681cd039e447c8a690fb00ba09540de81c105a60b5c2d6937f8336066415b821706410df60e38fd31e6e3ccc8a6810120f6447c0e490fb0bce066c0cc8221042e0ac4190825906fa47329bed1931fa63cdc799937d21f6073c0e4918d223e453483d8611209e4e14113937f03854e167e9937d21f6072488f914d039e46340e39383a7020e1c081828ca703184479b8f330386464c83d904f26ff01849aa537d838e3f4c9be911f039a45348c6822326d94df60e38f371e664534116c22d0446066436e85ad0b5e0ac40e18253003206fc10182d70641) (ReplayFast.packedGroup 6 0x4634106917307e600c412283db2016204488f854d01c520468a681dd00050f6e09c9351010108360bd80030272020402f820d2016020c9a681eb04be22ba106c0810c2a04e402f83db1fa600c4122820d0a9b1fa49588206841b020409c914d0c2a017c1ed800301c6077488f4207a72e01d2071d18d1fa600c41228067040e083410285d3030a020409c914d04b6030433d8f35009e002c3f992b100e6039c1c58288801717f402792d9102206aa001c24502720304040867b1fa63cd4180911f009e000c87d80310016153402f80e300e61e8c3d092270d2a21448a6932b20162ec48c685fd0ba6019c96c81ab030a0834103881185220d3c4084bb1810204e42a6885100be4534995900b00163f4c180911f009e091400190fb0062038c03987a30de2075c206840b26aa45fa457c0f701bd214604088510271038e040813901c6214612d914c81c7020409c854d01ce017c30a86f701c21a4c2c1836b0ece038c8a648118f162006400824a8a9b45cc040813900163f4c00190fb00620c0488f804f048a4bac04081390602447c3049393001704e40408fd307c2075c8b983f3001646320ebc05f1149002e040860b03ad000e0408fd30006002c1f088a522e60fcc8c6860b0bce18ea005c00b20e10df601993152599002e0059173010218541be91690a9a4e0c8c6454d9fa6020409c8301223e013c1228423805e4cec9298bb086fb000c00591730102185409c86f709ba22947e98301223e013c12280450be6102c0cd918d26761e9c42c81df057646520efc71d25e1002e00581df2319046626592ac801741c404081390602447c30483951fa6013c1228f371e6600bc03a87a30f421a5484e81a9079e08fc00582b1056e465c349875f064219340438203042e4532005c56f1fa600bc378837d010204e4180911f009e0914060867b1e6a066c022804122d2402c2e883ab239e0464256800b0845000e7e9813900be45cc0ef918d07e60204180911f0c1242ec122800303860002211c6f1009e05b401985d10d0e0eac85184230a9a11fc3cc88508007020409c8301223e017c8b986091fa6013c12290bb03be46341f98e6b0fe606a411f80e701c2050c408800309c622ba408cfd307e618240278245102139ae41c805883bf179c0ef4245827202047e981c70602447c0e4824521f50c0602e9028848b071c0408fd3039a46342f392368483174c01885fd00961e8c3d092270d2a019c0c292d903560a441968241048a0b743fc8214828f00bc1fe936a82733f4c838802f020e447c827804b1cd646340e6914d080e11a43d187a1244e1a5496c823f232e0e349c490711cd646348a68107223e3f4c2038469005e1e8c3788bb122d24dfc8cb838d1cd646348a681032016041c88f904f1fa6012c20384690f421a5496c8245048200bc3d186f1176245a495888870bfa073479a862d0e3a46542f7813925d243ea09cc07d0bfa1e8c913816d00ce0614405820d054a043c16e83010d0e20640ab839707320dcc4878139028e204a9c4c28b0512078c102806721f54dfe2e585d30b9e43ec8ca92e9808a4e2a922c5f3271139ae083911f1fa64ba487d81c9005e413c025924500ea45340f48e6aa48b49149b1c1e92299491673587a30de23f4c01781df0b96179492252e98102179c0f39236a48b4dac8b451938d4a0a8249dc5f3008a4d8a0e0c1c10fea4c9208cc6f11fa600b41be819b008a45a41c985d10756047c08c893b0d0d0df62e585f30be20df48b44c7980860f0a083c10722991f9e2f980450791167615085b103350e1e40d837485a717ec1f980310ba631e2083c2d3020d0b5e326820285a7020412b8617105e020412b8617038e070400781bf1fa63cdc7998387231a073c87d82d705a64dfa1c3c1c703bf48dc04041078102095c30b8107231a077c91b882f0101075e7e983e107ce491431d41078102185c8278fd3020e075c1f083f30b3a45ca0ebcfd3009648bc80581d721f60a56018807483af3f4c0eb8223008206642f9928322d1041e04082570c2e3cdc799810721f6075c0e081bf001e1a4c34883650b5e19340cc819b04420a52096c5bf0b5e1b62083c7a3244e3f4c0188067040a020412b86171e6e3ccc0ee81bf05ae0b4c34882850c9a0e1c1904081a326041c040918d0fce4e3487d812d0ba617dc315412d8fce04b480581071fa6221c95893971fa6041c096900b0fce4ba2917c02d009648ba9c6d3952562221c3f39193010246342fb8107229a4e3c8b485f3008a18ac2e7938c81c703f407153958fce04b480581071fa64e549cbc00700014e563f38fd3025a402c016810700e94e3e3d186f10fce3f4c096900b005a02048c685d126d641c29c6d1952717078c15d819aa71301141e352e9805a4ad2973c02d0bee03bc63cd2e700e51f9e040918d080e3f4a096c081231a3f4c203812c88ef1f9c0c2412da29a3f4c096804b209e013c88f8049045b0954995412d8102463409690fb0ba631e48c985f7020e4ba47e9412d98f2041c7e9812d209e012c03a812d209e08b48a6412d808205cc63c812d22e60e74040918d020e3f4c041805f0052043407b926902864e2403a87a10d2a093c23b84dd025e42ea9c4cfd3009a42ea23bc05f1fa6037c37b823f0c3a11da116cfd300960104040918d23261e8434a822d223e)) (q (ReplayFast.packedGroup 6 0x4dec43d52078ba2174c75580451cbd2fee0c7823296eb04d409b85c5250910de22883c484a7373409b8135086e094c014839b1d5600e41ce8eaf0b82171446189070bc20c6c18483e316ea08cc72f86730bbe10b485188270d2a42746cb90e91d8e18e40e381e111723a125bac1e70c71094e6e681731cbe00dc184831b0466170c0ba84371186241c2f08253038e2dd41f08673085a481c7599091279e3abc6cb805117f603bc3d08072a40f0f840b98e5f081e10347558eaf0bbe2fec41390a284a7094c6cb4bfb82ea3a14304909d00b238f2129cdcd02e6397c01b81751d0a0c2418d8233086e230c48381c9009e24d490380a301320f844a088d50936042c848840b04a63aba461c135026e4cd221bc9071b9a0c6c188802b11863aac21b81c71b2e0ff497b860b0c22183c3068e8504ca3abc763804f17f64dec8744add9bea11e475f44379b2e2b7430589070bc2005400b86450b92230c755802b1b9a0ff421b92211d5e081c5d1c05107fa1e8c3d086f1213a4c0c3028ec30d423b1a21bceab1b9a14bc29e8eb3212210dc3398e1b008e134c0c584c717452b764618eab005637346cb83fd27b63acc21b8e1b15ba20c43d58206a7b7230c7558d9707fa3afc0158dcd0a5e14f470d804709a6131c10387a30de22b740f38b99013610345398eaf01fe2fbe23c8df49187241c18d8309008a08cc72f8d971c36230c5f74bfb826e04cc07380e901b637d25f7cd9700562fbc5ba86110c1e18347428eaf1d8e13840404bef8bc20ecc207840b1d663abc23680771d7d2dd62f08636918714dc29e81c703923a142cf8611264a3b1c71e82bf009a13dc272933d253e20dc8748eaf0816230a483c31b061208e44838ebb1b9a2fbc7558d9716ea0f841f8840727b52dd66cb8e1b008a397c107802b0a6e14f42a681c7039e07245ba8eb71d0a167c3088ec709ee38f499284e517f6047c1728bc48a9b15340c14b759b2e011472f852f0a7a0edc26a8b75039e072475b8e850c224aba5f7cdcd1d76241c01585d717de365c70d83fd028e20c43d5809900e2013471e53dba7b63ada5f7c52f0a820e8c2338dcd1d7610f4184831b0472386c1d1852f0a7a2fba9edd1db1d5d4f66026806ea7ab0f840004bef89a6131c5f742538c12094a9bec43d07fe428a6cecd9d008a363a4a9c04d2679253e09b813301c9241e184831b0472150409a852f026e04cc75d8dcd12a6397c107894f08ca119c1cd802902ea16f44838e8526fa071c9e881831d5e1f8c304805b0d2a06a411f80e5279b03346fa537d82ea3a142de85b5126a072c9be8eb6929f397c1078135026e253c21c843d1d663aac1cd802902ea16d474283c5081e365c0f581c91269254e6e68ebb06120c6c11c8541026a14bc09b817324724f5401484671d56071c1ce843d0bae00e4757895301324f6485188311b2e1eac9e653d987ce365a9eac135026e4f52129c137026603943dc823f01ce094a9ebd25900e54f560cc81730b6600a29e9c34b06e9253e09a8137129e254c01453d197124f3e20581eaa79b014403948718ac20cfc438493b8c3a018449d53cb8576065a9e4c1b103661bda9e3c0a302814f16284850b157d4f0e56793c18a162b7a9dfc3a1073a13d29dec5eb0bd213429ddc54924990b2e1a382cb06ea4ee6406881ca76f1cb49dac64b0a854ece0bb817504c54ec62b587250a96200a9d7c4b109a54eb636386cd0b914eae2dc85ad0db14ea620d84130c1e1bda9d3c54b273d21461a98850a74b123c2b493a38a964e7c9d0d2250b1510461e884108a6714e429984f6a73f0ccc04c814086bb0d741b5877ca73b129c231539ba2be3eec1f3916aa1e7187c0f550c99f0243cc0e690c884d716043b3426784d60c3c133539986d21da29cbc373272b46ac3a953938ffe09220dfc61b037d4e3e25c8114a71b0cec5d253898a5213da9c1c3590af21d529bfc5ed033109d606082748ff30b743fc8212a6c70684124535585220ab2428c56b10a14d460f7821490f3154c43c50298d8240a2221c41f08854d362be876aa62b1e34430517f8ae245fa978c34d0ea54bae19886c10e694ba60bd8651047546562ae83410afa1db41b28ba50ece1da43319194814f02b405352e583f209cc1b48268814f029c01452df8a661192956c5eb078d494e8f68734915f15e4457524d86e6475439b52198a72119221fc41f087d40a619890290e691f6e40687daa36b17bc1e251978c2e06fa8cac6130f0d463625a8114a20f0724883517f8dca1d4a8b9c2330bda066a8b4c4b109e945360d082cc895b0174014421f843e0c8415085b1095931ae35b86b918d5447e058823895e32bc423f50fb86b246d43a950bb8c320f5a838c6850ea9413e37386f31ac140a690c82aea017231445b886490971d54425847e9fa712c42684f378a9e1adc39a4f358aea22ba799c6b7218d39ae96f861325c92ec63798752915f0d4c428c6e70ea5204621585428f9317a436a84ad8b7e19ba1d4c1af04c509162f38196841b0d841d4826c8103013c1f8860900ea49341e74003810207a4001413981024d8c00140e3895a1f22040d14d010243ec0f180028103463412281390182020433d8fd31e6a00c4106917300a20fcc071805d223e01d41edc5d300621e8c3d092270d2a019c0c292d9065a07bc00540e39fa6) (q (ReplayFast.packedGroup 6 0x364c0e58d8e9bbf04dc099825501b536b611580b49afb17b4117819895eb115c93644cf861214bc33a86730bd21d1a23bc135026e17042e1802887f3184c34843db844a4dfa143c5f1271509062ee82ab08ed000e75d80031e1204241c584cf1e71069e8e4908e824f0c6c1848137016e02ec0208234820f09b414340039b5a100c093839b0006377c02183f915723a646d681a71d760f6c703804b01da041c73880311afa01cc26182411e563c5430a81e926512ae609a813702ea0184014490788164232093c12707f33bdc1ed846f1c0d049e0838e711db6177c01f83db1c0e049c0738dad07f2012c0d380730f461bc40a38e28834f071c08381a71ce1049e2428edb07b6381c0838e710006377c09382051b5a03b41fc804b10f6071c0d3c1c9039e3a640d38f1490f7177c01f9255211d0f6e0838e710006377c242813702663aec07c8127040a21ec02f83db01b63b6c11f825b04aa00fc2ef8f2b1d32180c6d681c9009e4cec847487b9d76000c6ef80f9026621ec12d80e090f73bdc2368f2a87b7000c6ef80430736121475d80f9024e041c7388135026e04cc02f80db0052230c12a826f1d324ca478a81cb1285049e2a0852f026e02ec05a804308bd041e0018ddf008204dc75d8223020602d2001c08f0006381c43d810715723a62083cdad033e041c0018e07024e071ca0185e71d760f6c02f8ef708da48dc79543db8006381c09b813301fa0372093c1071b5a03bc0018e07090a1504297808f08ca04d409b83db1e2a049c483923903ca4aa476d4127805a013c03987a1213a1a543d1816d0a8214bc04784650266017c77b8e4b072a182487683cf03ce04ac0938af5012a1a1a1edcdad01de00b402780730f461bc408380031c0e12142a0852f011e119409a81370c3e473c76d923910ea017c20c41079b5a00b407780031afa39c40838f15080a073c2e9907b1d32013c97383db00e541ee0018e07011e2ae609b813300ba241c12a90ea8c7709549fe41078006381c04781071d3241ec02e8168820f39c40838edb10f60c6c0478309047636b40e4863a90f7100c6d6463b9b5a013c2f2802d01de000c70384850a8214bc047846500e61e8484e863b078a2ae400780fd120d18ee2058ef70c124da472541079b5a00b407780031c0e0fe49c88ebb106241ec3d58e99009e072403940039b5a023c001810702d201842378ef6834f184429b853d00c24fb2083c0eb0006077401685370a7a041c79593ef08f23bda083c1dd009603042018257270e169c7258ef710f6041a001c02d009603ac03e84850a8214bc04784651d3205b47258003038e500c0e48ebb1ce2179c714810f034e1a1c3d1863b08e23caa0d3c39328163b6a001c403245e496403e80eb00963a642388f2b1c9600b491787a30f421bc40d3846f1dee3aec00192ab24263c52001c23f057e0b2400192d51e71502e297853d008a17cc3f39409a7161352909c61503d24ca431c8edb0b96484a31dc60b0c76501e1f08070834f05b43d886950352069c06785a502461e02a02c579029d500e74c81cd1e2950060e692aaa7ff17340e6862aa7fb04dc099805d01c94fee78281cd1d214fe62ab83370e6d4fde759846d1d5d4fd675b83f31d5d4e1e0309386a7e7155c39b47fd8ffa207a926c55724994fc629b853d27df018430e93ed8dee3c6e2cf84f69bff39d40e78f1a9bb337fc6ec80e901d636926eccd7f01da37626ffcd831b8203bc6ff53eb8266059a9f4ce85039a3ada9f3d01d279b46dc8e34a6ba79a29aa9f2d3230f0d4f8e1f78da0a7c336f4267c133099d40468088120a7bf138c04053dd805e370a05cc1691b9a02e46fa80e91b2d2c3e0638b0e8173012402f805d1b2e3abc7428e3d005a05b430483f1012202e40878e1aa62f191498b4ab99572028c53f494f86360c444a753db9dbe38b408c93cb1e75253e132894e908b2114338537b89361ee299dd1c903514bce018802d1b914b7600b85c8a49f014492790e893b71e8c03748cf8bd6233a169c05105a5233e2288076840f00b4103471380a20f3a15cc64524b5094e1cd839d082d05a696e82531d6e241c15c937b1c7a04d409b8d971c360134087816900520e6c1ce8eaf082e138c4ed41699b9a365c0168eb706360c240b9816902ea08cc72f8e8503d6072c2348935119e1c4a96ecdcd04a63adc48382b926f638f418d8135061214dc09b93bf005205cc0b481750466397c74280370396015c6cb81eb1c36081c49a88cf021e1c4e3d180930d0d0ae61298eb71b9a241c29b853d05723a143898ec71c7a13dc96e83e107de0f7475752dd89ca1c6c9798d97240e04d409b81cf1cbe48e47558e1b028e30f496e52f3a40e4cec9424713a40e00ac30d8d97080e1c4c75592f31c790ae615c8e3ca6f70f841fd8401266b3aac75984378bd610da15cc2b9080e365a15cd3350bfa481c6e6831b061214bc29e82b91d8e4cec316871d1d863b2c2f486a10e764d0436a82bb09a608cc1de8674a67700ac44392b1040e365a15cc71b05714cd60e68d968e27167c0e381d9040e397c3d186f1244e4b341d581851d8612fc15185e90e254bce0268407240e00ac00a85370622011472f8e1b039e043c99d87a3256222849138887030a0aac76192851d8e1a8416d92f310fe1c343228768a50b17e438d862c90f7) (ReplayFast.packedGroup 6 0x6c601581b081f701749fb80fb0f71051e03b831b062209947578ebf08f2051c6fa41b1806600c47558e5f08ba08bc05e414782664fdc07d80e080ef05a403b805d1d0a051c37481011d5e4f7c71e4077828e01dc75740a58a6e0c4418b853d0d5a1cec3b3407780ee05a402480b902023adc1f981b7038600b403987a30f421ebc84e8df502d2000c2f6801d001e007c05c83170a7a01f423c822b1c9e191430b925b0d221a340d8819b03320814052842d0cde39549d687570d5908ae2fd8058838717ec1f981011b82371c0e1822a836f06dc374c02d1b9906de6fa83f301720404188831b04c6000c23c8ebf0c8a0fe4092d24f1d8d033e2e890a280ef051c0b4831b06224fd47578077047e098c0dc81b11d6e0e5405c81690092040497980730f421ec484e85fb079e06dc6f78dc91c6e01f40678125025624f43c041b7817205a4024810100e61e8484e85fb079e0e543d887a302d637d46e68e3d00fa1a1c09280ce80ef05a403b81eb036e051c31d931b000501de0a380770c772b747574077828e18ec979925d02d2012405c81010006191446793f51d6e3aac03985d10f461bc48518691085a16b403b463b81720404099810b14d6298a0a3c14702d20184374831100be0c6c131800f0202000c31d899d123e3a124cec409086d247e75f92f302d2012405c87c70fe64ac403987f99d6e0ffc75547c78c0606a41238df48dd30c440b4805f0636018413180490202000c0a3863b02063afc7558e851bea3adc6e683ff0139040e20481028c77191430a8690845701cc91793dc828f0c440b4805f06360184131810100063a146fa8eb71b9a38f4759802d080a130c9178ebf0f42191430a8695257e3b1c34787571d95040e22888748203000c0e381010206365c9f4814703be05a403081031b2e4fa40e3814703be05a402e85ed001e0664102819b0576012400f80b9061214bc18b853d27ea3abc6fa8e1b1b9a01f423c802f1d7e01c4322861724b61e8c35693230f5e1d1c9a380a4828f3adc0e78e5e8207051c16883110a6e182c3b58103038e17840ef8169001e066c15d853d0c1e4db429784d51d9618fc1c7877d0eee416c3f385950825077e0208d7c8207077c7428e5f0392365a080c003020604020cbc73b020f0e343bb41038206077c0838e29028e0b44307810303be041c0cb822b1d0218ec0e4846d1d1918ee2a085370a5e14f4236921a84570c4429b8147032e19ec3b5822a85a317840e38638820f051c0cb867b03be071c083422b8b2a0e343be41078bc208941ed800f028a010418d831125ee16dc33990910c7e126c9bd8106832f071c97c81df020617840e38e751e7e0f6c11281451c5a00ac0cb8edf27960a8c1fe8f3b27b61a6c38c878e83bf071c2f08078828f17840e3932e820717840e380790bc2362c6c3810f1b26015c0b6861f038e14dc18883170a7a04cc99784f705c236e430382c909ca04c44ce8b2d0f861f1c1c587f3193206b4194834b06e208fc40f828b0fee03f408181d51b0635fc01d928e828b01141ed41018006071c080817b0bda0f6c11293cb005601140cb82a3028a051c6ce8da91b0e17441fd936b105a48a49828d8a828f051c72381cd1c71051e0ef8e251e3e3b5c2ed814683bf07342038e171d42077c7444145800604042f681c7044a065c15193cb07b6011426b802b001e01040bd8537062214f431d859f210a1dac27b822b05a205147018ded1c1637e420381df83be4c0a168ce471c82384c72982d11ca105160a284e51e463b9c71985d1028f051c0efd22b2609051609981df02de05c44ac891f146e0ccc0a287250ff1077e3748e3303be379a374c04b09ae04cc3748e251c62387c6e184070bf21c6c98184c526960e4c03e8831169e048c3c846e983be37746f18dd305a3101c38d93030d361e3a0efc04b01d201f49ab8ed71dc6101c0ef82d100e108ae29b853d09ee00ac6ce8d871afe362c6c18db907264c14263810f00fa014c27287bb14161e02080c1c71c0e04046c78da902d608ac31d8d830dd236848428db1021211c46d24da19c0e04046d48d8f02d608ac374863b00c204246d08d8308de3692374cd8b0c76360c02986e9038e362c29b853d0b3e36e427b84e515ad08ae073822b1b0601746ef422b81ce071c6d6822b25a636f26d6c0c101ce37641c593e08dd3003c0308dad1b424f8c6bf85fb26b2361a080ce071c96040437480611de6017474a84791ce237fa374c1c71c0e392c0808e6d0062013429b853d0b3e3c8c27b8e150dd21e8403883e107e20f7477946e9a13a43a43748ef29c2b381c725810101ce377c74a80e901da3774782822b08ae02ea080c1cf1c0e071c70a800f210a37fc08093f11cc90406236847900ca37bc0808dde9c2b01340e78e071cc63854017839b080e05d42a081350a6e14bc29e8137157200a490d805d0bf63a5402c883b0f5601c407380e91b5a3722731c1cf1c0e398c70a81cf038e150429b852f0a7a2094263882d10b23a4473e859f0b4e018402e825724363a5423c8dfe9d23101c38d851509ca38da6d6c1371b5939d674e81c91ce93a0603281c91d2138a674081c91d4d381e7148e071b513a6638382e08f1f1e3c9654e959c06073c6f74e718c2e095c98d4e4b9c8e073c71b4e299c523a540e48e6c9c5307340e78e5a9c0f))))) (q (q (q (ReplayFast.packedGroup 6 0x17226f3c33d1bcd37d606380c5162137c602183c8905320a46784d83894a4512414c32b105219446c14def83f20cf403b91e5046520a63bf88289bdb0ec42524829905237b2101c087040537b61bc881b23de362c6044dc3818a15dc0a7482986f2206c8f7882905de1ca4145816706d621f405f8ded0c2607f434848298e520da40fc8ded04de0cf49f588290562370c11d4ded867a3b2c6f3c2351bc70ac41904ddf8b0a0dac3b54ddd8d16172237fc6ff0b91374e2b98dac888712242214dcd83fa4d0a6c1cd8306f137261a391ec9b8f431c35784d69b87023c3e34dc18ae6053a6dcc3751b63206c8f787ae9b5b03148df4da18d124d0a6cec04126b5364e09585730299363e29c845e9b17155c9cf4d87875e135a6c1c81b116e4fca6bfc315047535f611b823b03f20a2a0dec1d90379113e392844e9417158c505471387ca1c4a2ccc4070b3135ee2fe93fe8a9b0cac9dd4037806e1532211c3fb084501a61fd8068993317dc96241b58b9e06d20d8c5dd0361241e2f2890697df00bc9ec4bb18af243ea234c40708d10b4e0e782d29747013c9c24b2d807e4d9a01ec03d26d512be1cc84ae852705c4149499d84de267257ac333129d24e62bc8938923f0d4c48f47c7866e1f1a116c05d04592bc62f893ca8a9f153c9754add87fa4c0a08cc03d023106762f6819c95730e7455c4a6b808a4d721eec06107b928de02290e094171c9c228844524ae2e924cec3690d1606cc90b494f8aaa4f1a49ec55506ea47c49e3493986b21d4a48fc571176123561938370919f15449cf47af8aaa1eba45cc07d006a4042218c4310ea50ea61b083a890fb16141b58766895b0994134808309591fe61958f368f8f155c0a047b18cda1faa3d7c09b02811ea62bb87670ec60d1433d8af1029d1e4e93d8f12845f0dac935419d808208bc0ce4459889211642a14713806617442fd807511561e8c3d086f1213a0eac280871282a305441b480e08dd300c42e988aa8c77013c96c45998ba24c0c38e930c8adf00fc2ef83aa886f3d7481b81cd205908ae813902d03923d720e1c6150d1906de2f492ce836b17e438b862c83630aac0c24137801e2e22092c7a9035103ee0f4932e80ef01dc6cb40bd817a3bbc1fa8ece817b0f8c1f48ed2814b04d409b8937127200a204ec01f24c501de05280770202000c04e8eaf01f606d475981b1086e3afc05e8169036e049205ec00300ee178405e81b1014a027475780fb0202168475581c301ce08aa0e1c101000604dc05b80b5085a08141178e5f0bbe070a21bc1b5013a4fda0d8c02d036237320e1d0a32446423a092cec7024a03b46fa805d1d0a21f471e40bd836a3acc00180a5013a3abc07d80770202104c05e80b91b9a00b4236924f1d7e3b1c0dbc60b26463b2a05ec1b51d66000c052809d1d5e03ec0288101026e06c422e80bd24da081411780e71cbe01cc3d187a1244e4274847859926d238f20dac003014a027475780fb00a201dc2f08101026e06dc75581c300663abc02885370a7a05a405c8073249e1e845d18ec70d2a427430688b90c723a140da843389ea1c42115c033249e485476341b7881e10da07dc3e107ce0fb499a409d814a000c04e840307fa3acc4ce8eaa813b03ec02f8df506220e740528ab90636098c742804f00ee183c08080030456373404e81b6845703ec188839d014a2ae418d805f04c63a1402780770c1e000c08081b100ea1e8434a87c7036f4c6c75f40fb873a029455c8e85009e01dc0808003026a04dc0b4802903624bec0b98eab1cbe177c1fe80750f461bc49138433211e10b40a340a5801e05a40218eab07fa01dc001856f04563abc0078169005601dc080800301f63a1475980a51d7e130c0db8df4814b183c0078169002a005c2f08645014908ae0078169002a005c00180770bc215bc1158ebf129e2fba2b7c61103c24bda267d2b30fd111ce07b92688457191430580a58b9208ac3228015002e0c24297868d27ca0292115c66f016619c207dc60f0bc2103431b4077800601dc07d83e10b421fe207dc0fb1d6d070e22b8af5017a039c102822f10f6397a07dc07701f6003c02181011d56386c0db8df50096108a0dbc0f7026649a207dc1b701f60e7403b810100062ae423981c30456133c2b78072899f04d409b8049009e00a40b98e5a845701dc0db8473038603ec1ce8ab9020205ec0f5863b00e6012c26741c3800604dc07380b50386488c11544cf899e01ca31dc0030adf1e8c378822a899f04d409b8049009e00a46f880f711a911ce07d839d157206dc03b8101026e02f4936820501ce11cc03387e9256201cc027804b01ee37c2239c003026e02f41178e5e836f01dc0d8800281f701dc00180fb0c8a040400181371d5e01440db81b100e61e8c3789227038608ac05e8043240e3aac70d83ab023212fc76190f1099d08ae216845708ba3acc8448eaa838704040018205045e019c72f41b1826e06c20dbc051000604dc07381b7005600cc05b845d1d5506de0738101000604dc0db80b715ea02d4216845d1d6608141178eab2112397c418879300cd06de07385fb1af6023c08080430082481c7558e5f036e02ec10280670fc61fa484e9053079e428c20f856f091211ca0dbc0431d5617ec080800308ae3acc99c91f6828f081405e40fb828e01dc75f80fb0c75) (ReplayFast.packedGroup 6 0xcfc36785610e954d9e1ac9404a6c70ef43ce535d8abe119c29c84d8a6b747c446a53598b7218e29abc3d10831253e5b0894f19714d4633d80c104cd4d1e2df85b70e214cee2589339875e1e7299ac48d1a314cc630d8710a65346b43aa532382ee05d413253158b021daa986c26904ca0174934530981ba4eca981c5ed0ce14bee3969308a5e712c42af83af09a14bae1a88dc2858b0d4c2bc8939058a0532705c72b1c15472613482630c2e4c92250c55f09410b5e04382d69fbb47247ee80e901da3fd2879c17b21e54b9e35891c48c831a8432086d2a5bf12e42a15039a072083c81352d9918224e296ac34d06ed06960d281a326293b7e1ab8edea59f475486352cb8c321c323c1c78300e92d961aa835716c9080e1018320a567149c26952ab8a7614b426952638b0a479a8a6c60b2299353e24492628f2b0ca41ba8819103623048f78795028215446a752a983f209bc11a5263818e03ca17fc32905fd441e93190d5220e3e72931d263039a073c862484b8aea212a442c88f11094a6e18a82b504691f7e70187df11963b7a935cfa7221a072486f51e5867a0ac48f252639ef6072c7c4525f87921f9c0218232a4bb16ec2e0868ca4af1b9c65c468f8c2e1a3a09ec09b0279495619b87aea49f1b945d85239866e475a917c70d0dce455a911d2072427096c11752078efe02fa0d0c1a119e137be3288deea3ef14f429b84f487cb0f947d951f38cd602da753c3371d4d4236047908c9d5f0cdc2ab8eaea3cb0874190465d8cba3e9a81ac7110eb245a27eecf5d1fba03bc81a51c99eba3d440758f9aa32f48dc31c914d8c1a1daa79bcf371f2938467088dbd01d237aa180c301045d43ee31c92370c1a1d92876c60d0e1943ae25e8542a1c315cc1ac891f02564a6a848c35722fd42368d387c6837f465c0df8764a0f71cac2e441a186de068271ec3691c7941c61b391d8a02319ec1254f3f86ee206479dc8c11dbd154e2a984390e6d3ce60df852109f13cde7c381cb1f993cae2af91c096ef497c36141c58b0a0dac0e2482986561cd2126c7070ed506864148b7703420d34456881b23de1d343be887104993c8e36f893896ef20a419f81a10e9a0b945bb4795828215446a5851b0aa21d4c3738cb08cbf1e5440d465d9ffe03a481f459b8cbe166c32e4b778efa2dda78fc3291b713c5640c88c10aea1d4a784c3271c7138f634586891c7920a64148d6a83430b940d04ee386520d246dc4e1fa6161eba5f9c573237d068641481a117e635aa606d1e70f0d2fce07382ef17e60a341bc881b23de0bbc6b4824d10922ecc7778d190c7e01b43128f9c97e707e41bc881b23de20a41948205067e21245df905b0d9e0aec7844bd386d21a2c1328ba98c36377a5bbc7b110930ca465c8e1f1a61085633186690b9106864248e1310520854456881b23de35ac43881a1181a233c6a7424d9812233c6a442158efa1dfc0d0cc471c2622b440d91ef0342158c2b08bf283430ca470988ad10361fec8f7881905de0cfc10a81a117a6026446793511dc632c20d0ce1301ce06840b34215867e2ddc04c81ef119e08547718ba883431ffc0d0822f01820932771c6511dc53bbe3678d86909320a4777833d109235cc3be87b1065234dc6d8837890930cf441488491ad61ec4709832906e2206c8f787af1a61212607382ef05161dfc1bc881b23de20643ff8e131052039c19481670f5e21241b5813305de416c33686cf0576379c11b81ed011e05041178551018230fc658936317513c2611d808f028215446a44ef7861e08ea779ce5110313bbe39487271ae524f6194893c97e70ca469387af119e2fca773c3290f5d3b8e367874a85ff15440a0424d849a0bfc33d86df1bbd20a641482e5197235a4195834d06ea20644608f349dbf15d48384d338f5e34ca414c0e70e5e20a276dc34b1b853b5e19591dc9d9f062427c4ecba46a13e2763c3d309f13b0e40c91b71b853afe294853908cd3aee14b918c9d6f05e47204eb3869a47b213ad38304ea5012757c737241a1f1a753c8b723de155c3e38737011e19449b74ea18a4e4b7a74ec72d03fa0c82701c5791c051ede3db80f49d2b0cac9e64b43a3e61f721e6cb43079a2d62748c12b0ae63a361b891b902990bfe40487ff03420bfa744c355029d3a1609a829723b13a062ab83371d0204fa725c0d91c95253e0628577129d370606183551b813a0690690c685ff453417f82489cfb1ebc6554e758f5e30e2738c18f24dd39b61d793ae9ccb0d2480b81ef27262062731c0c50aee46f272dca6b09ad07160e2805d045d39468db901c905f16b44174e4f862a0c1c18d8e2c9bdb105c6f684189c97035c0144e4785321ab23c7c78f023138e61a38376947728ec71c4e41852e00a271ec33d23b247fc14c85c89c7328fc2e44829905235b271bc55f075e363c268494f9b160d443e591b7029d1c1619a85530caa1cdc45e91a7129d1bfe38286fe8f6f1edc4104e3384ca385c13446a78e520f7c2a186190d4e13bc3884e318086106a716d1ff26620c82597c34b068e2cba714c04126d938960708df5086d384e1a48e129c3f0d1c6dc4e1b80be105a2cfc05d0b3d385e02e93249c2b47c41bc4e13868e30923cfc3690f3d382e14c83209c07030c0a74d278f5e349a6ffc5b10b5a1c426bfcd7f057937e619091ff03fa)) (q (ReplayFast.packedGroup 6 0x9bc0ce91fd05e21df4086866d04de039c669410d81e2120c0fc826f033a47f41b38d27034203c4241826f05e21df40fc819d0466062c0b98d37130a06341b381331c96043414f88a90226253c90b88b309f9253e0c6817304de039c2ba8cd291530d9c13781f91b7206cc4549216833b04cc241836701e207e4645872706420bc413781a10efa1ec44a786630cd2067467a8d7102660d9c393832101ce49bc252937b16ca010c032906b22c61d1c8c384cb0ac231ea67ac36704de06bc90b8ce99d661a32645c2f10ef2120c1b3813301e209bc0fc8ce91ae633d49548d2725520684137898502660d9c3bc8ce903f2322c43380b30cca392c14f85750b92485c759c60b03d533d60d080f1090609bc178877902660d9c6748d73130a063467a91f91b63484445981550b0636c465c4db986ce04cc97d907b064133d6078818b0342120c13782f101ce1de4099836719d235cc4c281f919ea392c90b810d053e4824454811309fb120c1b380f104de485c06c82f10ef232e40a984fd09ee4b0a6d8d3b322ad13f60a984fd276641cc861912322ee3f6c01793de9ae70d9c13781af242e483c69b818b016620cc9544d3786ce09bc0d7921724ba07e41d480d901ae34dc014810d115135c68fc939104c534de1b3826f03f206bc1d4829b1a6e485a63dc2ab18f534de92e8e4a9a4f4e4c8fc4985930a26fc524832f069a482c1c34cf581b2035c1b3813303f206340c580b700520a7c2ba4ce99d9a47fa669c4a526f64512645c3670266039c93784a526f6004c0c58f13043e4aa2454c36702664bec190868d1d52184c30a8f4b1e0622a472c457583f206cc12f85c90cca4d0a14fc72b053e0c82173c9bf149215d41a682e70ea931362de85c30d1930e62e28027054130a68db88c104e92d963529193270a004c937494fa5521d145d2818d0d4a253a241c4831ad91f7e19292d48907311c2418b650fbe120c5b0447f865e11fa241c1590efa056407881a119a60d043d88483183a31346148c3918c30cbc6d892d4890703c466983410f6205640d094150906322c67b8d37065e36e2241c15901e2334ca0a83410f6206842418c611e3e31d2241d415065e3cfc197941506821ec42414cd382b206846698c1d189a31246148c4b06523acc8fa4cd3834250546698c8b1ae233dc6b98cdf86524f92669ccd3282a349a669c1a118c233cc67a832f23ea169445a88bd19be23048d390910f5e33a466984b10abe135426992892531349e1948f3e8f9f0a448f4448399a6120c3d745a58e6648342a7451ba3de506a241cf3b0f9511fe3998d2685cf0cdc8d642cb8d6a21da153c41f091211fa0f8c11f0f9d06a62fe81aa829322d43e5832f23ae0a9c86340f198122ecc35d80e702ce0bac0a481a1284616946438099284a0ccc11f83791032206c39c91ef273e04ec28e851b0a3e045c08d8cb9068e0a44173816f03e208bc06080f301e24cd41f081a90dbe377c33d84830f06013c02682ca89070e5424145a58b4a1aec3be54278b064b1a8f5d1eb06f150963da881f06f1508e35d8cf08b4b16945d9525784160b722d2c6bb172a0bac04c86bb029208fc0d0925710fa1b7c6788cb9068e08bc46a80c1103e1ed407980f1266a0f8464381a981320ccc1a388d5103647bc09d802f10322024148942323a2045c166816f03e2013403a87a30f421a1c34a85a50351484e90980bea4af1aec6b48d6d19e20ccc96a8819103623048f7939f0a36495c978541f860e4c325c6c6a10e191aee1788bb28887155422146b38ca24e320a4cc09171a039c0a4816685cf0264173424d86ca0932173c2e7103623520a4c1a1190e052462345ab8d661aec2d548018c1e17220a4cb8d0292507c3b7880106aa2d82400cdf503de508c40087d90cf62d844b58565029d507e6b681ef171a2d94a1187d91c062d825c6cb8d18111e1602f8784900307bca118800971b06846438c4702b250941a4834f283e2e32a12c1ef0666508c40d837119e1508e04c91ef05ce147c9cf5421801e037aa0fc2eb193550761b19040a82b0d241ab8cf6929f158436c42e7866647bc3fd878b027608461528210829335ac604941505ce039c0a442e7a82a253c5d982e719e15056a0a8d6aa837206c96a541986922352a0ac1592829505e12d8288a82b4f642ab8d6910ca47541bc8cf0a82712d425982a085af097416b5411822e046c3c848458bd22112a07d1f51ad150361ac8dc2a8170a6c190540583f247f411a80410bce066aa01c17d18114ffe5b093f71ad94ff67ff86dd21bd4fde0fc920b118a1f6413a53f58082066a9f8d3390a7240ba9f6cc291892384c9f2c37127c747548fa52e98556431a399c32f0aa2047c09f433186621ccc97482aca053155c08f9028a4170cdc2ab91ef116e482a13ac35904e9364e1a88d92a7c322d4432520b8f8e482c39b500b854e023c32882dd03da08e2457c557201622ba9eec04526c11f6e0958573059e1f6c0a651e986e247a415653db86564b3e96783708f9f1f3c15753d98342321a9e5c239046a4f1e0209374a777008c00a80b6a7671b9c3798d5ea5b34b6440c4213864e084a9c9c2630c8a4e460d9868c9bbb1a246ee538b868e1b9c2ba939506f1068617681a0a70b098c134925d24b54dfe0a991e71c954dee2448d30a6d715e41ac814ca6d3) (q (ReplayFast.packedGroup 6 0x5645b046bf83963eea23fc1a108fe321a35dd403176511fe23f80970342039c604809902fa4c449fe44bb9fc23fac1558ffa8907091c886447f838e025a173c32508fe0b9a125c619247508560f7832d0f15043619491dc81e30d043d8409797661aec07381670906025c078810d0d76092c10a447f833e1ad210ac1a101ce0bac678872903f20da4099846708fe09bc3bf8341064208543ab86bf094a4dec19483792286206c11791ef04be426c73e82c92209085609981f90e520da41a08321133a09bc6ef879f242e1aa406b84bb0542004c05b821523f91afe1a0905b10ce1a946ee46b585220d1c71c93b90599120e35d80e70906059a2bace1f1b8513f6011801d2611120e17580e7034203c4086809704961ca41b4813308fe120c1a08d6a890704cc137836903f21ca4241447fa3fe0d045224467949230e4157c3410641092e9ec942306f2092640d88b7281d025e04b8bb2844f439c10ec5390345025e35d80e7012e059a0f6d2e923ad025e35d81ed01e2025c0fac3410efd07b69ec80f1021a1aec04b81ed19e20c0c2c287690cf60d0419182eb038a384c886837702da206440d822f0ffe22dc0608fa720ce429c157804d022e046c125940f27be07d4523913d0f060f840eb41ed8342321c04b80f106820c8c35d82eb03da33c47098377103647bc45b87af281e34d20f6c0e705d6025c0788229044e04342c283030ece1da41a083232846384c1bb881b23de22dc399940f1a9a068c21283f88347157c23384fd08c9054e2f786d8812f1aec073816728460ca404b810d01e206840d181ed02a630720f6c32903da385473a41ed83da04cc394836b23fe161419481a106920ddc40d91ef0f5e11fc69989fb0ac20bac0e28cab04920b9c357874b09aa198c33484b328261724190914d043a07aa173c377103a1e5c3e790f30e3d07b60f68c46855f312c8fa8c4883db0d24194837710361ad48f787af1a69068e9ec8133021a1ca41b591ff0b0a508c194809701e2068417581c51c26068c4b88c251c72206c35a91ef18961ccc82d8563187e1abc36586c505ce1f3c2e4817b229a07aa0d1c57528460bac709810d02860ca404b86bb01e208140d083771032206c40e87ff101247bc40287970e661dfc336905b0d5e08bc06086bf1962352c9d582910f9e0abc0bd8117023608d40d181ed2022377a35fc58502661ca42b191e720b61abc70981c506d647fc1739013229a32e43e7817b03d50b9e21282e71d391ad6391881b116e47bc40c87c723ae431c80593f28aeb508c17583290d7603c43d8857527da312a2bac10d017e19ec43e942305d6384c0e281330e520dac19480970342039c1bb910d10321ffc11780c11f4e419c853824b023607b49ef8321227a1aa43c282a0875317b433741f1865e07c204bc6bb01ce025c0b341f183e21cca1a7d05b0cda1d5c3818dcd2025025e0d08097190d054e0a98c7507521eba04bd42305d6025c42442cf811210aa124c6df0dd64b1c6954097a8460bac709832f06ee206c8f78733012e35220d1c2910d5e1b7c952871f059a474426e806703464ddc0974097a8460cbc078810d012e0bac7098377103620148f78819034204cc2c287290ac6479c82d86af0cda0dac8ff80e7045e03041a783211d3a07b410b9013229a1ffc709832f188e32e451c8a3d04920a443e781a305ba0abc28f811702360b3c0a0434fa3260cc6010801b01bd0b3e102808f012208ec3c681ed0fd20b740c180671e2d025e35d80e702ce06846438d6b0d760bac3bf8723065e043435d80f1040a21f436f93ed0f2a1f1c8eb808f0122025c08b857505220d3c16783771032206c40482dd100a22dc166816f03da07dc19891f50d7e1ad452181a4859f0a4419789b9137a33cc35c91f5116a22ec40488070f2e0b3416782ad0e3e015c91980668aeb32ec9f185748f2b0cbc8f787d5103622fc8f091f519e515d66129017193513f61d784a68907120c19044bb90ce15d2241cc3903f22f4c05f887d0d121aa42e482a110ce06340108013016e08ca1d4c7d10f6a353a173d4130a850a7e38392c6821b04346b642318d5612e415041b3a7961d120d7c27106b60ce49fb410d97660bc40868b94833b0d34994418b9f4e3ffc077914482a7026c63a410d81e204341a0848306ce0bc413781f90ef6062c0ce818d03b2485c131867b05ce48441758cb91166054c1d4419d890603c413782f1021a0d041b3829f046208dc0ce92170c8a33a20cec0f1090609bc178810d06820a7c118823703161dec1858305026606840d981af03c232e40a9819d07521c3c25d93bf008e392a1d4c1a10752455a25dc5eb0e1e1c342df84b708b219ba1d4d3b30dce4b1c6b78c890b4a352a14fc26f03161dec1b381f923f20ea4907925d1b6108c6078810d0462120c137818b05e20d043bd836701b20bac65c829f242e483c92e9211116607ac30586370d1a192c25d929909f214a49e7818108be4dec88a90b50592462225dd3b30dee43fc891907321863f6c8bb803b27bd0a7e178848301e2043418283410ef60bac65c835304de062c18581a101ce07840ce829f0166334a14fc08f026649bc725937f137e157c3ca419d836604548c684bb097219e438693c9276643fc8c88fdb233245dc38e86e883170d9c2de85c30d1a4c8a086c0f10906) (ReplayFast.packedGroup 6 0x81c9298eb4840f221c95888810bfa38fc1038dd09c7f42742f993791d62016471f5253910e4ac4027925300e600bc70e525381ce03bc6e8808308da3ac402f80de812f0aec04b523b83ce078c75c52338e5a0c7418987290c2a075c1318696a3bf477c80548018e5a1cac1ce8800a42710b407cc041044603e493e4dc5805a00bc6e25211910e4ac48eb520d8bfa18aa8fcc02d0b9a4df28f9c43d214547a6396872723d147b63968729038547a61129302a3af0ffc94151d18e5a1ca430a8696a3731cb43958173073617cc2e443a58baa131421a83a4a34717ec2fe8e8ea32717442e78ee4a2ff491424c87e6a22717bc720465595c2195456351058bfa18b2092c5fd024943fe1a5856d195138f63948e3ca1f715b42a4847ea1e70ce4905497186c225c2848c81b20f747bc45b8895218d061e01d85dd030d41ce15d93c69d3b0cf48ec8e9d0d21414e29391689fdb13c485d4e7d9cfa45bc1fa915c9cfb0f2c1f48fec912739f44494e29884a11920f2c1e51c5140461118a6a8a2b138c28a4e29844638a2805c60924c13fb68b183e322dd3cfe30091c49e774d3c8d14f17869a15c49ca8cc6901315ac40492f08d771aec6434f138a7214ac2684eb38af645a2744c5310b2d39f682983ac886315ac2184e758abe1342738c55b25b6165a720c559238138969de866f0e5a4c6270fc60f07ad384e5ec92d49c070d349cb4df9864a0f9a6fac661268537c633386cb0e9537b619283749bc70cbc09f413d8aaa04f2389c0510e251ba60e786e899d30ca46744da1840236820d8c03b03610c6e18d80770ca20c2411c480b8076202a005c1cd001512b699184ac9b731c649a547bf87261efa6d8c3b71d7600a26b9c3291a9d35c619a87349adf0ccc0a04ce9866633a26b3c1751fd9353e9a781409a9b3e6c0e491049a97030c7444d4790d6162a69bc019001e02d24cec99d0b1534d630e85c8937b11744de4ba7839e07248894b9b974e2e6427f8b9a974f14242818ba69a670ca46544d2b8a7214ac26a48cb867e1d2a404c809119510c6218858a9a4f15ac9784d098ad60d346544d0597b20de2669c17319a533d619e82351ce208e2679d107129e3ae46cd81cd1d0d33b61a6844e99d30cdc5f247b38a961eca66ec3290281334e0bb8234998f0cac96a4cc58bda19da658c65100ed32ae25c811499370b540974c8b892a124c682850b1a1132262f283c698f71b9c3798cec98eb46e446a4c6199b6026c55b4b4f98c214142858b4e98c32d4c27f8b5c98970cf494d4c39987214142858d469873359c27f8d58983b0cfc9d6874a97a7158c22f4297852e0c6414c90ea96cb0ca49e9414b8ada052a55dccc70a1e33b206dc011001e036a524c33d1bf1291e25b86fd09ed290e66b8af517c527ee8f78af4937f17ac1e049bd8bd637c24dcc30d06060af24cec6f5029926161a591ba92e31bfc3b5494f856e378a45dc5ef0da522a618a83070579219e19e81910bc608d418a82bc88af115c676850b19b9045614b8114909347fc72083209013205c2c547dba3aa0de23dbd3c515a2143c55d47618b7216b4369474596da142c5aa46b38656494a2cec7f9065647b227ec56d069611fe2c586f5029d119e2338ce30a12332a233c50f0a16331222bc50509fe338a219c7b706f109d646091b703f209cc1b0827487cf0d348d6917e860314bc359810084931584809874683e31af40f8421f8d5e1d1a0dfc63b24b211a204bc5f10da90086073802102ce025c0e38809049202fc1b58301038e44349358fa7109207348a540b980225082010c809012e071c0d0847f04921ca4073835f06720084397815905d21d140df81f909fa087c05c87670eca149c29b868b0d121d1c9c6832108ce1f6a10fc4fd03f21cbc3948235046619443348663261a0404345832108ce172435486a50ece149c3a34021901209241af847f0672025c0e381a10e52039c0ac82e9004221240df81f901721d9c29b8321043e472400d800f0b39087e10f91fd0bda066c1e6c011001e037210fc04124d2066c00d85b1054102e60fc833906be071c39480b91672098c8e487610c2648d400d800f0f62066c19085b10a7a10ca05cc1f9038e167c132821f03f205cc05c91fd064217b43548c391165087e0e380e7008249a40cd801b00be37b43d884a7266a0c849fd8f9a837f071c07381bf1c490086404824906be11fc19c815905d2025c0e381a10e5200843b387650a6e160443381f90d1608d4119832125f2441c91a93250036464c10f845708ba106c99a9133213649e47cd912707ce49c41e64021901209241af847f0672039c0ac82e9012e0684394886703f213f411a82330ca24c3408083210d5230e43d888b30042004c8f94867838e092407381bf1bea038411548498bce43ea404c097038e0924073838b0516484c0b34807850e17c496e47ff9c960fe23f4c58127311d161af833b21f6178c2f087448fb717a435290130db11ec635482a08f3f0d443ed4785a35a247a124cd6d0342321c3c2847f049203c43cf42498f0a33c46b5834d064a09241bb479f99e231846984795839a44323c2c47f0f3e03c4698832f0f5e1f2c8db879503f20d6c1388c290f091e5662383570f291e7e23f83391ad61e7c623835b04e205649ff479f86ae35ac6b491f5116a46dc3cace030f0b)))) (q (q (ReplayFast.packedGroup 6 0x1a067748e0f0a2a017c9958de8840f040c6cd83ab1d0e073410340978072173408180970c4d19666bd8e86812f025c01c81030e361c746db8f451af64a0c75145a38bee00e42e6805902063b446d185a30de2220c6bd86271d1e4a0c04b92108b47040c0da85151bae41cc77e81191c4110be378871d110632621d5c1b50a6a14ec9f7403980b200e4071cef923d23ac201cd27911361cb439481c3007247a476e8f2f0bee36bc01980e31dba040c12588351e61092e966921f1bed038e8f481b51b5e00cc081872d0e5605cc0e68e9b0c3a48d440382bf05b63934798813909ca36e201cc1730072038c91d8d3481c73a1c0e6889e80733ab401c85d1073a040c396853f063e14d429681731d7a17b412592851d9100e608181b511061bc475e81df1ba200e4067842d0751001623080050d023c2a002c0591de249e478388351e1e1c742d182051daa040c0da87210db63a4c91a8061057e0b6c78880051e1a421475a40058bf21a6c2e883930c86326437c888311021d443a7888d0de221dc451865b0cb205bc00281710df610bc21d873101c60eaa36dc0591de220d47878ed50dba49e4783871d02061ca471181190de2220c64c86da8dbb49e478385fd02da17441c9839d02061cb429f872b063e14d42968173049617247888e230c2a1a6c08c87cd1e19168e02c8ef124f23c1c23081b50b46376c3708f0b0dba2bc478746e18e5a1c9c66246dd8e3a3b5421e8d388b47016477892791e0e3b5408181b500821b740cc82a30be23c3c38e8e230ba204643c786f10b464c7a36dd20f1e191a062ed8eb48cef1ca434645db8e5a1c9c2f682250ced145601c91f287531cb439383a880b31cac39386db0d0217ec28a81032326176c93080590c59176e29d852d09a21a0428a86e10796040c0da87130bb613146db46818dc23b6428a83cb020606d49558e27098e176e20b8b988a2b1cac39386db0bb61b843408ed91b56040c79084c515ba20b442c85151c91176e3708681020620d479087191e4a176c713468187961cac29a87290a761a0438e871b106a36dc7a281cd11623a8a41ac5f111211a062fd81030d02367c0e68e8b1d5a35148f48ee11dba326402cc881213a016472146818e561c9c34086db8be20aec95586da8d031b841e58417020614b429d84d10d0247a476284c51a211a062fd86811d8a16646cd46818bf61a0479885991b5d1a0629d852d09a21b841e584170d02343c41a8db69a1f040c68746818a7614b426886e10796105c0818d450d0236dc687c4c51a1d1a0608186811e7a326444186f123f211e46f2822d1c191a062fd85988bb73b642ed92831d2e016c304816d072a14b439387290a76132c08c84d9104e1a5484e8f412016184c26e8f1d0e1e0afc0d686850d0235649738d5aa5071cac394861b05b61c327a0c72b0e521c2c38684dd05b6402c74b4e2f8e4e1ca41c785950ef5351639687290d1f095c347489f9a8a36ba44dcf1923d23ae241ac1cd1d451b862f386e1106a224429d852d09a214d41e586df09e63ab444f8ec4906b179c37081b5265e3b22370c89b0bce0e540da852d0e4e14ec8f492370c7201e42fa860d106a22442688e2f0c863d043708ee91e8a3a942628add02da35446a992e7104d3d062eb85d51dc91b863218535079614ec30684f30bea1ca41ca84e121d235846b28a2710721b844304e2f8a7614b42688535079613cc7988edd113e04e241ac1031dc23cbc7a085d721d220d4378803d1c5d49f63428d1e9a8b47a46cd49478eea36fa44dc5e7079606d429a852d0a76367c44d8db70c72183426884f31b76227e262871909c2351244dc5e711231cac39392ab0da511860da853f0a5a11840ef845e8207040c1f081b50c7d040e44881031b560fc477a48918206101c1f78da287d70fac6d383f31de1222e31088748b5316a41fa83e31de116a676883e91da9040e2d4810290bb49e475c4621836a14fc2968145202211922d4c40724f249f476c81b507c2491443a93dd05763c8429d86af21cd040e93c81b51b56040c3118621176d040e93c8dab1c7e040c2d4927d1b3e46e429a839d02e614b4396853f063e17cc1258dbb1a6a36541f09245097e17d40da93dd054649e46d587292506222c448888d0d2a227c441885d0c4a1b0c15d8db690bb00240d586290dce251a081c17324fa367c2f98d351b2a05b48dc86151b6a14d41ce852d0e5a14fc18f824b1b7617d40da83e114d6011493c8dab063a0c2c2008da70206226c94182391b5e223c321885d0d360a1c6db529b9b5e05146cd5283a37218546da8875085a06d453582050206196c6d7527d87f649e41fe8daaa4f305cc2f38800a4e300cc97a523b8bda3af269ac72d0e560e7469a41b583b2078c74381b503c6366a843c72b0e524b2a71fc4011b4d37de38e9086836b06d43f992b12476078c6fb4e1d9c7e3872930c71d1dc9494e2e883ff2639484677e87171dfd38fe2e78ec49c3b3ad4202862a836b48ec20381c703c648ec0da82078bfa013c75685d1012e3b14908871d0c59025e3958727012d06d691d81e3038e1cb429f872b063e14d4296872702e60e6c2f982071132092c76481b51c392266103872b0e4e3ac444c8e1d812e3b126fbc4691c39081e8dc8881213a081c76086150c263ac48748ec8840f18ec11f8ba31bee) (ReplayFast.packedGroup 6 0xeac2e283e1094e121419b855702ae057c49590ff13890eae2d183ab143210bc2e286210aae0dec21e868f0b460e6c43591ef116e11843e390c727f2023c357865126ba286221ec5a30d2e21ac8f788b70f8e10f49fc46978c42155c1bd468f8c42155c34785a3073621ac23086968b4718841d4855707361b6c2d1886b06f6171236dca190c42155c36d85690b1621ac8f788b72472132486346db8c420ea42e246978b4627c2347c58b0aca28141ce83a10a0a13d44fb43a98d1e16542c883a88d1f0e6c8b18ed51da61a02310c62113c917162e085bb0b66171451d46818b1e164c8f34659945a13fc50c4625866e47bc45b85530f8d188624285db873a0e6c20945a3916e371a28ac58309e911868f788b72472132c863442f87360e8495d4405811e3aba1d5c4c5098e3a021d4c39b1dd63bb42c691e6874b0e741cd840307e24562025c04b01da101403943938ba618aa18fc4b1256645a2125c27121e509162f4873b251506d626991b509a9040e6b48bb30c4a3462071c61910fd00e60228005157224ea002c039020606d400293dd0a5a14ec15d84d501c5040e0da800527ba0aec081412589c63962081c1b5000a29ac10285f30a5a14ec26a917f248a103c3f3842d08a6114418e830b04720494204839b0206092c12287270e52251a125c7270e521c743ba8f48848b3714396872b048a3cc477e85cd11560734751925b07563cf2122c38b0e521c9c3bd8e3509923542071c7e70c423ad203dc3372499016675884e11d9100e603d8005036a092c01c80e324f221740a28f18807306d4002824b00f600e477c81451d6100e6242800500b205cc00285f31a6a3a1c00291b9036a4f741c981730be634d430f8039063e0aec03d84850bea040c027824500e64ac44438e1c872706d4002807b2535092e03d8485000a46e40da83cb0496222c0a2839308da3cba1c9c60b0831092e1e58485000a46e40da93dd0a5a14ec12586110832491415d84d4849700148dc824b1d72182c2368ec0863f01ec0da80ef1d7a077c6e8424b9b363a1c0da800527ba187c01c8051079601ec08182451d7a077c6e880ef27ae2262122c1b5005e37140ef8e2a840f11bc2368e08819f2b7c2498d38812f13d4387407b8ca2121400291b9012e033c42e8207083201ea103c60b1d8203e62368eb0819f00142428058812f194424281b5000a46e49ee85f302e6187c03d84191a6a025c02cc62100b1025e30a861f063a0c4c394803904ca2eec5bd86851d8101ee00281b50a7e14b429d8875248a119483990e680b31f9c00285f3008a14b429d940880730c7418f831319e5001602c803924f20014242841b031100e603d8ead000a00e4081809700b249e403d8eb924e21bc4441865880f700e402c9279012e00140818173019e3b6474b80330bae10d40b690a3104e20d479082071e3a03e4301807a840f0e74396872b0e52185490785c881f338142388f1c80f73b642eb8393090a017c07c8f1d0c86471434d8f250c3201ea07cc25b23a1033e01c8097000a12142308103036a1cb439485cd040e3a2c0e68d7b019e220411f8695048a10e46ea8d9d01f216b46fd8ba30d2e3b82122c05924f200142428461020606d428a4207800a00e404b848508c2040c21a92710de2220c6bd883504950166002848508c20164103842f1df1081e02c8ed1040e3bd42e88005090a025c20a839308c2040c0da872d0e4e1ca421a92711a1627445cb88270de207344418eb11d1e20d43478efd1df6190c2fb92e71931081e04b80591da200cc002848508c2040c396872b02e6179c1d28ef90bae10d4851882b111e081c102865b1df6182c2e4841313a5081e02c8ed1000a0e9477c8435012e00cc08185d72146209c2f38393036a1cb43958173048a4db400b85c9040e0aec77e43a5800a121423083a8812f0e9402c8096874b01641d28da2885f176c75843a5800a121423083a51b5e176c6cd424b9d4614b429d84d104950e96217839d000a040c0da872d0e5605cc6d58db51b3e18542e485f11b6e1c742d192c511061bc41d245a39b5617f42fc8d95266636ea28ac41b172d10be0028103036a190c6d58d9f0b9a17dc21a8d9b085e36048e7882710561bc444788830cae4b142388d850a2a365412a93868a2b367c1c9816d238a1ac441a8db6885f00146cf8103036a36742f88db7085e0e921d5cc99110a196a125c4c51a51025e93c8da2800b025c01c8059020606d40028ed11dea0e4c2eb85e7106a388477e8119104e18e4103c5f50c1618343088efb1dfe3a3c321869b02da4712002c00524f2025c092ce2f1e51025e02c8097024a3b448f68ee0824b025c092820700b2368a103c72d0e52070c6da4125812e01640928efb006601647588d451d1e468c0e68059020620d41258efc824b025c00291ed1c5e3d0a067c1cd009e049204bc5a30bee040c04b888311021bc434a8207106a0eac0678d9f1b6e04646c440cf906a1bc408180cf17463a2c75181191c31033e01c867b0de2033c41a85f70b9a040c0da86db0a2a05b40e6804f0c7606ac15f86808a2b3a2c6f9851500be4cac6e540cf8b9a040c18e8313047e09b431d8e8b0a2a00cc6e59213019d1b6e2e68ea30db608fc31d46db9dca383428a805f26563792340c23f0bee190c84386f10b9a1a0434d894510ed)) (q (ReplayFast.packedGroup 6 0x3c1c2018daa83bb101c71f40f981f2185c396867681f306a40c480f91e0e3c742368ef481f306a407c818903ba0c4c002820700ca3bc4786822d039e369a116c72917421a1423c8b7904aa3802103c1a901f206240ee831305960b4c116820685a700142368e791b6a378407782d28597001429f85350a5a1ca429d8da324363bec0e78ba10d0a11c45bc82551bf903e675a8ec101f20014730816b1d823ae42fb85d31d6a0c4c0ba87271a6a0c640e383931b36220c91383dd0062061475685ef0bd63b1475e86431a3a278c16543dd800a39842e9803f184e10d475e85e90b323b1218cc06107ba14d429d8f1a862706241f58f071b560fb477a41a9807a18fc394872705e21dda092d27d186500f60d48f03062638d40028e83024a3bb42ef83e3007a209c84e8dbf000a3a0c0e490e91d524a0c7a54125802e06a478181251e520c4c0e385e50c7a3d2c0028e830e5a1cac29a853b09e6138418c89d70b92184475481c91b7d0c4e189831983523c0c1f88dbe86272e740928f2903d23b32092c1a91e0614d429d83ef063200147418125039e36fa092c1a91e060fbc39492831d520c4c38782bf024a477a189c1a91e060fbc2fd84dd0626402a18ccf4b09e6138438d8d16862700147418839110e0e4a0d4c0051d0606a41898f290396176a189c1a91c6a071c0028e83061614b418c853b0c1e4abc7a482bd05560c4c77684d9099631f2189c0171c6a00147418f4905560c6418582bd0e5a1cac296853b0bca172426a84c9130106a60d48f4b0a6a0c4c18c853b085e3bb472c84f709ca0f7475482e10592328c1fe8dbe885f06a4217861d0c1e3d2c7948ea91cb213941648e691c6910be0d48f4b000a3a0c29a853b085e3ca42e98659250a220434a8e5909ee4afc1ee8ea88cb310bc79484071b7d10be396872b0bca02745c441a98e561ca430c8e5903523ca4941842f0e163aa426e80570cb21a5c175932c8d2f0afc0028e831dda177c3df8e348cb306a4794861911921cb4395809d1b7e17941fe8eec835336fc72c80051d0600c40e7804d080e01d43d086952506421c75482bf0351176e0c48ea8885f1cac39490ec8753123c1bd43a186960ca42a58d4e873f0114535936f26c10e7600b85ed05710c7e57d8aef03e22bda17bc56d065a0d2c65440bd85ee0dd200bc39f147e005c32c83a9073e28fc3a8831e802f005c1ce83a10b0213d200bc39f147e005c05e89e70a16275400b80bd0ea21a5a1cdcedf2366407200bc39f147e152c00b839f147e0e6c3e688910bb61214217858a8737005c1cf8a3f0a960ca449587cd12660e7c51f8017073a0e6c209848521fd24ae4f780170f9a24cc1cf8a3f0916222a3e6c3a914a61d443e649158652152c47cc48f19511f360ad8a3f0f9a196244cc81927a51b6e3be88708d1f1df4078442f97b2007a084c1f904e609a2013c5610efd00962be8762803f0ca496a4017938a057c013801f002e0094084889905e2359a084c159021210bc458897702c628fc495868f0a9615b41aa814f236e21a40b18a3f125615b436d858a890740fc241915091630d6c1389216913310bc084801f004a226459c43ab8ad60eaa451c76f12d51c4e79b81c9039e4472217c15f0e2612140b18a3f02b210ba44fc54b0b15214e61488528ecb0d7c3b2489b9f86072488a484b86ae1a14063884a9133056406e41db863a076a403cd4d00c91b768d58cc68b8303f407b81688b770d2c46a442f91f224ac4b080c50f65094e3b780f083b7001411a41098b8216ec346839f021210bc529410991321c4c242839f147e02f444d81090ac6126c40389ab11162452084c39f147e1c4c44c889b0a96041408480ff003e1b742e085bb0d220da43948485093e094c0ed8a0112c215a49d08af483b7007c00b834103f208cc0ed82629137059c2528563100d22661d48a53073e28fc44c8713017a49743b780f113ca258424d93a511f122660af839f094a1c4a448c56b0ada24ca2e2c2710b891a3e34788f89117152c19490fe87e70fcc7d54885890e162a403c133100d217606387b2906b1f64415d1ef274d201e39492628f9b0e741d085148f7347549e9479f8d6e1aca3c7c77d00411dd614886eb0f3d1d461cd83a10e9f15842694731854e1ce43e546db891e23e21d5c4930b150c7e18f8a210a16297218fca5d073a0e6c282831f14690e7e0b088f907561c4c36d84990b2a007c398839f0f7238421cfc727073d1cc6393801724da0e7a389c0bd0bb6279237cc55d0afa1db42cb46e184e246ba1d5c0bd0756294a36ec109020a05a236dc0bd13c91a5e1d489ea8d1f24ac06189768d0315ec27a4621a26a43441078ff28b8b0d6c92445b38af6165a05ec39b073a02f42d483e10b6616ec31b45a987e2101c1fe915a8b4716042a143a587c60fbc7d640bd8b6616ec1f0839d017a0f8c1fd86371f6902f61cd8f9707c20e9405e8109094d11861fd8fb4873f0e7c1d084608b2315b41a8899c87530eac21780bd87520e741cd85a30b2202f42ca83e31e01168e1d4839d073616a42ca83e31e0516461ce839f07360e843408e7d08c316442c6854287530e741cf839b07420ea42428e7d0b26163c2d480bd0a8510be21783ab074b0e941ce839b08c10f961ff83e488c310f47d483e91f5510f61fa83e31f650e961fe83a4885f) (q (ReplayFast.packedGroup 6 0x1c7e2b5875482d30bbc0b444bb8a921aca210c72906d647fa0b4c2eb01ce0dfc0b489c7129a25f44cb829103e226c4104816713764e9c3e587d5118222fc42891f5139a27242c28a010a0a26da104c99712fa271c2de85b50b8e056c2ac890d0eea26dc2bd84b11c8245a496384d30daa1c344c286f882d3039c00a8023016a0bac0b485bd02ea171c0b9842112c6268c4c58933064e0d1c78482911ba23fac7f78fe11b9e3f9c49e881b0592047c3c58a0323de3ff450d82090abe4e9c38884b11ff229042bd845909a510860ba817305d607ac0e389f701ce005401180b50c3e108426e84bb1296267c04c8fff1ea23f847f38595267e100c7fa44bb86f2206c40e91ef0f2e244425d84b1133625742bd8e4109ee1abc36f871e933705d40b980991ea23fac7f78fe11fce00c4164810f04821c7a25dc5b50b8e05cc36c89551302026425d49118e66233c4a4442181ce005401180b50b7a171c388891106f2108440c881b236e47bc4cd895b119e28324cdcd930a02284448bc15b123524464a5899b01323ff42728fe6884305d41a383791e3e206440e91b70f2e10844ad80991fde3ff41648fe688431bac6c9871f0d5e141c21089f91b0e2772210c15b122e1084488482b86f220ac40d4a018ac216f40ba801d02e645a42588b89279e134a4fbc3790a9627c64108817075127be2c0870c93db206446a49eba5b2007a1c4d02d207a0b2480a437f86fe0e241c78ecc93cb3fec10790da87130e244f249e79fde3d440e48fea93cb05dc0bc832102be05a24e9c9d314b6263435e8a1e93a7274c4c086b71315278e86d910b03923e8a4eac3f7184d274e35c86c1143505a600a801d004602d40b449d182ee05e419c8cd319620c824e2c98714961ae452749ab91f623f435c88dc935319b41a08cd2933b056c493491782b6245a4c2c5bd003a48c24bbc4990b2d25c600a8023016a03c49dd496ba0fe41e24b0c15b1211251e76188d4928b3134136493f8efa2e9249dc98506f124ce04c896284a30c64128492b8e061d22464c6cf238122e630793269167122c55e46558caa2a1215cc2690572098a21ec5a9087a22461d28fa8816f006400780b6884315641d784210a72134a43bc34912791cc639887ae840308046fa48498bc6350241cd40d0fff1bd41d447cd8ce21d9a3dfc7030dfa07723c3d1ab003d0e762b68d4a821307e4084827304c647f41ce82328ec715f43b8835f0ecd197e194865f003d1d468db91a08e9316043b14721916e478c39a470b8eda0cfc3a346ff8afa15743b386710ed1069e01881c9009e069c0d546ef804223c234bcdff265d19f62e8804f039a475c94091048cef38549cf46718c262e9432281f28cb3017c80d463b8c8a18540ee462d86564f4a2edd23911721f1a2e4c57b0479166602189bd079214d62f7874a810b191c042842a802f005c4b8452d802e36c2265c017149112b600b8c1c88f3005c75b442f802e1ffa1f6c0171091092600b8248869f005c1a743eb802e37721eec0171c950e4e00b8e3c86e7005c716432d802e393a18cc0170dfd0c4e00b84ac8573005c15c42cb802e4eb2053c017014d0b1e00b91948587005c4594295802e499a116c01724b5081e00b901283ef005c3a441f3802e1e1a0eec0170b9100a600b802883530e5479f4197971216dc21540f9809a043c64d80f8820f488400791cc81f300c495e4097904638e2033c5350e5214ec843809680b319e494484d280971cb439385e10cdd00f62f086708017349463985a51a25002601e8e2f007a0014394822d0012174c2e682071cc2065c7394009859600f407c81a900b2077411682d3020e002402782bf000a002c9068881110e4274958804b052a39fa025c04f000a1ca4843870f09ba402c14a8e66801708b401e80f9035201640ee82cb05a6041c00480050e4e1ca40058883220a1b9c3bb8ba1071a07aa005c067009608b401e80f9035201640ee82cb05a6041c00485fd02da489c005887680cf00f407c81a900b2077411682cb05a6041c00482c70bfa00143938729127e27b44f481eb0dce0e3431689a911020cac1b98695103218ec4608ede809703e40ee822d05960b4c18c8106801700f407c81a900b2077411682cb05a6041c00482c3058e001439087270e52002c6928ba103d60e34666832b06e620640258bed04de30d40fb82dc809707cc16e400b8bfa001439086e70c5a22044438695256218ec33f81f71e1a39e4018818500ce012c196800a80130afc16980050e52397474f816b0ba60c4c2fb8393001201444418e8f210e3a9418c88770cfa347a18cc7290dc61bbc69142d3800a07340e78e5c820f00f40d480f900b21c9c39482d3020e3b02169c2cb045a077401e80050e4e1ca418c804f05a6041c7304319845a0b2c0ee80f90626013471d4313800a397401885f7256a0e4a169c5f703561a544408392859708b40ee803d035203e402c8da71b2a36d42368da30596015c6c642cb800a36440e585fd0726220434a81ab057e421c6dd92bf1b1908b60d48eb9045a00f20eec1a903b901661168eb91d6a10041168eb9000a398474381cb0e5648cc75882cb23be13743de8058859708b475c82cb0e561ca415f92090e363b22165ceb9000a398474381cb03d62e7a116c7270e52041a103c0050ba6173c73d41dd83ba) (ReplayFast.packedGroup 6 0x123c42e4935826641c21d2c3f1074924b62f186d487cb0fdc1f240c38682030a2d9c5590b6511362ac8fd2863b158c6f841878556061a187c30f06390216226808483b70c2c0ed491182ea34d2482c6651b99228e0028d9090cf0014737482b800a39820d2c16d03491f3e3938c0c869f0d3c07847cd868e1f3a0f6c32f03d90a5e18b82968f7b178443346ff800a47920dec00503790cb6002894e863b0c7419644218b020f7c10087be870716043df87668677160419d835f07050e1614e86ac87071dbc3e688a286ff1db437f4363868219b488f42af8e4e0aba180c369064109ee2aa8d7282d316f42da8638818705dc0b98948814b0ca41a5856d11160ddc07591ba80470ca4684401d8652047c79d40159222039c3938015003a008c1a0816923fe04cc9f589d10722258c13d827101e20c04052892d1282241404d80c282d3039c0b48383070a25c41bf4169868a008c1a0817702e605a411d866d13823c7c4fe425386523cea0b4c1691222039c3be897082d3008c1a080e70e4e05a41af82530ede0bc48ff93bb060237ac04d894082d3008c1a0842112f9008e0738015004602d41b1891101ce1bbc24787bd274a039c4c183630652152c0ba801d02e6008c6848967017e08bc06f825b02d249ac49a47bd92b626121b1c95b130a256c073898312224fac393898b129a47fc191899906c60ddc40d91ef13190d8e07385bd0b6a05d40bb85c702f205cc1a3834910560d8c17582e1051a18e43de910704ca24da415c82b12952666488895b0ef926369d3895e929b262c4ad8983068a0dac4a6498b922216f42e385b50b8628ea48ac34d12292616488898a929b26142b58915129923e619488f8931726ec4a6d3a5129926169d289669307256c4be49818ada46fa4bec9111729259643683a892c7244407383910ddd258619787ae9223058c48889c092b70e2c1bf49558afa1da2488c15b12220ca41bb8819236e25521bfc17702e60cec119837e92ab370c49349498cda08ea490c921126723d4496c49313f9248647a897501870e740618b4292370ca42aa813e91d70b0447589831302262a475c2c1123623ac522491b93a624b42858329143e235c967891b069a0d1c51189990a0a0d8c50648fd865223f248bc329069623f6848837691d7169450843878d5e390217dd3890b2d0b0649082fb05ca0b041c38e410d5e0ca49678a4e870f248417d82e505820ca42da85c70da623ac50f855706ea206c45b890d12aa46a41c348eb8b6a171c369892105f60b941608551121a23ac4b291a911f923ae2da85c70da6248417d83290aa20b9416083751036243445b8d730b3a24cc1c3c16111d50b060ad82c085f716d42e386d51c82274c194892d05f6287c967834b122d0bee1948949131a1ccc0f891ef05f60e1a4a4c329259e16941a58960925b296c4c585a5143524864908a4e924b0ca49e649219242155c1948a2912be19dc47a815d124e0d2c2b98e8d259e04ac4e282e513412486490834b1339248619492cf0d5e24344e249118696249a486c17902e64bba484cedf12e923f60b088fc9203206446089a1123e28a247dca61134e259c480834726b6362a475c8fd11f63ccc47548e78396365246ec32b1b921cd246bc5490f730cac3dc8864903b177434d84c905562ddc0d847978a9220a2105c79706fe082c4b182eb138e0c9c4d1834702ae2422105c20b0b6a171c40e82ef0da910860998420903b0bac46e88d7103a1e5c17782c102c2239c490892491cf23b451288e7133d23b6194895c91cf1dd4282898291bb237410548e1a6ce4d449c148dd8b7a16d40ba801d0b8e05cc17582ef0db2158425884d327a216f42e3916913de13e246bc81d0f2e082c1bf85bd0b6a05d400e85c702e6243417582ef02c2265c4be86d903d61dd42b089b70962134c46b88dd0b02244246ec9970b7a171c91789cc91af16f42da86370b7a05d42e38173279e1df481a84f8903b055c3cbc2ef02d2237446b837f11c2082c35785bd0b6a05d42e3817305d6237c36c88fb03d60d1c31b893d11ce0b9c99c86eb11d9082e0b4820b0f2e055c0ad88f08f2f0bbc3cb881d041605a4175815711ae237446f8347052224f40f888e711d6439c28288ed896223b21b1c36302ea05e474c4797841605a40ab88fa841720740b482eb05de1e5c160820b11f62426496816112ba2902105c2c104162524160879706fe059c4c28909130625ec2b68e8d0256256c4c0c50b130126161608985133e0dd440d91ef0e6614144ad8998930b0a444c2892503e2246c2b084d5096224862828920930b0a443ba81f112b628444aec56d0a960dd46b988191042023c8db8817029e162c06084850215256e2b084d5096228944ad893d13e6361c28789d69293058446e88df11a20a443ba81f111da3904475420b841605844ae42c186960d1c485420b8f2e0dd440d88b7041625248fa896484170dd440d91ef041629144c68505127a1ccc5188a071e56287a105c72306ea206c45b91ef02ea05cc03d87c723ea082c107897b0f160b04862495d802a05cc01188d711be02d447e89ab068e279403d42c1858241da40ec16906fe271c4708157103a2432488d3d122d120760ba801502e60bac177899703d625f4148877503e226dc4d884b109ae439c26a91cd20a51e5e19283271291)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c20b2c47b0ee6212c24e86f902ca273a400c8e302ee240a23dc84b072a0e5c3cc86f90eda121424c849d11fe031447485771002236c1b48955063219ec1a0847b11b227ec42348ff869623ee1ca83970aee2be40a7400184e600023ccca590ee7242c42587990ee60d644e18dc30fbb46dc40c83788f3323fc2bc8395072e1e642428499093a23ec474479992161e642bc83590e4a370c3ec85510c091e66425879901e2242c2ae85970a620d640b1933912ae251c4d947999216039c2bc8359072a0e5c0628dc30fba1e6446f847c91ff23fc485c16111ed24261cc83970aaa20543e58ee7138523fe06285790e4a4d9c3ec85550c0923ee062847d109a1f849b3487fa6ca1102425c84b10fe23aa47ac55b12ed23c60b189ce91d7058c4e148df93fe122447b48d78e0e13e2425c577109523461cc83970a4a1f843ea814f01d6050243fc55707320e5c39185770a4a21ee411862c909705840b188ff13960ca46d648018aee03341ca8397090a11f442687e120391f962c191688f9f031c0628b128f7f0b240d3477b86d20c1418382e10eae09b23b2c20b002d1b7610481548a3b121c56544c3898614744254671875618ee91289608c0b0e5c1cc88028b8f157c86388bd211a4a422e1c66102e515be02d83e30c0a4b842b745bd88a226fa2dac58b0ad615b45b7852d8a162d5a261c357091e1a1422744ad869232a21d5c547075510be0fc826c88430c3490043eb86d209cc90b4109855604221eec69b0e324c82084cb77030900060008108814f0004053433b80020cea1c1c00107050e36000842084a300041284381800218ea1bfc0010f7d0d3e0008670863300041bf40e38002038a00bc001002d0b2e0008800858f000429642c3800212b213cc001085d09260008248848300041a7420b80020faa104c00107b9081e000831883ef00043e741f580020b2a0f9c001058d07b600082c283bb000443f41b18002081a0bbc00103ed05d600081f282e700040ee4029800200a20b4c05725fd030e022837c800300040e3817302ea030c0b49106802b138489e40018186171c0b9894302ee00041778015125a455483390df214e05e6264803b048100560008177018616f42da817502e6005431b83e120ce437c88690a71f4e00ec02b93df04f24c3c89e4001871a08240618943041607d400041779286030c0ba817303d500061c682090186250c105817702f2334c3288077000247fc15787290ef50006061817302ee250c1058233011e334c1c682090b7a16d40ba834505d607ac1ae86370efa0e043bf83e106d21d6c00a89a90e76170c08280f7000207b44cb4001818605d40b983890dba00043b2914f228643742618fa48003030c0ba8173218a3e2488580010fca06c23b2c0c302e60b2484d90771ee64284261c03b09851b76061817520ba419416490548b870824478892111a10e36178894285830c946844209818605cc0bb8943041608241a08233135205849dd42818af61bda13cc0c31286082c10281731f4e437c43d91308413250c0b182c105d60bbc4e48209130e16944d841ed85de0bac061890b133e268c4bd88d7134a005447688de82bb11c47e740fda19203f488b81c91f8903f60e781cb1f1d03ee19f86d8818703f40f680c30502250c13c89750b8616f434888eb01f61a143b28a5681fb0e34061c6dd0b6a171c2de85c3018628ec4e081ed02ea05dc194815d04ee250c31c80fd11ea1db4486894482bb16d42e385bd0b86030c51d89c103da25d41a48377103246dc80e815d124d030e36e89c103da15a4194854b121225d41a48ca911f6121c06189fc921327040f6827311f60d2c48448fb8a960ca42b488fb06ee32a44fe881b090a122c8f789e10282023c9f88a150a16292a486c36906c2295c4d0938b149524260ab89268dbb261436e890d12851b7652789c103da09dc4af8a570dba24224afc95f03da09dc2e185bd0d220574903495f83da09dc4ba8a4f1382249c499cef3202d24362de85b50c721dfc47a4901862214dc3b440c38162030a47dc93d12bd23d60ba81730ddd03ee2da817302ea03ec37740fd81fa07b2475c17502e6448487e81c91fad1c4e7ab820f1fa91bbe3898f37219a073487c41ed83da23d452741ed83da0e2c4e041ed8dde0dbc2c3897111ea059c0f6828d05d6488c1b781670b7a171c17788fb06f223ac3869427120107b647a86ef0b0e05cc1bc881b23de22dc3e390c727f2023c3578651121a261c47581ed1a56068c252893300c91bbe2e185bd0b6a171c51d86ef0722262a377c6ef11ea260a4b8c38b12e226844be898b11ea1dec37789c105160de440c881b118222dc527898d0ef61bbc2a482ef14be21944c8498d90a2292a4c5c8f5130b0b044e0497d91ea25f44c1c2c102c627024bec38b12fa23d42e185bd0d22481a4bec38b02cd25c61c582eb0515259e1a4854b13e20dda4b1c549075125561b4895491eb005447a418d831a4aa24adc5630e95253e08780530f01253614d938e913b1024871488f911e2272120c10f0481252e30592969293178c2f0874286fb0aec9ba41b987fa0df2053c135014e0c6a084c36103f2098c0dc8727068204240538135281504261a0872706c207e418d923f0211250608f865e853f160414f493797b2235235ac3250d691f3619287cc90bb) (ReplayFast.packedGroup 6 0x242e1a6854b23512426334866302e5025e4398325012d23ee6b2904f196d1aa616f86a9266123be19781408247048c6b14605a3de21ac1d441238246058c30248c5816e49a2432c6511d7d18160918ad702b633ac1958b5b06962312094ce3124dd048e094836f024504a6094812315ae068464085c71abd16469d28c02825333ac56b85491a0a0ea2091c8ef19d6357456b8605091e2b5c0ac81230ada2d6a091c54916b6162c4358d61274647bc45b850b10ca25645e282e317a20d442c881230252176c87d460595ae0ce4138920b0c09238e47188848deb0ea437a92ea873b0e748db886912c523de24a93a291df33ac0ac8ad711de06846218c8116b2357c8fa87d7203923be56b8549188a2d6c3ffc7ff073923a60628b0e91c721ac8f79254912f15b444b839c84b7096c8a248df893238da3a4c74916092346395923e90bf218c42f48c586ee20648db88a79b862d6a00fc01f129d176e00f85da8f07007c3c145ab803e16aa44ac01f2821069600f81a4801b007c0064791803e1e423c0c01f0f01218600f886090bf007c42f488f803e47123c6c01f0f191a1e00f868690270edc26b4749a81a301a398c577018a1cc239acc450ad212b2361cd091ac9196e33d819c8c0b21ac4b14553892634b2261c48f09850e8632d888f0d8505de0bb8734814b02941d0452591823c8a1ccc4870d0a33b21cbc3371a110e5640d862c869f0d2c63a901c858b2bd4912888482cb0d6439291b711820b1416e40d3803e1ae402991f51d0222f4087811b234e04c43e3928f0f85007e1cb839502ca007c52685050a1e0d3c48489d90a4a03041cc879b11de121424380d327520ebc4fa4525921608bc00f434f8a4a0d3c00f45259216007c48180c1073305941ca8397073110e630c89828733123c3cd434f82ae23da0fbc7cb10d222d43e385530b15007e49481650ada152c1cc839703ee007c39183370a4a204c3ea88bd218e225450b41f783ee1c8c00fc01f14a107de00f81650ada152c1cc8397102622f40fb86af218e29420fbc01f03ee0ca4197833713960bb44c741f789ae0e5c1cc81650a9615b440988bd003e07dc32893f9069e28241d790e713d212c42818a32869f05942a5856d0c0a21ac44241f782ca152c2b68397073214943ea8141011e34ac302886b0b16121440988bd003e48f40fb93f9110a28220fbc1650a9615b41cb83990a4a1f540a0808f0c0a21ac2c5801f087228240fb89ad0e920d544b686e112a2362c1a7474982ca152c2b6860510d6162c468834f82be23a20fbc397073205942a5856d0a4a208c9e9401f918a238c2588561003e242c2c08037277a078c3a386c5069e1d2449581f6869f0d3c1c084f283c7160418183090ed24edc1c140378b0212c42b087270e862e94365830306120e0c9da8768803f007c52c890f0696231447188fb02ca293428793cd02ca15b42a589130b1623142c0834b06de238c258856107320e5c0a792c722d21d5c383891905460dd46b9881b09aa134c39d80e3114e109446f895d05e6071c238880303c639dc6d980371e592466258856109aa1b3c4c449138696308a487c8c511c61584485833b138509b6187826c9217007c52c48fb8ac2007c194832f11f61dbc464899291f71584464897e91c70594526850b142d234e2f783c0918b2934515850502c9007e0b2854b07320e5c2b593b1118a1f64435858b11f6238c4858561003e05941cc8397276221ac4878159125e143c4898e6d02be24641d588d2921f007c4878159125d243e00f81650a0a0564491490b803e242c0ac88e302ca15ac2a58399072e4ec4435858b0e4a204c45e89850faa24bc498850f066e1f1c863855312261abc6c38918921705942b5854b07320e5c9d8886b0b161f6446288fa91c7007c0b2856b0a960e641cb93b110d6162c3ec88c502b223ec485401f82ca0e641cb93b11036238c00f81650ad6152c1cc8397276221ac2c587d9118a23ec48748e382ae05942a58399072e4ec4435898b0752238a4c5c16507320e5c9d8881b003d261e2b081b10e8526160b2854b07320e5c392856b0a49260e37b897d80be08ba4bdc2e1053a082a4bbc5610e8e1d0c18286670cc2081c12890d3041525d61d7849b083525c61948e9092bf12dc72341f78e521da4480830303ee150c3238ba483e30a440f8495786821c0c1bf81f50cd206446bf495583624bca4a3c4b10b0a13da4a2c7190e69250e3bf8020925b126c9f849278bd21b6248ec757069d242e485891c924308bc3f2805f0112082406f490d8d722372485c50b125d24264848a2f0a16283a484c50509fe2872475c8eb0ea905960b28a3c92070dac82048ff8ad211f247dd38311d711c49b3416582ca23aa3edc2c91cd11e66212817282cb05943ed879902ca1f6c0ad810d12250e1e45b8387218d1f6e0ad89290fb6242a478c57b258d2396367905a91b7010c8e548d989ca24e23edc48d0fb5212e1eb901b0b5a003c1e247db86961f6a423c61921c520061e183c1001e4dc23edc0c511f51e660b088e486330c4418483188ee70da418c45c78fb647d223dc3b7275d05960ad8165125110161d785c70d5e38dc7898651080a40ba0bbc6af0e6e194471b416590961dcc23d81651002211c24284990f3205dc4d68577018a23ec17e8908908f212c3b9847b0df2)) (q (ReplayFast.packedGroup 6 0x3afa13cc587000e04940b3836b12061ca49f582950dfa1c0c33282b304f207f4177828b1bcd0ace3bf8757120a0ab214ac36b0e5225b443e82950efd04962c38167000e32ac2c1812509624b1c27a86190c9e0d9c36e90410022003c87182c709ae4aac15989348c9f0494327858702ce160c96386df13ee152c4c7880915c5193e2c3800702ce240c2c192c7096213d430c833d0c9e129405c812924de02fc177828b1315193e8718902899724643c38d268733121c56642b58c32183420c41258b0e27dc25282b5131e161c0b380070f2624d465585830dba00ac0a189f709ba049483590b50f6e043c1f08fc3009a326c0384125800e161c0b38cab0b061b740c78367067a4fac0fc8e0b0a961dfc3be82b307321c0c484823b06f2023c092881a8733377c489820b0cd2232a1aec1d712da14a429c87570e06242432782c2856b161c4fb854b000e1e6c0948923056a0e6448c42b58b0e059c9f58007067a240c1b580bf04f202e40fe864524de0cb411d412982ce4fac93d877f0efa0d740948902852b0cf46ef891309f23b1c30a931b1d3a0ad4465412985de0a2c14a86fd0e06242467a831503fa132c4ab87bd02510a566558ddf09f23b1c30a931b01720a5467a479b93ee1eda005c75700151e0e2c385f182ce157c25881330b0623a425892990f3a439c07187e484f3240c43e80bf066202e413c451586ce12943c98e850b0604cc25884bf040a1dfc94c90410fca1b7406c81d70c320bbc0c783b703820f84032916311362cb224ac2ef132d12061a68347166d11f615d8d7c8867183c27c42b5856a49da160d05b0d9a1b1c2a742ad8ac60b0a005c90506fd001e003800b156102462b4841f090e11f2005c00b0122001c2a58d050ad2221499d8ac681234f0c003c00b13ee17c400380910a960ea4434886b236e47bc4b0933b167620e49758cdb053e3252048c00b000e12c42f889f70266160c247854b065e0ea443591ef116e25840a0933b0a2a4a641e58619132647d466c87270ac2150c26a841d0d8a1e6c060899a800f17c44fb80070ad2123c2a583a910d221ac8db873923de1ccc21982c1018a4bac6738c970b021202003c5f113ee002c1f085870b06123c2b4854b065e0ea4434886b10da1ce48f78805116e1ed46f187331052050408d811719c626bc047809123ea33941a0905b0cda1a3c35789030182120464b8291055a05ec6be81c7000d03d606084950fc9001e00380f48be327dc631454f84160e32240c7070902093224ac3cb11fd120627c867b07961202005c00b1346002c4598494899f122c54a44958a9615a4682858a88672cf43998b1a8017161c0058166858320e459e425b81661fea092d1ef19b9008e64987331ab5002e2c384a7091e002ca1387e5096218640eb8903133641043be85b106ce3f0c31b8125080e45f2005c4670b0e002c011877d01e2096c24a836703ae410212dc3410a5212dc3a387831749075e2c19299108e13d2011c00b0b0e129c247890301820d042c18133040a25b437e87030e0e438c48484f50a5214e425c874b0f6204b453a86d90be2077418085cb00ca49dc5e98049016e0f941798fe3038e423c26784328017123c2c3854b03ae0b042a580230015075e253877f0b06240c1b5901f0ece1c0c05f81d70b0613d4294825b0d224c6c05c854f0b5e0f1c8cf454f8172153c1e18e7c934b451481f80ed1f4d268e559850f1555264e04d8cd6905325846f1811f199d12562a58c8b092a008c4c9466b953e19aa24ac4950581153e19491d306ea206c8f788b7134620a46358d110a9e31ba44bc493112d21ee43d88729347342c4b08c709343339c63485a51a0526764ce8ad4933f0edc20b41d7817e075c481466b8cd62b424cecaa10b4a2ba2160c4670a1e142463f82c11ab1266e481941d0e19266609a92de932f0a2c8a24993999a30d47718d0c932324243a547fb8ff602ac014498f890e2b1a4c6c3250959262e1fc931b131307f411c4985a33a162a180c72903f20c024c1c34b1bd911fe2b6847e92ff40147e080e9209125b627c89599bbe075c117495187260c4a4a7c64b059d16462c88b5292630ee4023492f818a2c5a495c92b18ca33fc3608ce292574a4c63386b718b924a62498cd487330e645464925954e142c55149239592142c562491995ce142c56a49138a524dca3fccab715d22b9c3fc8ad48cd72b943608a9c8ccb19ac33281728ff71fec014409d8e121c0404e43f39882142c62741258d2604948c143e5a7360f941f991588dbb0d9c36e48e9a76e2412453c3bb1ce91fee14a92648d5b12dc35647838cd21b622c8c6c10d6e2c922a9cad70b0e1a9409180f10aa602942c882711b051cd619785748b231b0c2c386a515ae048c0788553094a1642361c15901491a961c780a48b232b5c47480e12095154e2a98d5c814b2b5c67580a516b60d2c49288a6875712641d78412814b056c0524215a44a0eaa052c0a51ab908463fd8325069207bc1088214814b2b5c0528ceb091e152c19486c2814b2b5c39a8ceb014a1a942c840a5814a2d6a352c1f902460d042a583690e4e2b5c0998321075221ac8f78ee71a5a19b482d86a50a9607e466e808f23fa08ec13785f1056a4f7436c878327391cd656b848f19d60ca42a587348f073afc99c4007800e1e0a487d29f0019) (q (ReplayFast.packedGroup 6 0x206c40f89ad123646dc46087f7012a02849b5814f270624e40878053003e1a0c33f8243048e1e3400687a10f16059434f8861052605fc0e981d10c4601c205ec15704b608d413b82eb16c232e419485791ad2196c05e423582ae096c5b0839b188d06461a081f9046a47f41b487291d0a0644189868b0d120e4c29782c287d71a1c4ed425b99e2096c0ab855507d62d842e08c471ad609cc6b487b90bba0cf464345c1926635aa1f5cc090e0a35aa12dc25b19e109ee06084f70eae4b9212dcd6d119a055c5b083eb01ee32e413981f906960d04194872706ea09ec3c1881b011e35748f791fd06ba160412d8663190e0dfc39992c71a910fae5b0834b06524f9c62340f784e607e41b48341000203dc06a85c123fa0d744688909041606ec1f548e1896223824d9c20b273123360ab8c0916c20d2c49e47d78fae364a463c37f12bd22668f88b64901b30943c18b1082e34f4c1ba8349162105be0b7817105b90b362ac84d484eb09d444c40bd8af20d2c3738bb125e2030446388cd04ce2034411819f017a0b32390c3370e41193e59c930d079a193a4d8c27323f926be103876a935b155466e49ab8dce27aa4d4cc4b2795269e1a086690bc61d2a4d1d15f07fa3eea448c5a91121266e20d860f0825265e1e884168bb7043c2ed45dda4160e52084c5dd0211264e3e78a8c931f4c2c52149898ad22f6433e443f8ac2194439d8989087d262e17a87ae93130e8c26c43f9a68e0fe2223c487088d25c657a8a7c92cb31ec3728c9e923f247c599494586560d3466391c71036230445b89451a4d03d607a822e89a7134c71c495192a22b324abcac7273e2fd2069d1f5116a46dc9b580d326cd25469d28bf891c315849de8036870723048db8ecb11c106ce06880d5005106361b4858127321a241c187670dfa1a2c39381f904e60d0412d8909031a06ca12dc34106d209cc0fc8e8504b614bc03b831b0ca202b48d8874b06260644363820a84b70da413981f904b64dbc8d880ad032225420fbc3370a8e07da491cc2927c123164cc802890bf1a6c42f83dc91672ba443c8a8a8ff715a4912867c8f7f2bd45ea40a38136028c545447b8ac211ea3c3c5690cf9076e24781da8f070d444b8467d8a8e221232ec48f1165185e247898e8bdb178490a4481869612022a9c0070aa50b9e1a382e68ba317444ea45b586963a322d3c337212113ce1a4834d06962c62269d1ab10a112562438cd489072bd45f3444786aa04a21ffc3b7008d0e5e2a4839683b7121c5564067865e2bb2011c3ff0cf9001e003802302b20bb417882e9088e019c0ed444786b609c40fc84472392003c05b864e846308c42d1412780ee049c18d44558c1e13ca0fec0cd151d008e0038159004607f40708693151a125424182e908a9120e003838b090507f624a800706be255c2c087690ece184c13585af03fa4c6c19c838b05da16d49fa823489734e1c2d384f888ab255c79c41358c0e1efa011c007004604d44ab81db0bda0bb4033c06700be0f34239864e80cf0ce417482ed06b607e427c8067248211520edc35b04e207e419c8b390b8a185c0ed82ed05d2472491a84f9003611563d891f70641111e1e688c505da193a09ac007092a008c1388587094a04d42f683cd24de062a09ac023000e161c25282711245018e2af83bb09a5008e2f680e10bda1e1c4ab84950f0603c400385870cba269404780b3088e115424282e9094e3ce403187fb026a12e465585a32676008a4abc2f1000d008e2a580228f07001c24a815901c21e0a414c82909f124d606380c5162924a64648638924712544d24811a06e3e740748ff684d71a4c1fc826a8e7f1cfc3318810824f194409348ff8d7a2d522d1c7290b4523a69d586388e9f12c43a748c987a2183427c45278a4e4b6a2dad31b0b6909362c0824c90db106420985e5246d211e25b8458905312dc38645b593121a42011c5b510d647bc3e388ef0046130c6104385896e0e12031c3d300c51ed62098419008618d41e443858e020e1202cc05909a91ea619890408f370c8411887b109ed1e4e886914b0396437a0edc72b0cca076a3c3c38b000d1e0e2c384a5091e1f3c825464f84e207e419c91730dc117c69fc8b688bdb056400342c185822c4a29dc5ad21c9145629e8230899741ec3ec4495871e001a1aec2390bda08ca118c53b04620c82160c4c316d5049620383fb1f5503ce20f80cd0f51001e0928ab105821e0c2c38167024a24a40798007058221c42c384a50a2a1252160c125056733e42858ce08253033423f40f3824a2ac40798128831f160c36e41298b0e1df2079c1290b0e1dfc00382c10a960494494872906d23a140fc833d0b0e059c9f5890304b603041048cf5031e09bc6be808f01e61ed44b242958ac2232213cc0c5018e2c32094c58702ce4fac003877d0efe240c094905b0d9a002c14a41298b0e001c25281290b0e001c3be816712064fac3bf877d052a075c37e87030a520d7448481fd0585096e2c086630cd20e4c1bf83de847714a46c741258b0e059c12d8367000e07e419e8cab0b061b740c7812501664fac705823b0cca17c44fb82790e060aca13cc4f907a21eda12dc9f7024a09e412d85870be20ace36f84ca84b7161c2f88167000e32ac19e929909f212dc34989050f6e0f44763866502e606441d8927704b6) (ReplayFast.packedGroup 6 0x97c5d48e1681f341ac85a889b01f23f0a3bdc8c924421d7641484f48eb309cc0fc833d17f5195e2eb86431126195a38fc4b126c51c5657193a518251bb6216865523de22dc57a93f915111ace17682dc8c4b4e9453245a7865215b41a4941913da206c2d391b723de18948d046ab8a8e111a284c007156a1c1453e432b8656308a265c337099507160e28d590a12348a311cc010a16305216ec67f0d5615b41aa86b319d63584513854b06520b743118d6285bb152c6b0850b0a1e350c68a8eef06f2208440b82dc8d6719fc35586b302fe1bb2379cd1d267634ea376c67f06aa33ec67c85490a1633842878cc9267604a624a81288d671aac33f817f19f2142c14a8ce08d5704445ad81110cfe1aac59f834916ce2da41bc93db0b3a20843578b51102e12c487386b18f0e2d22355c111052a1a7e5b3850b16a11a0e8f785da8cff0e5460f465b8b4e2352329ce130b1617748e3439585da0e52312c5db029d0fce245858a872b0fcc2a48111162615b43128979185a0d2c1958e952342053c47e83948c4b04441f98b130ada15244b98c2b06960cac311d1c70a1646dc8d0814f072b176c8f783948bb7014c2ed813e8bbb15b48db88c111d50fce1f985d5989e141462245bb97b216ea1f9cc51052a0fca1fcc0b1021504461fc811102b230aa150c6ab05410fe60ab83f88b8310e49618dde87f3056408883f9014a15e62828cf887f3001c0ac8ab110ba2f82135c58506d61ca409980bf10fa09ac1fc454d8f8e4fe404788648a3f2aec28285031995146e3758aa8899f0ad438a44bb8dca1bcc553411182ae0442235c46b0e3d12b62458d4685bb15a44428d2c84d71284212826a8507126c20241fb8ac619b428f41ef83f64992088c1ef02222a320f7c11103de177462741efa74a2f02088c111191a146c2a581ef0bba29ea0f7c3290ad20d241b7887719522a5c282850b099e029499d8a988223146c0888adf0a1607bc14a8ace83df0dbc05285670a96161c282850315b22afc1948eef019e12b20e2c50f0a16344a0d2cbfd12163552088c51b0b820d240888553000e15e2088c5c10656152c1b7834906ee12ec40d86af116e2b7c4a2879f0d621414052854f045e0b940e280c106560d241bb881b23de206439c84bb0a9a1754357872306de094c66e803505062a0c55181ef0ca6024c73282dd02220692141c4b10fca439c26b83cb05de4cb453580910506441c53845c195ca170454485dd8a0a154a2e0c34906de24f456585050a1e142c0528ac126762b4a2bcc5670656152c2c38377097632a440d86af0a0a140c56c8abf0c4a361c564454f8ff222cc25890e7159914de4f891e087430d342a4839709fe124c1d0452f880a2b0a1d0c32b0ace0ddc359854d103223041d045258692123c80643a18baa3c5c3aa86ed0741146e19489668707152c1d442b9861e099203dc5570e4627b403d92571ae50a6e0e690248527118c91e83bb0f3105c60b88f8321ea07348654241860a4a8a11ac343064105c60b881cb039e3e420b8d11903923f22092c171024a268a0b8c3f50802100c7d6411d9f760fbc7d940a78e4e09cc00087f501aa029a00fc52f0a6e0a4c480400d82be007c3a6800d0d1e08d200fc11d003e05c400680f10ede33c20b8c15f19ed04760af8234803f055c1c1829b16c20ca400680f106de1df41a080b10cda26c42168b2f040a039c0b8896f101a15dc1bc82b90b6a206440d91b723de053c0648241187e154466e813f023a007c3d642418b0209020b8c00d068202c433689b102e1090612092c68707055c14d8b61001a03c41b7877d01ee311c00680f106de1df407b8171865205c214dc36f0469084614d918c83a715444a0400d801a057c678419d8d9a232a081c49b021500362a78c090206003465c8d6d064e38e440c88c112721b9c6b4400d82ae0b945b0800d1a6214940818d6d1812321c1938d690af237e43ef819d1aba206440d867b236e23048f7936712721ccc06086df1a92084427c41038a4a003469881031972153c5b28d69103246dc6c98d5d055a136464381f11a91040e2a7800d1a6214942bb834b18120c9c1728c8706e2206440d881f236e47bc3fb814f0e6603046a482eb17661aec08181d3033e0e0c2e082518a3625dc33086670d8a082c12845c18eba1d6490145258a4a153e0ab8b608a4b3024623834913da3944623451f867e24fa1c1c36907060c143bd82e10626146a1c1c369063a0e0c4bd83de85cf1abc173451b9b4225dc4c386cb0d1609421c6c5850cc2199c189801710fa082c39d93368423080490181bb12aa062209dd1ef1ade04ec28f8210855b0ab433086670a9e0dfc363895e855b158c4658da1055a1b34345838c89b312c42b184d500c61b142a743938d96229a18bc31d0ac61c9c344868b123a082c12481b10966434c3ae895b09b20c5c22c43838ac6247410082068207187c4ba8102862719843338206861b199c156400d86de0032109c1ef28321ff410942b9828605c46214293923a1d9a13ac7ed05c105c6779817084b70c34121c31505320ae211ac00d1a6105fe194834b27cd02f61a68784801b33c40ab825b017a00345b08329069a24f4604827304ea32e48708e391aba2064292838282cb24a431f400d82ae039c51c8b61188e2ecc1948579069a1c941bb851b1032)))) (q (q (ReplayFast.packedGroup 6 0x4fe0498326824322d445e91b7234e1952049c2e501260d2c31182a3033a12fc0908329027e235440d91ef0ca632fc3c18d62827f024c151819d0c5a048631182ef033a011c0af85870e4e158419f86cf10e24da404fc77d06d2135c26a8a6b0bd614c429e84b311520af4105876b268e1aa43398421015221bc06a847881270b94311819d008e057c2b685890a96024c2d4858b0bba121428f8705080a335c2828cd08127011c0af819d0c4616242b680930b16147c7778494812721ac8f78869236e15b425f82a30666050409f809f0126119c0a7814d00a6043c09087bb0f02265409589b48c470a8c0ce84bf052a0b9431183290c5a19dc44c86538a920d2c2b689ed0ca61d4233bc34b1aea24f428786f28c5b0ca42a587dd234230442b6834b097e18b432dc819103647bc329462385460674023815f052a152c258856d097e2f8467d83350c4622d445e91b7234e32741a88655829a194e8db8723029e05bc2ed46239ae221e435790e719a91776677850519fd16a643491b7193a364c675458997c614145ef454f8b0226ca233c3511939097612e8a8687ff141460743b997ca29f492a8bda872f185c44f437398260c86194834b064106760ce835d981e142c5fe419d8082067434f43538a0a2d6a193c04106a62cfa190d1c7061f15b42a58e130b160b161a585dc833b0c3c0ce82c51aa235544d582e519650b16187819d0a1635dc2a5834b064e15b432942ad858a33520cec19d061e0d2c1908d510a0a350c156893d1a510c862a5819d0ada142c27f8d61055a34e457a91ef10d62612187c04702be0aca0cec321033a0d74190830f122e2ff2187c321061e2a140af8be086bb3044190c0410d3e0c3c2a5832086a7057c023432185ca4f0c0af83211aa6142c6ba4321864232f42858cb286430ccc2b682a306a20acc4f691b7029a053c190865b1aa10c8671c850b1036284c341430f81ce011a186c83918250aee9d387cb236e35846c98cbc8563101432e425f8a0a30545eb87d7218d09762a586f517ad07d627f850517fd06760208b06808f0bb40234193891e031423f418fa46a4c943088418823330e45a784ff0a0a438465a40f989fe14146a840478b0e059c020c157008208bc02081f502b20bbc14683670266161c0c782ad023202ec2528617008e377c4b692990d161a2412e84b702e60cb4498404782320a5415682e505de097c39481430dfa1c0c0c9804700ca03e40eb83c1137e14a40ce40f98e0613741f083b9061e03e20c7c0d900820b940ac81f505de097c146833f0e520d9c09985870b82063c6ef825d0f5a0cb4190878b061a02ec2528617008e21b440383bf1735063e0ac804103ea03642e082e505de097c146833f0e5237fc34b879f031e1b3c3c6418f814a0a341588503031d0ac6052841714d6441c27f8505175907d6020822f05de161c0ac804103160b941b381f51d76082415882bb0e3e12c405d83ff03ad0aee2c28dff08720aec8a6863d254a204a15dc0a5133e1414281854b0a3e2afc33b8bea85630aec72d41f585de161c0ac80410316167c1b381330efe481c146825d065a49ac5d5850b176d071627f80a483270d9c09982b70562064c1b9418f8a0a13fc688418b8efe21f2020c2e505de01040ac81f50176161c3bc86750b0e185c252828d2302062c32a404185de010208cccab031d01061ae8159008207143fa404182320d7438f8041091e1eda020c367208232ac0c7871f01b212140ac83b313364c941cb8589051a32ac0c781f502b2161c3bc8041124a24641a9915524d605646748cab031e0d9c0998005056e0ac40c9837312be419c36f84c90ea646b45574041831601049354397891e16a208cc35d0232071675d886f21ce14c436e411982b21fd40fa835d02b2161c3bc83670546160c8208cab031e03642a781190f6e0714233890b072e188a08cc3e107661c3c8c390b520d6458c982922b02311c3e3bd8417051a48d43ca454f8a96153c2c583a90ad624622a7c873104621ac45b91ef10d223043f593a70a9e29dc79a8a6c8c830ebc9f88d3727510d760fa81590b0e1de4320871f014a1c3c1ae471f9d761c7c0c7464182b21fd40ac828d03ea1d84320854b0d5e161c3bc83670b0641046558e17031e0aec27c84f721c612dc1d986d3008e178c0478793175633a40a0850b0faa2ef45c888bf0f2d07d617281f4834b069467044838906336a3fac0a50b0e30e422b850509fe0d342a58ad923522ffa3f6c97115591fae1bc8b728fcb442c7d181cd229116a653b850b14e507d617781f50e1e05642c3877d014a0d76146835c8ac742d4272918886bb429c272915683eb0bbc1b3904102b2161c3be828d06ba03642c1833f0b0e158c18687eb0e8e19840fa85a9228a197449493568b53129c228877b132d0d7630b8d8284871ca41b48e85067a09cc058824306360c02121c33d03f209cc05880a90eb208e41ae8243005103464cd841b0c72178c2f08e36815307fc068842701520232121c0d504850c3e1b487570dfa0c3a186c5ad0b5e0c32230d1fb24a50e9644885a9074a11823dcc52924310c3e1878e328f5b0d9c09980d701b209741f647959f4e1e548a5479f86ce04cc18a86a90f151e66199854b027d005600a91568c6718cc31a81728f1b396c15e478b862a0a64105826484bf) (ReplayFast.packedGroup 6 0x316a041c36505c1019e7f282ab2005005e0ac808300ce0dac2c2872902ae024c0998041002e240c14f84b109ea1ea405c894700be24843d880df0b46021c2b08234802f055c3618083002e055c30b80bb0b0e12941448ff50a0a4692041c0830112005c0ab80670b0e129430b877f017e505c8a24089802e055c03385850e52024c0998561011204841db822f01ae03641048ddf042212d42a1841d08564d1c30b80f50a960dea07ac8690e7203d2090c0930106048425881d68243055c3618567002e0e5c439882306f2147a06cc5850e5204cc4a78543096a12cc10483bf041502260ab80170b0e019c2528093011208bc06c874f27510226049815700ce005c2c384a50c2e020c06c874f09ae1b0c2e086cb0d8a082c0338ddf0346141468d4083845e019a00bc1590126055c03380410b0e005c0418902802f022400b815700ce1b0c2c3818b051210e43bf913d09c6429a044c041002e019c049858703160d0c2c28729026608bc182877f251602fc6ff82d7250d005e044809300ce055c3618041002e027c1d7822f066202e4946812106263afc62a8393084a081a090c36b0e5204cc13582030e7a097a04fc5050241005e033808908720dac2c28093060a1b2c362820b040206c48a68017075e105a00bc0670b0a024c18286cb0d8a082c100801703b6055c36185050a06147c0d28ca68113024c0338157013e1214044865c813f161c049815700ce21f4361809f051208bc0a480b9075e4a3418b873b1b0d097e73a87411d7d076e0ed825f0126055c24282b115c10c5e75f879c84074d1c3d88202860b157c26a84d7096a0ef436e425f80ce055c04981db090a19741d780890872104a044c3af10fa022411780b9251a40bc231873b1e2502260448dde83b7055c2a586c30ace162c439882306f22ac20d1d21507c905264ac84a72266450c275909a813f019c6ef809301131a2c344831703620c1426b90d30776082a033c1590126027c0ab80a50b064b1c0d1825f0112019c247854b0dbe15ac2c5880910d647bc9d183b880cf068c049809f02ae0294044804100ce160c96386df04be0e5428e81db069a349c460848715022a5c0a4807a872b068c049809f02ae02940448583258e1b7c12f854b1012142455640898126158404f8157014a12c42c184f5258e18640d18089283a2e3426a40898b064b1c09984b109ea158439393010c32075c02f8089085616fc23d870d042200a20d1c1590126055c04f855f008202942c184b1258e0cd402c4083872a0cd4258858309ea075c02f80df25e6109c041884503450e56258836720824ce40eb43358962160c27a92c70c3204cc39384a1084a06c49798e7503ae1164820830312b50aee545849317f10a562a5804115162fe45e581f58c76162a051c58b0a061214297409f83ea055c30b856702b2028c2a593a30b1621ac8f7809f052a3b9c5fa429580822f6c3388bc2813f027c4b08950814705640fa81570c2e159c2a5858b10d647bc3f6832919ba34240518acc83eb159c0ac81f504be24549d28be084bf055c38a41f58126055c2b381590a9613745718ab1069a34cc24286410cb906962a5834723520ffa0cec48f153504fe85984e322d904862818d1a8127024c090813f02b22f7209fc157012604849d2813e8243024c0ab89f7159d024e0ab80930a16056455993a517c5024e09081570126240c2a281a5033a1814399419d8182123c3d9819c834b06940e2ce150e650696020850b153904860ab8120833b01045e3409382b2024c0d2815701262b3a09fc159155d024e0ab8545012604fc39991ef10d605641d48ab0827f01040ac8a93274a2f0a090c1590389024e0ab8093069a00741a6856b0a8a23e42b58545008229ec090858b069a15ac39283290a8a094c1bb84c110322054460846a82430d3449b409380823854049409f80822a849d28bca81271ccc55088cf1795010615180410222024c19386b28127152c15180410d6614140ce813f072a0d5404984dd02420a543918335013e097c0fa42958a0a0d3c67f425fa83220640b785a683eb147c382828319ad048615180410d66140c282813f072a0d5404984bf0ace04845f586af1b0e111c5fb419d82be04fc04982a300821acc1ca82e50339048660a83370242431a0cec505033a027e04f8ade833b14142a5850304be2a1c5f586af112e361c5fb413f854601041ca835501261acc17282ed0a0a140c09f819d283220648db8d93194e24f47778cae833b141417284dd0a3e327c777898f1b2504fe151804107fe1aca049c2a300821acc26e8111169e0a8c02083950d66137409f8093069e115a049c15f012504fe151804103ea1aca04fc8351b81024e17282a300821acc26e8111169e07d426e85870a0a0aec56c404185ca0102023c50516bd01060498041008e0d4c5b34047813e011c2a58093033a0104258813f16da1c145a5855f26761c842b484ad168d04fe04980411662011c09f836f0b0e1dfc0ce84b1013e0ca40498041068e0de4269893d103622dc14a90e716910a5635786d10d92431c2a78b70813f011c09f819d0126010458582e50ad20ca42a58afd08ce38e446e84b110421abc87388170cfa2c0a023c13f033a0b9414a936910e21b3c19f85610e4e011c1b7858705de027a233cb090a0a2c12193c50516cd)) (q (ReplayFast.packedGroup 6 0x87a101c1f50a1e152c0448c4e83eb143c0b7c15716cd02560af816f1a3e05bc68d85870efa05bc0fa801702ae152c6648b450652134c4a2834d194a3474053809483eb057c0b78d1f02de346c0b7921d0b0e1df400b81f50a0a063c04ac50513be332463680d3012a34740788d0683eb05bc0f6c157168905be0b7815f03d907be2b5854b10a507b6287856b0a9633e41948e1307e5074659f894516d107160538b2282df143c6bb40c9892234e201ac8c112724e0c2b587250a960cbc28588ef1bc605bc01a8117019102863598b22812b26ac2a58505065215ac39287df1ae6197c2da91bd10320254050811700a64cf40b7890e8363005c0fc8c290606482c67f8329061d032e5b88ea71651032623a80cb019220543c884e90d3a12ba0c8c72904e60da40568e85032206cc328866904b601dc8ec41a3862a26a20cfc4dd12c9064e2d888c680e30d2c03840ad815a1d6200fc309003d063e15186b282fb044c1504109815607ba01dc7270e7d007601d8108802f005c0d8818f003a0104583856d033e05f443591ef0dda49540c9419f836207145fa419392c22f2200ec19f0ac2071400e81b10082064c19d818f03da2fc45e28ad70c761e1a0c9c209036207140c7856d03460d642a5819315090716100818f03a2048c101820903ea152c0cf81b1038a0a7c99d86f5179d074610182010a96067c2af81b1008208441d7838310d647bc45b81d503a22f220eac3af11de023c0ea8d870bd20c5a108c1f5036214145f54203841215b410081f5031e152c0cf855f03622a2453f8405075e12142c5886b23de22dc0e841c5841208040fa818f0a96067c0d8821104060ebc2a583a90abe21a443591b723de22dc0e881c48423063c0d88a848413005c0d88b06840300740fa818f033e157c00b81b103da080419d8c02840308042b6854b150a123c101858b10d246dc99d8748840720e45f64201960a4cec58041f5831e067c00b81b103da07d4091820104060a7c287825c8407152c2878a871072305a100c50f161107d60c7854b002e06c40fa8b07061a2a120fac1ed033e157c00e81b10676143c60241ed83620ffa0edc08f0ca208720e2ca89281a3062069c8af01a506c60e2818f0362152c2b686170b1621ac8f78af512ad07566c3933909661b520e2c18f033e07140ea8505274a4cec56b41d5a74a2b7a068c49b075e03420e8c54d0e4107169d2818f157a06c40c7856d11ee143c56f41b1802e063c312419f833e0d720d2c4932741068e15d8294833f4e940cf818f159d067e9d293c1031f057c00e405d80ba063a0c5cb6f123e2d720bec5470b16124c542414ba46a441a0a4c4ff16a1047e2828b5281b30c0ca0f40bf98ca141462f409199ca142c67f408798ba142c632407186b20d54618401d8a9602fc00e80c1008215a40388149092a11fc2c5814b05fa0d641a8886910d6047c39c91ef010e03645ed8bcd083e024414f880309ce2f7a0a4c149017e15a400e804117c2318c0be8485091633240c5814f19c1062e2858cf882fb0ccc2a5858b10d647bc0a0873319f2023c670892d0a1e33220a7c3af0826106c99d88b880e302fc0384149802e491a05fc0170b0e059c194801d018226040a48017017e2c1a0a4c041002e2c8c2a58379103620848f7881719ba1ccc04785690b16122c5a8892d1689048624981f4803b005c2c3801d02cd047e24187fb19b5024e3c38b1c80c71aac66a401d812615b4031801d0a962f84156857919d64cec664850f19f1036657a8cd480e3005c59f4063803a024c031854b00e22f0406c844717e903662a583ff18064cec0448be880e30074049806301b20d3c03840d9823e048406c933b069e3112090c50f069e313a08fc4dd069e175206cc34f186501c661d87fb15e9018e049801d00c601c45fa898906f101c61a581210292047c03880d9053e053a038c36906960afc038893d1a7634b425885811a7245a427b850f0c321b7c37e874f1a0e1ad41da819f03da09b208fc1490a960d2c08f87df05ee0b1440c414f927a34b20a4c04118ee16ec3c341218a0a03d208fc93d1a7903d68ce888a81b332b43fd87be80c7024c2b6801d0a96018c06c8c11050621ec1f98be881b303d41b940638126007406c80f50242018c6b18283023d018e1b48587096216043bf87e90ece1a24031837e823f34542a5856d023e358a090c505013e0a0c6ba40f58a960d2c26c80df093635cc04793f081bf027c6b0850f1a29036607a80df01b20a0c99d8d62823f21ec1f940df8652157c1a5858701b20ebc24d899b08361df44a4863904ee257206cc0df01b2152c24582f681eb14141908d7681bf0c8468f40d98a9615b402085bb0b16035c641933b091631b206bc5051919024e00e8017160e024c05fcb4915ea47bc43586b081270c9c5ad8b670a1e4cec5a2408986aa0334245847e80f746dc46088d926d5007600e82b280e30ca4148807a803b02240498071003a2ff2038c089012600741a58c750ada0d2c0a780c92342014c1a78c4114260ca42a580e71116094c1bb84850916046c08b88951036207c343888923de1fdc3d187ef028201c4047810b04ee2eac0be81d503a217f496487cd035900761a5801c8127010463e850b1919022600b8041164607145a84087810e2f743998bc2810f2bd43cc8ccf023e) (q (ReplayFast.packedGroup 6 0x162a069d1ef2416258469d40d183f209c432740cb802e154c06482a3013e03e42a5860503a903262828ade811305640008088817f154c00b4089817e02243b7858701c2185c252904b0f9e264c56386ab14c902fe04480a98ede03c4100408982b2005c0448001000e048c053c505189d022600b80a70002001c09185670a920224471839d091e2d242c5886b23de22dc3e385f1218e023c32886af0002161c113814881130cdc2a4800114ca407435580cd01120d543ec84cb158e2af423f88b7159e12140bb40a798a200045b48ae10143152c3ff4097818e24ba04ac4e51ede41f40e690748127146c5734087819a2a42033cacf03e22a92023c06700c900d60cf8d010dd63282000c15f0002021c00b8035012a024c023842d0936090c0384047810e46740438cf91116011a049c001010e005c01a815704e60254049842d0162126c05480d30216035403880ad05ca00a465581191ac101c60388c8c8127021c02380f50002021c023856d002e00d41398cd719fe34040fb8787036221aa000c15f0002021c023821d19f2011c00b803504e623b2000c017006a07e41398363010e011c2a580f706c200048ce80c103de13f4680408782be021a048c5051909021e023856d002e00d4139854b010e02440498097067a090c24a858b10d6482c67d4097810e024c023809519f6142c04b849b080a338204bc56d0a9612542c5886b10e622dc41191f5042102460498cfd008e152c0488093193a0d4400b803504e61b9c5d88431018212141fc84948123021c0238017006a07e4139809506c20bac17282350122034424a856d0a96162c0f7886b18d248146814091934202442858c5c8123152c4918090810f011c00b803503f209cc2a5834106c6021c1b4819101ee024c24a809718ae02fc1a88581031a145413d847e812f011c2a5856d006a005c043827303f20d8c04984950b1621ac41f880523de03dc0c88341065e142c477808f063608cc4d8830102f605f41044087802e00d40fc827306c6021c023856d0a96024c24a858b10d2230464e885119f9024e00b803504e608d402340878126025c0238017006a09cc0538235010d024e04b80170682011c01a80950b0e158436d877d174a198c1248093191e318c4d58c58812f005c01a8273008e142c11a8ce1012a005c01a8273008e08d40fc83630682161c2b0877d174a1d1c33186af0492024c197856d0a9612542c5886b23de20140a0808f046605ec9aa8c9c812707e4139836105d600040dd90a901fe018e4368264808f057c0ab8b6702ae2cfc0238017006a055c13980970126018c19e83791036482c3a24093808e005c01a815703f209cc1b180a10322024a050c097008e005c01a815701420ca459884d30a5902860ab81c4812f011c00b803502ae07e41398095012e028439483690192032c0568e8503660bbc9728263246a21b40828def26dd032e593828301270de45ec8092819302840ab829f05ca141459040a1802e055c139854b03da0cf417283791032206c460920b0196214459a4097808e005c01a8157012e064459140978b0e1df44388b22808f055c59f81570a96161c28580a101921dfc023809716aa243459540d384e602c40a78102812f028406485870efe011c0ab809506a64cec04b404782ae407c2e38046819302840ab854b03a22daa050c017006a055c0fc827306c6028407b80979662025c35840a18b0e1df400b83410a160cbc151803502ae07e413980950a962dac5a8834d1bf2134c2b08d7316b62cc45d2808f08f60bac8b940719a7235d420285a51aa100d60af8035014233e410f8070814300d46274071806a05ba029c32f184500d60af803500a6032433f817f18c5018e2858b1e80a700d40ab8505014100d60af8053006a0254285832f002e018c13e807104063382038c355012a152c06881f50251018e285823519c2005c03180b11259018e11a8062806b057c02980710a16310401a8053054614146158095002e09f4068888b05e60a7c2438c3680e308d4615405382be02540ab8b13167e142c5a8854b069237b441088171ae6023c49686b0806b057c12d80350cfe14140c7839b191d00d612d80710a0a00d467e825b00e2141401a85870efa005c038854b01a603c424a844f0d0a30aa01ac32f054615b42a58017130626044768819103616d46b9807d04fa47bc0298253006a046c08b82f3057e04c43e18a550d0d096e12d825d0a0a0b7212ec1571645096e12d825d02ae2cfa12ec25d19be055c5b4425d84ba096e135825b06ae097a135c15709e509762c3877d002e03c42a5825d0ad212542c588691182096c3aa868504bf055c586425d9bda208440b81570d61096e0ab8b4081a70e6c4b480d3185d07b6593894516510326282818e812b0254064815f03da332400b8273046b0d2c47640c9812a346c0af8095019214140c78c6c819302546198cc9019207d61aa832f03e9087e194820386aa07d62b680cd237903260f6809582be07d4287821f043a025467c85690a9635d419583f2812b143c0fa821f043a005c10180950ad207e4139854b0b0e06441b180c9093e0fcc23f886b018247bc11a808f19ba23bc632423584e6042a10fc017040602542c380f70efe407c06f421d86a20d2c64f421186f2318a104ccd5193a33849aa8561087e) (ReplayFast.packedGroup 6 0x6be1818ef6834b15744d341a18fce0af2079c16104e609fc079417797722edc2ce8baa81e7055c07940ffa55a0f0c8e5895a81e7046405180a912660412033c0f300ce3352079c16301fd019e07f832902b62d241a58371103246dc07f815b1692058476d8025804a29940ad8176804b05dc0b180f302ee2ac40128ae315be37e44f581d315ae1b7c4788ace804b2b7c0d08ad715620d2c079817719be2b843b6901f004a019a0d0c17715620d2c0798adf19be1dd42808ae1154a2b3c3b681f3150a0684128893d158d06865428ab1069e2a32079c1a101e62b8c56f89ab154a0536172800c81e705dc0b18ab1029a05dc0068163156206942be8adf0aba1db419f8773174a1b3c3668a8d159e140456b8597090a03cc1a78a8481e705dc3b6857d01e2198c563837f01e506960bb81a502c62ac20d2c177001a06940a6c14d15c106962ae870a83432ac40b18176829b0d2c19b81a106ee206c8f78819236e155c47981af15ae15cc5f9814d034a176a0d7c33706ee206c0bb8387159e06962ce8ade83430d2c66f8ade80f72bfc735876280a701ec029419fa22242542759122833b2e4c5bf85a5171506469f48d96831f122407f418d803e05da0c5c28b00021dfa0c3cbef05aa254a06fc15f0151028e000816e813f13240c3922d029d00de1fd8825187a0562006c00d01be2c8a006c00d18c60d2c194809f1cc62a6a012c4b10aba1c9c2bd8319006e23842a1864703c60dfc12480250c2a08f2006c16301450006000800c82ff00043c7417d80021aea010c001004101a6000806882f700045df417780022b6a0b7c0011ad505660008510829f000428941498002145a0a0c001092d04a600085188243000465d411f8002357208dc00116c504660008b60822f000460441118002302a085c001176904160008c468207000462440ff800234c207cc0011a9103de0008cb881eb00046b440e58002346206fc00102b6321a06bc5770125035633c86ac81a7262c6e140ad8022003c05680e481a31c1c27b40cf8bc220ca065c72b0e5a05ca064c30326bd02fe0008bb28153000467840a78efe437a051c001190d028600080a102c235a2050c001011202840b08d6a8143171c04fc00102c2321a049c34b0aae0ca45b2865b0b6902260008161001901ee03d8b1f0d6e2c9a03dc6b911fd01d62298c7880e301c45d786b9170101c635b86bd1709014e2c88b6c808300044a1401f8002068200bc3e100e9001e25d80928003001c02080a3040a0a8c07a8017000215244a283a100a5000607a8017069a028c194878501ea014c003804100020b94176801f0b0e32fc0fd8cad042a034a029c017065203d41a680a30f0a001c00080a6802f001c05182ed0af1001e05180d70002014c05480a1002e028c00382710672159c28285030a9601c4044809f00f6482c435858b090a101406f407b9a4207543e5807b02b22db204fc0c90141022605184ff0a0a005c05080a91aae06bc0ac811e80e3028c282854b0a06159c00b80070142007c61c8d23011235e4202920b090a351a029c0a30a0a159c2a580a900a610b405f8cf9013e01c41a6848501a1014e2a580d519f2014c044c01f15ce02246bc40a98002033c05185050152028400b8007003e02fc2a580cb0cda1b840ac808f11de1f2c460807b0315032e05480a30a0a005c0508271017e07e41ad81590195033e17480a88197033c0f78a670ce22d2a054c0010146141400b80f50152032c1a6854b0ad6033c69940a98146141400b80cb015103d60518505017f007c6bb4053869a014a050c0a10147005c0008552814302840ac80a1000203d42b38111017e0d34051848f0a960342051c0a3151903d605180f8817f30ac051c0ff017e130c05140bf817e028408880a30002005c2a98df915bd02fe00b80010aa6141405f40cb803e161c34740bf80022aca051c0a102b2000400b855301ea028408880bf01960d242928001002e154c2b385490e5e0a8c00f899d00a6028a065c0bf0142032c0884089803e000439780890246159c2a488e31a7d02fe07a80170002154c07b80bf014204442a583250a6d03de0508159002e007c2c3868f1a0503d605081110546007c000854b002e154c2b380f701ea26342498d3c81eb00042a985670a9603d207fc159014103de00f8001002e154c2b380a1022203dc0ac801f0002318466d854b034a23ba07bc159156d028600080a0817f007c2828ae68143007c05082c101422992053c2e51549028605080a7017d02860508a8d073603da07cc01f18a503de00f8ae281eb007c55083991319034e5528c9d1dce32b2068c0530b15032e197854b0002005c2a985670b0e0acc55880cb0abe258c43591ef116e1c8447781db0e6d031e53480c7162d021e06280868197152455888e319a90246212837e803f000400f89f70195007e048801f19f1032e0488ade8153022405285670a962acc0908cd68123000428280be8113001c00b401f8002056400b808906be001c17680910aa6161c3b780f1094a007c0fc82af0152067417882e901a2158c3458aea812302240548017033a001c09185670a96162c435824b002e001c0548091192102a6044858701961dbc0548617094a005c13891448197032c04480c9802e0ce4138854b0aa6035443580d3019103562b38505019e))))) (q (q (q (ReplayFast.packedGroup 6 0x3dec00090d121aa008c085d333220d008e83b84df00024344104812b05b64314011810b219e1024032412b970e04ac0ad8afa82170afc17482e502b650045c88b8315f61fcc19292b127aa03b48df4057a0ee138c868861921aa1374085871d21be436c95c92a52692436415f82e5218a17dc1228057220e435c0d585cd0d2a2204128410ba0ee138c86884dd262607ac883810a810341dc026800121a2102c8678033081a01943079059098e020492190db15ba20b4418922910b21eac9828129280e1ae4076902725ee028c86b90d9086a195a040c1c705d606e495290da800308540af83cb003e000413d811c800309b40e3808100024b5c86d40018002433c2078065003e020402883cb20b2058c2648161014a0564340885501ee42740c6426d803e09ec82c802f00ca02041e5907727be4314237826d0b3e409a13dc59521bd09de07b8680831b090c300860908de436486290270eae3df207dc6a1031a3502040c0510796437427090e91076437c3d580fb01ce501c017905880030f2c1d184130002127404090dd09c2437c07dc4f90d4902061e583a3082e1834000803300a220ac72f8277038e18d40dc801721b61e843d386a1213a21640b9815f0102090c0ac90c50c0212fc86c88490db21914326855d067e03ec16f927e84ef0f2c1d1841725ae436c2628add105a216413b400187960e8c20b803300a20004413882d1062427442c87ab21d2005c86e81c70c1a490c86d84c504ef05640afc4e320ed00061e583a3082e2b7486d8001038e057a0c6c18d0db1057e2f1863925ae16e486e84e121d220dc42c8159097e4eac0c686d280032b7486d83cb0746104c0198051002e1e8484e90e921ba000486f842d0492092c2eb84bf2682435a000c4a502be000213ad28104a1029e0b482c909b5000600080a684e71bac0f74271a1064284123901484db078408e426b94d64adc0ef852284bf0e140ea425d8d5e3904038425b94de27ac53c41b58ab206d211cc33d0471045608a929d05e501ce1f0807284a70f84313425187c218aa0acc3e102b105261f0814882830f840a0424b87c20e9a124c3e1214504a61f0812884870f841e7423d87c218ba08fc3fd023d08d61fd811e80db01b408f406b80d6047a117c48d023d08b6286811e844f0fdc08f421f8806047a10ec507023d08561f8811e84270fbc08f421187d2047a105c3e3023d0826203811e840f100408f41e38b020342056c0ad0799015602a81e2832716fc0c941a383460b0a063c1a3119500ee336803a810f021c063420387ea047a079c28501e60a2a07dcba501f61d0a100c6a5014a4e340914021804200920fec4e309c242920fdd09909ca44ea0ecc3850e0214cc351403983b200e20fac1f5003d07de2ac801e83eb1874030828083e724d40fe8a6683e3232420841d183a20496092841b023d074e08f863f02490636000818c834707c42ae818c832b001443a9245031711142504007800e2b5a08ec419023a047a0bfc69b003905f620a843d023d05ee1d2811f8276047c664416f8af612c42d98a0b0e9d055e04d84428277058c00f41338962389208fc105168a0466086811781320092082c15b003d03e607c918f0e36466207cc71d0e32464207bc5291d1103d62bd82fa81cb3e4c2728f7081bf0f1488983c281ab0da49a640c1a39617bc0ee84cd084a0f1205cc2710672501497c85e103e902a601081f68147017c96140a1801a07cc6ba86c11aa102660b0801e81271c0414e92c701a901061818268803f024c0128041003e0032020c0f50546024c051811f004a028407b86eb0a0203e406080a902fe0bcc1a387831e3e0464033822f0082037c0f4850701ca0ebc70d85c1082d010604980250146047c05080f7018202a43c1811902fe02e42c283471e3e019c40d804102de140407c905b060a045c04c810481bf028417380f68183024c012838f00410106049802500421cbc1c780408147024c0128021071e024c01280a101ee02a41a380a3003e003419283751032206c78f91b723de019c39980f9066a3b6c08c40a381260104012409381be024c00680a101ee055c08c835101ea337c0514093814203dc0ab811906a203d405182ed0152167417680a90546055c08c85770126028a05fc36904160ae205cc37901510266192809881430ba405480b90142009205cc0b905d205fa05cc0b905d202a205cc0a1004a00841b782e505d600343bf832506f2206c8f7873312c203e403381fb023204cc2c2822f03a6041405c8341022e026604c813a81730414012802106de062c3bf85610e5e02fc1b2831d232e02e43a5905b0ca205ec0be821281730c74060856100421ca439d80b9084a150c2668ebf08be023c24291ea81731b1410381b1045a020c88380b9034606520e9c585071a0c146d0873d03a507ee086802481430b9405041f782be00920fac079116107be6bb904f197901c603881ef177907ce35c86bd1aa507c62ae800083df1cbc0388bad0d822e0a0f6c36104e9078e301934483b70f044df8534806f131c01b41d58cce170a0e9c31d0d8a1d920e8c639133618fa0e2cbbd15f62e444998b7c837706ec7b09031039240aa0ddc1bb1eb6072c7ac41bb839e0a6a0d9c065174e1afc7c5411d823a100c20083e91f69047608e840707e245aa0d8c365135d) (ReplayFast.packedGroup 6 0x48685d90ef2405046e83e8f750392422a011c02311f5044608885290ab2041c0b3411187b2042e0859163043e3ec2085c203023e3f0a083c1d72839040e4be85c081f704742ca803f807e08547dc820922e103de26688ba81cf04fc27284e12159033606684e509c24062066d04309c6408203fc2071ea901be7a982092001016e7d8820b1f7101567e682351f6100fe7e682131f7100c60ff81f90169009e3bb8fb909c23f6a011c1ef04e61b946604019804e387c26e802700aa060402d860f004600040b58b89001e012400c8c8900623e5c6cc8f9f1eba3dcc01f85df1ece131c087814f10ae215437888a10d0e093c1d6930500fa01fc99e812f08760a9415488ef06a21f4a018c60f1712003c644818909ba047c84b91010062072490a85e3225a05e482f4031806244a484b9101225e17640e482c90c0e05a43f787f1244e218c0c283dd0df60a8c89686990bc61b6200cc0270c1e2e24024818900aa060402d802301ce047c00c942711e201bc9c0909720664404066912e80df23c425f84dd046e03dc08880010062083c81c91090272427c07481c900de49640b440f793ce3fbc7fe80f71fcd0066011802700b60154073860f1712003c00c818900024c3c08f8031097e137489491010bb2040c0e4814f10ae489c0c1908f028e3fc2073c1890302365c6cd80e71fda03ec0818d9b1b2e183c5c48019020e4c042ac849e820f10ac2d79214820712c473a85e3242903ee0c5810681cf3e247b98f5d284e3e9447880cd8592046c09080cd03da040a02ac0e70bca015401340f7829e05a43e2885a81cf039c10f82031f2d039e7cd811f224d016e02d8026810316cc07b857b08b226fa02dc5e100ab183c31b402780460154013821504163e5c2f293811ea2016c2de84510bda18dc7d2853b09c2022425485c91a5e026c56b405b804e085402a820b1f2e4e0401180011f3e08dc10a820b1f2e4e047a8820f181d009e02a8f99023e44942f29215023e44942f28023000244ec01385bd097e418489e863f038e18dc2db80e702fe44e2013c11f224a4e0411b8621227a16540884023800205ac011863f038e078402a808100b6085408f913b004e440c89285e30c0e4e044a5913d1fe644dc53a85b701ce44d431085d90306190c0d387e30dc6223a02dc055045a3e247cc8fa50ade1c647cb8fa71f4617949c0894b14ea3d447d085b700b63e7c073c451260d016e304805b02d617640c186430fc61a540d486e30355020602a860d01023e6410592971f2d02063068215023e4a5c892405580aa3e6c10a913280ab084410f8f98804f44e438c913a804718fc3078001038e07840118f89261e3e5c101803f0bbe3e6c0c08f5d0c6e16bc2f085e31f3e3e8c38c8fa51f4e009c0268fa0804f05ac30180550c861fbc3e285ab26a5008e0f0811f00464c3c88040238046047c10f800102d64c3c0139126809b1d5c0e140278c1e29d48968719225e18dc2f091290b62060475581e1045a009c81981c705de0bac939912b04ce180c02a82470c861f142d58c1a804f183c31b85b114ea002478982f105d61c44980844d004d008e08f930f226100067bd80010412087c10a811f21aa019486890cf0c1e4a5a000c0011ef6013483b40019ef603ec86a8001048a433a000c3a3026204ac040810b21ba1c6486d90df01f643540118f7b0002039c86886a5081a14cc489845f071e2bca098c12b01f643547bd800121a2103403280e7031e0092073c0fb21aa3dec00090d10816433c01980810046039c09894068257020408590dd21be03ec86a80231ef604ac25f815910aa216c84e87ab21d2434420590cf0066501c47880e70d4904ae07d90d50102042c86e871921b6178c0af90d10816433c83b808121ba1c6486d90df0046397c82c812b0b26163c0b088570d4a228429993050d4613ea085cf7b047a042c07d90d50102008c7bd840b219e00cc00b81318f4e21640ac84c720b1042e0e38f7b047a03ec86a808100463dec20590cf0216436c56e84c5025320b442c8158821703ec96b90d481f7020430f871b21ba04a408580810252008c07d8409219e00dc82c40fb81021c7486d871b21ba04a483b86190d42187c0118f7b024a17bc82c802f021e005c3d087a7049e21640988159057e12fc5c686d30df203ea094c23d1ef502067bd9077009a057c8689059005e043c0408209043e047c86a8065219e4e040c085e51fd6409c03e80e9025218f40e381e107d605b486241299ef6020410490d5023e433c10f806527023fac0af90d10302409c074905920ee43749538129038e07840c382c9218904a67bd8081041218fc86a4081a0ee41647bd802f02be434402681490c1e102c20690cf00ca131c094808110b610d43d590d705a2005a0a4cf7b20b200bc0af90d120ee013486a8149254e042c0c6801682933dec82c802f02be434483b804d0292215442d824f0f56254c0a580168217071c085414b857e071c0a54245881608f600090d0831b4ac4443823c82bf00047bd412b898e0562040c129187a092a02bc57b0941008e01192a720ed008e10e80231ef613740404023843a435438d90dd00ae13747bd90d5000241dc868861900461c7486f850121b64b8c95293490eda0afc17290c52512500423090ce80473dec00090d109ba008c98981ea8047)) (q (ReplayFast.packedGroup 6 0x291a041c12508ba17ac224811d0cf207740c581ab0eee1ca41c08047255a05bc353930101b6020c98a408ba08a08247af4047823a04942f583810316077439484491332117405683d3076605cc01484770c92023435380e0808304ec0ee82f30086235c049824d25f20e041d8812480770f441174013820a02640ee8013031a06ac39d874103fe010404585990bd60f2400880ad008e242425b83cd007637640124047813204ec0828013011602ec0ee818d03561d0439d81ff0fce166414682ef008d02ee0ee818d03561d0439d81ff0bd60f242cc83cd02e902b646493568117004c0ee818d03561d0439d81ff00821c9c04c8651024a07c42f092f705de079c0f48077015a150c3238085085619cc0458232815b07740c681ab0e7612dc48480bb008f0094033800d013612240234097a0c605e484d404b9ff645040778fa2808306340ed81250043006409684328027077429d8013003205bc09289bf03ee04ca009c53b020a04ec0258125023a17ac1e980cb0cde191c00982ef05ca48d401081f7046a0edc23b9300804319d419e85eb0cde192441981b70792497c0d080ad084203ca009c04b024a17ac3378649106614ec0658675020a04ec04c86510f9207fc1e483cd00260104114826f00420bcc128810104190106020925e804308a413782f3041a09343bb8f46802704140258099024a17ac3e481ff07920f3400989bd0fce19bc324853b0196047433a813b0042148417981eb045200940ee8dd90f36020e1a2814b0106060449540839fbe411c0778f64809714ec33a8105027602642f0804b019e4bdc33782eb05de079c0f481e10b7e191c3e48127010603d438680bf01c22694012408383fe071c0d38777017e038404193010f6a05d2041c0e103fe4c541a2808315be07cc1c4813e8107019c0708025012e12240418719208d09ae4dc931484d30264146415f83ba133200fc15f003d099646f801e834b069400f403d807a007a040c081003d098e759801e84bf09ac00f425d8d02007a0dac1b5003d096e95d801e80af015c00f425184ba007a127c523003d092e95b801e848b0b3400f423d91ea007a06fc0df003d03d607a801e80f701ec00f423591e2007a109c5b3003d082e37c801e83ff390400f41fd9ce2007a0fdd17f003d07be93a801e83db4a5400f41dd8af6007a0ebc57d003d074e3b6801e838b15fc00f41c38932007a0d5c597003d06a62ca801e834f164c00f419d8b1e007a0c7c58d003d06362ae801e8317156c00f4187803e165402a40d581aa007a0b1c1c702c5061600f855b0c164c5c8cf8690810742cc83480832309022619e808908fa031a0bdc41702f5060e13280a304c505fe45188e71b5503ee07d801e82ef0eac00f40198c7e006431b4163824a29ac8834161a20207247cb415ba07603b48a0405f80be203a048d00f01da418a038c3df01224c02010c02100e20446174877680e3007c0ad80210ee20b9414f8707049a0bac25c882f246e03cc33c859503a24f74883807122a6452438d81c48043026401081630042056c07082eb01e640fc083c7cf004902de10482071f3502a67ce821f227d0276878825e8087007c04e85950085027604c80a90086129c04e8e408153010c25380b702b6010c04e82e505d6041c088805501f645fc2de80a9114a2e2437792d1079a1c24038920301f207cc8284111a44213e402d85e50c79041e16d8ece816f010c04e82e505d618fc00780a900ab0154104811f22cd02a68bf85bd19124b4407d81890dde01c47ec8209231d010e02180a9003e15ec07a82770b2e1c240b0855b1712044400780df024902a602181630151010e02184f9025a0472050c21f0422080c7d4408382f20192029c66b018a014a021c01f031202dc17282eb020e04949ee82e9048202740ad816111e2010c5c4800f01fe1ddc041828f02ee02840b84177833a0c7c1a58176808706242d68615078e0f34021920301e605d67ee8024820f0bac31f40b783121c2427884ef21c62e24096816f024a002400f8161020e116c05b41078e0e041c00f816302c2049436f81751fba0bac172817f27ba441a0bac707003e164c0b181610e1202741c2817483030434029417f84b6298a0bac77702ea0d044c8417585d60a32096c63f0032485204ec09d0012007c2bd8595025a23c48b487091712003c53a80c1824a03040b7c16f1e0a08246d2416f843e081c6d4412d813a007c2ca857b025a13dc25b82e505d61b642f781d2825b0274096873d003e16543848a7502de2e24092800f01fd05be04e801f0e1229d42ca811c825b0b9433c409d813a0264010409d8af6027496391690e122e2400784b10af64b1c2ac82e500b205bc0da409d82b60b9417482eb025a4eac9578161013a13e40ee817a813b19e42ae93ab255e04b42bd81891712003c9ba809d09ee090425b8927174902765c490e30312157480f82d902ea027418383411a6e0a349078269220e009436b881104123d720b3d0b109ca45da0afc4650f72118c299842501c61a020a7c3470b39052e04b8934829307f40fd4097812e09e42ce8147818a2d4209fcb3319863b5c64f405b80b6085408f915c814f181c053413182623eac10a91588263047c1058fb2803307a42f38635003104be98090ba825708bc012403d824a118c29186470079) (q (ReplayFast.packedGroup 6 0x43ba04ac0090bfe06240d98e0721de062c9808207043e029c7c6811b0e320b240218cbc810307741dd82930962032c22d407f8be649146ce829280af229400790ef00ae07ec14381fe80af114c8f681c70312381c04b9311071635f419e824105e5000e03681890316000c228807f00ae42ec10080ff041203940e580951f09015e0c481c71c0e114c2288445262206bc1c5801d1afa22742d6830b00ae0f1c08283cc80ff000c03681c7000a07ec2f9804527ba066448281730c3208d409d8659038e0624079801d024203541888367031e11440c5820111ca111426682a3097e06a407c80d301ee15c41948e03017a04fc003400380da071c0c58081000617cc02293dd033249146ce88e505263a8430c81ab072203cc06a8776800702040c481b30012062c103821f1f8e04bc1d180030c8606240d9821f040e3e343018f7f0bb2381c0ee80a109de186422d90e300fe0092050c1b3040e046c0ee821f1efe05ac7c680a7258e13dc16487b911b6217c0b84081838e06240a281b30ca204042d080810cb242ec03f80a115ad020610f82071b5611240c5930101024b4c33680a10016048a036c06d08a202a2036c189019200940368f9b220e071c0c58045248a0df40ff812fa176028410040c9825e071c0c49379026207ec022819906fa0e7c064824503fe14c432c843702aa041a098c189220d04be0c485f3220d02de2f58380815302dc054408588260212048c0911ecd04ae0c580cb0dee05cc00d842521d5049e0e18124823f02fc30d817305ca4d1a087d1f105fd00f604c803c81ff046c2728fcb2236072487b40f7827633e207ac13b0eee4bb439e8d7c81df0ca45b292d516d503ae2d8935880a708ac02989e281d3026c5a640e3834a23a482d40df8652374a06dc13b01af026405240d39af2340406b8b6e8143087c050820709ca3dd203fc1b3037603ac076807e819f2d4455780d715a503060ad8fa2817f12cc3508244815b17e4314925102d101f685a8227217101be30584ec80d7061c092406583ba06aa00ec28d085e03ca008c011003a06a410a9174803b06a47ea401180060044101811f1f7900460d48003023e3f52001c011003a02fc05681890182033c88b816d009e000c0e3806b01fa451c92280c3202207fc836900707ae196487790bb0bea42dc826806f02720b24087807d00c9000e0c491170316000c04c821f22f2025c09c80d30402139485b40d389ba42dc16481690fe24a7c4a9906c819f4c3c060c01d00324592008c01d017e02b4001801100b2087c8b040119096077406f8011001e2e240cb85ad078213340ff40bf9e323b742f282ca815b00747d78fc50bca183c0568137078902b630785e51b5e000c70f91db21c6003c7b183c700ae11147de890702b90076001861f04123ebc6d78099040e3ef400e8fd11ed602fc0c58097031204e47c780ad09ba07740ca80fd0fb63dda05fc5ef11a60f14008800f1096065c0af401d840e3ef46d78003003a04e405dc0970c3242ec5c4800f01bd025e0c58445025d00761038fbd0132187c001869b003a062c0c48f8f015a13740ee819501fa025c7bb40ad840213947bb401d8e3a187c43a8f81100212fc0c480fd003a3daa04bc717012d029e050917b04123f02050c207043e3f2a04ec09d043e08548b7409d9f7208447e140978d36029a049c18d1749022e0a480a4810b02840984083a126138c887407782760292037d117209a091c8c540658d0e1fbc0d6404d83ba14e429585330c9613d402681aa80b3026425140198c1e0062025c0470b5a17942098018808f13e430682ef0c7100ee258825b00760edc0ff85ef03ee077412e83d107a6032c11a80e308ee133421482c7005201644a6820b171900ee258825b03fe011c0ee8009007606d412e816f0022003c0cb84cc808f12c40ee933b03fe096c004803b077a4b1c12e8619018101060ab883d108646dc3ea80d2807b019c24480248077077400c812d08a9004e0d981bb01d603b47aa8f4d03963d3a005c099004a004c0c58105013219440ee800b0e4e082c3308667007a00ec0b281e900ee008405686330eba12dc1e98543101e02147ee403b807a0774009818b0356002c39d81ff0e8219b4393810502760264092811d0892117401d8a3705e6071c02080ff02de4c041e6812b12fe01bc04580e91ed201947df87191039010608e81250e4e077405683b307a607545ba8846807b0774009818b0356002c39d81ff0cda010c056809c8077004c092845d089204740ee818b0356002c3a0873b0cda04ec04c865105de0b9412f828d246a22a44dc807702c600040258e0b012e00ec0ea400b83ba004c0c581ab020a04ec04c86510eee1ca404680830016071c0808041007a0b94092811d008e11242f580f707024914980826a81070774009818b04c608d4258879d03fe4ef499d805905de186499783bd0181002e09d81dd0026062c0d58777011a1ca4082809900160bbc172803d024a047402384490bd60e04922816f26021b4c135403d8bc20592005c13b03ba004c0c581ab0eee023408280990ca219e402082eb010617840f081e903ce01dc01e875b00160dfc1a184250c9208c201ec5e103ba062c0d58777011a13e4307930f0702199400c80bf007a4c541e98473068a00040a5900f202a05e481d408d83ba) (ReplayFast.packedGroup 6 0xbca009c0010b62071c0e883af076603ac08e818b0026019498986ee8027062c0e3826901e60004075811d0e5616c43bb91c3033a005400993131572095c03840138cf2047404c80010e5616e40e38e0702e20bcc046866b053a4c9c10c8012802b1cac0e3829905ca476491a8e06800f00042d881c703a20ecc2df85b914d64f7400a80f307b6367410b81a31d42001c8e1823c802b00042d881c703a24f7453580eb023a00e41d980990b720df482d809503ae064c11e93272496071c00080eb023a16c40e880390b724f74535905b012a064c9938107086d001e2d8818b00d636740a2822127ba11942a08e0a800b0cdc67d4001800200c40e180850062070c000811d000a071c9ee82e50276026400285f3038e29ac01880070046070c04386110c16005400e8174802b000409d80990062070c0c58105000a17cc0e38a6b000e008c04393dd0096009c1b68015028a3a840d580892385009e05286110c1a182c0e380970291008e0188005038e4f742f981c3013204ec0008d9d023a011c052932f029100561b48005038e4f7417285f30062070c04c813b0002005405284cf0291005699784f8800f00c400281c714d64f7402285f30386041404c813b0002038417281f9023a0174003801503ca008c1308057056a0132011c1c700c500560fc818b08ca08e42a082590659001e0188099038604140708005038e29ac9ee82e500ba000408e813b028a1994005866d0c160ad4052921723860052002c005000200ac0188007027602640c58065014a08f40eb80850bca071c31c80790c1a008c13480f1004e25ac0e4819e8047071c04285e500f249aa003c001006205dc002802b010a17940e3932f10da014c04285e5038e01e4997818b020a026409d80f304d203540fc877720b6038c07a804b05ca023c22580a512d6067414b8023000e0d1424082af006a394a011c13b01320294011808309c607247db40078276026405281c701e603543bb826903f2001c0668259055e394c2708e44800f04ec04c80a501ce041402f8035000e35cc2a8814680bf11bc8574053810a17940e38639013204ec026c8c9011500c600281c70c7d00ae00281c7038618fa002c001000900a609d80c5167d001608e81c301f500060c581c7009a070c0028001005204ec04c81050062185430e80530056119411b81af00be0072015c04d0386001404c81c7000200a401580310c3a01fc1ea83b311860f4408283af004a004c92084bd00f61162018c13b009a00ac1d881c7000200a400281c3031605cc043842500a600c4232402b809a00040e381270053183c20592f703d9000604c804d038600ac00280290276049422583b1075e38c40e382690316014c0fa931300c248d49c3891113321b7423982e502a60004012800d01220aac0604053838e09a4883402b827601343078029000a071c01586388063002c989402b8816070c01593a9013234da015c1c30bc617842058527049608ec0fe8053084e172c01884dd085a071c01580af051a00044f18161098a04a41244053884e071c9899235270e00c4057828d00a603443bb405383a6256c97e810501b100c604c80b48053001402681c30316071c03680810c1e1994125823b233e07f42a0853f02e60694014931300c248d49c381c103c602e43bb4029838607f411d80ab016600c41e98029071e06940e3877703c632ac17940318bc609940d281c303fa092c29f8541016202cc047818b040204ec3bb805302061d7c0c280310306086414780a705ca0094132808f01422d440868ce0814302842808c65205233fa053c0a70142140467c40a796a233843c18cb28143043c1bc4053917206942f181c70eee040c04b87bd00a5025e0798369003902060368127009901b605580b3009a070c0c583b10816112c00d931300da01fe0bf82d310ce072474b406d800a0134205818b038602cc05583b10896006c9898e07075e01b41ea812b262601ee0ce86ee80db0014026840b0316070c05980ab0762112c00d931300da441c1c580290a62071c08a406d831601340e180b30156071c1d8840b0896006c37b85b70bea4b0c3c48029000a117498980fd1c0e02c410083af047a150c1c7811301fe01b40a982f320b606c4088406d8b9a0814002804d085a0cf415e86d30e5e166c012888d1106094c2808ce1020a04345a8401b83ba4d5c1e980cb11890016026818b038e001403f83b314d6020422580ab003607741e988c48037071c03f8a6b0102086c808804d00da030c82d93dd056e0ecc1d883af0072001404b80570dee4c9c00d84bd00f602540eb819108b501ee17185c500f61a4a04bc0ab0162416c30a83d5118600941f68345027604149348267029610da040c1c700fe29ac02683b10386021c1e883d50101021e0c581730cca38a2040c1c700fe29ac026806d0186416c9ee83b3075e00e40e186f72586230c09d8099020a02040a286ff010e04240a880958eee1e52043c09902760a8c06e8267086e3f740f980870fca1adc06740818276062c3dc87c1022a00a203fc1c7009a070c092806d8386062c307840b0bce05cc212919f03be093a035c225044607b202bc173120a0662026c003003201aa001c1c7265a02640e3818900da000c30a90ef114a02dc007805700fe381c04091cb02e202540c58465009a)))) (q (q (ReplayFast.packedGroup 5 0x264003801509ca01dc0ee84f909ee4b1c25b81fb0b7a01d4008801311a6000c0c480171f9a3e542e6871b0159005e10490f9201244742ec820f0269004e00a84e501f2004a00acfdb04124642009c01304123f647c38f6d0e26027a009d18f21f24024837820f013d003e0078099000e138c0108076801f02640078021027602940968166801f004c00792208027004c04c85e5254211440f78019004204b40b382008027006402d4007800e42d400981c3002a42e400b80192161005e00390b50026070c10a8f78802b001c85a80130386008a009cf79003a42e400390b5002605ec8589057005e04ec00a8017210207ec2f9804504c6009c86085cf0e3a22ac0e381cd0336047c84a4027803a42e400390b5002604ec00a817b002e42040fd80bf04c601140c790571caa39640618287099a4d2417590950e224d1c0df8613059e09c200bc01d2172001c85a80130276005436f9057005e42c402885fb004e395c2e981cf0dd2005c38e87a11016430484e9095048613749a44027803a42e4011c2091ef100767bc8007216a026425190a7000e42d420790ab081a04ec0f4801d002a183496b90c115ba1314416885901d618e40ac85e709ba420438881c905b6425200ad0b10132005200ec007216a103c8558033081a42c402881b9002e43043d092d7213a43a48614015a18613e427080a4800f00f40038015042242c200ac015000e007485584850037476c70f800f0426322200ac007040e42e2003cf79085a001c00e90ab075e08f40e28023003642e41d98485023a4c4c00a9095009e009c7f4802d00e61e944278140804f17f400e90ab137a42f482b85cd04ea11a200dc485004e42fc7bc801b0239009e2389023214e4b0412a823f212a3de485c81bf20ad008e00e90ab081642c4011801d215608f40eb806f000e102c858809903160804270919b21850076101803d000e00741d18485047a02140fe81d7117201bc8118471217d008e23690be803b0074242807d21723de401e8033085a42243188140803b121403e90b9074600f421680071ef205f401980ed2046028c85f85f70ba24c4c0e69094803703b4051902280273de410484092156004c26e803720ad004e00990c30c323de420490ab26261bdc84a8049039a108c82b4013881a42e420490ab0e36004a00ace55039e07348409095214e01840de401380d2415a003c1dd0479000600085b1038e03ac08e81d10766001c0099107031607d4989923515720762009c0010b62071c0e883b301d6047404c872b0b7e16e40c580f304d207e4009820b0682416c078868d0d8e03d422580ab00364c4c9938e07041a) (ReplayFast.packedGroup 4 0x9417c84c7098221fa000c0150276050c003801d01b6070c000803b171e338401387330031009e00987cb0faa46dc45f802d1e6633f40e98cfa80330bbc0064005803200bc1918093000900661a28359003233f200ec013003a001c9278cfd03a633ec007850119c1005609d801501b608740094015804e0164014801519c100a61168012804f004c01d822d19c1008e00e8577006200a417a884d0fc2008a009c105002500262aa801b0e46009c3e587d10faa205442088bf0956110486383a30d5e002201ac0e9022d001e003823c80671cd408b40318e62045a017c575022d00b6a06811680573b9c08b4029854e045a013d255022d009609e81168047370c08b40218f5e045a00fc00709ed007606281168037026c08b4019800e1da2009c0f70652004a00bc041022d005601d80038352000a009c11723ba2d9a001c007047a000a008c18b003d003e0e18404801307dc2684007827602640048329000e077405281c503ae2d9c1f38b6a8013071459f8007813207740eb8007014a009406f8cfc800f0264012809903ba02940e280070052493c67c4007818a159449d400183860002002c3290009000e001809d0216006c003917d043e3f32003c209040e3f0a001c00f000600fc0038055001202ea003cdbd04123c9a001c00f00aa)) (q (ReplayFast.packedGroup 3 0x6c033400b82760004008834d001a035c01d8b510016005436f8017011e1ee400f4017865215446a740118276004c000800d01ae2d04077803b0016206c5a891ef116e1ccc17f8f331652023c01a8b710022031a006c013002a1b940064015800204ec59f801500022dac78a80ee802b0d34006c00116d5001e09d801300022dac59f803b0416001c5a840098026002401d821d01b500260098001020a08b45a8400796d2053c2d2814d1661001640d91ef0055000608c813b000200f403380170046194433d8005002e194420f8577000e33840048cfb26d2074c0068cfd06b200ca003c01b0aaa107c2bb80270042) (q (ReplayFast.packedGroup 2 0x1400181c304161d340038b6901ae003c2808b508007000c00440058276000459f800b001a070c002834d115a002c00681c3103647bc0158066800b04ec0008b41169a0014077400d80022dac009813b0002005437386e501ae010c598400b800204ec59f813b0002003406b803b16a200441a680170016) (ReplayFast.packedGroup 0 0x41409d8001167e000c0338e150055000e09d80130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34058 : (runProg 6 (evenMask 217) (s34058,get4 s34058 0) p34058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h76 h80 h92 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,Z7010,(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),(R (R Z4608 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1835 44),Z5492,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2587 49),Z6140,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3793,(R (R Z7319 u64 64) u75 75),(R u1 Z207 1)⟩,⟨Z1244,Z4804,Z1244,Z1244⟩,⟨(R u39 Z2002 39),Z5638,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u39 Z2803 39),(R Z6398 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z389,Z4046,(R Z7568 u24 24),Z389⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5212,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u44 Z2245 44),(R Z5751 u124 124),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3041,(R Z6598 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z904,Z4442,(R Z7811 u64 64),Z904⟩,⟨(R u92 Z1639 92),Z5345,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u109 Z2420 109),(R Z5956 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3317,(R Z6801 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R Z7066 u75 75),(R u65 Z28 65)⟩,⟨Z1132,Z4668,Z1132,Z1132⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5519,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2642,(R Z6200 u74 74),Z2642,Z2642⟩⟩,⟨⟨(R u14 Z265 14),Z3848,(R (R Z7339 u24 24) u75 75),(R u14 Z265 14)⟩,⟨Z1304,Z4837,Z1304,Z1304⟩,⟨(R Z2078 u103 103),Z5662,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2921 113),Z6438,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4230,(R Z7629 u64 64),(R Z483 u12 12)⟩,⟨(R u93 Z1499 93),Z5241,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2303 45),(R Z5786 u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3105,Z6664,Z3105,Z3105⟩⟩,⟨⟨Z941,(R (R Z4498 u56 56) u120 120),Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5381,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2494 49),(R Z5994 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3351,(R (R Z6825 u24 24) u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,Z7137,(R u65 Z67 65)⟩,⟨Z1160,(R Z4698 u124 124),Z1160,Z1160⟩,⟨Z1946,(R (R Z5568 u56 56) u120 120),Z1946,Z1946⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6254 u75 75),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z300,Z3880,(R (R Z7396 u64 64) u75 75),Z300⟩,⟨Z1374,Z4866,Z1374,Z1374⟩,⟨(R u44 Z2140 44),(R (R Z5704 u56 56) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2965,(R Z6480 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4278,(R Z7664 u24 24),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1535 93),Z5267,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2326 109),Z5816,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3199,Z6696,Z3199,Z3199⟩⟩,⟨⟨Z985,(R (R Z4538 u56 56) u120 120),Z985,Z985⟩,⟨Z1759,(R (R Z5427 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2516 113),Z6030,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3422,(R Z6861 u68 68),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,(R (R Z7229 u24 24) u74 74),(R u65 Z130 65)⟩,⟨Z1194,Z4730,Z1194,Z1194⟩,⟨Z1972,Z5603,Z1972,Z1972⟩,⟨Z2768,(R Z6356 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R Z350 u103 103),Z4006,Z7523,(R Z350 u103 103)⟩,⟨(R Z1412 u75 75),(R (R Z4899 u56 56) u120 120),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u44 Z2197 44),(R (R Z5734 u56 56) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3000,Z6556,Z3000,Z3000⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4356 u56 56) u120 120),Z7743,(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z5857 u56 56) u120 120) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3254,(R Z6742 u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u92 Z1024 92),(R (R Z4574 u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1818,(R (R Z5460 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z6088,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3467,(R (R Z6905 u24 24) u74 74),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R Z7026 u64 64),(R u1 Z11 1)⟩,⟨Z1102,Z4615,Z1102,Z1102⟩,⟨Z1845,(R (R Z5499 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u49 Z2591 49),Z6156,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R Z7324 u75 75),(R u65 Z233 65)⟩,⟨(R Z1251 u120 120),Z4811,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z2034 39),(R Z5644 u124 124),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2828,Z6410,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z399 80),Z4202,(R Z7573 u24 24),(R u80 Z399 80)⟩,⟨(R u93 Z1487 93),(R Z5219 u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2253 44),(R Z5758 u124 124),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3045,Z6610,Z3045,Z3045⟩⟩,⟨⟨Z920,(R (R Z4455 u56 56) u120 120),(R Z7817 u64 64),Z920⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5363,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u44 Z2440 44),(R (R Z5964 u68 68) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3322,(R (R Z6806 u24 24) u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7087,(R u65 Z34 65)⟩,⟨Z1136,(R (R Z4678 u56 56) u120 120),Z1136,Z1136⟩,⟨(R u109 Z1917 109),Z5537,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2650 u56 56),(R Z6214 u74 74),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z277,Z3855,(R Z7353 u75 75),Z277⟩,⟨Z1324,Z4848,Z1324,Z1324⟩,⟨(R Z2082 u120 120),Z5671,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u113 Z2934 113),(R Z6448 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z529,(R (R Z4239 u56 56) u120 120),(R Z7647 u24 24),Z529⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5246,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2314 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6672 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z959,Z4515,Z959,Z959⟩,⟨Z1735,Z5398,Z1735,Z1735⟩,⟨(R u49 Z2502 49),(R Z6006 u68 68),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3357,(R Z6839 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z7150,Z88⟩,⟨(R Z1169 u24 24),Z4704,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1956,(R Z5578 u124 124),Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z6272 u75 75),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3884,Z7496,(R u39 Z315 39)⟩,⟨Z1380,(R Z4873 u124 124),Z1380,Z1380⟩,⟨(R u44 Z2152 44),(R (R Z5713 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2982,(R Z6488 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4318,(R Z7675 u24 24),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5281 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),(R (R Z5843 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3208,(R Z6708 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z992,Z4546,Z992,Z992⟩,⟨Z1763,Z5441,Z1763,Z1763⟩,⟨(R u113 Z2521 113),Z6046,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3430,(R Z6871 u68 68),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z153,Z3758,(R Z7270 u74 74),Z153⟩,⟨Z1198,Z4782,Z1198,Z1198⟩,⟨Z1976,Z5607,Z1976,Z1976⟩,⟨Z2778,Z6370,Z2778,Z2778⟩⟩,⟨⟨Z354,Z4015,Z7541,Z354⟩,⟨(R u92 (R u76 Z1445 76) 92),Z4903,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨Z2205,Z5738,Z2205,Z2205⟩,⟨Z3008,Z6564,Z3008,Z3008⟩⟩,⟨⟨Z830,Z4377,Z7761,Z830⟩,⟨(R u93 Z1594 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R (R Z5863 u56 56) u120 120) u124 124),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3261,(R (R Z6756 u68 68) u74 74),Z3261,Z3261⟩⟩,⟨⟨(R u92 Z1033 92),Z4583,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u44 Z1823 44),(R (R Z5469 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2553 113),Z6096,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3495,(R (R Z6931 u64 64) u75 75),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7054 u75 75),(R u65 Z20 65)⟩,⟨(R Z1116 u24 24),Z4654,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1865 u108 108),(R (R Z5504 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2605 113),(R Z6166 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3814,(R Z7329 u75 75),(R u14 Z249 14)⟩,⟨(R u29 Z1255 29),Z4824,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,(R Z5650 u124 124),Z2041,Z2041⟩,⟨(R (R Z2836 u103 103) u120 120),Z6418,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4214,(R Z7604 u64 64),(R u1 Z414 1)⟩,⟨(R u93 Z1491 93),Z5230,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5771 u124 124),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R Z3049 u124 124),Z6624,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z927,Z4466,(R Z7842 u64 64),Z927⟩,⟨(R u80 Z1652 80),(R Z5370 u124 124),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2476 80),(R Z5976 u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3327,(R Z6815 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z7101,(R u1 Z38 1)⟩,⟨Z1141,Z4686,Z1141,Z1141⟩,⟨Z1931,Z5541,Z1931,Z1931⟩,⟨(R Z2654 u56 56),(R Z6222 u74 74),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z289,Z3866,(R (R Z7369 u64 64) u75 75),Z289⟩,⟨(R u92 Z1335 92),(R (R Z4855 u56 56) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2110 109),Z5688,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2947,(R Z6460 u24 24),Z2947,Z2947⟩⟩,⟨⟨(R Z536 u12 12),Z4247,(R (R Z7651 u24 24) u64 64),(R Z536 u12 12)⟩,⟨(R u29 Z1507 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),(R (R Z5807 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3176,Z6680,Z3176,Z3176⟩⟩,⟨⟨Z968,Z4526,Z968,Z968⟩,⟨Z1750,(R Z5405 u124 124),Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R Z6014 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3382,(R (R Z6847 u64 64) u68 68),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R Z7171 u64 64),(R u1 Z92 1)⟩,⟨Z1177,(R (R Z4715 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1962,(R (R Z5582 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2734,(R Z6282 u75 75),Z2734,Z2734⟩⟩,⟨⟨Z329,Z3982,(R Z7503 u24 24),Z329⟩,⟨(R Z1384 u28 28),(R Z4886 u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2183 u108 108),Z5719,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2992,Z6536,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z758 80),Z4335,(R (R Z7684 u24 24) u64 64),(R u80 Z758 80)⟩,⟨(R u29 Z1565 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z5847 u56 56) u120 120) u124 124),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3229,(R (R Z6719 u24 24) u68 68),Z3229,Z3229⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4553,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1799,Z5448,Z1799,Z1799⟩,⟨(R u49 Z2525 49),(R Z6056 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3455,(R Z6875 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3763,(R Z7285 u74 74),(R Z163 u12 12)⟩,⟨Z1229,Z4790,Z1229,Z1229⟩,⟨(R u39 Z1987 39),Z5615,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2782 u120 120),Z6382,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4030,(R Z7545 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5197,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨Z2232,(R (R Z5743 u56 56) u120 120),Z2232,Z2232⟩,⟨Z3015,Z6572,Z3015,Z3015⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4404,(R Z7786 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5312,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u45 Z2394 45),(R Z5867 u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3300,(R (R Z6766 u68 68) u75 75),Z3300,Z3300⟩⟩,⟨⟨(R u29 Z1050 29),Z4596,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1827 44),Z5475,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2557 113),Z6118,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3503,(R Z6972 u24 24),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R Z7059 u75 75),(R u65 Z24 65)⟩,⟨Z1124,(R (R Z4660 u56 56) u120 120),Z1124,Z1124⟩,⟨(R (R Z1869 u68 68) u108 108),Z5508,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2615 113),(R Z6184 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3823,(R (R Z7334 u24 24) u75 75),(R u14 Z261 14)⟩,⟨(R u93 Z1287 93),Z4831,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z5657,Z2067,Z2067⟩,⟨Z2893,Z6430,Z2893,Z2893⟩⟩,⟨⟨(R u14 Z466 14),Z4219,Z7620,(R u14 Z466 14)⟩,⟨(R u93 Z1495 93),Z5234,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5779 u56 56) u120 120),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u44 Z3055 44),Z6656,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z932,Z4486,(R Z7852 u64 64),Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5375,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z5983 u24 24) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3335,(R (R Z6820 u24 24) u68 68),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7113 u24 24),(R u1 Z42 1)⟩,⟨Z1145,(R (R Z4693 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1940,Z5554,Z1940,Z1940⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6242 u75 75),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z296,Z3875,(R (R Z7387 u64 64) u75 75),Z296⟩,⟨(R u92 Z1346 92),Z4859,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 Z2122 109),(R (R Z5698 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2959,(R Z6472 u24 24),Z2959,Z2959⟩⟩,⟨⟨(R u14 Z689 14),Z4260,(R Z7657 u24 24),(R u14 Z689 14)⟩,⟨(R u93 Z1528 93),Z5258,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z5811 u56 56) u120 120) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R Z6686 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z979,Z4533,Z979,Z979⟩,⟨Z1754,(R (R Z5413 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2512 113),(R Z6022 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3399,(R (R Z6855 u64 64) u68 68),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R (R Z7203 u24 24) u74 74),(R u1 Z103 1)⟩,⟨Z1182,(R (R Z4719 u56 56) u120 120),Z1182,Z1182⟩,⟨Z1967,(R (R Z5594 u56 56) u120 120),Z1967,Z1967⟩,⟨(R Z2756 u56 56),(R (R Z6292 u64 64) u75 75),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z343,Z3991,(R Z7508 u24 24),Z343⟩,⟨(R u92 Z1393 92),(R Z4891 u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R Z2187 u74 74),Z5723,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z2996 u124 124),Z6548,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4345,Z7733,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1569 29),Z5298,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),(R Z5851 u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3243,(R Z6734 u68 68),Z3243,Z3243⟩⟩,⟨⟨(R u92 Z1017 92),Z4567,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1813 u103 103),Z5454,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),Z6070,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3462,(R (R Z6882 u64 64) u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3769,(R Z7311 u75 75),(R Z167 u12 12)⟩,⟨Z1235,Z4798,Z1235,Z1235⟩,⟨(R u39 Z1996 39),Z5624,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2786 u120 120),Z6388,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z382,(R (R Z4036 u56 56) u120 120),(R Z7556 u64 64),Z382⟩,⟨(R u29 Z1472 29),Z5203,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R (R Z5747 u56 56) u120 120) u124 124),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3021,Z6584,Z3021,Z3021⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4409 u124 124),Z7803,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5330,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2398 45),(R Z5872 u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3313 u124 124),(R (R (R Z6778 u64 64) u68 68) u75 75),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u93 Z1070 93),Z4602,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5480,Z1831,Z1831⟩,⟨(R u49 Z2577 49),Z6130,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3527,(R Z6977 u24 24),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,Z7013,(R u1 Z5 1)⟩,⟨Z1091,(R Z4610 u124 124),Z1091,Z1091⟩,⟨(R u44 Z1836 44),(R (R Z5495 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2588 49),Z6146,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R (R Z7320 u24 24) u75 75),(R u65 Z221 65)⟩,⟨Z1248,Z4806,Z1248,Z1248⟩,⟨(R u39 Z2003 39),(R (R Z5639 u56 56) u120 120),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2805,(R Z6400 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u80 Z393 80),Z4047,(R Z7569 u24 24),(R u80 Z393 80)⟩,⟨(R u93 Z1484 93),Z5213,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2247 44),Z5752,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3042,(R Z6600 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z906,Z4450,(R Z7814 u64 64),Z906⟩,⟨(R u80 Z1640 80),(R Z5349 u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2421 109),(R Z5958 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3318,(R Z6803 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R (R Z7067 u64 64) u75 75),(R u65 Z29 65)⟩,⟨Z1133,Z4670,Z1133,Z1133⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5522,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2644,(R Z6204 u74 74),Z2644,Z2644⟩⟩,⟨⟨(R u14 Z267 14),Z3850,(R (R Z7340 u24 24) u75 75),(R u14 Z267 14)⟩,⟨Z1307,Z4842,Z1307,Z1307⟩,⟨(R (R Z2079 u103 103) u120 120),Z5666,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u113 Z2927 113),Z6440,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z524,Z4231,(R Z7632 u64 64),Z524⟩,⟨Z1500,(R (R Z5243 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2306 45),(R Z5787 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6666,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z953,(R Z4502 u124 124),Z953,Z953⟩,⟨Z1712,Z5383,Z1712,Z1712⟩,⟨(R u49 Z2496 49),(R Z5996 u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3352,(R (R Z6826 u24 24) u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,Z7143,(R u65 Z68 65)⟩,⟨Z1164,(R Z4699 u124 124),Z1164,Z1164⟩,⟨Z1948,Z5572,Z1948,Z1948⟩,⟨(R u49 Z2682 49),(R Z6256 u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z308,Z3881,(R (R Z7397 u64 64) u75 75),Z308⟩,⟨Z1375,Z4867,Z1375,Z1375⟩,⟨Z2145,(R Z5705 u124 124),Z2145,Z2145⟩,⟨Z2970,(R Z6482 u24 24),Z2970,Z2970⟩⟩,⟨⟨Z724,(R (R Z4298 u56 56) u120 120),(R Z7665 u24 24),Z724⟩,⟨(R Z1552 u78 78),Z5272,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2328 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3205,(R Z6700 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z986,(R (R Z4539 u56 56) u120 120),Z986,Z986⟩,⟨Z1760,Z5432,Z1760,Z1760⟩,⟨(R u113 Z2517 113),(R Z6034 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3424,(R (R Z6862 u64 64) u68 68),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3739,(R (R Z7230 u24 24) u74 74),(R (R Z139 u68 68) u75 75)⟩,⟨Z1195,Z4768,Z1195,Z1195⟩,⟨Z1973,(R (R Z5604 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2769,Z6362,Z2769,Z2769⟩⟩,⟨⟨(R Z351 u103 103),Z4007,Z7531,(R Z351 u103 103)⟩,⟨(R u92 Z1440 92),(R (R Z4900 u56 56) u120 120),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u44 Z2198 44),(R Z5735 u124 124),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3003,Z6558,Z3003,Z3003⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4358 u124 124),(R Z7747 u64 64),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1591 93),(R Z5304 u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2363 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3258,(R Z6743 u68 68),Z3258,Z3258⟩⟩,⟨⟨(R u92 Z1026 92),(R (R Z4575 u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u44 Z1820 44),(R Z5461 u124 124),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2550 113),Z6090,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,(R Z6907 u74 74),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z7029,(R u1 Z12 1)⟩,⟨Z1105,Z4649,Z1105,Z1105⟩,⟨Z1847,(R Z5500 u124 124),Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z6158,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R Z7326 u75 75),(R u65 Z239 65)⟩,⟨(R Z1252 u120 120),Z4812,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u39 Z2035 39),Z5646,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2831,Z6412,Z2831,Z2831⟩⟩,⟨⟨(R Z402 u68 68),Z4206,(R Z7575 u24 24),(R Z402 u68 68)⟩,⟨(R u93 Z1488 93),Z5220,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2254 44),Z5759,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3046 u124 124),Z6612,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z921,(R Z4458 u124 124),Z7833,Z921⟩,⟨(R u92 (R u80 Z1649 80) 92),Z5366,(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5966 u68 68) u75 75),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3323,(R Z6810 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7089,Z35⟩,⟨Z1137,(R (R Z4679 u56 56) u120 120),Z1137,Z1137⟩,⟨(R Z1920 u103 103),(R (R Z5538 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2651 u56 56),(R Z6216 u74 74),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z283,Z3857,(R (R Z7361 u64 64) u75 75),Z283⟩,⟨Z1327,Z4849,Z1327,Z1327⟩,⟨Z2083,Z5675,Z2083,Z2083⟩,⟨(R u113 Z2939 113),(R Z6454 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,(R (R Z4240 u56 56) u120 120),(R Z7648 u24 24),Z531⟩,⟨(R u29 Z1504 29),Z5251,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),Z5802,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6674,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z960,Z4516,Z960,Z960⟩,⟨Z1736,(R (R Z5399 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2505 49),(R Z6008 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,(R Z6840 u68 68),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R Z7151 u64 64),(R u1 Z89 1)⟩,⟨(R Z1172 u24 24),(R (R (R Z4710 u56 56) u120 120) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1957,Z5579,Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R Z6274 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3885,Z7498,(R u39 Z318 39)⟩,⟨(R Z1381 u28 28),Z4874,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2156,(R Z5714 u124 124),Z2156,Z2156⟩,⟨Z2989,(R (R Z6490 u24 24) u64 64),Z2989,Z2989⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4322,(R (R Z7677 u24 24) u64 64),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),(R Z5282 u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5844 u124 124),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3209,(R Z6712 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z993,Z4547,Z993,Z993⟩,⟨Z1765,Z5442,Z1765,Z1765⟩,⟨Z2522,Z6052,Z2522,Z2522⟩,⟨Z3451,(R Z6872 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z157,Z3759,(R (R Z7271 u64 64) u74 74),Z157⟩,⟨Z1199,Z4785,Z1199,Z1199⟩,⟨(R u39 Z1980 39),Z5610,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2779,Z6372,Z2779,Z2779⟩⟩,⟨⟨Z357,Z4022,Z7542,Z357⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5193,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨Z2209,(R (R Z5739 u56 56) u120 120),Z2209,Z2209⟩,⟨Z3009,(R Z6566 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4378,Z7770,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2385 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3263,(R (R Z6759 u68 68) u74 74),Z3263,Z3263⟩⟩,⟨⟨(R Z1038 u68 68),Z4584,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1824,(R Z5470 u124 124),Z1824,Z1824⟩,⟨(R u113 Z2554 113),(R Z6098 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3496,(R Z6947 u24 24),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7055 u75 75),(R u65 Z21 65)⟩,⟨(R Z1117 u24 24),(R (R Z4657 u56 56) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5505 u56 56) u120 120),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2612 113),(R (R Z6170 u74 74) u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3816,(R Z7330 u75 75),(R u14 Z255 14)⟩,⟨Z1278,Z4827,Z1278,Z1278⟩,⟨Z2045,Z5652,Z2045,Z2045⟩,⟨(R (R Z2837 u103 103) u120 120),Z6420,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4215,Z7606,(R u65 Z452 65)⟩,⟨(R u93 Z1492 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5773,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R Z3050 u124 124),(R Z6628 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z929,Z4467,Z7844,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5371,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2477 80),(R Z5978 u68 68),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3328,(R Z6816 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R Z7108 u24 24),(R u1 Z39 1)⟩,⟨Z1142,Z4687,Z1142,Z1142⟩,⟨Z1935,(R (R Z5547 u56 56) u120 120),Z1935,Z1935⟩,⟨Z2664,(R Z6226 u74 74),Z2664,Z2664⟩⟩,⟨⟨Z292,Z3868,(R Z7375 u75 75),Z292⟩,⟨(R u92 Z1337 92),(R Z4856 u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2115 109),(R (R Z5689 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2950,(R Z6462 u24 24),Z2950,Z2950⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4252,(R Z7652 u24 24),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5255 u124 124),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2319 109),(R Z5808 u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3180 u64 64),Z6682,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z969,Z4527,Z969,Z969⟩,⟨Z1751,(R (R Z5408 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2509 113),(R Z6015 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3393,(R Z6848 u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3722,(R (R Z7175 u74 74) u75 75),(R u1 Z99 1)⟩,⟨Z1179,(R (R Z4716 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1963,(R (R Z5583 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2743,(R Z6286 u75 75),Z2743,Z2743⟩⟩,⟨⟨Z331,Z3983,(R Z7504 u24 24),Z331⟩,⟨(R u92 Z1388 92),Z4887,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R Z2184 u74 74) u108 108),Z5720,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R Z2993 u124 124),Z6538,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z759 80),Z4336,(R Z7685 u24 24),(R u80 Z759 80)⟩,⟨(R u29 Z1566 29),(R Z5295 u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),(R (R Z5848 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3234 u64 64),(R Z6723 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4556,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1800,Z5449,Z1800,Z1800⟩,⟨(R u49 Z2526 49),Z6062,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3456,(R Z6876 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z164,Z3764,(R (R Z7292 u64 64) u74 74),Z164⟩,⟨Z1230,Z4792,Z1230,Z1230⟩,⟨(R u39 Z1989 39),Z5616,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2783 u120 120),Z6384,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4033 u56 56) u120 120),Z7552,(R (R Z377 u16 16) u24 24)⟩,⟨(R (R u92 Z1461 92) u124 124),Z5198,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R Z2236 u108 108),(R Z5744 u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,Z6578,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4405 u56 56) u120 120),Z7789,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5316,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2395 45),Z5868,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3306,(R (R (R Z6767 u24 24) u68 68) u75 75),Z3306,Z3306⟩⟩,⟨⟨(R u29 Z1051 29),Z4598,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1828,Z5476,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6120,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3505,(R Z6973 u24 24),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R Z7060 u75 75),(R u65 Z25 65)⟩,⟨Z1127,(R Z4662 u124 124),Z1127,Z1127⟩,⟨(R (R Z1870 u68 68) u108 108),Z5514,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2616 113),(R (R Z6186 u24 24) u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3830,(R (R Z7335 u24 24) u75 75),(R u14 Z262 14)⟩,⟨(R u93 Z1292 93),(R (R Z4834 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2069,Z5658,Z2069,Z2069⟩,⟨(R u49 Z2895 49),Z6432,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z476 14),Z4226,Z7621,(R u14 Z476 14)⟩,⟨(R u93 Z1496 93),Z5236,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),(R (R (R Z5783 u56 56) u120 120) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3060 44),Z6658,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z933,Z4490,Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5376,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z5984 u24 24) u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3337,(R (R Z6821 u24 24) u68 68),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7115 u24 24),(R u1 Z43 1)⟩,⟨Z1146,(R (R Z4694 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1941,(R (R Z5555 u56 56) u120 120),Z1941,Z1941⟩,⟨(R Z2677 u120 120),(R Z6244 u75 75),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z3876,(R Z7390 u75 75),(R Z297 u78 78)⟩,⟨(R u92 Z1348 92),Z4861,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2128 109),(R Z5699 u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2961,(R Z6474 u24 24),Z2961,Z2961⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4261,(R Z7658 u24 24),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z5259,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2323 109),(R (R Z5812 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3195,Z6690,Z3195,Z3195⟩⟩,⟨⟨Z980,Z4534,Z980,Z980⟩,⟨Z1755,(R (R Z5414 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R Z6024 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3412,(R Z6857 u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3732,(R Z7207 u74 74),(R u1 Z104 1)⟩,⟨Z1184,(R Z4722 u124 124),Z1184,Z1184⟩,⟨Z1968,Z5599,Z1968,Z1968⟩,⟨(R Z2757 u56 56),Z6350,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z347,Z3995,(R Z7509 u24 24),Z347⟩,⟨(R u92 Z1395 92),(R (R Z4894 u56 56) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R (R Z2188 u74 74) u108 108),Z5724,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2997,Z6550,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4346,Z7735,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1581 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2357 109),Z5852,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3244,(R Z6735 u68 68),Z3244,Z3244⟩⟩,⟨⟨Z1019,Z4568,Z1019,Z1019⟩,⟨(R Z1814 u103 103),Z5455,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),Z6072,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3463,(R (R Z6883 u64 64) u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z194,Z3771,(R Z7312 u75 75),Z194⟩,⟨Z1238,Z4800,Z1238,Z1238⟩,⟨(R u39 Z1998 39),Z5633,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2787,Z6392,Z2787,Z2787⟩⟩,⟨⟨Z383,(R Z4038 u124 124),Z7559,Z383⟩,⟨(R u29 Z1473 29),(R Z5205 u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R Z5748 u56 56) u120 120),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3023,Z6588,Z3023,Z3023⟩⟩,⟨⟨Z883,Z4422,Z7806,Z883⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z5336 u56 56) u120 120),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2409 109),(R Z5907 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3314 u120 120),(R (R Z6794 u24 24) u68 68),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u93 Z1076 93),Z4604,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1832 44),Z5488,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2578 49),Z6132,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3528,(R Z6979 u24 24),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,Z7014,(R u1 Z6 1)⟩,⟨Z1095,(R Z4612 u124 124),Z1095,Z1095⟩,⟨Z1837,(R Z5496 u124 124),Z1837,Z1837⟩,⟨(R u49 Z2589 49),Z6148,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3795,(R Z7322 u75 75),(R u65 Z227 65)⟩,⟨(R Z1249 u120 120),(R (R Z4809 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2030,Z5641,Z2030,Z2030⟩,⟨(R u39 Z2807 39),(R Z6402 u24 24),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u80 Z394 80),Z4190,(R Z7570 u24 24),(R u80 Z394 80)⟩,⟨(R u93 Z1485 93),Z5216,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2248 44),Z5754,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3043,Z6606,Z3043,Z3043⟩⟩,⟨⟨Z907,Z4452,Z7815,Z907⟩,⟨(R u80 Z1642 80),Z5350,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2424 109),(R Z5960 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3319,(R Z6804 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z7082,(R u65 Z30 65)⟩,⟨Z1134,Z4674,Z1134,Z1134⟩,⟨(R u109 Z1905 109),Z5527,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2648,(R Z6210 u74 74),Z2648,Z2648⟩⟩,⟨⟨Z270,Z3853,(R (R Z7341 u24 24) u75 75),Z270⟩,⟨Z1315,(R (R Z4845 u56 56) u120 120),Z1315,Z1315⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5668 u56 56) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2928 113),Z6444,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z525,Z4234,(R Z7643 u24 24),Z525⟩,⟨(R u29 Z1501 29),(R Z5244 u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5788,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6668,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z954,Z4506,Z954,Z954⟩,⟨Z1733,Z5389,Z1733,Z1733⟩,⟨(R u49 Z2497 49),(R Z5998 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3353,(R (R Z6827 u24 24) u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,Z7146,(R u65 Z71 65)⟩,⟨Z1165,Z4702,Z1165,Z1165⟩,⟨Z1951,(R (R Z5573 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u113 Z2708 113),(R Z6258 u75 75),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3882,(R Z7489 u24 24),(R u39 Z309 39)⟩,⟨Z1376,Z4869,Z1376,Z1376⟩,⟨(R u44 Z2150 44),Z5710,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2978,(R Z6484 u24 24),Z2978,Z2978⟩⟩,⟨⟨Z741,(R (R Z4299 u56 56) u120 120),(R (R Z7666 u24 24) u64 64),Z741⟩,⟨Z1553,(R (R Z5273 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u45 Z2330 45),(R Z5840 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3206,Z6704,Z3206,Z3206⟩⟩,⟨⟨Z988,(R (R Z4540 u56 56) u120 120),Z988,Z988⟩,⟨Z1761,Z5437,Z1761,Z1761⟩,⟨(R u113 Z2518 113),(R Z6036 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3427,(R Z6869 u68 68),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z147,Z3741,(R (R Z7236 u24 24) u74 74),Z147⟩,⟨Z1196,(R (R Z4780 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1974,(R Z5605 u124 124),Z1974,Z1974⟩,⟨Z2770,Z6366,Z2770,Z2770⟩⟩,⟨⟨(R Z352 u103 103),Z4011,Z7537,(R Z352 u103 103)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z4901 u124 124),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u44 Z2199 44),Z5736,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3005,Z6560,Z3005,Z3005⟩⟩,⟨⟨(R u80 Z823 80),Z4362,Z7754,(R u80 Z823 80)⟩,⟨(R u93 Z1592 93),Z5306,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2382,(R (R Z5859 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3259,(R Z6745 u68 68),Z3259,Z3259⟩⟩,⟨⟨Z1028,(R (R Z4576 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1821,Z5462,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6092,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3489,(R Z6909 u74 74),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R (R Z7037 u74 74) u75 75),(R u1 Z18 1)⟩,⟨Z1112,Z4650,Z1112,Z1112⟩,⟨Z1850,Z5502,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6160,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3811,(R Z7327 u75 75),Z244⟩,⟨(R Z1253 u120 120),(R (R Z4822 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u39 Z2037 39),(R (R (R Z5647 u56 56) u120 120) u124 124),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6414,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4210,(R (R Z7577 u24 24) u64 64),Z406⟩,⟨(R u93 Z1489 93),Z5224,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2256 44),Z5760,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3047 u124 124),Z6616,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z922,Z4462,Z7835,Z922⟩,⟨(R u92 Z1650 92),Z5368,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u80 Z2470 80),(R (R Z5968 u68 68) u75 75),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3325,(R Z6812 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R Z7095 u24 24),(R u1 Z36 1)⟩,⟨Z1138,(R (R Z4680 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1924,(R Z5539 u124 124),Z1924,Z1924⟩,⟨Z2652,(R Z6218 u74 74),Z2652,Z2652⟩⟩,⟨⟨Z285,Z3860,(R Z7362 u75 75),Z285⟩,⟨(R Z1329 u28 28),Z4850,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2084 45),(R (R Z5676 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,(R Z6456 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R Z533 u12 12),(R Z4242 u124 124),(R Z7649 u24 24),(R Z533 u12 12)⟩,⟨(R u29 Z1505 29),Z5252,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),(R (R Z5803 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6675,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z962,Z4519,Z962,Z962⟩,⟨Z1737,(R Z5400 u124 124),Z1737,Z1737⟩,⟨(R u113 Z2506 113),(R Z6010 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,(R Z6842 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,Z7158,(R u1 Z90 1)⟩,⟨(R Z1173 u24 24),(R (R (R Z4711 u56 56) u120 120) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1960,Z5580,Z1960,Z1960⟩,⟨(R u113 Z2720 113),(R Z6276 u75 75),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3886,(R Z7500 u64 64),(R u39 Z320 39)⟩,⟨(R Z1382 u28 28),Z4875,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2170,Z5716,Z2170,Z2170⟩,⟨Z2990,(R (R Z6492 u24 24) u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4326,(R Z7680 u24 24),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1557 29),Z5284,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z5845,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,(R Z6717 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z999,Z4550,Z999,Z999⟩,⟨(R u39 Z1770 39),Z5443,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2523 49),(R Z6054 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3452,(R (R Z6873 u64 64) u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z160,Z3761,(R Z7278 u74 74),Z160⟩,⟨Z1200,Z4787,Z1200,Z1200⟩,⟨(R u39 Z1983 39),(R (R Z5613 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2780,Z6378,Z2780,Z2780⟩⟩,⟨⟨Z360,Z4026,Z7543,Z360⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5194,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨Z2215,(R Z5740 u124 124),Z2215,Z2215⟩,⟨Z3011,(R Z6568 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4387,Z7774,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1604,(R Z5310 u124 124),Z1604,Z1604⟩,⟨(R u45 Z2386 45),(R (R Z5865 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3293,(R (R (R Z6763 u64 64) u68 68) u74 74),Z3293,Z3293⟩⟩,⟨⟨Z1042,Z4587,Z1042,Z1042⟩,⟨Z1825,Z5472,Z1825,Z1825⟩,⟨(R u113 Z2555 113),(R Z6102 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3498,Z6951,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R Z7056 u24 24) u75 75),(R u65 Z22 65)⟩,⟨(R Z1119 u24 24),(R (R Z4658 u56 56) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1867 u68 68),(R Z5506 u124 124),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2613 113),(R Z6178 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3818,(R (R Z7331 u64 64) u75 75),(R u14 Z256 14)⟩,⟨(R u93 Z1281 93),Z4828,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,Z5654,Z2048,Z2048⟩,⟨(R (R Z2838 u103 103) u120 120),Z6426,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4216,(R Z7611 u64 64),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1493 93),(R Z5232 u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z5775 u56 56) u120 120),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3051,Z6654,Z3051,Z3051⟩⟩,⟨⟨Z930,Z4469,Z7846,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5372,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2481 80),(R Z5980 u68 68),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3331,(R (R Z6817 u64 64) u68 68),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R Z7110 u24 24),(R u1 Z40 1)⟩,⟨Z1143,Z4688,Z1143,Z1143⟩,⟨Z1936,Z5550,Z1936,Z1936⟩,⟨Z2670,(R (R Z6232 u64 64) u74 74),Z2670,Z2670⟩⟩,⟨⟨(R Z294 u78 78),Z3873,(R (R Z7376 u64 64) u75 75),(R Z294 u78 78)⟩,⟨Z1342,Z4857,Z1342,Z1342⟩,⟨(R u109 Z2116 109),(R Z5690 u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2953,(R Z6464 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4254,(R Z7655 u24 24),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z5256,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),Z5809,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3181 u64 64),Z6683,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z970,Z4529,Z970,Z970⟩,⟨Z1752,(R Z5409 u124 124),Z1752,Z1752⟩,⟨(R u113 Z2510 113),(R Z6016 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3395,(R Z6850 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3725,(R (R (R Z7176 u24 24) u74 74) u75 75),(R u1 Z100 1)⟩,⟨Z1180,(R (R Z4717 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1965,Z5586,Z1965,Z1965⟩,⟨Z2754,(R (R Z6290 u64 64) u75 75),Z2754,Z2754⟩⟩,⟨⟨Z332,Z3986,(R Z7506 u24 24),Z332⟩,⟨(R u92 Z1390 92),Z4888,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z5721 u56 56) u120 120),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R Z2994 u124 124),Z6540,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z776 u75 75),Z4342,(R (R Z7686 u24 24) u64 64),(R Z776 u75 75)⟩,⟨(R u29 Z1567 29),Z5296,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5849 u56 56) u120 120),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3235 u64 64),(R Z6725 u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4564,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1801,(R (R Z5450 u56 56) u120 120),Z1801,Z1801⟩,⟨(R u49 Z2527 49),Z6064,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3458,(R (R Z6877 u64 64) u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3765,(R Z7307 u75 75),(R Z165 u12 12)⟩,⟨Z1232,(R (R Z4795 u56 56) u120 120),Z1232,Z1232⟩,⟨(R u39 Z1993 39),Z5620,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2784 u120 120),Z6386,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4034 u56 56) u120 120),Z7554,(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),Z5199,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2237 u75 75) u108 108),Z5745,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3019,Z6580,Z3019,Z3019⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4406 u56 56) u120 120),(R Z7790 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5317,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R Z5869 u56 56) u120 120) u124 124),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R (R Z3311 u120 120) u124 124),(R (R Z6773 u68 68) u75 75),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u29 Z1056 29),Z4599,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1829 44),(R (R Z5477 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2575,(R Z6122 u24 24),Z2575,Z2575⟩,⟨Z3506,(R Z6974 u24 24),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R Z7062 u75 75),(R u65 Z26 65)⟩,⟨Z1128,(R Z4663 u124 124),Z1128,Z1128⟩,⟨Z1871,Z5516,Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R (R Z6188 u24 24) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,Z3845,(R (R Z7337 u24 24) u75 75),Z263⟩,⟨(R u93 Z1293 93),(R Z4835 u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2074,(R (R Z5659 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u49 Z2907 49),Z6434,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u14 Z477 14),Z4227,(R Z7622 u64 64),(R u14 Z477 14)⟩,⟨(R u93 Z1497 93),Z5238,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),(R (R Z5784 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u44 Z3066 44),Z6660,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z934,Z4491,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5378 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),(R Z5990 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3339,(R (R Z6823 u24 24) u68 68),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7116 u24 24),(R u1 Z44 1)⟩,⟨Z1147,(R (R Z4695 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1943,Z5558,Z1943,Z1943⟩,⟨(R Z2678 u124 124),(R (R Z6246 u24 24) u75 75),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z3878,(R (R Z7391 u64 64) u75 75),(R Z298 u78 78)⟩,⟨(R Z1358 u74 74),(R (R Z4864 u56 56) u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2133,(R (R (R Z5702 u56 56) u120 120) u124 124),Z2133,Z2133⟩,⟨Z2962,(R Z6476 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4265,(R (R Z7659 u24 24) u64 64),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z5261,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3197,Z6692,Z3197,Z3197⟩⟩,⟨⟨Z983,Z4535,Z983,Z983⟩,⟨Z1756,(R Z5415 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2514 113),(R (R Z6026 u64 64) u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3413,(R Z6858 u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R (R Z7215 u24 24) u74 74),(R u65 Z126 65)⟩,⟨Z1190,(R Z4724 u124 124),Z1190,Z1190⟩,⟨Z1969,Z5601,Z1969,Z1969⟩,⟨(R Z2758 u56 56),Z6352,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z348 u103 103),Z3998,(R Z7510 u24 24),(R Z348 u103 103)⟩,⟨Z1401,(R Z4895 u124 124),Z1401,Z1401⟩,⟨Z2189,Z5732,Z2189,Z2189⟩,⟨(R Z2998 u124 124),Z6552,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 Z812 80),Z4350,(R Z7740 u64 64),(R u80 Z812 80)⟩,⟨(R u93 Z1582 93),(R Z5300 u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2358 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3245,(R (R Z6736 u24 24) u68 68),Z3245,Z3245⟩⟩,⟨⟨(R u92 Z1020 92),Z4570,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1815,Z5457,Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z6078,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3464,(R Z6889 u24 24),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3773,(R Z7314 u75 75),(R u1 Z195 1)⟩,⟨Z1239,Z4802,Z1239,Z1239⟩,⟨(R u39 Z1999 39),(R (R Z5634 u56 56) u120 120),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2801 39),Z6394,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u80 Z387 80),Z4042,(R Z7563 u64 64),(R u80 Z387 80)⟩,⟨(R u29 Z1476 29),Z5210,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2241 u75 75),(R (R Z5749 u56 56) u120 120),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3037,Z6592,Z3037,Z3037⟩⟩,⟨⟨Z894,Z4426,(R Z7807 u64 64),Z894⟩,⟨(R u92 Z1637 92),(R Z5337 u124 124),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u109 Z2411 109),Z5935,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z6798 u68 68),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4606 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1833 44),(R (R Z5490 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2579 49),Z6136,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3531,(R Z6980 u24 24),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3566,Z7022,(R u1 Z10 1)⟩,⟨Z1101,Z4614,Z1101,Z1101⟩,⟨(R u44 Z1838 44),Z5498,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2590 49),Z6150,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R Z7323 u75 75),(R u65 Z232 65)⟩,⟨(R Z1250 u120 120),(R Z4810 u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u39 Z2032 39),(R (R Z5643 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2809 u56 56),(R Z6404 u24 24),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z395,Z4194,(R Z7572 u24 24),Z395⟩,⟨(R u93 Z1486 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2250 44),(R (R Z5757 u56 56) u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3044,Z6608,Z3044,Z3044⟩⟩,⟨⟨Z908,(R (R Z4454 u56 56) u120 120),(R Z7816 u64 64),Z908⟩,⟨(R u92 Z1643 92),(R Z5360 u124 124),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2435,(R (R Z5962 u68 68) u74 74),Z2435,Z2435⟩,⟨Z3320,(R (R Z6805 u64 64) u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7083 u24 24),(R u65 Z32 65)⟩,⟨Z1135,(R (R Z4677 u56 56) u120 120),Z1135,Z1135⟩,⟨(R u109 Z1906 109),Z5532,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2649 u56 56),(R Z6212 u74 74),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z276,Z3854,(R (R (R Z7342 u24 24) u64 64) u75 75),Z276⟩,⟨Z1317,(R Z4846 u124 124),Z1317,Z1317⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5669 u124 124),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2933 113),(R Z6446 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z528,(R (R Z4238 u56 56) u120 120),(R Z7644 u24 24),Z528⟩,⟨(R u29 Z1502 29),Z5245,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z5797,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6670 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z957,Z4510,Z957,Z957⟩,⟨Z1734,Z5397,Z1734,Z1734⟩,⟨(R u49 Z2498 49),(R Z6000 u68 68),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3355,(R (R (R Z6828 u24 24) u64 64) u68 68),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3682,Z7149,(R (R Z87 u68 68) u74 74)⟩,⟨Z1167,Z4703,Z1167,Z1167⟩,⟨Z1954,(R (R Z5577 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u113 Z2713 113),(R Z6270 u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3883,Z7493,(R u39 Z310 39)⟩,⟨Z1378,(R (R Z4872 u56 56) u120 120),Z1378,Z1378⟩,⟨(R u44 Z2151 44),Z5711,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2979,(R Z6486 u24 24),Z2979,Z2979⟩⟩,⟨⟨Z742,Z4311,(R Z7673 u24 24),Z742⟩,⟨(R u29 Z1554 29),(R Z5274 u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z5842,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3207,(R Z6706 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z989,(R Z4542 u124 124),Z989,Z989⟩,⟨Z1762,(R (R Z5439 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2519 113),(R Z6038 u75 75),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3428,(R Z6870 u68 68),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z148,Z3756,(R (R (R Z7237 u24 24) u64 64) u74 74),Z148⟩,⟨Z1197,(R Z4781 u124 124),Z1197,Z1197⟩,⟨Z1975,Z5606,Z1975,Z1975⟩,⟨Z2777,Z6368,Z2777,Z2777⟩⟩,⟨⟨Z353,Z4014,Z7540,Z353⟩,⟨(R u92 Z1444 92),(R Z4902 u124 124),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2204,Z5737,Z2204,Z2204⟩,⟨Z3006,Z6562,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4366,(R Z7758 u64 64),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1593 93),(R (R (R Z5307 u56 56) u120 120) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),(R Z5861 u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3260,(R (R (R Z6752 u24 24) u68 68) u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u92 Z1030 92),(R Z4580 u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1822,Z5463,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6094,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3493,(R (R Z6920 u24 24) u75 75),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R (R Z7041 u24 24) u74 74),(R u65 Z19 65)⟩,⟨Z1114,Z4651,Z1114,Z1114⟩,⟨Z1856,(R (R (R Z5503 u56 56) u120 120) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z6164,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3813,(R Z7328 u75 75),Z247⟩,⟨Z1254,(R Z4823 u124 124),Z1254,Z1254⟩,⟨(R u39 Z2039 39),(R (R Z5649 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z2835 u120 120),Z6416,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4211,Z7603,(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),Z5229,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2259 44),(R (R Z5770 u56 56) u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3048 u124 124),Z6620,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z926,Z4463,(R Z7841 u64 64),Z926⟩,⟨(R u92 (R u80 Z1651 80) 92),(R (R Z5369 u56 56) u120 120),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u80 Z2471 80),(R Z5974 u68 68),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3326,(R Z6813 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7099,(R u1 Z37 1)⟩,⟨Z1140,(R Z4683 u124 124),Z1140,Z1140⟩,⟨Z1930,Z5540,Z1930,Z1930⟩,⟨(R Z2653 u56 56),(R Z6220 u74 74),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z286,Z3861,(R Z7368 u75 75),Z286⟩,⟨(R Z1330 u28 28),Z4852,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2107,(R Z5677 u124 124),Z2107,Z2107⟩,⟨Z2946,(R Z6458 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R Z534 u12 12),(R Z4243 u124 124),(R Z7650 u24 24),(R Z534 u12 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5253,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2317 109),(R Z5804 u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,Z6676,Z3158,Z3158⟩⟩,⟨⟨Z967,Z4525,Z967,Z967⟩,⟨Z1749,Z5401,Z1749,Z1749⟩,⟨(R u113 Z2507 113),(R Z6012 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,(R Z6843 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,Z7165,(R u1 Z91 1)⟩,⟨Z1175,(R (R Z4714 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1961,(R (R (R Z5581 u56 56) u120 120) u124 124),Z1961,Z1961⟩,⟨Z2731,(R Z6278 u75 75),Z2731,Z2731⟩⟩,⟨⟨Z321,Z3911,(R Z7502 u24 24),Z321⟩,⟨(R Z1383 u28 28),(R (R Z4885 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2179,Z5718,Z2179,Z2179⟩,⟨Z2991,Z6534,Z2991,Z2991⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4334,(R Z7683 u24 24),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),Z5292,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z5846,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3228,(R Z6718 u68 68),Z3228,Z3228⟩⟩,⟨⟨Z1005,Z4551,Z1005,Z1005⟩,⟨Z1789,Z5444,Z1789,Z1789⟩,⟨(R u49 Z2524 49),(R Z6055 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z6874 u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3762,(R (R Z7282 u64 64) u74 74),(R Z162 u12 12)⟩,⟨Z1228,Z4788,Z1228,Z1228⟩,⟨(R u39 Z1984 39),(R Z5614 u124 124),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2781 u120 120),Z6380,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z366,Z4027,Z7544,Z366⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5195,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨Z2229,Z5741,Z2229,Z2229⟩,⟨Z3012,Z6570,Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4401,(R Z7775 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R Z5311 u124 124),Z1606,Z1606⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z5866 u124 124),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3294,(R (R Z6765 u68 68) u75 75),Z3294,Z3294⟩⟩,⟨⟨(R u29 Z1044 29),Z4588,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1826 44),Z5474,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2556 113),Z6114,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3500,(R Z6959 u24 24),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7058 u75 75),(R u65 Z23 65)⟩,⟨Z1122,(R (R Z4659 u56 56) u120 120),Z1122,Z1122⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5507 u124 124),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2614 113),(R Z6182 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3821,(R (R Z7333 u24 24) u75 75),(R u14 Z258 14)⟩,⟨(R u93 Z1286 93),Z4829,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2056 u56 56),Z5656,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2839 u103 103),Z6428,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 Z465 14),Z4218,Z7618,(R u14 Z465 14)⟩,⟨(R u93 Z1494 93),Z5233,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5776 u124 124),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3054,Z6655,Z3054,Z3054⟩⟩,⟨⟨Z931,Z4470,(R Z7848 u64 64),Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5373,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2482 u108 108),(R (R Z5982 u24 24) u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3333,(R (R Z6819 u24 24) u68 68),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z7112 u24 24),(R u1 Z41 1)⟩,⟨Z1144,Z4689,Z1144,Z1144⟩,⟨Z1937,Z5553,Z1937,Z1937⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6238 u75 75),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z295 u78 78),Z3874,(R Z7383 u75 75),(R Z295 u78 78)⟩,⟨(R u92 Z1344 92),Z4858,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2121 109),(R (R Z5694 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2958,(R Z6470 u24 24),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4258,(R Z7656 u24 24),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5257,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2321 109),Z5810,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3182 u64 64),Z6684,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z972,Z4530,Z972,Z972⟩,⟨Z1753,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2511 113),(R Z6020 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3397,(R Z6854 u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,(R (R (R Z7187 u64 64) u74 74) u75 75),(R u1 Z102 1)⟩,⟨Z1181,(R (R Z4718 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1966,Z5587,Z1966,Z1966⟩,⟨(R Z2755 u56 56),(R (R Z6291 u64 64) u75 75),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z340,Z3990,(R Z7507 u24 24),Z340⟩,⟨(R u92 Z1391 92),(R (R Z4890 u56 56) u120 120),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z5722 u124 124),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R Z2995 u124 124),Z6546,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4343,(R (R Z7687 u24 24) u64 64),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1568 29),Z5297,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5850 u124 124),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3242,(R (R Z6730 u64 64) u68 68),Z3242,Z3242⟩⟩,⟨⟨Z1016,Z4566,Z1016,Z1016⟩,⟨(R Z1812 u103 103),(R Z5451 u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),Z6068,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3460,(R (R Z6880 u64 64) u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3767,(R (R Z7308 u24 24) u75 75),(R Z166 u12 12)⟩,⟨Z1233,(R Z4796 u124 124),Z1233,Z1233⟩,⟨(R u39 Z1994 39),(R (R Z5621 u56 56) u120 120),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2785,Z6387,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4035 u56 56) u120 120),Z7555,(R u80 Z381 80)⟩,⟨(R u29 Z1469 29),Z5201,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2238 u75 75) u108 108),Z5746,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3020,Z6582,Z3020,Z3020⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4408 u56 56) u120 120),(R Z7796 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5322,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R (R Z5870 u56 56) u120 120) u124 124),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R (R Z3312 u120 120) u124 124),(R (R Z6774 u68 68) u75 75),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨(R u29 Z1057 29),Z4600,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1830,(R Z5478 u124 124),Z1830,Z1830⟩,⟨(R u49 Z2576 49),(R Z6124 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3512,(R Z6976 u24 24),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R Z7064 u75 75),(R u65 Z27 65)⟩,⟨Z1131,Z4666,Z1131,Z1131⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5517 u56 56) u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2628,(R Z6194 u74 74),Z2628,Z2628⟩⟩,⟨⟨(R u14 Z264 14),Z3847,(R (R Z7338 u24 24) u75 75),(R u14 Z264 14)⟩,⟨(R u93 Z1299 93),Z4836,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5660 u124 124),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u49 Z2908 49),Z6436,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 Z478 14),Z4229,Z7625,(R u14 Z478 14)⟩,⟨(R u93 Z1498 93),Z5240,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2300 45),(R (R Z5785 u56 56) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6662,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z936,Z4494,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5379 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),(R Z5992 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3341,(R (R Z6824 u24 24) u68 68),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R (R Z7117 u24 24) u64 64),(R u1 Z45 1)⟩,⟨Z1148,(R (R Z4696 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1945,Z5567,Z1945,Z1945⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6248 u24 24) u75 75),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z299 u78 78),Z3879,(R (R Z7394 u64 64) u75 75),(R Z299 u78 78)⟩,⟨Z1360,(R Z4865 u124 124),Z1360,Z1360⟩,⟨Z2136,(R (R Z5703 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2964,(R Z6478 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4275,(R Z7661 u24 24),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),(R Z5815 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3198,Z6694,Z3198,Z3198⟩⟩,⟨⟨Z984,Z4536,Z984,Z984⟩,⟨Z1758,Z5417,Z1758,Z1758⟩,⟨(R u113 Z2515 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3417,(R Z6860 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R (R Z7228 u24 24) u74 74),(R u65 Z127 65)⟩,⟨Z1193,(R Z4726 u124 124),Z1193,Z1193⟩,⟨Z1971,Z5602,Z1971,Z1971⟩,⟨(R Z2760 u56 56),(R Z6354 u24 24),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z349 u103 103),Z4002,(R (R Z7511 u24 24) u64 64),(R Z349 u103 103)⟩,⟨Z1404,(R (R (R Z4898 u56 56) u120 120) u124 124),Z1404,Z1404⟩,⟨(R u44 Z2196 44),Z5733,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2999,Z6554,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4354 u56 56) u120 120),Z7742,(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1583 93),Z5301,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2360 109),(R Z5854 u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3246,(R Z6740 u68 68),Z3246,Z3246⟩⟩,⟨⟨Z1022,(R (R Z4573 u56 56) u120 120),Z1022,Z1022⟩,⟨(R Z1817 u103 103),Z5458,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),Z6082,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,Z6898,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3774,(R Z7318 u75 75),(R u1 Z206 1)⟩,⟨Z1241,Z4803,Z1241,Z1241⟩,⟨(R u39 Z2001 39),(R Z5635 u124 124),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2802,Z6396,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z388 80),Z4043,(R Z7566 u64 64),(R u80 Z388 80)⟩,⟨(R u29 Z1477 29),Z5211,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2243 44),(R Z5750 u124 124),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3038,Z6596,Z3038,Z3038⟩⟩,⟨⟨Z898,Z4427,Z7810,Z898⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5341,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u109 Z2412 109),(R Z5954 u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6800 u68 68),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4607 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R Z5491 u124 124),Z1834,Z1834⟩,⟨(R u49 Z2586 49),Z6138,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3536,(R (R Z6981 u24 24) u64 64),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34058 ok34058)
