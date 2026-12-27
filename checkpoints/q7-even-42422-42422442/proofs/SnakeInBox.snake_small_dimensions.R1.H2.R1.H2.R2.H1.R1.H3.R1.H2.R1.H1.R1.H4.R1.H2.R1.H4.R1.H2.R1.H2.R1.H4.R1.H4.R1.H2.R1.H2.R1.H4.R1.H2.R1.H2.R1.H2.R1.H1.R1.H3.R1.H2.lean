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
private def s43007 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 9076734924254977064998) (lf 57349)) (node (lf 125906229469349) (lf 963877534318641198) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430052551) (lf 7822284270745919422504) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 76974940848136) (lf 15503777959) (lf 15503777959))) (node (node (lf 11208417415) (lf 3293515) (lf 1098992666072973368) (lf 11208417415)) (node (lf 15771984011) (lf 1080973874818842696) (lf 15771984011) (lf 15771984011)) (node (lf 14966907023) (lf 7822230230848925761582) (lf 14966907023) (lf 14966907023)) (node (lf 7584211047) (lf 9003056020057410568204) (lf 7584211047) (lf 7584211047))) (node (node (lf 96217938911371) (lf 3187075) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 7822203192758487072784) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 8265096208204882935862) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641074869) (lf 134150351650836) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12282224791) (lf 954849988058832926) (lf 12282224791) (lf 12282224791)) (node (lf 1548443) (lf 7822203200455068467230) (lf 1548443) (lf 1548443)) (node (lf 17248821457) (lf 140747891392526) (lf 17248821457) (lf 17248821457)) (node (lf 25636552814) (lf 747687704002871332) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 1335431) (lf 3375405) (lf 16375513144) (lf 1335431)) (node (lf 127005338443943) (lf 963869282075574307) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 6641611587432091074604) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 129751499767816) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490004103) (lf 3293529) (lf 1153030369411907652) (lf 13490004103)) (node (lf 130303739076749) (lf 1008923977362178134) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712329) (lf 9150449847353957941294) (lf 1712329) (lf 1712329)) (node (lf 62129856913489) (lf 7231871352502177021966) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250834952) (lf 756694357259911184) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1098981675319574676) (lf 7896026197850478526480) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348821) (lf 9150539929242110165056) (lf 53332287348821) (lf 53332287348821)) (node (lf 113038991888536552793096246) (lf 90170020102166) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1302683) (lf 783718705078321192) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 7896026205547059920926) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 1044925283906158628) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 891802890870915108) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 13959364688) (lf 2483200005)) (node (lf 57728185999399) (lf 1008906383028650038) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 9150395803058917769260) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 8560226073697495678984) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1140957195) (lf 3195235) (lf 1153049061244076102) (lf 1140957195)) (node (lf 96218744414351) (lf 6641539514444890226704) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178546321) (lf 7084369478396991160372) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818464107210014928) (lf 17181032462) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161207443) (lf 954852740864573456) (lf 14161207443) (lf 14161207443)) (node (lf 11437512781245968695318) (lf 8265096187314162008080) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 778323) (lf 8855401042256591503444) (lf 778323) (lf 778323)) (node (lf 66528440393817) (lf 107762206408726) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12819095695) (lf 878297596391964716) (lf 12819095695) (lf 12819095695)) (node (lf 21475369016) (lf 8265096195010743402526) (lf 21475369016) (lf 21475369016)) (node (lf 107598678076773038304034852) (lf 15570526312) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260681) (lf 9002902910864219226148) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 135255500439656) (lf 1543577607)) (node (lf 1044928033423917192) (lf 1008911876090232867) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906513093) (lf 8265042159511796252716) (lf 15906513093) (lf 15906513093)) (node (lf 132507057873069) (lf 82472767504396) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25839664226315) (lf 3342703) (lf 25839664226315) (lf 25839664226315)) (node (lf 7717969971) (lf 8855193839290336739344) (lf 7717969971) (lf 7717969971)) (node (lf 64327403610133) (lf 8265105214304626065460) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306159669) (lf 7231862348601457147924) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 117110136283269) (lf 1116999919636250640) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558569) (lf 8855193846986918133790) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101321431) (lf 891797947497889800) (lf 15101321431) (lf 15101321431)) (node (lf 141303956283625) (lf 8781541974282720559126) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 417827) (lf 1116987273641295907) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 7379481348182792060968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 1044942876092203076) (lf 7986864231) (lf 7986864231)) (node (lf 3277077) (lf 135251071254566) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286727) (lf 3260709) (lf 8781695105466144456742) (lf 286727)) (node (lf 8412526040113757855906) (lf 1008913530592428078) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118210990497927) (lf 7822320299542938452008) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642281) (lf 675614716802023432) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1122313) (lf 3260753) (lf 134148203937848) (lf 1122313)) (node (lf 59926403964965) (lf 963886879429279828) (lf 59926403964965) (lf 59926403964965)) (node (lf 122059750949006) (lf 9150395804158429397038) (lf 122059750949006) (lf 122059750949006)) (node (lf 13503521126143666995246) (lf 6124994650483552600078) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671480967) (lf 3383707) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337380) (lf 9150368766067990708240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038389123694614) (lf 8855401025763917086774) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9150688575524852891828) (lf 81369766494228) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14429905047) (lf 963877533244899358) (lf 14429905047) (lf 14429905047)) (node (lf 1466539) (lf 9150368773764572102686) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 747682760361295894) (lf 942181) (lf 942181)) (node (lf 17249018097) (lf 11006312484) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597579) (lf 3408175) (lf 114362363281476) (lf 1597579)) (node (lf 127005875364007) (lf 1008905279020490804) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 7822203208151649861676) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789388489) (lf 17180983304) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11342585993) (lf 3440987) (lf 1044942872669519940) (lf 11342585993)) (node (lf 1062952877763674252) (lf 1117010368419266646) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206729) (lf 8855337970971087274030) (lf 15101206729) (lf 15101206729)) (node (lf 1657386792662171728) (lf 8707610878401625505806) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 114908697059465) (lf 878297594512916496) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 7379562399781945344016) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 8855446067257749012544) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775440055) (lf 738672808166719510) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 156136825323532) (lf 864783498371137576) (lf 156136825323532) (lf 156136825323532)) (node (lf 1548461) (lf 7379562407478526738462) (lf 1548461) (lf 1548461)) (node (lf 1925283) (lf 882796796832153638) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 1098968476816965668) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3309881) (lf 134154378182736) (lf 10000343173)) (node (lf 57727112224777) (lf 1080971125167358006) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 7896026213243641315372) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742795) (lf 1071931485487562760) (lf 7315742795) (lf 7315742795))) (node (node (lf 3020005381) (lf 3539301) (lf 140751447720016) (lf 3020005381)) (node (lf 131403384938639) (lf 7822131135164449013776) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 7379562419573154644020) (lf 16309199059) (lf 16309199059)) (node (lf 1153054011731804368) (lf 1044913185855569934) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3556941843) (lf 963859940119330832) (lf 3556941843) (lf 3556941843)) (node (lf 105015642742935) (lf 8855401004873196158992) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728667) (lf 9150666041026793046100) (lf 1728667) (lf 1728667)) (node (lf 66528440164409) (lf 127553416003606) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1581215) (lf 864785690750451747) (lf 1581215) (lf 1581215)) (node (lf 1597507) (lf 8855401012569777553438) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 16510050422) (lf 15638241445) (lf 15638241445)) (node (lf 3244301) (lf 1107975676206186532) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 135255903092846) (lf 2617368583)) (node (lf 1400875) (lf 1080969474624847936) (lf 1400875) (lf 1400875)) (node (lf 15839396036) (lf 8265096202707324796972) (lf 15839396036) (lf 15839396036)) (node (lf 16175177957) (lf 738667310608580620) (lf 16175177957) (lf 16175177957))) (node (node (lf 25840603750411) (lf 3391859) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308936883) (lf 6715389541134645952528) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 9150666023434607001652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 112434528969722038816768052) (lf 9076536755975767752724) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 47830836371475) (lf 774706001822973982) (lf 47830836371475) (lf 47830836371475)) (node (lf 66524816023605) (lf 6715389548831227346974) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826975) (lf 140747891343368) (lf 1826975) (lf 1826975)) (node (lf 136905708437736) (lf 9076734915458884042774) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1466531) (lf 810743601377476654) (lf 1466531) (lf 1466531)) (node (lf 13490495621) (lf 6715425583125804515368) (lf 13490495621) (lf 13490495621)) (node (lf 7986798631) (lf 1044943975603830854) (lf 7986798631) (lf 7986798631)) (node (lf 3277079) (lf 91265371144230) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 1153055656166457382) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1116999921649516590) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 7896161319033439420456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820840) (lf 91268592222216) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9740061023700435124228) (lf 3424597) (lf 1108013059601662008) (lf 9740061023700435124228)) (node (lf 11068532865973856059428) (lf 1008922871206674499) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1712209) (lf 7896026214343152943150) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 738668407972724750) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 7822230214356251344912) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 7822320312737077985344) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 9002902902068126203924) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782210711) (lf 1008913529518686238) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 7822230222052832739358) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 891797948437413910) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 11006574628) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3277107) (lf 114362497499206) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1116999922052169780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 9150368781461153497132) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 882780299661443080) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454313395251101828) (lf 3375457) (lf 8560226107782356140102) (lf 7379454313395251101828)) (node (lf 25841409253391) (lf 1080987068958376032) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206673) (lf 8855392014166615818286) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363565) (lf 107761669537806) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 936828446616682632) (lf 819744752043212816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508519) (lf 8855301925681393827856) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526426865737) (lf 8265096218100487585864) (lf 66526426865737) (lf 66526426865737)) (node (lf 1117028513516142806) (lf 91269531746326) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1302559) (lf 963862690173468712) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 8855301933377975222302) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1044926383417786406) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8560172045895129923620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 15838576728) (lf 11074117765)) (node (lf 10920940896786378440712) (lf 900825483422752832) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128107132035209) (lf 7379562415175108132908) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857723322538) (lf 9003056017858387312648) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 11610988683) (lf 3228009) (lf 9076897076931306881104) (lf 11610988683)) (node (lf 1071961176664260750) (lf 9150296708473952649232) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 8855301945472603127860) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 6051207677487115059220) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704687637) (lf 1008895936393117712) (lf 5704687637) (lf 5704687637)) (node (lf 1107989974220161190) (lf 9150666003643397701648) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761941) (lf 9150666047623862812768) (lf 761941) (lf 761941)) (node (lf 66527500640313) (lf 17181098006) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1581201) (lf 900827139401121836) (lf 1581201) (lf 1581201)) (node (lf 680003) (lf 9150666011339979096094) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 114359611818040) (lf 16443547845) (lf 16443547845)) (node (lf 3326223) (lf 11140530214) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 17181884534) (lf 4765048839)) (node (lf 3154468875) (lf 1116998268757762112) (lf 3154468875) (lf 3154468875)) (node (lf 15839297676) (lf 8855401020266358947884) (lf 15839297676) (lf 15839297676)) (node (lf 16175177901) (lf 114358605185036) (lf 16175177901) (lf 16175177901))) (node (node (lf 9961448974183116652550) (lf 3252619) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8929043885775664726162) (lf 7895981161854204739600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134154714497220) (lf 8265006136212335362102) (lf 134154714497220) (lf 134154714497220)) (node (lf 16443662549) (lf 747678907909849108) (lf 16443662549) (lf 16443662549))) (node (node (lf 10256777031044682629126) (lf 810734798842003486) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11511308769138242404392) (lf 7895981169550786134046) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12986944728738600517712) (lf 936833944040112140) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248985277) (lf 1098960780235833366) (lf 17248985277) (lf 17248985277))) (node (node (lf 55528894341157) (lf 819750800632234030) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 8264952085320225423400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 1098992668690514000) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 140748628885542) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 720952) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 864790088998453300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 9150548923247225389096) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205353373736) (lf 108860778528776) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9740205152083120300038) (lf 3490135) (lf 140753998102584) (lf 9740205152083120300038)) (node (lf 95119232770189) (lf 1117009266760155220) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192721) (lf 7822284274044454305838) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080995317913796782) (lf 9002749776382260445198) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 44531361882121) (lf 123156241842243) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460773) (lf 9150395787665754980368) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568553951382) (lf 9150485886046581620800) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986896951) (lf 1098959680724205588) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659209) (lf 1116979577060089886) (lf 10134659209) (lf 10134659209)) (node (lf 4094074925) (lf 9150395795362336374814) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 140747891458070) (lf 1876163) (lf 1876163)) (node (lf 141303956119745) (lf 134151425392676) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4630585349) (lf 3506485) (lf 130855172161606) (lf 4630585349)) (node (lf 31338833174565) (lf 900819991971561526) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 7822230229749414133804) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 891787498916200456) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9597722763) (lf 3490145) (lf 1098987168514900038) (lf 9597722763)) (node (lf 1360112928808026126) (lf 1117024662070427760) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 14027399313) (lf 9150548926545760272430) (lf 14027399313) (lf 14027399313)) (node (lf 141303419347177) (lf 127552879132686) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 900799095143424016) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258007) (lf 8265042144118633463824) (lf 65424633258007) (lf 65424633258007)) (node (lf 12691900407449987498056) (lf 9150548940839411433544) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1117028512710705334) (lf 747680007421476886) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 157236471259150) (lf 1008913530189774888) (lf 157236471259150) (lf 157236471259150)) (node (lf 175926223011896) (lf 8265042151815214858270) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693605) (lf 13154607172) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 1153029267752779812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 2097240) (lf 13221798021)) (node (lf 128104447402121) (lf 954868679756505152) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044945627757707400) (lf 8855301941074556616748) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639371844329750572) (lf 78074720927756) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 11610988677) (lf 3178861) (lf 140753058463832) (lf 11610988677)) (node (lf 3691421747) (lf 7379454313390888255504) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 9150485879449511854132) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 9002686729286012026900) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283283) (lf 1080971122617221136) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 7379454321087469649950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338079) (lf 747682759421771784) (lf 6510338079) (lf 6510338079)) (node (lf 13872496543862660726840) (lf 7674737329858134196246) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1335331) (lf 1008900885470511148) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 7822194198753371848744) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 17181139000) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 11140792358) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 1044943972181000248) (lf 13355786375)) (node (lf 11611234443) (lf 963880284506996808) (lf 11611234443) (lf 11611234443)) (node (lf 16040845521) (lf 9150666019036560490540) (lf 16040845521) (lf 16040845521)) (node (lf 15906676909) (lf 134149814779916) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956871) (lf 3375481) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864371) (lf 6641611572038928285712) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 7896107283534492270646) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 108861583835156) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671546515) (lf 864780749256523806) (lf 10671546515) (lf 10671546515)) (node (lf 172627352502314) (lf 6641611579735509680158) (lf 172627352502314) (lf 172627352502314)) (node (lf 1585320401457315920) (lf 85221681070094) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17181868220) (lf 91270471270436) (lf 17181868220) (lf 17181868220))) (node (node (lf 99517413531813) (lf 900815593925050414) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664485213765386246) (lf 7822239234749645635624) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 130852286480472) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 8560181054193896308774) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 1044926379995103270) (lf 155653)) (node (lf 99517413499013) (lf 1008901980485435427) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 8265006128515753967656) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 78074452492296) (lf 1908841) (lf 1908841))) (node (node (lf 13355901063) (lf 3342667) (lf 140751447654456) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 1117002669690388552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040648847) (lf 7896017207143898185774) (lf 16040648847) (lf 16040648847)) (node (lf 7584210991) (lf 6051198666989325418510) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671480971) (lf 3219847) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 7895990169053459496976) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 8855392018564662329398) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547861) (lf 135249863294996) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429708439) (lf 954870333990141982) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 7895990176750040891422) (lf 1564851) (lf 1564851)) (node (lf 140752589668560) (lf 747682760227078164) (lf 140752589668560) (lf 140752589668560)) (node (lf 25636552798) (lf 8560036937906308562980) (lf 25636552798) (lf 25636552798)))) (node (node (node (lf 1597575) (lf 3391789) (lf 16509747256) (lf 1597575)) (node (lf 100616656707719) (lf 963869282075697204) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745223) (lf 6715398563727063498796) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835915945) (lf 130851011411976) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92918464454789) (lf 3342681) (lf 936856480538820676) (lf 92918464454789)) (node (lf 846771849111306380) (lf 1080981571400237142) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843409) (lf 7822320302841473335342) (lf 1843409) (lf 1843409)) (node (lf 62129722695761) (lf 7674593210272011567118) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 878294295977984016) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098977826827436180) (lf 8264961079325340647440) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106603593) (lf 8265105220901695832128) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775538391) (lf 738672806019235862) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1269907) (lf 878297596123529256) (lf 1269907) (lf 1269907)) (node (lf 1581245) (lf 8264961087021922041886) (lf 1581245) (lf 1581245)) (node (lf 1892515) (lf 140748495478820) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 90165859516452) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 127557308317776) (lf 4630683653)) (node (lf 57727112241161) (lf 1008906378532118582) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 7084369473998944649260) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579047833768) (lf 9002947931467330224136) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3020005387) (lf 3260771) (lf 1044949469739286608) (lf 3020005387)) (node (lf 131403384971431) (lf 6715326490739862650896) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 7379517383576880857140) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 78071231610894) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161436819) (lf 954842291477438480) (lf 14161436819) (lf 14161436819)) (node (lf 11437512780695877238806) (lf 8855391997673941401616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154291384394) (lf 9150548947436481200212) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 66528440393785) (lf 108861718052886) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14966841503) (lf 810742501865848876) (lf 14966841503) (lf 14966841503)) (node (lf 17248559295) (lf 8855392005370522796062) (lf 17248559295) (lf 17248559295)) (node (lf 15906709733) (lf 15838961772) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 1044925280483475492) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 130857722298476) (lf 2617319431)) (node (lf 1044928033423917192) (lf 1008911880586788928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027366541) (lf 8855337969871575646252) (lf 14027366541) (lf 14027366541)) (node (lf 1941739) (lf 6125057699778824273932) (lf 1941739) (lf 1941739))) (node (node (lf 17043571204103) (lf 3375473) (lf 17043571204103) (lf 17043571204103)) (node (lf 92487031301390908245950482) (lf 9150341744470226436112) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 8855401024664405458996) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306044981) (lf 7305649324896429572116) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 954862087049461892) (lf 756694358199435294) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023607) (lf 9150341752166807830558) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 936833943771676680) (lf 1843423) (lf 1843423)) (node (lf 1153058410315284712) (lf 9076689879462610255894) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1351843) (lf 1116987276527599660) (lf 1351843) (lf 1351843)) (node (lf 11953940565910645915652) (lf 7822203205952626606120) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927751) (lf 140750642962500) (lf 7449927751) (lf 7449927751)) (node (lf 3162391) (lf 17181229094) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 9003056034351061729318) (lf 548871)) (node (lf 8412490009117514285188) (lf 1080971124630487086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503909063) (lf 7896107275837910876200) (lf 15503909063) (lf 15503909063)) (node (lf 62129453998121) (lf 1153003977105915912) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 22541129293831) (lf 3293521) (lf 135247849783352) (lf 22541129293831)) (node (lf 59926403964941) (lf 963886874261880899) (lf 59926403964941) (lf 59926403964941)) (node (lf 130855843971214) (lf 7084369475098456277038) (lf 130855843971214) (lf 130855843971214)) (node (lf 16175194347) (lf 82472901722126) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3408255) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 6715425569931664982032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 8855446061760190873654) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 1044916484390191124) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 1008893184392323102) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466523) (lf 6715425577628246376478) (lf 1466523) (lf 1466523)) (node (lf 827427) (lf 10403102742) (lf 827427) (lf 827427)) (node (lf 17249018081) (lf 107763145932836) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335443) (lf 3457327) (lf 13154058308) (lf 1335443)) (node (lf 127005338427527) (lf 1008913530995081268) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874309) (lf 7895990184446622285868) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 1098953083654176776) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13490069641) (lf 3490139) (lf 140750642413636) (lf 13490069641)) (node (lf 8707709974640019669132) (lf 1080987063388209187) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948553) (lf 9150485876150976970798) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792662138960) (lf 8781397854696597929998) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731940489) (lf 810737552788455440) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796951) (lf 7822284257551779889168) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526426882121) (lf 9150593972437638709312) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775308983) (lf 8560027923010472411158) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 156136825651220) (lf 900812295390167080) (lf 156136825651220) (lf 156136825651220)) (node (lf 12953575607) (lf 7822284265248361283614) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 891803996086911014) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 1107975676205924388) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 135253889826896) (lf 11074084997)) (node (lf 57728185999369) (lf 1116992774085738550) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 8264961094718503436332) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960523) (lf 1098953083654438920) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887652990688889487364) (lf 3424615) (lf 9003056057440805912656) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 7895918111459421437968) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 7822284277342989189172) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011597586640) (lf 1098956382189322254) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5704425491) (lf 963849490866397200) (lf 5704425491) (lf 5704425491)) (node (lf 135802505322663) (lf 9150548910053085855760) (lf 135802505322663) (lf 135802505322663)) (node (lf 14899888282) (lf 8855446079352376918102) (lf 14899888282) (lf 14899888282)) (node (lf 66528306077785) (lf 129752439291926) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1843359) (lf 864785697394393132) (lf 1843359) (lf 1843359)) (node (lf 565315) (lf 9150548917749667250206) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 2097307) (lf 16443613413) (lf 16443613413)) (node (lf 3162383) (lf 9003056033251550101540) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 17181818990) (lf 4764852231)) (node (lf 3154485291) (lf 1080969471201927232) (lf 3154485291) (lf 3154485291)) (node (lf 13960249484) (lf 8855392013067104190508) (lf 13960249484) (lf 13960249484)) (node (lf 16175177957) (lf 8560027917512914272268) (lf 16175177957) (lf 16175177957))) (node (node (lf 25840603750407) (lf 3424627) (lf 25840603750407) (lf 25840603750407)) (node (lf 12282388627) (lf 7084324422609508073488) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 7379562420672666271798) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114419) (lf 91269397528596) (lf 16712114419) (lf 16712114419))) (node (node (lf 30238650327047) (lf 783715955963707422) (lf 30238650327047) (lf 30238650327047)) (node (lf 66524279119913) (lf 7084324430306089467934) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843297) (lf 698136016963354636) (lf 1843297) (lf 1843297)) (node (lf 140754200477928) (lf 1153035863883120662) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1351717) (lf 810743594935025710) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 7084360464600666636328) (lf 15369674949) (lf 15369674949)) (node (lf 6912794663) (lf 140750777180230) (lf 6912794663) (lf 6912794663)) (node (lf 3326231) (lf 1044926379994841126) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 13153894456) (lf 1106053)) (node (lf 30239724216359) (lf 819754099167117364) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 8265096200508301541416) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 1153012773199069192) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9740205138888510980100) (lf 3539285) (lf 140753058463800) (lf 9740205138888510980100)) (node (lf 11068532857727317475340) (lf 1008922877850550356) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62128917192777) (lf 8264961095818015064110) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 7305649321597894688782) (lf 16175194287) (lf 16175194287))) (node (node (lf 9346855575561) (lf 3539327) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 7896017190651223769104) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 7896107289032050409536) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 8560226080294565445652) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145159) (lf 1080950779504255006) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 7896017198347805163550) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 936833944711200790) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 127554355527716) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3375413) (lf 13288276038) (lf 872488965)) (node (lf 8486322021408760414342) (lf 864791188308672547) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 6715425585324827770924) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 8560172030501967134728) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1138699) (lf 3408225) (lf 8781587036667273412678) (lf 1138699)) (node (lf 61026049810471) (lf 1117015863829921888) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948497) (lf 9150539919346505515054) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363561) (lf 108861181181966) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1204243) (lf 878301992559493136) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 9150449830861283524624) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526963769417) (lf 8855392028460266979400) (lf 66526963769417) (lf 66526963769417)) (node (lf 1117028513516142774) (lf 747680005273993238) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 157232243326990) (lf 963877533915988008) (lf 157232243326990) (lf 157232243326990)) (node (lf 12819292319) (lf 9150449838557864919070) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1107976778201088038) (lf 7852597349) (lf 7852597349)) (node (lf 3449251) (lf 8781532974780047196196) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 15972810840) (lf 13221601413)) (node (lf 10920940896786378424328) (lf 900827140743299136) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1044949476249747652) (lf 7822284272944942678060) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 1153049057083326472) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 3260777) (lf 1153055658985029712) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 6346436645261274316816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 9150449850652492824628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 6124994653782087483412) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645083369476) (lf 1008885487811190800) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107989974220161174) (lf 6346436652957855711262) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 698134917183275016) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164312) (lf 891795194289520662) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1843345) (lf 954857684640038947) (lf 1843345) (lf 1843345)) (node (lf 1614019) (lf 6641602578033813061672) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 10402594872) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 107763280150566) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 891820483057057848) (lf 9597689991)) (node (lf 7181033515) (lf 954873083104755784) (lf 7181033515) (lf 7181033515)) (node (lf 14966988999) (lf 9150548925446248644652) (lf 14966988999) (lf 14966988999)) (node (lf 16175177901) (lf 9395961868) (lf 16175177901) (lf 16175177901))) (node (node (lf 96216999387275) (lf 3277175) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 8264916043329066860560) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 8855301946572114755638) (lf 117112082825364) (lf 117112082825364)) (node (lf 16443662517) (lf 8560036929110215540756) (lf 16443662517) (lf 16443662517))) (node (node (lf 10256777044239291965458) (lf 878300893987373086) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 499763) (lf 8264916051025648255006) (lf 499763) (lf 499763)) (node (lf 12986944728738600517712) (lf 140747891376140) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248919741) (lf 140747555405846) (lf 17248919741) (lf 17248919741))) (node (node (lf 55528357404677) (lf 864786790262095907) (lf 55528357404677) (lf 55528357404677)) (node (lf 1630279) (lf 8855247895680004816936) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1107999867945271376) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 1153029267886997542) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 15570108472) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 900818886352863267) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 8855446054063609479208) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 114358336749576) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9740205152083120300036) (lf 3178841) (lf 7674737355146901635140) (lf 9740205152083120300036)) (node (lf 130303739125925) (lf 1117009263874179139) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513271053890756680) (lf 7896071250339426730030) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1974385) (lf 9076536752677232869390) (lf 1974385) (lf 1974385))) (node (node (lf 1224988445433233416) (lf 734173610343907344) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702322458773) (lf 7084369458605781860368) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 7896161332227578953792) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798679) (lf 9003056024455457079316) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237129) (lf 1116999920575774750) (lf 1237129) (lf 1237129)) (node (lf 499765) (lf 7084369466302363254814) (lf 499765) (lf 499765)) (node (lf 1876131) (lf 747687708499165220) (lf 1876131) (lf 1876131)) (node (lf 141303419248833) (lf 135250937036836) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 134153707094086) (lf 1409392645)) (node (lf 22542605918217) (lf 963870386754863158) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 7896017206044386557996) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150666052579048063176) (lf 8560181037701221892104) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3514795) (lf 140750776631366) (lf 11476787339)) (node (lf 1360147563759878182) (lf 6198817656675055681552) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 16175079633) (lf 8855446057362144362542) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856721) (lf 129751902421006) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 900809545336029200) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 8855337954478412857360) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900407449987481672) (lf 9150593976835685220424) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1112522164304265398) (lf 8560036930209727168534) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10671546511) (lf 1080956280485314600) (lf 10671546511) (lf 10671546511)) (node (lf 175926223011896) (lf 8855337962174994251806) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852564549) (lf 13288824902) (lf 7852564549) (lf 7852564549)) (node (lf 3383707) (lf 891802892078989348) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 129757942218856) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 963875879145439267) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249747592) (lf 9150449846254446313516) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1639371844329701420) (lf 6051198665889813790732) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 774698310208405636) (lf 3195245) (lf 1108019656671527000) (lf 774698310208405636)) (node (lf 3557187603) (lf 7822176171160722800656) (lf 3557187603) (lf 3557187603)) (node (lf 64327135158341) (lf 8265096207105371308084) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 6125057704176870785044) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925125) (lf 1116971880478433296) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558581) (lf 7822176178857304195102) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 10402988040) (lf 778327) (lf 778327)) (node (lf 141303956300021) (lf 891795195497594902) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 303139) (lf 1008900880973979692) (lf 303139) (lf 303139)) (node (lf 55531042021381) (lf 7895981175048344272936) (lf 55531042021381) (lf 55531042021381)) (node (lf 7986815079) (lf 891820488761327684) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 127554489745446) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 1098987168514752568) (lf 10134610055)) (node (lf 15772000427) (lf 1008916278633300040) (lf 15772000427) (lf 15772000427)) (node (lf 14966988943) (lf 6715425586424339398702) (lf 14966988943) (lf 14966988943)) (node (lf 1941677) (lf 17181016076) (lf 1941677) (lf 1941677))) (node (node (lf 96217938927759) (lf 3424633) (lf 96217938927759) (lf 96217938927759)) (node (lf 29140480991253) (lf 6715398548333900709904) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 8265042165009354391606) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712114357) (lf 114359142055956) (lf 16712114357) (lf 16712114357))) (node (node (lf 12282159251) (lf 864777994370547742) (lf 12282159251) (lf 12282159251)) (node (lf 1564861) (lf 6715398556030482104350) (lf 1564861) (lf 1564861)) (node (lf 1585320401323098192) (lf 936833944174329870) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17181802684) (lf 747687701855387684) (lf 17181802684) (lf 17181802684))) (node (node (lf 95119098552453) (lf 954858789453594670) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736542807803314182) (lf 8264961092519480180776) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 135250333057112) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 1153030367398641702) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 1062940778773020710) (lf 90119)) (node (lf 125906229502117) (lf 1008901984982138926) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 8855301938875533361192) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642343) (lf 81372987424776) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13356032135) (lf 3178833) (lf 127550328864824) (lf 13356032135)) (node (lf 1417261) (lf 1117002671837872200) (lf 1417261) (lf 1417261)) (node (lf 16040845455) (lf 8264952088618760306734) (lf 16040845455) (lf 16040845455)) (node (lf 7449960495) (lf 81373390077966) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 8264925050528321617936) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 9150539923744552026166) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547829) (lf 17181081620) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282159239) (lf 963859941058854942) (lf 12282159239) (lf 12282159239)) (node (lf 1564843) (lf 8264925058224903012382) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 10403086356) (lf 843877) (lf 843877)) (node (lf 25636487262) (lf 9002758795676143108132) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 1204363) (lf 3457325) (lf 2097208) (lf 1204363)) (node (lf 127005875314855) (lf 1008905279020367907) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964745) (lf 7084333445201925619756) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608430249) (lf 134149546344456) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11342520453) (lf 3359067) (lf 8560226106682844512324) (lf 11342520453)) (node (lf 1062952877763674276) (lf 1117010363385823267) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1974481) (lf 7896107279136445759534) (lf 1974481) (lf 1974481)) (node (lf 13577312605488510992464) (lf 747675609374965774) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 774708755769425936) (lf 9731956877) (lf 9731956877)) (node (lf 1098981675319459988) (lf 8855256889685120040976) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 66526426882133) (lf 8855401031261475225664) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775538359) (lf 7231862349700968775702) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1269899) (lf 819747502097350696) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 8855256897381701435422) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 11141341222) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 1044925280483213348) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3227961) (lf 129756331606096) (lf 4630814725)) (node (lf 31338833158153) (lf 1008913531129298998) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 7379517379178834346028) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052578913616040) (lf 1153035862943596552) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1140957189) (lf 3309923) (lf 1098992666073038928) (lf 1140957189)) (node (lf 105015105872015) (lf 7084261372214724771856) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 8264961099116549947444) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 1098956382189060110) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7748434236364146507923) (lf 954870333050617872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 9150539902853831098384) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 8855446078252865290324) (lf 1827027) (lf 1827027)) (node (lf 66528440295513) (lf 114359276273686) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8191210140077751713934) (lf 810742495423397932) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559293) (lf 9150539910550412492830) (lf 17248559293) (lf 17248559293)) (node (lf 16443580645) (lf 15973179502) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 1071946878650351652) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 135255768875116) (lf 4764803079)) (node (lf 127554691580040) (lf 1008911876090257472) (lf 127554691580040) (lf 127554691580040)) (node (lf 15906513037) (lf 9150485875051465343020) (lf 15906513037) (lf 15906513037)) (node (lf 15906726061) (lf 90169349013516) (lf 15906726061) (lf 15906726061))) (node (node (lf 25839664226311) (lf 3457393) (lf 25839664226311) (lf 25839664226311)) (node (lf 12282405043) (lf 6420241635954756255760) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 8855446060660679245876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305913909) (lf 738671708655091732) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 878294296917508126) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 6420241643651337650206) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 85221278679048) (lf 1827031) (lf 1827031)) (node (lf 1153058410315284712) (lf 936831191771381782) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1368227) (lf 1116999921515298860) (lf 1368227) (lf 1368227)) (node (lf 14295834821) (lf 8264925063722461151272) (lf 14295834821) (lf 14295834821)) (node (lf 7449927719) (lf 936857584546742342) (lf 7449927719) (lf 7449927719)) (node (lf 3211543) (lf 891803990382542886) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548875) (lf 3326245) (lf 1153049059096592422) (lf 548875)) (node (lf 8412526037914533249156) (lf 1116988373152940067) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430036103) (lf 8265042157312772997160) (lf 14430036103) (lf 14430036103)) (node (lf 66527500509225) (lf 90169080578056) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 40133315338247) (lf 3375445) (lf 17180590136) (lf 40133315338247)) (node (lf 59926403915789) (lf 963886881576763476) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783577230) (lf 7379517380278345973806) (lf 130856783577230) (lf 130856783577230)) (node (lf 132507192090799) (lf 6125057700878335901710) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745353871) (lf 3441023) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025196665124454420) (lf 7084360451406527102992) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 9150593966940080570422) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147507) (lf 891794095985967124) (lf 8121147507) (lf 8121147507))) (node (node (lf 118209782145171) (lf 1008895937332641822) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 7084360459103108497438) (lf 1400987) (lf 1400987)) (node (lf 942183) (lf 85222217941014) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 108862657576996) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597587) (lf 3506479) (lf 127556503011396) (lf 1597587)) (node (lf 6715398561535624495238) (lf 1080962877555081268) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 8264925065921484406828) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 7305793433487435923464) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 110512261177481) (lf 3539291) (lf 1153049061109858372) (lf 110512261177481)) (node (lf 1062952877763625100) (lf 1080987066810892384) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027399313) (lf 7896161322331974303790) (lf 14027399313) (lf 14027399313)) (node (lf 1657386792527921232) (lf 9076545759876487626766) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 114908697043081) (lf 810727102260609040) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424767508531) (lf 7896071233846752313360) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287332425) (lf 9150666030031676768320) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805995245751) (lf 8707601875600417259542) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 156136825651212) (lf 900827139132686376) (lf 156136825651212) (lf 156136825651212)) (node (lf 12953575599) (lf 7896071241543333707806) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 936839992360697894) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 7305793448880598712356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 17181573200) (lf 13221568645)) (node (lf 10920724715757726105608) (lf 1116999922186387510) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912455598217) (lf 8855256905078282829868) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1107960283043397640) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 3178857) (lf 9076843033735778336848) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 8264852992934283558928) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 7896071253637961613364) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 1107963581578280974) (lf 7986913395) (lf 7986913395))) (node (node (lf 3556941829) (lf 963877532305375248) (lf 3556941829) (lf 3556941829)) (node (lf 135801968320663) (lf 8855446040869469945872) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 9150593984532266614870) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 130851950936086) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12953313425) (lf 864785690951942188) (lf 12953313425) (lf 12953313425)) (node (lf 581699) (lf 8855446048566051340318) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 107762541953080) (lf 15906676933) (lf 15906676933)) (node (lf 3211535) (lf 9076843009546522525732) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 135256305746036) (lf 2617434119)) (node (lf 3020251147) (lf 1116998268757737507) (lf 3020251147) (lf 3020251147)) (node (lf 129756332327052) (lf 9150539918246993887276) (lf 129756332327052) (lf 129756332327052)) (node (lf 132507057823917) (lf 91268860657676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81604190059559036492267526) (lf 3178869) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308953267) (lf 7379472327789397770256) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 7822284278442500816950) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641320661) (lf 7305658332095684329492) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 47832447049751) (lf 878297595452440606) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023593) (lf 7379472335485979164702) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332690018385) (lf 10403020812) (lf 53332690018385) (lf 53332690018385)) (node (lf 140754200461544) (lf 1044917583902081046) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 29140078370853) (lf 878300895061114926) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295801989) (lf 7379508369780556333096) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118569510) (lf 114359611883600) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375389) (lf 1062940778772758566) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 13288128568) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 864790088797028387) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 8855392010868080934952) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 9127264264) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 1099008059235991608) (lf 79791760605864921497911300)) (node (lf 11068532865973856059404) (lf 1080980466318344227) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53331750363153) (lf 9150404811357684154414) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943791) (lf 738668410120208398) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898509) (lf 116561319460899) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 8264952072126085890064) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951430) (lf 8265042170506912530496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440148023) (lf 9076734914359372414996) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7896026205551422750854) (lf 1080971123556745246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 8264952079822667284510) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 85222218203158) (lf 1925349) (lf 1925349)) (node (lf 141303956250849) (lf 129753378816036) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 127556637229126) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 864791194952532022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 7084360466799689891884) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803241) (lf 1153029265873731592) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1006739467) (lf 3440993) (lf 1153035867104346182) (lf 1006739467)) (node (lf 61026049810447) (lf 1117015860944044099) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101206729) (lf 8265105211006091182126) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074449) (lf 114358739402766) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1543675923) (lf 864780748316999696) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 7822320286348798918672) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210438565960) (lf 8265105225299742343240) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1117028513516011702) (lf 7305658333195195957270) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1288081172555022350) (lf 1008898686447255592) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819226783) (lf 7822320294045380313118) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 140748629696550) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 9002893903664964468772) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 16375513176) (lf 11074183301)) (node (lf 92919941079177) (lf 954868679756480547) (lf 92919941079177) (lf 92919941079177)) (node (lf 936859236700815496) (lf 7896071249239915102252) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129722662957) (lf 1153055654153191432) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731940485) (lf 3309929) (lf 1099005860212703320) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 6420223621556246741008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 8265042163909842763828) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 82473304375316) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925139) (lf 1008913528579162128) (lf 12147925139) (lf 12147925139)) (node (lf 1107986125593821334) (lf 6420223629252828135454) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338135) (lf 698136016694919176) (lf 6510338135) (lf 6510338135)) (node (lf 13872496543863466164280) (lf 82469278122006) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1843393) (lf 954857689941966892) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 6715389554328785485864) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 127553751547960) (lf 15369543845) (lf 15369543845)) (node (lf 3408145) (lf 108862791794726) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 936857579513495608) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 954873085252239432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730823) (lf 8855446056262632734764) (lf 16040730823) (lf 16040730823)) (node (lf 1941733) (lf 127552744914956) (lf 1941733) (lf 1941733))) (node (node (lf 9731956875) (lf 3309943) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579237) (lf 8855211853688846254096) (lf 31339638579237) (lf 31339638579237)) (node (lf 134154714497172) (lf 9150449851752004452406) (lf 134154714497172) (lf 134154714497172)) (node (lf 134706483601589) (lf 9932570644) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256777044238822162438) (lf 819744752982736926) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499755) (lf 8855211861385427648542) (lf 499755) (lf 499755)) (node (lf 1585320401457348696) (lf 747682759824424974) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17181868268) (lf 9003056025554968707094) (lf 17181868268) (lf 17181868268))) (node (node (lf 88255274378863047984037892) (lf 864786796906020910) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 9150395800859894513704) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257831) (lf 140751448268880) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 7674737338654227218470) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 15838576696) (lf 1138823)) (node (lf 100617059377319) (lf 900818892459933748) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852103) (lf 9150593959243499175976) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789404873) (lf 9127526408) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731907719) (lf 3211609) (lf 891820484265033796) (lf 9731907719)) (node (lf 103915460010125) (lf 1008923975214694486) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513262256791027728) (lf 8265006131814288850990) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 62129856946281) (lf 91268994875406) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851340) (lf 711647910458277904) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 846776247694688404) (lf 7379517363785671557136) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108007568553853078) (lf 8265096213702441074752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798647) (lf 1153055654958497812) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220745) (lf 774711505823563816) (lf 1220745) (lf 1220745)) (node (lf 499757) (lf 7379517371482252951582) (lf 499757) (lf 499757)) (node (lf 1925351) (lf 11007123492) (lf 1925351) (lf 1925351)) (node (lf 1157561459784024256) (lf 17181212708) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 135253218738246) (lf 2483134469)) (node (lf 57727112241189) (lf 963870381587324982) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 8264952087519248678956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063144) (lf 1153030365385375752) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 765696608578928779) (lf 3539297) (lf 9003056051943247773766) (lf 765696608578928779)) (node (lf 1360147563759878158) (lf 6346391609265000529936) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16174948497) (lf 9150593962542034059310) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347153) (lf 130851414065166) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14161191059) (lf 900799095143686160) (lf 14161191059) (lf 14161191059)) (node (lf 11437233557518980268054) (lf 9150485859658302554128) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 778333) (lf 9150666034429723279432) (lf 778333) (lf 778333)) (node (lf 2039929) (lf 8707610882799672016918) (lf 2039929) (lf 2039929))) (node (node (lf 12819095703) (lf 1116985077504344104) (lf 12819095703) (lf 12819095703)) (node (lf 175926223011896) (lf 9150485867354883948574) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852564517) (lf 13959913552) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 8560181053094384680996) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3473729) (lf 130857453863016) (lf 1105927)) (node (lf 92919873962120) (lf 963875884313002048) (lf 92919873962120) (lf 92919873962120)) (node (lf 1044949476249731208) (lf 7822320301741961707564) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175177963) (lf 81373255860236) (lf 16175177963) (lf 16175177963))) (node (node (lf 1171471) (lf 3285391) (lf 140753863868504) (lf 1171471)) (node (lf 7717953587) (lf 7895963147455695224848) (lf 7717953587) (lf 7717953587)) (node (lf 64327403610181) (lf 8855392017465150701620) (lf 64327403610181) (lf 64327403610181)) (node (lf 1108019665060905138) (lf 90169885884436) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 14295408773) (lf 1116982327450206224) (lf 14295408773) (lf 14295408773)) (node (lf 31339772813353) (lf 7895963155152276619294) (lf 31339772813353) (lf 31339772813353)) (node (lf 6376054815) (lf 85221278416904) (lf 6376054815) (lf 6376054815)) (node (lf 136905775554793) (lf 8560181045397803286550) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 319523) (lf 1008913530458210348) (lf 319523) (lf 319523)) (node (lf 11953868501719538221060) (lf 8264916056523206393896) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7047274567) (lf 936856485035114564) (lf 7047274567) (lf 7047274567)) (node (lf 3195157) (lf 130853024677926) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 114355115524152) (lf 11208351879)) (node (lf 11745452171) (lf 1008916274136809539) (lf 11745452171) (lf 11745452171)) (node (lf 16040730767) (lf 7084360467899201519662) (lf 16040730767) (lf 16040730767)) (node (lf 1957999) (lf 1044912086343942156) (lf 1957999) (lf 1957999))) (node (node (lf 10671497359) (lf 3449251) (lf 10671497359) (lf 10671497359)) (node (lf 64324987412517) (lf 7084333429808762830864) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 8855337975369133785142) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641205973) (lf 9932832788) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642899) (lf 900806791725080606) (lf 14429642899) (lf 14429642899)) (node (lf 1548467) (lf 7084333437505344225310) (lf 1548467) (lf 1548467)) (node (lf 15101321425) (lf 85221681332238) (lf 15101321425) (lf 15101321425)) (node (lf 16376496316) (lf 7231871364596804927524) (lf 16376496316) (lf 16376496316))) (node (node (lf 125905692598437) (lf 954870335063883822) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 8855256902879259574312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 17181139032) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 936839987864404006) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 140748629147686) (lf 155655)) (node (lf 6641602578041397330052) (lf 1008901980485607470) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 9150449844055423057960) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 666607517547266056) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7305658333200028598407) (lf 3244369) (lf 130849266401336) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 963886874261880867) (lf 24741897609229) (lf 24741897609229)) (node (lf 130856783577286) (lf 8855247898978539700270) (lf 130856783577286) (lf 130856783577286)) (node (lf 7449927727) (lf 6051207674188580175886) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938911367) (lf 3359103) (lf 96217938911367) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 8855220860888101011472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 8265105215404137693238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443416757) (lf 891794094777892884) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642887) (lf 963857187447791646) (lf 14429642887) (lf 14429642887)) (node (lf 1564827) (lf 8855220868584682405918) (lf 1564827) (lf 1564827)) (node (lf 876645) (lf 85222083723284) (lf 876645) (lf 876645)) (node (lf 210014640652382) (lf 1153012775078117412) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1335435) (lf 3359023) (lf 108864805060676) (lf 1335435)) (node (lf 100617059360903) (lf 1008905283517022260) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 7379481350381815316524) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 135249057988616) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13490004101) (lf 3391835) (lf 1153035866970128452) (lf 13490004101)) (node (lf 1062944631225090188) (lf 1117010363385823299) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712273) (lf 8265042160611307880494) (lf 1712273) (lf 1712273)) (node (lf 1657386792662171752) (lf 8560036925811680657422) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956873) (lf 783715955024183312) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 9150404794865009737744) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 9150548936441364922432) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775440087) (lf 7305649325995941199894) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 156134677839884) (lf 864783491727163427) (lf 156134677839884) (lf 156134677839884)) (node (lf 1548469) (lf 9150404802561591132190) (lf 1548469) (lf 1548469)) (node (lf 1925315) (lf 91269867438118) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 1062939679261130788) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 130855843250256) (lf 9463472261)) (node (lf 57728185999397) (lf 1080963977066709046) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 7822239236948668891180) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 1044909887320686600) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020038157) (lf 3342691) (lf 1107999865461997648) (lf 3020038157)) (node (lf 131404458746023) (lf 7379409277394614468624) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 8855256909476329340980) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837136) (lf 1107963581578018830) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1220629) (lf 963849490866135056) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 8265105194513416765456) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 9150593983432754987092) (lf 1826971) (lf 1826971)) (node (lf 66528440295481) (lf 10067050518) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1302673) (lf 819749701120606252) (lf 1302673) (lf 1302673)) (node (lf 140750441922748) (lf 8265105202209998159902) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 16375832692) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 1098968476817227812) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 134156391448686) (lf 1543626759)) (node (lf 127554691563656) (lf 1008913531800387648) (lf 127554691563656) (lf 127554691563656)) (node (lf 15906414733) (lf 7896161321232462676012) (lf 15906414733) (lf 15906414733)) (node (lf 15906726061) (lf 738667308461096972) (lf 15906726061) (lf 15906726061))) (node (node (lf 25840603766799) (lf 3482023) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170899) (lf 6641602564839673528336) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 9150593965840568942644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724918087124272316500) (lf 8560027921910960783380) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 30238650327059) (lf 774708756708950046) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542185) (lf 6641602572536254922782) (lf 35737953542185) (lf 35737953542185)) (node (lf 14967038111) (lf 1044920334828765192) (lf 14967038111) (lf 14967038111)) (node (lf 140754200477940) (lf 8560226081394077073430) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1400995) (lf 810743593928343587) (lf 1400995) (lf 1400995)) (node (lf 15369576645) (lf 9150368779262130241576) (lf 15369576645) (lf 15369576645)) (node (lf 7986798663) (lf 108862053744710) (lf 7986798663) (lf 7986798663)) (node (lf 3227927) (lf 936839987327336486) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 1153052357631524902) (lf 548883)) (node (lf 8412526040113556504708) (lf 1116988376039227438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777927) (lf 8855337967672552390696) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487820872) (lf 1153011673687425032) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 40134926016521) (lf 3391829) (lf 1099005860212703288) (lf 40134926016521)) (node (lf 11068316684945203691532) (lf 1008922871206674467) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130856783495310) (lf 7822239238048180518958) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194343) (lf 90169483231246) (lf 16175194343) (lf 16175194343))) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593222676) (lf 7379508356586416799760) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068487) (lf 9150666024534118629430) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147495) (lf 8560181044298291658772) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985488007) (lf 1008893184392585246) (lf 100615985488007) (lf 100615985488007)) (node (lf 855787295240175770) (lf 7379508364282998194206) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 843843) (lf 882790749182656534) (lf 843843) (lf 843843)) (node (lf 17248952545) (lf 114360215797796) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 17181474884) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 1116991674574110772) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745221) (lf 8855220876281263800364) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835899561) (lf 7674728314962298044424) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13490266249) (lf 3318163) (lf 936857580050448454) (lf 13490266249)) (node (lf 1433647) (lf 1080987063388209219) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 8265096203806836424750) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 9529917454) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14026940553) (lf 819734300642795536) (lf 14026940553) (lf 14026940553)) (node (lf 31339772698647) (lf 8265006115321614434320) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 7896161336625625464904) (lf 66526963769429) (lf 66526963769429)) (node (lf 135805189939383) (lf 9002749780780306956310) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1279072875734794252) (lf 954855490918711336) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953575583) (lf 8265006123018195828766) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 91269867700262) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 882795692824231972) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 15570108504) (lf 10000375941)) (node (lf 10920940896786378440740) (lf 900825489529700416) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128106595131529) (lf 9150404810258172526636) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 140746615881736) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940491) (lf 3211625) (lf 1153049061915164752) (lf 9731940491)) (node (lf 1071952929991475342) (lf 8855148803294062952464) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 8265006135112823734324) (lf 14430134419) (lf 14430134419)) (node (lf 13651122103080490516530) (lf 9076897040647423164430) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 5704425477) (lf 1008885487810928656) (lf 5704425477) (lf 5704425477)) (node (lf 855784546461073558) (lf 9150593946049359642640) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794717) (lf 9150666042126304673878) (lf 794717) (lf 794717)) (node (lf 66528305946681) (lf 135249997512726) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15100797073) (lf 900814494413422636) (lf 15100797073) (lf 15100797073)) (node (lf 614467) (lf 9150593953745941037086) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 108862053597240) (lf 15906676901) (lf 15906676901)) (node (lf 3244303) (lf 1153049058962374692) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 17181868148) (lf 4764917767)) (node (lf 7181017131) (lf 1116998271643877440) (lf 7181017131) (lf 7181017131)) (node (lf 15839395980) (lf 8265105209906579554348) (lf 15839395980) (lf 15839395980)) (node (lf 1974509) (lf 9395699724) (lf 1974509) (lf 1974509))) (node (node (lf 9961376916589078724614) (lf 3195253) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308920467) (lf 7822194185559232315408) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 7896071254737473241142) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320629) (lf 7674593213570546450452) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10256632915856606773254) (lf 810737553727979550) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11511308765289750364200) (lf 7822194193255813709854) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332555800657) (lf 85221546852364) (lf 53332555800657) (lf 53332555800657)) (node (lf 17248985325) (lf 1062931982679998486) (lf 17248985325) (lf 17248985325))) (node (node (lf 29140078338053) (lf 819750793317302307) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369543813) (lf 7822230227550390878248) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 1044949473161969744) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 1071947978161717286) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 13959299128) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 864790095440904244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 8265105207707556298792) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205487591464) (lf 107761266884616) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9740205152082650513412) (lf 3424599) (lf 1108019656671526968) (lf 9740205152082650513412)) (node (lf 11068532865973856010252) (lf 1080980471888609364) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 62127843385361) (lf 7379562416274619760686) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040911023) (lf 8560027918612425900046) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898505) (lf 117660831105059) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996881045) (lf 8855247882485865283600) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917328870719638) (lf 8855337980866691924032) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986896983) (lf 1044916484390453268) (lf 7986896983) (lf 7986896983))) (node (node (lf 1237141) (lf 1116982328389730334) (lf 1237141) (lf 1237141)) (node (lf 532541) (lf 8855247890182446678046) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 1107970730551590934) (lf 1990885) (lf 1990885)) (node (lf 141303956250817) (lf 130852890460196) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 129755660517446) (lf 2483101701)) (node (lf 1384489) (lf 864791188510081078) (lf 1384489) (lf 1384489)) (node (lf 48933703852041) (lf 7379508371979579588652) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789159081) (lf 7674737322161552801800) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5033271307) (lf 3473761) (lf 1044943972181147718) (lf 5033271307)) (node (lf 61026049777679) (lf 1117015865977405536) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 8855401021365870575662) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363537) (lf 9530179598) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3422740499) (lf 864770297789153296) (lf 3422740499) (lf 3422740499)) (node (lf 65424633258023) (lf 7896107262643771342864) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691900403601495457864) (lf 8855401035659521736776) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9150697582724241866934) (lf 7674593214670058078230) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 157236471259158) (lf 1008898681950724136) (lf 157236471259158) (lf 157236471259158)) (node (lf 1581121) (lf 7896107270340352737310) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1269816) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 9076680879959936892964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 16509747288) (lf 13221666949)) (node (lf 128104447402149) (lf 954868685058244672) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 8265006130714777223212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1639371844329750628) (lf 6051171644292049518604) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11611021453) (lf 3342697) (lf 1108013059601662040) (lf 11611021453)) (node (lf 1466419) (lf 6715371526736136437776) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 8855337974269622157364) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 675621313871790100) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 1080943082922598416) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220062870) (lf 7084306415907579953182) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794719) (lf 738675560167014408) (lf 794719) (lf 794719)) (node (lf 13872496543863466033208) (lf 1044917583901818902) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 123158188507280) (lf 963877534184423468) (lf 123158188507280) (lf 123158188507280)) (node (lf 1728707) (lf 7379472340983537303592) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 135250333057080) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 114360350015526) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 108857557303352) (lf 11208302727)) (node (lf 11745468587) (lf 963880277192015907) (lf 11745468587) (lf 11745468587)) (node (lf 14027382927) (lf 9150593961442522431532) (lf 14027382927) (lf 14027382927)) (node (lf 15906676909) (lf 130851279847436) (lf 15906676909) (lf 15906676909))) (node (node (lf 96216999387271) (lf 3342711) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638579221) (lf 9150359758868735950864) (lf 31339638579221) (lf 31339638579221)) (node (lf 134154714382484) (lf 7822320307239519846454) (lf 134154714382484) (lf 134154714382484)) (node (lf 16712114405) (lf 107762072190996) (lf 16712114405) (lf 16712114405))) (node (node (lf 10256777044239291965446) (lf 878301993499017246) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 417835) (lf 9150359766565317345310) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 10403037198) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140753864851644) (lf 9076843001849941131286) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 88255274414891845003001860) (lf 864786790463569966) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504451858498) (lf 7379517376979811090472) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 127553751547992) (lf 16577847527) (lf 16577847527)) (node (lf 3522845) (lf 891803991590617126) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 15972810808) (lf 1204359)) (node (lf 96218610196615) (lf 954862087988478004) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 9150666016837537234984) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404841) (lf 127552476479496) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11342520455) (lf 3277145) (lf 8560181070686570725444) (lf 11342520455)) (node (lf 130304812884133) (lf 1008923970718318659) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271052884049936) (lf 8855301942174068244526) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 62129856946257) (lf 747675607227482126) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250851336) (lf 878288798419763216) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1098981675319574692) (lf 7822239221555506102288) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798001593970114710) (lf 8855392024062220468288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 6125057705276382412822) (lf 7986667575) (lf 7986667575))) (node (node (lf 10067542152) (lf 878296496611885096) (lf 10067542152) (lf 10067542152)) (node (lf 12953559221) (lf 7822239229252087496734) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 90170355810340) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 882795691481956388) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 17181491270) (lf 4630618117)) (node (lf 31338833174537) (lf 963877534855512118) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614661) (lf 8855247897879028072492) (lf 114912455614661) (lf 114912455614661)) (node (lf 8855486620552901755048) (lf 936823495189987336) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3162467) (lf 9076843028238220197958) (lf 1155085)) (node (lf 1360147563759845390) (lf 6420178585559972954128) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 132506252353737) (lf 9150666020136072118318) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314385) (lf 135249460641806) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013723795) (lf 900827137522073616) (lf 12013723795) (lf 12013723795)) (node (lf 11437512781245968695334) (lf 7896161305839299887120) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 761939) (lf 8265105231896812109908) (lf 761939) (lf 761939)) (node (lf 66528440393833) (lf 10066788374) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14966579351) (lf 783720904101576748) (lf 14966579351) (lf 14966579351)) (node (lf 21475369020) (lf 7896161313535881281566) (lf 21475369020) (lf 21475369020)) (node (lf 6778560549) (lf 1269848) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 8707755005684329529380) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 134155988795496) (lf 1006706695)) (node (lf 127554691580068) (lf 963875879145463872) (lf 127554691580068) (lf 127554691580068)) (node (lf 1486246156182241290) (lf 7896107278036934131756) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175177963) (lf 6051207673089068548108) (lf 16175177963) (lf 16175177963))) (node (node (lf 17043571204107) (lf 3309935) (lf 9076897090125446414440) (lf 17043571204107)) (node (lf 3691405331) (lf 8264898028930557345808) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 9150539922645040398388) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 738671706507608084) (lf 2007157) (lf 2007157))) (node (node (lf 14295670933) (lf 1116971880478695440) (lf 14295670933) (lf 14295670933)) (node (lf 66524279136309) (lf 8264898036627138740254) (lf 66524279136309) (lf 66524279136309)) (node (lf 778271) (lf 882790748243132424) (lf 778271) (lf 778271)) (node (lf 141303956300009) (lf 8707754997987748134934) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 352291) (lf 1080971124496269356) (lf 352291) (lf 352291)) (node (lf 11953940559313576148996) (lf 9150359772062875484200) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274535) (lf 107762542116932) (lf 7047274535) (lf 7047274535)) (node (lf 3227925) (lf 134151559610406) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 1044949469739221048) (lf 13355835527)) (node (lf 15772016811) (lf 1008916280780783688) (lf 15772016811) (lf 15772016811)) (node (lf 16040845511) (lf 7379508373079091216430) (lf 16040845511) (lf 16040845511)) (node (lf 7584211051) (lf 1098955282677694476) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745239183) (lf 3539321) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 7379481334988652527632) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 9150485880549023481910) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641205941) (lf 127553281785876) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671546503) (lf 900827138461597726) (lf 10671546503) (lf 10671546503)) (node (lf 1548459) (lf 7379481342685233922078) (lf 1548459) (lf 1548459)) (node (lf 17248821471) (lf 1098963530759962638) (lf 17248821471) (lf 17248821471)) (node (lf 210014640652382) (lf 7305658340891777351716) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 99517145063557) (lf 963865983540641827) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 7379562412976084877352) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 140753864188020) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 8560226090190170095654) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p43007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x426f82ff07c245941b74e858c020f5402f805d08ee35dc7428e891d613a1602f808d011618041ea805d1d0a10440cb8ebc9d0b10040cb8e84908f237442347a182321e840308f45101b0184032805f1d151e8608c80650f4220348184ea787a63a9a406c06300ca1e844068fd49d570f4c0f18059005d3a96263854a901b1e8440683270222019402f8ea51d663aa60f2805d046a17fc0dd810f08f6005401281950a2a131c81385a10b263a9e25083f09d4b1e84032805f1d4a3aca004c2ff00113a9603287a11b76203481382c9058206ec193808b011a017423d81051d3e3a8e7ac81949d430f1481f47dd82a61f744214e9fa06640540cb8ef907a640e46dd81e500ba05f401780591f1a0bfc00490350b8e17d42a584cd0b5e11843284009801200042ec87510b6e3cd23d0c80d064e0464046811100c6017c02e87a122ce3a7c6d68ea30376043c2408025117e065274fc32722ce11dc7508d7508e610fc1ea8e9f1d4a3d8c208859f0bfa17cc75687490a96050426984eb0ed21c7c69c47a19dde203408c80631fae0f54045808d00c6017c02e84771d423a7c752843f08ea11cc7558f63082217f42f98ead1d4e1d243d084611d513d8e6ba88be9ddf203408c805f01123bbc75a805d0c020f548148dbd1ec6410c2208411090222fa7fac007000245023eec9030fb93d8e6de832700ba0794300823307aa180c7b0c26700b21204082802f1eb305042a54f53873e075a777c80d1ddd3cd630a81f7100e233a777c05d0c020f5402f84771d6235dc744c43f082211cc45fc50d0a951e862f0800b001216c43238615119a1e8445f87190b212036406832702320184031806500ba3a247778f5922ce3cda777c11901160234031806500ba065c7778ff520ea42bc0f282350bf617d4859918f21613bbe08c808d0222018c02f805d22ce3a8c7fe8eef1fce06ec0878025032a13e428991470e924002744c80d064e022c046806100c6019402e91891d123cd40f282350bfe17ec2fa8f631ec23d7489e8f529d130c9c406918900c2018c02f805d22ce11dc7445189811602340cb9188a28f137c8a3514182a6450429b5191913a201e4818806a27b1d1c89e518f8ea244f28c4c06300ca017c02e918f1d663f5477c9015206611f40f2823509be40e42fa91892069463e8b384771d3945e63688736a2d304ec1c7480da2d20c9c8bc47b18f62203205ec1a50179462e08881d6a2f30464030806500be45e408c808b011a019402f819722c2462c0868eb31d7a3a128b0c06300ca017c02e800b000e000475a90311fae3bec80b90410906079430084df208e08cc8c4904304ae45847c7518b832e022c046806300ca017c02e800b000e00048c68e851d663f5480a8ef9206611f40f284df2072462481a85f50466095c7c691618b7e0bfc8b083e0a313002c00085b50bb21d448c54e85811a018c02f805d07aa11dc74e8eaf1d6e3a1430084df082213e428991891d7d463608884a903ad3af6005800108ee11d42228eaf1d6e3a1475c8ebd0ea2137c2da85d92317185489d83e0a3131d248a3518791a6461646e889ea3070c0c66f51818bb2176c83451698232023405f81c9018e45a28bfc4a308d545a6193806100c6019402f805d03aa0eb48b483d908d61284630854f0aae31840d98b6ca2d30e8413b82a303c645a46de8eb520623d147eb838f020a0f54300813f046645de0fd802ea2d309dc15181e31d1645b47598dbb020a11ec1c7911b22d204fc101802ea2db11dc8bb47f9a2da1fe28bec67d05a145ee12b8f8e836706cc3ddc7f90f7622c42bb51799e8a3a2e7a184771d1545de23a82d0a2eb17fc119517383ca08d28b8c27705a145be08682d0a2db2424458516b82ae0574017516984ee0e3c2a586db02860bc28b3c1e50c0208d28b2c8671206210a8b1c4b508d51f2647887c8a27b176489e516182a6457e43587e191ba1f828aec66f0cf631d28add1430a6945068a087dca2b30e9c3bd51578016000429d914307b945564818866a2a718041194895921222528a8c7ef1165208e4828822913322ec44c514f8f66225a8a6c00b001200042df83df03ee21b643688af1015452e1d09126a29318e422e5147801600041ee91458a6e450e43391419206227289fc83711fa1fc289ec00b000216d41ef86152277219c48188cea27307b47c95137a25e1aa289ac277059944ce2f8863a8c8b09dc33c81fd0549190e32185930c8944c62fb8732a25f241c48488e2a25b0584472c3ed09ed1ed63da88e4a2570d641c482d4a253079c0f4838ea24f09dc1545125875219ec3be51238f6a1f5c08e512190b21fbe48287eea23f07e41d282a2a23b216441ac9051069446e1eb854aa23324fc49d802ea22f1314283511581b2080c155511385ca444613b83a5071d443e16c8340a21b17441f8510b9202203a884d0ed0781218648983bb0f731ee443051078f4222fc2c85105a2021e12881c2bd2203243c415c8e71055209e4848826827304e401750ff898e13d287ec3bf21f706e487cc85721ef24243fc50f59222200645d8800a1e7242448350f1874a0a92877c3bf21db241c4848856a1d70e5c1df80c721d3217c0d687b78f6e1fd2873c0c7035a04743f789050fa943962a78397035515ee2ac81b68af315ec29e8578a1c71944870c38d0a95) (q (ReplayFast.packedGroup 6 0x4884906515389fa454a902c6cd2409488e18184e302a5454e1e6823f0bd6488c19791f88b130f2c2c445e980da17a440948f583ca454a433c72b06a9162626f80430a6e22744508903115e219c47a83e10b121c8290cc071243148a609a84df02ea14dc913c7eb10aa228a912c72b0a350fc61e983f0a44747b41fe522181e21f3c43a521f87120b2a90ec04309be04d41f0817510ca1f8e48087e28b17162c2c2921b865e0862902c879240a1c8290cd1f523da026e0ee809aa42f219c26f8903113a14ea90ac13502e90f7e1e583df0f7d484e2d085a3005d47b68f68878a403171c90052118a16152a907c5650a9548362f183faa41701948fa5209868e0d2c1c75207888218fa47bc85511ed230648188c10b21481645788f48467079411952038be611042e38640a3530774031809b8bd246a204cc0990002026a900c4410c7547fe3f787faa3fb09fc1c75199a332219a8fdc03923c947e60ee85eb043147de1e681dd0bd608641fe832709f21cda8fac3cd0bce13ec1fe51f380ae067a8eac6cd0e4118463088816901f0cbc3a68303101e47528f8c5df065e1d448ea919723cd47be8aa8872a3db22bc40a43df9206219c1ef51eb8bee44c48f4c5a50d31479e2d88614a3cb0f2c2dd84dd07c1478e3e2885510f60fea1fcc3cd07f1463e2b181d68a3b0f54221918e8a37146c2a2851ca3c3131c28c51df8da217442d751dd89be0f828edd1d702e944361e9910c91af0cec8ea461190aa235c30851d9879a0ff40b891d7864a21da3e1c8af0f850d5e2fe807908210d561aa838306ad45060ed9140a3ab07748e851d383ba0cc41208219232e185a3e7c8f10f9d47462ef806d0431204e0ee8135065e08640ba87e990260c9646e87e882c307fc0b08323864a0df419151cf8aae47363c191cba1ea06da8e4c565080214528a9c08522a5471e22585c70c7547160f18051040d470e2ac8f589cef39d473886a11ced20964738824a383177430a51bf84d60af28dec5d5041d13b6276854aa37702e406d423587660ed411a50b3860242ca882c3b1069d42062d6802e9d0342048828e81218546e62c991b78b2a1a62882d08120fd3a063a790ca9cff441415e4e7d9d0239fc3a68e7c9d031d443a78e8083eb076c01e828d03e9420684090c50e9a41f2840c7510e964202823c6d122611ce605c810e8e6b1cd42cf8738a08b4114823869d208546d60f291b38bfe08d28b8c3ad22e146c6489885386f2218c42951af868246b6486883f91fa20fa754c4c90db923be48188ee9d433a8475451ab83ce09e4017519580ca46528d4c3310431469e01085aea1b717ac1fdc3cd07f5425e84b874d0e96422a84bd0970ea2436a8d2c2e5071d468e3a18741210946860f285fb0b5d467e88587bca33b158c244519b80e641d28ccc9030f7d465e88588cc911722bc4454885a2c222128cac3cd07f6241e04a887190e224043de488d920e2424446519384ee0b2a448c8fd1121463e02683f0a31316bc36b854aa2f717bc31e517986f2215c484884a91f70e5c1de47b38f6623ea8b2c3cb07bd0fde1e683f6a2c32404438515783b607d28a6c3cb0b6a10ac1ef51478da6152a8a0c2ff0b6e01040fb513d8b6a10bc30a50b383ba01b41978217101f0dbc4078901108141d613b80bb021d40ee3838778a003060c2b381c49eb33d642ba4fd787ca11aa7b1c7030de216ba3bfc7110efd3d862bb8f59877e3cd645c88bb10bd15c62a6852d0ae13bbe37c877c9d7b141c8a787fc8f4b1efc3d1c0110f4a1e8a759c5771d631e14756d0f311610236289808c9d53413c80d874920c13a8675090190e8e415a750c7510e8a408a74ec5c904ae18fa045c5b703e90026004811900c2022c7a2480d8ede11c2045c80d00130464032800920620024031806501163f52745c4eb0a9511ee2b581d681170024032805f01163aca046c34d22f1022e03280091b76022c02e811103763a7c23d8349068a02341c7447b88f636ec02e81bb1d4502360888ea11d3a075a045ce8b0e7a0794004808b011a019402e819703123be480a90330ea21d3c81a903f207617d435f85c5046618ec12b844b1f1a409c17f914c9d3f02ec160810e9d3b160481f4e8b89f20024045808d022201940cb81891df240cc8a390271d520b24160847b020a3a7a744c5c50c793a16176838e913f0f5422285f308211f7617283508013002408c806300be3a7423b8fd68f43201c42140099d0a18040f281190116023402f8eb50fba40a43d08349068a405c6de83d500ba065c0c4817b1df6410420884830882411c82180091f1e175402c8eab01760e3c1d383a9041d1e8674281190fba40a402f8eb50c0207941ea87a1011a022402e91670466065c77d90172082227c220825708223e3c27c851305fe412c3a48cff1fea138482687612091227e6de83d51ec11eae3d5889f0a6d1f7608c8e850c0207943d0808b011a022402e87dd22ce08c41a6904b202e0f6430083d500ba065c0c48efb208210443a4845d1d1245ea3eec11900be3a1475a81bb1b7a18040f287a101160234088808905820b14745834d043a0d1480b904b071e0f641ea805d032e062477d90410822137c3a4845d1d123e3c2e487dd05e608241d081d70ad6455a3eec00700021f741b74e8b9d0a0464045808d032e4582744c5bf0016) (ReplayFast.packedGroup 6 0x2dc023812b04be02c2481cf9f1dbe3e947d188c911ed2406646816d19491866359863a8adb15b430c48fd84b201dc05848f18be21d7491047a787120d3a30cd2471f1d15be592816d169115b605b812b008e3e3c03c88e911e202c226cc1e50bf608cc01782eb028905c64808f8881df1f3c3d340b788d6066c0778e57221e01347c78e95016e186474b40b79d0e013447e8e93079a01bc27e85dd14ee0ff44398877064a4614481856d0ade06747418e91026a00ec3a881710f4614dc05b81b909b2200c2a149038a7214d43a584d5120523f6743807906ae23ac74d8e8d067613fc1aa8cf881df013407786198b8e0fc48fb91f0893f096431f40ef893e467407746178c32161430b40ef833a127c887819b1f1e122c7c6806b11fa01dc2fd80ef015208cc19389399e423e4427e83f910ee0c9490a8edc81df01ac1e691c112722cdc59c80ef09fa3f0c7348ee50bba02d409a803b24ae0fea077c06b1e5603bc91d48fd833a396c08a926b0152397c78f8f831f023dec47e924e9cbf01ac86d887b102e3c847c4921b1f25396e72f8e6b1cc6396c7338e6924db090419784fd0fd149ae59b8b3924d63c7c27e8f80a4d701ac86d887b102e03bc27e8fa324363f0a077c8750f9e01ac72f8f29016a13ec8e780eea4d31734237525d9f463f0c1208f80921313bc886449f80f2454c02684110b2612342b185690a8a0fc44758357221e066c7c7819d09ea097c1aa80b10222074424f8f211d4222245de48c992123eac3a28fa4911334e40b68cfe893f0d5412f84d50e7a1dac156869b093e22248c28f2100ce232429b926909fe49745ac48c99f463f0c7e488c91f0149a612f853702da13fc5fb925d92023eaa926c5291f9147de03c88e8a21f47dc03c809f221e171c24585ef0c7e1abc23752479f1a10747c851f7a21e23a402685c707e247c60ce848b120a17bc27a846f0d5e1be431d510fa21e3e3a8f6c325002144ae1d8912aa3bf0e241ac51d98f5a20528e9c5c30d5e18fa8e0c1151cc93efe2338fbea34716d430951538bf21042887cf91086a3e4a873d0db23da47e274cc76d0da21daa484c7490ea23f32482c545091123c612f88eb11e1240e1f885d11d3123c64788fbb083e3f0a480cf9311fb09047bc48f38bf608c2478c435083a3ef2475c601082123a62f9841091cf01c48fb48dda2364932465c06f23b123262ef91d2918f0e74873409b8bbe026a462c5f7248d230e0389152917709048f848b9884647022c5c06d0b1522be1e991de915b1cfc8d1408b83b6022a3bfc55b0efd07de0ed81f687bb0f2c1ee43e387960f8a455c35b221d086e0ee821a842b077410a43fd879a0ff210bc1dd042d0ffe1e683fe90c710bc92e480390c6200a3fbc8630fed1f6643187d890a322ec4284855917622e23d7c8550f5d1f4642a87d08f8b21543e24831915e20c23d6c8af0f59228645788a090f322bc43c487d91ce21f240ec8e710391f5e47387d68d9f23f436745ed91fa17b241bc8fd106d206e47e881a914b2414452484f920a213a40fc905103d21fe484887e9077242441d47a991ba1ea2453c8dd11e5221e4788886909b240c42642e392060b8a3cfc9010f3d1b3e47586ce914b23a436745ed919617b22e0c8c90b8116464638590910723142c84881918616422a1c8ad0a8521fe452854290a322ac2a1484f914e150a22fc88308bd213643f845e9063220422f437990a20de2417c84f06f1207e426837885c720bc17147a990620b8a13ac81f04e900463d480108f4f1e9c008479f8f3e00423d6c7ad00211ebe3d78010a3f301c48fc435787aa0d5a905c425241508d60f28234a37b078c8de41f58b7207d286dc07121b540060d09000a283091c8a04e9d8bea3a7274fc07d1d3d05160d181448507079c141423183ca08c2117c1e5045d083e0f1820e841b078c106420983c60822105c1e3041508b60f2822c88230f5420842f183d20bc2269c3d709a5081e0f18206838b06840e25175810245d2289c5fd0a25459e04291669f5b3dfc7d685df11ed499e1c4838506a1499601785a10461465e0bc802e91ef10bc47b42ad8df21e7210cc5df03ba465c10c42a7854e0dfc15652638ba23a2c28e52618d261b128e8c0e902dd1fa603681dd242a1fa48e851dd885e477290ec3cb0b6a10bc90e525f8aca123292ec04323b9444e1d891128feb1fd41bc88bb10a1205e42a8816a437090490d525b8bee1cc292cc64d0b5d23de021913d22764772407c241101d1fae39088f70fd5026e12087470136465e8cb8614a2eb07941a69174a4af1e8c4395227a44e05d292ac569090d494e27288b3111f241444751dd879616d48ee5251a2420ee2927c4fd181522a61e688a8a49b451c2a5814109a5492e2b481d6a49304f42a55247a3d21cc2922c1dd056e085a1f0c3cb07c1490e0ee8218a43707742ef921aa4830c9c390523f874e0e3a91ec113012946ce04081e5069a46ca91dc5dd07f547062d9874b238148e601a8096a46f041401748a989fa0ff244bc5050a86225c47e88a8a46b466404b52118a1e4842919c4810a95144e1ea80830a261042409c06d10253ace2ab8eb2a4630eac1a948db9206236a3e5c9010f9548be344881710aa2382425c90910960de2900c5f3240148b609a84df0086054a915c5630b0548863688730a41b))) (q (ReplayFast.packedGroup 6 0x481e2e39206a507491c18087a0a4ff171493f413980f604e2940c5eb042d48fe38482e5247d3a4e03e8e928013002404b527f8bde1acc3b0863ca46b1ad431f51dda46a47928ccc035247246648ee48a980fa22a293ec5df0ea244f293dc84b10420a5293cc47508dd49de028820aa4eb215c1df525d8baa497236ac6d505e149ce2ea80591f6949c63e18090a4df01542e9831b041949b60199194a4d716942ca8708a47b00cc02f923c8013002404c525d80b20fc2404c80903ed242602b89089f6f095c7db5257824a46ea923c301248d493e2e287610c75467e2f280330226467a923c5bd03ed48b62df9164a43b178c90e5229889618fa90ec0330232465290dc15f06411e863d0836e901320240a952178bca018c08b919f856e02548cf8216a3e3180411851ef87f621c404951e78f8e032a8ebc3fb23de45928eac04305fe07da8e8c06d065e490a8e0c5d30419443e17283b106a5439e1d291269f9b057c87f4fc982fa05127e3c5c904153f16263920e9f7f01142df8fbf05fe21bc3d881f69f7f137c1f04fb989fa10741fe46198bde18627dbc5f50b923ed61198231041a444c1054fb38baa08327d8c04d089a02c27d7c5d504153eb626c84fd0f571eac43b4fa9826a02d401d83cd24ae13627d3c5650a293e8e03c8449016120263f088089f3f013422780b09f07018c1219238816f13f42f38333016d3dee5a58b4f0a422d12793c6730d893a4e16489398bf645ca454c2c911e516261d9835289b301bc45442198dd616ba05bc7490b11026e458857480d73a3c04d84d904b201dc2fa8233064e02dc209819d0336086403589389cbf0eac1e348c9904a20ba43ac575109e22ca26cc8c900d63e3c1f980b70826114c26c91c11f263e4429b85dd07f645844668e9308ce3e5226cc4d91f86232405b806b013621d42fd8077082602bc0ce819b04663b9c795832709fa397c1fc48759e4e232226cc8c907e602dc2298f271192026c2fd806b016e104c2ee83fb10ea1f3c02683d307e601dc057819d033608c415780f10166241426c4f2787e6122a792c6a11f2d3c7e172831c9dc317fc1184e9185da3aa2464cf8d1f22026c74888f50c020c9c05b844311923e4a53bc27f0b5d2326464819d016e104c7c7819b14ed3a0e2a2848c94ef3e2c7c48f211dba16d40338863243a21ac8aa84ff11761f844678f9d245a0c0c7cc8e831cce183c2ec8f9691931d443a588c89207151c24448cb8ad20712464c73d119248847d445378ea23e2204dc09b1d1d12763af8f9c81373de405b84130336240c7c78f21079a067404d844f089202ac2f590db1f1621cc43b887b064a461440b8ee109fa3b74465849d0a6d240e05b8f8f0336067404d821988923e3204dc41302e2026c7908a771ef1026e7bc8171082601a410c809b1e3e3e4a10cc06908263e447c684430432240c7c94f238bde170c357863c9dc301a40ee819b033a3e8c7948ee5065e04d4021821b23a21e8a24ecf8f093a14a42978b3f120a13ca465c5eb079a01a40ee813500861e8c06f88ca813749747d18fc31e52026c7704f1f91921cf43a8874b1f423ea4774c5fd2441026e197809a9dc33eec2218fae9dbf04d4465453789be14da24ed0db110a127276dd1550086137c1ee4e9b8b8a17c43ae863c9d2f461443b4901a3ea13ec4804e958fde4392749c5b10d46183a734c397077e43b43c2490190ee461429c48f780da486a3f4d21710c5086610c8fb11f9a3cac4808ee7067648a210cc5df0fd216d447b82191da20cec77447e99e4a3edc770833b09fe1fa2481c5df1cd22334885819d0bbe240c90d8f2511ee3b42748c0af016d3a3636b925a9d0f399c7cb4e838d423e5c7cd8f991cce3e72735c1690f4539a630a86170b6616d43508fb51f663ee4733c6d10eb6496a481cfa50bbe3e8c7cf8edf1206218c47b85fd10ca1cf43a5910b1f52490c36883270e6d026e2da809b1f92177c10c92430e7a1d348858fc7119a1b448d1925b0d423f12731c8a723a9396e0ac81449caf00fc8a64a779cae3e22480cfc309fe3f3245dcf9109fe3e6a2b6c56907660712077c0ef01e102de53b856d016e011c0cd88bb12023a1c74a8e9309fa01bc0ce812b1d0623f47488e8d065e17ac90a91d707f9240645d8a770ada02dc023819b033a04ac47e8f8d1e423e4403584fd07f221dc1928f891ef23b741979214917729dc2b680b7008e066c7c788bb00ee24047438e971d2a3a4c2ee84fd00de0ff443b9161230a233472d812b01622cdc748823709321d4430b4e5b8a721d447484901917601dc53b856d016e011c0cd8f8f025602c411b8f8d1e423e4403584fd166e0fe443b91611f263e248c288cd0ea2185c24c8538917729dc2b680b70336067409588bb1d0e3a0c7488e971d1a3a549368e9291773e3c24588bb1e463e8476f8fa51f463dec86d85eb09fa04d44398b37119645540738863194a3e7c34984671a6e1a8c7d348bb9cb6019c45d8f7f1f063b6c7c084fd0bba04d43a883f9166e21dc1929185242a14e419384991a6e232c0738693120122ee033832f117649741208fbd1dce436c27e8e5f90ee0c9490a48bb865e439c7de8fbb1dc61d4445d8fbf1f59396e7948f271da23cac78f87510482177c86d88f722c23c94466846723ce3cb272bc32f21cd29de03c88eb11d2) (q (ReplayFast.packedGroup 6 0x367401e81e51b4a0e041c682a307be3b6c405823b00c6267491480c70826248404a84b90f7a11ac8b0844121b636ea76dc1a3034a484a1efc80b1ada4e341ef82371db64e6c6ad8db91b7e10c48ea520d88621efc3de915522c247ec9058dc70eba37228eac6bb0b864754250863ea3ab0e341c385ef0bea17cc6e28da5059a36ec031939724f235dc05a82b724193b6e405938d07be08dc6df8db9009236142a484df09e611ac2e185470a921aec228863f0be617c46dd8dc90a2a105c27d8d2e87bf4e346dc80311b7e0f7c6ad804b009236746c285bf09be0f8c43787b123aa36da1efc3df0bde202c2e18019003619342d78dbf271a36e40188d6d086211ac23a8dbb0012127e03284310f7e1ef48aa916123f647d46e386d11b910f7e9c68db91b7e127c6ad8431006235b476d80551b3a16fc1ef80089db74e346dc8dbf093e356c21880311ada36140048edb0f7d127e6df938d1b72202c2e18d6d071a0e042a4804b00920a8c6c284f309be4e6c35d8451270e17d424f53879b8a0e341c38da5059a4e1c6bb82b717c630a405180c716014e6e9c6846aa7331ec42c8538d901635b402c804d1b3a356c9ca938c902b205443c83fea72f06940d081110226043c6bb538d809a356c0188dbf07d24e342fa85f30be236946dd8dc909f621c29c6c04d1ab601646ce846127194e4e37c84f4a71b36fc0188dbd023210dc04c87bf100e372c35c924f1b8e491c6db52298b8618fc8b6c6b91b95202e9148dc31ada4e4c6dc804d1ab601646ce8031071a0e1c6df938d084a10dc21d8dbb1b7a370423b85f322da35dc02f8113101608dc11d82311b494e360268d5b00b236740189395271a07d29cac2451b6d4e4e1ec8470a72310c46df538f80c20242938c4130131202e0fa927110154e3640587c300114e2e9c58de5086e379a9c5c421084a37b29abc55926ad4e1e0d281a1270d4e162fa8230a4534e2c9145279834a068493c5229a4520e041c682a903460e1c0d281a11b8635b46e28d9d051a11bc23883d3005e07941668da5270a0adc6bb9279894e043a914c381071a0aa40d181a51b8635b49c58d9d051a11bc23883d3005e07946d29229046e49e40fa8dbb100a17ac038910b042e06844b3847d094e35dc0738924a45307946d285a30b36267411e8dc10d6a48a29c5c1a3034a3aac23853898886110413053878252043a9c2c1a3034a27044df802ea0770e9c81d47ab89f61eac8fa53838c0202149395381843a09929bfc15f033d4df6296852f16794dee2b3872b0322146219ec33d077a20fc42d537987d211729bbc4b70cde4dd61f28468a6e7155c2a7884ea6e3131c279536f84fa0b429b6c3d308d14dae334865d0b5d4da637987050b5d4d9e2ab92931d5a15d29b2c59f0b261c229b1c66f08e14d862a7934ea6bf3a2c234535d8a9e4d3c8a88574a6b7153c9a79359a2a215da3ecc7d911794d5e0dc82978ff215d2149c29706ea0a4a9aad0f321ee4c740dc867d01ba123a9a9c565091d473e3858165239d4d46252848ca69f0e7406381aca69b0ebc3ce534b885a10ac72950ada14e38d421c90aca6930874167534781f21034245530781524c1a9a2c39526154b361bf837b043e4b329a1c5d3041d4d0610f825ca67f088c12e42d38aca103424742cf85a60e14167533d8aca4cee0be8518a67319bc2345337843a0d5299ac70b06a1330e99a8cd906c6330a99ac36906b633fa999c21d2663499c16653038e224c0a997c3bb21da1e0a996c5ff045d05162678144a65707b41b586091f494ca61d1877aa64f01f4116532591ea122a991c51311d60d42990c68326394c7e0c48352a63b157c3c2531ba03a1dbc810430f873207b41b5830ea3d3167c8f453198e260b648d88782a62f1b5c269517d81ba45f298ac82d057908262e78208905b2004416531386ee0c22988c6830f014c3e16c835f06114c3610485d30b9e1df2949c55725254c2e1358294a613087c01753078c6a099a982c40f09154c0e26285250a0d4c063c592ff8df61de297ec54109cd4bee329877ca5f303d405e52f784221c2c1aa52f5844e4412979c66d0cc216ba978c55b258d4bbe1a7835103122312964c1f905ce0c72446c4c50a4a1c44273888d0f05034e1d492c8819b034c06652ed83f20c72975c5f50c754ba63418784819b033401752e785ca0c82972c60920354b8e2e683f0a5c31c2c0b28354a5bf088c1a752dd8abe4a4a96dd1ad0f054b660af84f4a5af084419f52d5907e1ff2969c5fb045d4a6e389878325361d52968c4cb02894b3e11d8fdaa59b03dc16552cb8fee224a47fc7b911fd4b263c792b0a58f1c443c152c58c121ab2961c1f9257e4b063b782a4a57f07e418f52bd898e145a95dc213067d4ae61b2901aa56f01f401752b58d0644da959c40d030e146a958c6710ef54abe33980d7055144de89b8784a55b20ac15d52978e3e0b6494b52ab8a5215e2954c783254f43d40dc52a5a28e1c22951c7130e3e353a950c38905494a7e26384f0a53b0e14152529b8f66243294cc85112214a5e8d88786a52b1c7c3c152938e261e0a948c151035d226644c8910a51f174c104420780aa081a946c16525171c2c1a95289843a0b2a8a2c5c9041121c603184250bd6025c43883fc87c3137c021914507c14a1e2e492858096082a8fbc44923ed) (ReplayFast.packedGroup 6 0x8dc2a38d87151200fc6ad86610be2367c042807d1b421abc9cd8db1894212226d0cdc5147608dc6c38a891ab600fc6cf80851b7636842098e9d0d764e2a6d0c5e3147608dc6c38a891ab635b4019803f00ba37a48f746618cc228ec11b8d871512356c01f80811b3d19863308a3b1ab617d46cf4661846e170c6c38a89007e004c10680231476356c0f1838d070e0e2c2a483530cc2367c03e822f05a219342d786ef0db9367e6d2823f1b6d19861c585491b0e08dc544803f00263f1c2e180231476078c31e86610b5e1b74937819e951301445444d879476356c9ca8d9c9abb36946ce823b1ab5355e6ab8d871b3d355e6ae8d571acd35666d08d671ab209046ae4da19b4236c26cfcdd50492367a6c3c24b1b0d36c66ea82431b4d3686125823f1b61355e123824b1aad361e6b382451b412a262e782a1041528ee0cd819d27624ecc11b85470a92361c6e7844f0892145c51d8dbb1b1615242798dbf034a068c03b81e5005e13f45468d8509be36e251dc5470a92145c1c3838b069e362c544832f1b7e36ec27e80a10346069451d8a3f005d2a262a484f3034606946c18daf1b562a246d44dcf846e4ecc6c38dcd11fa02c403980791b4a362c2a385490a2e0e2c1c3834f071a0cbc1658dbf1b7635dc27e93971641361e6c38dcf11fa01dc095803e9b9f369c7d48dcd8256027401f4d879ba6361c6c681a30a8e15240d2844f089213cc6e685171b9e2a2626f84fd151a2a24050802e9f53363403681dd1ba6361c2a38549016201cc03c8d790a2e373c27e85eb276a11842338dd11ade10747d453b59ba6361c2a484f31b9a137c20b8d2ea7634ec49d9c013008e00fa9d8cdc1046e4ec46d282411b6d4ec60d181a503ca01dc954802f007e0f54095846508a602c29d7c67301b54e7e2a38073273d4eb63a487aa87c313bc1f048098b7a0c1440453ab825a011c05853a9834606940f28085005d4e9e2208618a74b069406d805308d14e8e1258098a4fb068c0d2927ca3e302fc237458f8826024a076c1dd0f96442c10b821501da163c0b3879e9af7157c0dc4d7182da1c7c6cb4d6b810a47c26aac82510b9354e6aa8d53022604546b14d539aa6045c6b84d559aaa35ac08c8d7aa74306840eb539f80f212229cec3b703ad4e6e2e1863e918710944614de9807e0e342a383870a9235b46f48d770226356c03a807700f2362c1658dbb1b7e145c27e93979b4a362c1c3838b034236dc1a7832f1742039c6484de980e601fc03e807b1ab636ec6d28d8b1b7e10944618db69bc337846f48419085e379a6f0cddb1bc2108c6ef4de99bd2105c6fb538d87aa121a9c3c1890e560d4a954c1a3034a0f4c026802ea4fb078c025802ea4b30e341c381a50342043c24182cca453160c1e381d6a427157c95451e58a26067a8c6c0ff15b142060c4819e928b151c2474907920e109420d8dde920f376c2188de690170194483920a900f253429089448b6f1efc04844d98a8e121a004c03300110f8618d816287bf19348d0403f901635b401f8dc11b7e36dc3a883e11ab600cc125843b00121efc3e19155100e23541ef83d307aa36e46dd85dd22790f7e3a883df1b7216d48f2927d227a42046e38da50bae17646e485cb0da2079492c8dc487bf068c0d28eab07be367401785b703ca18542ef8da487c300fc6e08dbf1b6e1d446b6880b231a0f840f181e51b3a369412f803d0b6e091c2ef89ab0c2a233c466915509b245946dd84431b710f8601f8dc11b7e36dc405918d24261d440d181a5005e0f4c1ea8db91b7616d40ce819b1b0a362c27e83e0a427013402580491b7236746c282471f7d47561e983d508b14636217843522db36e42308dbca2330fb427950818bb61d1430a4a1f8b6a16dc6dc80591b390f7e02c80571b3a45046c24257834606942d59080807f068c0d283df143e00bc1e9846b1ada06940d183df143e00bc1e98db9007e0f546dd8edb1016170c1c683810d7636fc20b8257054636742df916510de1f1488c8d5b22da36da88cc1a3034a11444e880c7025e44628b6c065048a025a12bc3d51b760f4c6dc8dbf082e00fc2d5916d08a2356c03282570e7a46343b0875f1b8e372426e87aa84af019431e823704ae36dc6d291d524321ef46e4910b22c2239a8c6c3d51b7611446ad806507a636e46df8417007e0e041c381a1241a0f1c8c68092a3ab08fc04b516d882e18fc31d8e9d046e096c6d28d5b00e2483404b4a1f9b7e35b40f18d9d007a07941ef8edb1016475411b8a1f082645b46de846b2712113c6dd8d5b00ca136408c87bd012945b620981e31b3a112c2228db91b7616fc26c886522c9287e0f28da503c636741c085c303460e1c1c5916d0d7618ec2308a1f0ef21d7437c86fb1b6e0d446e481630662361417f8a12943f36e40f18d9d07020e2c2a4924f1b8e13c46db831f09ba0c0450f516d83ca36940f18d9d0702170c1c3838b22da18ec23583f10df2371c3bc875f1b6e0d4418f8dc906020cc450951d587be3b6c40585c30a8e47546ad92131b761124058863f0d761abc093848ca4270f7c76d880b0b86484c209841d0c7e1aec6de5213a3aa356c0f18d9d03ca369490982391b6d484e4d5844f08a211aa26cc1e51b4a01c42f581e31b3a068c0d0910b22c213641fe8d8b09f206541938db7047247e28eacd6d03c6)))) (q (q (ReplayFast.packedGroup 6 0x376a09dc315027545361ea93a89f5f01647d7511784b64a1a475c08511d542ce02c91bc9f7f43dc879855f0f0606dc38581650a313ea6989828e9d7b0e9c0af8707064139ae10e91049caf156c94a4df3828e069a6f8c4a30919379e1ca83b89bcb15449a74ddf8abe43dc87981b706661e0a6edc3b5021a07126ebc5fd0a1610426eac5570ae9374e934846a9ba316bc17491109b9f0b9c6cb4dcd8aaa371e2a785748adb06442b64dbb9d7a06da19bd0f30f020cdc4254db98ab215dc75988b10cfa43dc8b880dd037136ce892867b08e211bc15385d100b23a9c383820c9b5f15d46d6cead0f0536ae29091169b530ec49444da78e024b626d2c18107660d3a6cfc6fb0eed366e1c4837d03f20a926cbc2cd05a202e495b4d95874a4a8418f4d93874a07e495092be9b23128c2374d8f8946160a6c6c4af0b05362603e91b4949329242464d8580ae13b49714d838a9e15da6bac67b0ef535c63dd81b89adf12942374a498e7201fc2434a3b84d60ee41bc8329057125162e583de827704ec36a4933888e4eaa473c5ff0465202e8fb85650b8e3a9428e47b18b8e110404283f11f8a23a235dc5f504b223f425e863e89b301dc2ff927284c3068c0d28260812b1be43bc408b811602546ad40b7816e379c6f284291bb502de05b8ddf083a377205bc417082a37b204acdcd2766370c04a8413016e360c01f40b7814202566e185470a9202dc01f8de900f201d428b80951b8236ec6c58dbf09b213f459b44d99bc211846de841f086a379a04ac0b7007e01e46e1809500f21ec205bd3b31b86119c05b8edb00f201cc26c8de10bde251226ccd751b8502de6e193b308ce28ec05b84d901621aec1ea93a904bd1aee6e18a3b1bc2202a26ccdc308ca4e7a05bd3b31b86069406d86670d7611946b780b7012a136205bcdc32766119435d81a501b6199c33c863b1ade23f40d180b7005e239c3af81a1034615242a38515070e0e2c1a881951b861aec6c28a491266125c6de49338342247c4a68d71126529260d08995154635c45244d859b86360e2338d759476202a473c3810a8e0e1c0d09228816f0e042a38387034248a46e181a501b619e435d863b0e7a119c51d866103460e042a38387071615240d087610ebe13c418f851506a2058c0ca89030e720abc4738d83016e36446c78d891b2e36546c68417243102de6ba80b69b0728e44988497148d35d6197833b1bad02de6d58daf1b52369c6d98d83083a02da6b7d3b311fa0e342a3838700f249641658699091928ee0d282a101b5202e6ce8db9008a202a473cdad1f1e37cc6e88d931bca37c42f390b291af01142df91568f63151c039848e8d7706949d7449f80fa043a04cc023234d02562e1838d070e193435785ef0c7e1a6404a847d043e0b2a04ac547093e1a62045c08b1b86026404a8a3b1b8a1ec435d803e8f63370c47387b1013236ec46b80950a8e119c6dc880b024a1222405c6611b86069406d8285054236742df880a9477370c47380951b7a1ec404c8dbb11ae019433081a50bc648748ca83fb1ada0444439846701b645546dc82a1245a3672473c0331ade35b2405d16510da455a35dc5ef1b96151c6d0849f8216122204acdc3013236ec46b808b0b86198435d84611b7211946df80391b7601942a38549007e37a404a880b0f7a483424f8dc9221645842f888e70c7a369411180810a2e1cda46bc41b084245b204ccdc3013236fc21b843122d9026646b807f1aee0f543d893a90106362c6d2806303ba022433081a1147637a46b68099006602d48cf87bf1b8a11d4098840d080a2cdc563893d1cd528ee46b838707aa1ec49d4838d00fe0b2c6d28063011617cc6e186611ade025c3de910b147637143268a1f8d5e1a6246bc3d50f624ea46d280630cc2370c0d181a5007e00bc6b7846703c636e46ce9391012e1efc8aa922c8f63004c01f80531b724e44009803f009e36140288d9d00a636e43308db71f7e36fa045cdc311ae022c2338d9e8117022c6e0426183c60144017408b8116235c6de84651b85022e46b87b11baa022c029804f0cc236e46c282611aee017c8cc8dbe84c319846e184831b8a176435091a31b8e233a045cdd50f620f5446b86611b864ea404582611ba6068c0d2805d00c600bc0f18d9a84c3235c6ea808b0f620f549d480890cc207ac1308dcf012a017c6ba408b9b86069408880db011621b450f4d759aea02526e7cdcf1b8535d60d181a500ba018c0178d75024a24826eac8d71ade370a3d8c8d70cc2370c6dd80650f6235bc6e9c0951b9f1efc6e3d155143f11942338dbd229a36e2045c6611b860a14150808b1b391ec60328dc31ade04443308dc3034a287c23280db08ce36f414282a11b7245346ce886f0f62022a50fc0531b72287c2ee91d69adf00e42338db891af235c6dd803f00ba37a43308dc1084e177493685dd084e478c9d18d6e9b43193435886989b3f37042198db89477179410b82b71aed235e01f807f010a01743308dc311ae11d42308dc51b7236946bb8dc11ada10cc8cf48d7870e00fc03f838d010a0b2c04180210cc2370c6d28d771b8235b46c58dbd0bbe00cc21c9217247a37143df87bd0f8619342fc91552216235472b88d71b7237244578dc70b66184c34d86988cc3370c3308a3b1ab519863308d879b82092c6db46619476) (q (ReplayFast.packedGroup 6 0x50be33e942ea90306b4a2ac5511a8e14f42a887830e263402a28cbfb296a12948f8424f849e52029e2c85926231fbc0d5465b832e0c52127c111262219c41278147278a093c32d82e5074e0444a2a9124a84f02fc0d3465b8ce2051c32d93c5a94202fc1cb93c48cb74fc40af81470782215c42c90f30fde0e5c32d94270e261e0c29e81aaa84f1964680465b9a8e19662a881aa849f093ca1383a7049e0b9418e81f906421c14379811128a1161e32d85870cb152de33d82a4849f093c1d3811128b64c469d08277074e19c415281d7076a4444916c3132249093e1d3824f03f20c7476f9480a3031c4c9884edf8ce2366a159c2b30f01093e91693f1078221643f7824f072e06b42a891250e0e3402127d3f1078221643f7885721e643dc76f941d049d3b7e65e8713072e50fa127d3f1078221643f78857107643cc1d38397296a093c18e832305ae1c1c95d87132892351a127c1eb27e20f0442b90f31cae217440e88590fde52d4109824f049a023c77a8fd111ea4b4c996822d010240548c08edf1e7d52d660e8713287f50fc0d6522da7e248b43ce9024a45b02fc338922d224a1c1ca4a54b38aca23aaa58c70127c952be38094ad82be0c8aa55c7ad092200dc09054a98fda37929fec0c710ae216442587ef10460b5ca3793fd051d529e38594a58cfa1e1aa51d3e7283948b61d2922d063952860fc82a6a453031c1ca83a70fde208ca379228a93f18cc22d549da7d606aaa4dc6fb2249526637f82010645525e33982a6a92b11c4989925ca927100c22a53058d2e00bc91b9304a9230efca48839518ed52461e083bf06c60e54625548f8efa4da4a46c27f0ca1522ea05831ca913039c76053459bce35549a2548788021152a42c6530ef5520e9f58de4a9031e74a3fc3a71ae951f62ae90fca8f7014c06d5479a2364da2a3bc1ff063951d60ff8322a8e7194c3b7829103d60c7aa38c6750ef951be0a3815f0356069c2a880c718d151b641187ef074e31d4a3380c70e0e057c914546b8cf6366aa34cc4b1bca3402a33cc751bca3512a2ecc771bca09aca2e8d46a8cb0e9c61680c71bca069c65781470e0e48a63be83230ca648a2a2ed45d1095518e0578c60a8c31c1c92c545f97ca2f741358de51096304ca2ec2d71d79516e3ce8d74a8b31dbc19154578bea406aa2ac6f30e0a5142a29c21d1b49509e0889426a8a3075c0d081811b4a0ecc1c783530bfe09ec04c8230a89f056c18e544d874e512e337877aa89315440d65447a5ba2d7aa22c4410915510e65380e7177151065f280e716bd50fe29e8782a87b50a40eb543b83364e02a1cc4010915507ea0f8c4aa86f23d428d4dcf87060e246e75435a2da4a340db542d8ad21a4ca1654338c6a1b0aa18c1eb064550be06e9350a85b04349a8542b83d24f0a8bed31d22fa35eaa14c1830629509e9d09112a84b0374465542384f60e3aa10c56526a1507e63b92dd16e550762af93a8866f0cdc15d519782fe465aa0cc5692831506e03980b0a8334f6c24654178c060992a0ac82b057d4f769ee8cbaa8270e941c7831d040646aaa08c2050dfe0c8a891d1230ffd4f6e08493daa81f05b42ae940d877243e40db540b85ae212a159c37705660cfa91bc10b246d50260d182e72221501e1b29024a80b0ae41bb8342a807120c23e8452a7a3041c9e854018406056c19153ff9d5e4c9c7e853fd83d60c7299fc0e7267d4fee41287f2a7e34fec9f88c1ca7f70db41b08d0ca7f312dc79353f787ca4dc29fad3c70b5e09ac50453f3810208c29f8c36317f54fbe1c482cca7db4fa40eb53eba2420efa9f4c18106294f9e87c83bea72b18dc9ca53e586463ebc27b53e38ca216ba9f0c18303ad4f7e1d2838906220a8a9eec0e717994f6e081802ea7b309a41c753d786c62e8a9eac38906fe0e3453b53d387120dfc18f53d1820200ba9e7c45b08c211629e6c2e90db94f2e18f83212793015410553c793b227742d74aad955a2ac42d753c5877e21643f781a6a7870b9c01753c1874a444489482e90b5d4efe16693b905a14ef69d2846e94ef44a453b838e9f8f01447e353bb80a246ea9dcc07d04654ede89083c0a76b09a415553b185d20e3a9d4c0e703714e9e65e80e7179d4e8e1c7912904f616ba9cfc07704594e5e1bb82ba850702ec1415395843a02bc1325391899213c29c7c0af08b94e2e06c802ea67f15740dc533d89423f5a989c4a108dd4b663dc83bea57f0ecc1c752b784f61942950c2e51b494a5625b9374a51305b4943c55d036d4a061f2927382be13da937c20104cd49b6172926983020d4a92cc3e509ed48f62d7921d04520d42916c389055548a60f58292a43b1c9439485aea4330b5c1905207a40e1b0290bc82710ad4836345868f0b5d16261728588a40f17dc34585aea3f707e413351ef874a08148f1c2770549475e200851aa37b1a3434885ae8d77114435d44d984aa13623f4c42f0fd136ae2aa8daa8f6345343d851a78b8e4e9a8d1c4cf2679467e04f933ea33300d49c75195874a4afa7c1c43b1f053ee60378fb88f5307843d442e383c20b8a13ac1df04e921361e7884c88bf0f3c22f4831879e20c28b6c55f0f0537c62b18df09b1f158c6c74d9f874e367a499c079126536862fb8da0a2af01c494050978be6481a844c43123f5376e84b873f0e8e1d1484443158ad2) (ReplayFast.packedGroup 6 0x72495c8205137226d45af94c7246e0b442fd869526d24492102c49f04ee0e941d683c725721e443c694091b0e0b94889808b0ca60a940f182051ab236041138d77156e2ac43048dc09ab34db46ac4d87893e09dc1d283ad078e4ae40e487910f1a50246c38f2303d20ba4a0985fb0466008ca7e83df245a0a92a09c277075a45c49df85a1246d4ae61d2820325825002791c277226a3c8ca6392b89e470e948bd8f23040a0a926c3d40904ee0e941c7808b1bd2194c15280d903c60814a098d591b02361a6acd13522f63562a09d36d00ee3b6c119536d8116194c0d28277226a0b2c23e807326da00ba9cfc5fb0d31127e0e4849ea717508c34c4d818bea3602977c5f50c79127e1d2849f131a26445c28b5f2a3a2f34341938b17460b941d583c70f1a2f3c304951f05ca534c977818502f63714a09538b96be2e14193821327163f441b2949b179d4e2e11792d3273e17d4711901f0496417224fd51d093e540c5f2449fa71654741d28d750f1a0f0ca6d82e5074a0444a6c82112a42039ca0e849f0ffe20aca82552183ca0b945048cbb197a1824a8fd5212a3e4492a90c5ff0bea3a82a8fc705074a4da431e8dc1284553662af82e506a2534c8e6c70b02ca47329c5d38b2a3a53629eec79128954e2e193951d29364e2c1b287132046484c9ee86092036535e2f894d70e654e2e6a88cbd04264e2aa8ec3a525631e44958551b876a462a473c51b00ee239aa8cc67d2639545e1d981d6aa2b1c4490955138806122a903d2070ed54f8e26687230dde4f32979d2f327c553cea798b5ea823066c7a851cb8abe472c98e4dd183420c5434a8697032e50446e855118646170c0ce8266aa1f34343888d06a5732f345d18bcf0c124ae2a86c5490a8e145aa7ec3a5040a19e415254d385ca0d3aa67d075071d4c9e8798e56a4d30444a69932703ae533c17282310bfe49a2993cc9d180608bc11693270bea0204a7e80e711962ebaa85c19b04b94a8608892a103ad54269ed88caaa0f395c6914e039c06396408c8eb4aa0b4f6415c5503a922306a6c0cd810c795406359848a9b030e946c054fd9c0653f47574d879b0e356aa69d39f00ee0b94a6954cf80fa533aa7fce031c02045470d54fd84963ae2a7dc61f0b5d53e683a8739055153de2008db0a9eb368428d54f3983a53c63899212a9df1004a764e0f9c1e384aa76c565090d360610285c5063d35ce6c08d69022635caa75c67d091553a60a3831ca9cf01cc0588015021d53967e28194a9c7125c30386aaa9b7536c64954e189a6152aa6fcc93196a2e14a6ec55d1cae05b48e554db9a1652445d154d997ca306ca488b5ea9af165c31e54d586220e3aa69c2310bfe066c1a954d1828e067aa67c081119550563858786a717039ca0e8683282a1ffa6bbd113281206949c58de8893f069424f8d76a99b037490954cb81ce484aa09c3a5071e504c0ad91aaa99301ec83a54c784ee0b2c89a80dd0cfa531687a8d7aa98701dc77053c180ee08ca336c66d0d1a1a449e054c1a5aa0d0aa5fce731c3a044c75b54bd8fde06a230ac4130c2924e603b8938a9231a0ca0e90f5a1ea4c72a45d4230b5e48741128350a5bf46ac0c792dea903156c974546d9a1633ec3038d0ca3df09dc8b7466d8cda47ba8b7c3b522dd5196395819106a551761398685057551564828516a65b4cb48b3822d28a3020428d4e0f9c1e08f47295447978e3f145e05427828e509aa1ecc1d288e2fea98ac68326294ff680e8f890512522a9f8c857078148a665e941d179d093e127839727e20efc42c87ef10ae43cca2883a7022251bc91482e507620c8437d86f30e0a1e743bd93a10cc60e3c13493fd18ee4f1c978822918de06248825229849e0e5c9f883bf10b21fbca37885721e643dca2883a7287a1bec914877d0642312c33a866307160ba472b93c718de3f1434b840b28521594247945f01ba35eaa1ec24f072e4fc41df88590fde215c87994510f3a40eca3494811cae031ca1e8c6ea8a30e5c1df945110ae216487b90f30fde208ca3682e51d7a5194a0e868328be1e04945c18107664a2aa28c397077e2164a3683bf10b2208c3f7885721e643dca32946f283a1a0c97487810a7a156c38590eb189631bc5b987130306517437d83230ed2445c0cf516f8d2645ba9f8c24f28a24fc2a1ec111287951461cb83a7289619bc3be87890e0e0efc42b885921e61fbca2883b105ca0e9c1df88590fde215c879866f0efa1c1ca2a8e6b043a06041a8945f28c71c2c8b65455874e0b941df88590fde51bc18e866f0efa1c14383820b00a25252a28d46928aa4d3c63b871322da50b4a2f53f1849e0e5c1df83a70cde1df438393f128a20b9442c88230fde215c87b83a728de519418e941d28be06046d28255033d517e5b98de5178151461d3866f0efa1c1c36f944b0f120e5c1df885b0f66216441187ef10ae43cc87b946f28d25154a328e5721d65074a2e8b7318d231bc1b1871303061d5c2989463033d4fc6127839727e20b941df885710b21fbc41183a70cde1df4382944b0f12517ca379465063a51741058faf06da012c028846d1c2a39bc25b808f018e31829f8c3a70cde1df4383944b0f124fc4a48885710b243cc3f78823072e5144a34946504265174a5dcfd10e264cb4811424fa936093aa5cd2fb011552d633887891b3d))) (q (ReplayFast.packedGroup 6 0x92c73692ef1ce9566e10281c91b760eb41d38e012abe0e24ac85599822254f4009815b00a649dc1c494ff01ba04742488468ab170e9c383877caabf08146dd945f2b16048406e84912abd565e6258bdd06ca31daacac0dd2a25564e5fd8b5f1826377ca54529b8c124a6aa2fc7d30faa1fbca2f8ddf28d156460ce9582ab1f0e9c6dd958d875a0f1aac5c11b0fa61f5487b87ef1af6517aac4c3a70df61e343bc55879b7656161d68791074e0f1aac1d56300960c7296ed0f325b956065508565223537466e882d4aaff1a4c9a853cba7960c7c2e4876caafb101c22d557b8b9217141915579880251562b29454aaeb0434aba55778cfa037416755758d260b3a992d325059d55ce1f284f2aae321843c2556f84fa02f2ab6c1e703ca0b32ab5d43516bd55a63da86a6aacf40747c4828d1cdd4a9e2af92a6aacb092470a5563863a50c41055561894a1b12984d237059602f4984555f859653fc03b8e02aabb52342d7555b84420b3aaacc71f0f0d555e97a8784aa9f1a5434b85aeaa7f54fcaa75555898e0f942785553a1e6546487b90f31af60ce406e954d10955546879931caa9f0eb41cf91bb28ee0b42aa6c26905a1552ea9f953caa934db41675547831e062c01755458712043418a94ff01020b2aaa1c5f50ed1550617294528673157c8b68339036d54fe0278051064551de1c4827d01b6013ca3b54f3a9e62feaa7fd4ff05a154f68dd80db003a09f49b794ff859617ec1194e71818e31da701d4ff1c06044c08b8e70aa771c4c3aa55398fde4d3aa9bc8990a0954d6267854aaa6743b4a98c395077d54be108834eaa5b088c017552b8e161d4aa32c3b328c9549e2528488a9d343b472b5277a86249dc18e54b78aca2922a1ac55f21ee43cca1a5431863a174c19041bf837e2372916c4a5091a1a2c91652bf85ca4afaa09d41328394c5607393152839504e4008378a5f70c7c2e793caa587097c133807722e536ee1d38dbb28264b0c97d94b6a8274beca74540b8cde1df297dc3a71b764beca0992c3873a031c135943128164b0aa09d41325f6081463a9491289307245b952fb83924bea9ecd3d925854bee6dd83a725f6549c3c68cbd2a561e340459448aa570814616839d074e36ec65a94df25e20b9448583210fde51baa24c205185a3f14a245529a1e645b2a93c3a71b761de29fdd3fb052954961088350866f209c19b547582b651d2a91c19129a550c61ce87ed1042069ca18828ea5870e7418f832103d6051c96142b3a1e620ec159884aaa4309ac147551fa9023f14637551d8e161e02961d2c3034d50c60a39430aa3711bca8bc4692a0b014c8dd54838c661db26ddcdbb290652dc063839d0e0e1bec1d3824f193a34746f287f3104a4c2c32994fd8f3a1deaa74c24f1939520e3838dbb040a520ca5b80c7073a1c14379870705e6093c5338a631a3a379401b80dd01ce2ebc2b492dea9771c4c26285250ab6141aa5bc205049e315aa41cc9d185a32bc51dc397290507de39c8013237500de13587ed0fe61fbc3db882710961f5c4128859057a0ae40f0811b052a0a3c343868500c608ec2dc803703ee2014885924305c228ec5329106a2071a0c88192e8a9431a0c15e52fd8fda1fc4879889125fa1e12a3fc6070d591bfe29e87848ddf1bfc377920c9b03360414754678ad24d4299ac5670322071296fd20d26a136ee0e492df28fe09ac38386fb073e08149ee946705ca0eac6dd945f179a1fb434190f3104e0aec3c082112669519e6dd8bcf28be2f345d187ed21e646026ddcdbb0fda5244a33547fa5be1c1c37d9449995e37943f690f321ee32f45c2855f036e05948b6870b0e26324c918c2e524614b7e1028b73185a4b7ca09c39f27b94db62ff8732a5eb1edc48847a58f4a025a96fd49118e94b3e31a86caa5874fec14752b9832e0c72950c2471fb54a76255949ea4d3031c5b9522d894a123434785af26d63b7e2e884689cb347fc6bd4dbba1ee50726cac0c71cb10c4e2ae8dba840b0c4c0fc83a50cf6478c1d28d75022208140eb949b049e299c189879d0cf607e41d28edf29420c741528d9501b205541c292de9e470e5ca244dd191ea123a24fc49f1f264b3c70f449f893e090c1248f789b371d5427087589b0307aca744d778ad2446a189cd9b1b0208141278a6714c60c4c1728d770cdb061497a4313840a093c5318a671b02366ca0482770222374469583132802075c9d093d105a240043368d230e6a1e743889070862708141278cf1180636046cd8dd11a560d941028277074a04449d0911106260a943b790249ba3298c533940904ee044437d940103ae4f446e882d09b373604102951a9b0f0e2418982a49b033604102824f1806327493492a119e2084c7e88365293634aa6c0c2050222545ca3f8205049e3604a4d8c0319e23274109934d1a562ebc1b280e727fd36066018cf1193a084ca5a8d2b06ca52ea102c3a5040a07e46c08277296d36061d2820503f236046c383c70f1a366c1729195063a4b0c3798705071a079c13d819729a60d4c11285af155a1cc4504911b0ace52444c84d9b840a19ec6cac1f9074a366c1528d95063a09ec3798705033a097413385f5013245ca6c3c3a507060e149618d749b031e44338929d078d35667148fe304763e7224fce0d047a3842102c3a5093e0eb41e3940904ee) (q (ReplayFast.packedGroup 6 0x195c6784379ab8e242c1ce82d906f21edc6f28d1d1f8a541a32bc26b2b8e20a43ea80c7073a0c9c1d981811196037415e82b902361a1c342821100c6490c6d2881105ae236c417927b104a0a3c0f88656abaf011c0cf55c7818e571aaeac0472ba7013c0cf42f7818e0e7417b81a69193072410288c9199e3394642839d077e43ac42b853d2ba343cc97448c983922322ae7c0dd0ad92326464879d0732068406395cf193a281450483bf10ae216487987ef0ad237940d38caf028e0ab487f854b196a132c72b84f719260fb41d981812a11573e063839904d657349a7853d2b8e242c42c83bf25d234a2ae6c7ed0fde43cc42c83bf1a521a0ca4083371096348c67882d728c923261cc80c71192327481283bf06d2216465e87ef1bca069c65783030df241ba464c26b2b9a09ac0638399034e409417bc2ff05ee2322ae6c0c7204a56ae1cc95aaab9717c41aa55c98e22408aae3c39d0fde208c40f81a72b8b0bec14755c3a1f24a228ecc21d2255455e03891d922ad570631c8264a6630ec410e95c1100224448b6931d0e1619f499855c18abe35ec0db80dd02ca56f6ade8da8a73b04449ce55bfa94a0b42adec3891cd556eeacc8bcea87750ec73555b987625662adbc181033e0224a12811aab6b09ac15c881f04220b5c6d255b38ace06448f055b198960d6c62b55af85d639aaad6c3bf18ad4a5e341855b252d56ae3f687f310962094ad255a982224bc467084a51ade545c2b6534380964d0aad3c35104220aeaad2c37705ea0a3a8d7c71f235e395a3d7c149029a1ebaad1c2ed0dda3aa2ad0c0d901a200bc8b582eb02f64b42acfc1ed1cf647147ce559da1ee35eaacdcc3d06d631daaccd0f721e650d41c4917cab2f1cac0c488671ad6146aac9cfb3054d563e1548269103d561e3c08553178e1c2c0c491e0ab031c2c3b5555f8312552e2b291e0aa8b15a48f0553f873615440a881aaaa23159c0c184c72a2154f60f68e6f238a3e22a88c70b0a31543ea148e5719c13ece02c8fb29193232414754d98fe252ee41b8306a5ab05b42ae834125aa06da88ec3b9223a0c22a47c13f062951de05f846ca8df4094a36d46d198a0d9c678546d86ba0d84667545f86ce4092a2bd13f0615501ea488ce48dfb1bf42d751c185520a9406c91c0a7b30f5c1e984f0a7971beca2753bf80a2013c18e5281aa1e45be389871f1a9938060638c569b7754a442b424f872a0a42102ce01074e36ec102811103ae06841da824f2252315c53380c725025504678916f277e4f2ca3a93d905ce4f448008d230f3a08141278c57073a031c1d38e5712161fbc411946f1bca0c8c68e81eb1dde194c14953cb8df61e729dfce010222093c6dd81d72502550467883a70ef208141278c57207634746f287ed112a36ec37d8d2b062a50a40b294bb1a4545be9408e010222093c0eb83a72816299c6dd86f30e0a0ed48b7957504424f52940c2051c0204441278c57018e299c6dd81d7076a0e9c0d09129250204447008205277e093c6dd81d727961e741028c57018e36ec1da81a1074e1becaa293d8a79733c40888c0303ae4f2ca038d2aa7970ed41d386fb2a8a4f2a9dfc2051c0204441278c57018e299c6dd81d7076a0e9c0d09129277e4a06172928123fa4da49ec53bf849e300c1028c57018e299c1d38dbb022233c4a2687891a560d94737954b2a7a013c02886f30e0a011c93b8f891c2a0e248de8249059a515c9df544f874e4bec3be53fd80ae0c72984c32100aa0c7a940c2e50452534c1a881bb0bee0b3a730ce6d065e3982700cdbb075a0e9c700928105ca39ac10e819b032e06241a8938111e20c82940c111040a36ec1d38e01075a07241e392810ede51d49fe944f0ca6022c894945f07120b9ca369308a8bf36ec1d38e01075a561c0e483c70f1a4a043b7947527fa194c045912906420e3c0cb819d02aa09f4a2f946d93222914a6e9580a8bf00bc91b821f010e0b3c13285f9080a18eaa27c65301160eb4a9f9477283e46ec9d883df05954ff61009510a50336ec1028111250207a41c493fd07a611c4a0fc0290036036a9fec3a70efa1c14379954f059a0884a475281874e1df4382958b1b760814088926925024a6e98983f108e14a06a3b80db034a0e3a934c1ff289d39c6aa987ec9c0339c47008dbb075a0e9c10282e525f61dbc1e34e758abe06da700c111040a36ec1d383ad1ce239d417281c91c0249a43be86f30e0a53646f4822923fa031c9e34e01822208146dd83a7075a39c473a82e52b223af4ac4958703921df437987051bd239bc70091fd25025674609956b29514a065b993c70452536273ac2e524ee056c0cb80db220a0d4c0d2827d241139c6ac79589040a561c0e48dbb075a0e9c94d86530ede022c97d912907120ba473a8e71283e19d406389dd22ba2f74304954f20364bbc1664e75840a0e9c97d8389022236ecaa586531cf239bcacb839d0cea4ff40af92810646190c0f58e75052651b43a688212aa62f3a9fec2052b2e557cace9592a5375624102958703920e9cac5877d0dbe4ff405f92691ce2157ca0f929b292a559a94dcc7518964a6c5ee541f818e565a9fec3a7040a07246dd83ad0222517c737953d2b32056c02887d321e6507c1ce93fca8bf0e9c3be87052b160814ac381c91b760eb4acb945f2b265664acd959d847e) (ReplayFast.packedGroup 6 0x20fc2b28de5034e0d046098dd1028e05948f084c7208e13d2144c5ed0b7207245af87910f1a307460d89b9136a08145f880c7006e0eb408882890d9e56640a886e106060bfc3f68c13238a3e6441782f71f8a1c0c3788269182e553c16885d38e225332144c5b9040a17b40638e6f238a07245af878d183a2fc41ce8037075a56646db8f890fda174c17d83051bca4c6c60982891f8a207c60b890b25e11b3e2af839d034e1fb43f987f12b5643dc87987b5106e0ddc6bd87830f0a4bc406e87430e8e19f460b925f061a124437145d3834e3bd43f6804f21e655ac97882eb182e3f140b145b9806e17b40e480c7073a1e341d68205022216e45ca8ce70abe4cc466287132aa653743c187ed19c224446f281a71002336c0a381b71f8a05940d28d6d01b64ecc0cf45b98392031c3c683ad040a04442dc86cf018e0e7436b8de5034e0c0c17f820502221b84417880d06be51a47e287351a0e1c447cd906d0ba60144107482f834a367402880da8daf1fb487990f70dae0d7c5d1917d04d256aa36bcbcf2aa63432367c1c90222081406385b90f1a39bc3678ef502a236dc406882f0e26408c39a85651f8a152c5e086d724261ccc89880dd2ab520be6db8d011f8a1cd4ae48d06901b2f3c6868d4729ba1c3e7e28d4c8d9f36dc1d683a3022206740278e152376036c757827d022e0e3c80b813b08ca1df22dcc78d075a16e473786e1043a0e740d386cf2b761fb2370c2ff0606399473c90b310191b3e1ce81a71cba1fcc3f8819d104a20dc739825d2b4a1d3c0f5830c8b7308742dc8da9119246ea2dcc21d071209f473580db033616e232ac6d10e6518167e293648bdb00dc10ac3a32b1900de10a803716e630b41028c3d0736507487b8857292231d48ae85ed0f2256b22f6d3292b59085601b8111042a075a2c8c6750dee1dd210cc77b0ef2198c33a8218842f56ac17b421587464f7401b8205042a2e546728c8504d64c5210ac82f1976085c5038a03006e2e145f280c7073a0e8c2af8a2501be038c3708de5269e0bdc0d38caf0a7e0ddc1378149029a0bfc18187af0f46228c3f288110d9e1e3465e835f1fe2085441088e311f20a4c32a88a50b221a043878605263a1d4c355890d1222125c2f688010a6a13f40db48a58e1a2294485916c8d9f282450294850ef61de4149866310421b3c7b146e1806e2e1451280dd0abe031c1ce87ed0fe61fc4ad590f721e61ed441b8377036e0594370878d0f0a45b465e867d0e161c443a38743196a15949a991e1080232bc6538151092e0c34371c2890d591b8606380372b561fb45f28a09140a2e141d1877b0cc619d43708cbd06be324c36783ab286a0bb42d746e187461dec33a86630ef22e1450286eb27ea1b3e2af90f7036e0594879916d1bbe1c2c649822506a9085e4178cbb140e280c01b8b85018e0e741d18a2501be038c9038de5269e069c657853f028e05240a687af0f461f9440882170f1a4e9c7f888211066238c367931d1216571c37086530ede1a9c92c8607194d1b861d1877d0dbe3ea4144931a8d9f19fc34086e11f5207c42c882fb0e1a45b4367890c8dc31b8437185908d9f3ea436781f10b213fc62af90f721e606dc978916d0e2605d210bcb8501c628245028be50ef61de43318f630bae085c6ec8ff11f8a0894a6f5207970a0e741d187ed0fe243dc879883724524c745c28cbb144a038c06f9206a4532e142af81b702ca1e348b692290e161c443898cb529b615941d5835323c20b5c65781510dca0c2a903c6810cfe1fc441b87f3104a1fb487990f7170a281c50180c7073a1dec3bc86530dbe0a54149837703e20c2c0a887af195e164437c92290e1a45b2512c0c70abe2824502839d03721fec3ff87ef0fae37940d3811b023a32bc0a380890922125c65383e52ae64964234845508ba132438186630be616ba417c26b006e571c41487fb12160e74a0e8bcd0d060aec108882f269e14f4974482f8fda212c16b82d917460eaca8e8350806f072401b8a2518ae081461e839b077e081461e89d913ba044442c87ef2a7e31a433781a1105d289601b8c2d0392315c0d08c75040a30f41cd83bf10ae216487987ef2a3e54fc63448db877e215c42c90f30fde4ba429e81ac919302942dcc05104b90de63378d6e85c319bca8d42df8922194c36340379192072401b8be5193a081464282df06d20d6c65e8c930f1218d41bc8caf1bca06041d9942505c10de637c876c85c3031c3f987d7023a124431a8a09140a1e243b6876b0dee1bac394936b240d0b7e1028c85018e0e746f3885710b2217441d87ef2b8e1f5c6f281a706ee32bc0a382df19260b840cf81a10112027c057811b0242037424885691f8a12248a9935085c305940c183410e3e32d216fc3b32b6d00de46481c906f208146678a29144a09ac063839d11b64d14662836319ce1e2496f87ed0fe600dc413884b0fae209407080e506520b8416f828f052a0aeca2e85b90ca619f4343888329561b1a9a2c205199e031c1ce83b303024d14a128036a68b0e7410292df19ce19bc1df90ed2b514b7e3c482051bca336c337927b8df21dd246dc205144e28ac06381a10222379c9a288590ca61fbc6f28cdb105f15a42528d6f08d2152c1f683eb099246ec96f437986f209ac32bd5c710b254c21bcc1c904d6232434d81a106f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1745d1835f0e26407c898902280bb08145ca953f17821a0c1cd8991131e262c4c68037064e22ac485890d121e453c415805d01c2039413880bf018a2044ac74271864e08145ca953f17820e6c4c7898b035a069c29e853f029a0524008832502de09c45e394470312362a138c7110a12141c1f9852b288612841f280af08a901761cd82bd04d209c415480bf2b42069c08e811b00ba05340a484970f4922ae34192f12b0e4ba2448cbcd0d062f3c4c8898d21e6209c8c092f10f02536c5e3870b0756481c425826903120aa41aa835301b2034450142bf806e001c10282bf172a3214a0e90f710ae05dc387cccf0b0f0e5c1df42bf806e001c1cd82bf0b0e32749f592168b0f05dc01b42bf873605dc15f94a302ee0afc1cd83a9077e216433d87ef1dde54fc5e042bf975e50743fd87ef2a7e447468e417787521e346ba41738ab65562003c037040a06840e4800717e226d46018397057e05dc0b942bf806e0ea41cb8be5040a2fc415f8bfb06b60ee442b88590fde54fc6ba878911210afe1cb89b5040a2fc401b817787660efc42c87ef2a7e3ea46094007839200dc15f8007034208140bb8173190a331467383970cae1c4c1dc885710b243cc3f791810f06339429e8671094a47c40d6417387520e4c0b98c93197a0d6c38983b910ae216487987ef0f0654fc2a98d75224a32bc6e8879c82e70e4c1df885710b21fbc87983932a7e05cc1b492f1042e161c680421785b2085a2c3cfc51a0d05de1d48205193a333c6788d2b07360b64389835f042e1fb441988f92a7e34746ba867b224a1e7436f83090eaa07ac30182a504d246c445541739a1a351c72b870e800f0afc0e4931b0f3a4cd401b8205076606841d491290ce2001c5158ce7072e0efc42b90f325e235b46704007876606841d491290ce21a6c1c983bf10ae43cc42c87ef064e06c4142953f03024d141b492f1203a3cfc2c388d90fc605dc0038172a68b0ecc7d48d46a687100422d53359a56299c1028ccf0766068401b83a9225219c499a8d1d2a7e1fb487992f11a4635b62b48d6f0a96133c6b65335806e0ecc0d083a922523ea2186c4c72466145a15fc1c9006e081415f830d190a324c64e839706b60ef442c87ef242f54fc657911d8df24492186c2bf039200dc186931b0f124d143c483a9034208141cb83bf10ae44746728cc50d06236c7e2867b066e02fc1349495055544761cb83bf10b21fbc42b953f11230e5c1d4867b224a3bbc36f8d011a8a224416c88db03d6212c05f93b491230b641ad911c8b7f1fbca9f430d857e072401b8205199e33c498a87891a521a0c1d482d90736299453082850cf6449477786df1a3a54fc2a881510fda1fc4ae690f3106e224413992e90f020c342a0871d0e3213a42df939911ad22ae4558e570f02544469142bf8766068401b83a92252072410282bf190a32741cb83bf10b21fbca9f8fa9195d0afe1d981c9006e081498d878926864d142b3933503221cac43380dd23c208449d38ce5072e1a0c1df9217057d4e9e1c983bf10ae216441387ef057e1a0ca9f8d44a68b08149a28ce519c20e5c8779480a68b0e4c1df885710b243cc3f7953f268a4d7e1569124a68b3514a408d3ea6870ecc0d083a9225208146678a67073619ec8928eef0dbe1bac37b8d1d291654fc0a882d707120bac3f88837061a07ac6b682aaa63700dc98ac3a91ae94b7e0c088ca8e8f03743a352d783c6079412f52298e561daa903c37705ae569a8aec78d078d455e0a894569fe307ec06c82a69f5306842b4854b2236449433d84cb09d635b42384dd18ce612949af4d6d81b20344aa39508944b0bac1a94a0385d654b2464c491092e11a41f28ca690230ddc16d82bd0576039408a87a30d5620442ef9242915719f4ab0474784220afa144c68320d5085e38982b2806f085c01b82890e8e462a452c36907791d1e62b8205187a4fa462595b10e8d20f633787748e8f081461e839b0772215c42c883b0fde54fc63481a1062a3f140b28c6f0e3e22aa144c217040a30f41cd8bdd006e0e8c1d6828918960724ac68b730f1a31dc17bc71305ed0a269989448842f0a24088821703ad195e1ad836319cd17b61e69156867b0da46864217842e0e742f683bf10ae43cc01b8205067a543c662433d8bda085c01b83b5062a0434a148165073a00dc1df88590fde571c9a783770a7e1d1c19e835b0cad0cf61ce8211067a195a10bc5ed051200dc1da81a10ad20c5408681650a9650a42618216905f02bc0cf46cf87a6507c9b14657873a081466283bf0d9e195c33e954c842f08146678cf11a460b6410b871f0ab608441a1883d107e571c48682692b7d2036a7483be8e8f0e741448037042e195c13482d50cfa0efc367c85710b243cc3f786ff269d085e063839d055e29845328cf11a460b6438f855b0d9e0d041a1821704d209b416a867d0f0e242c48687ef229e069c2848149029a455a10bc0c7042d1b3e41e883f2b8e243413486cf0f0d1b8e12f934304c91b8637c87668daf0594385867d225517b614481110bda075a367c67d05a917b69f480368b731ca410c42f786be0b642af916d24264c6448680dd04d220fc96b82ca851317b43c68037075a08141ce80c70b722fc460e81c916be157c1448bfb287a53cc16c835f0e26537498c890b121a037460b82690fde) (q (ReplayFast.packedGroup 6 0x4484a98486190c24bc2985d46d26154bde2af90f721e6209c0db87870576059497b54b7a5123382a55d569121d528e0f68edca9173ebc104946fa38a11b2a36d5d1104151a6253846aa8bf0544a6c953ea36f45ec2f791b6a8bb1b943a3545b83a2515c0038b15169a07241d183c7075a2c143418acd1646516c5a7835f2049516e1cd8b050abe2c8c16c8095168254fc3f690f721e6212c9448d7b036e1e1c5a382b102ca1c2c1998fd122ce146a414c6830abe0b6446c826b12161fec41454578746397a6e8c21d01fe0b2a414c8290f0e374415d544985b22362a23c185044e0d52a21c22504c9510674f9208a87f128423440998e1e02642d7543d843a499c6d45411865e5042a12d0b3041e173c23453f5a8da2fec5f8835b18054ed6012801f021d462688d9188a74f0d9c1b58d2a81330264014810ea7330bc41c753978cee1bdc3bb538f83da3e229a2c25f04ba02bc31d4f0186020bfc780533586d63e9298fc1ff014a097295dc6d905e146b638f8173235a4aea948c39b25214c6e0f68c02a523154494852fd84260d949cb92baa56305ecad7528f90c2395a903c701243538060b691ae800f4c5400348db87360bda14ac6df0e8d001e9038205052a001c6728bf1187a0e541db82050222075c06388db190a4fa4a374dd9983607b463a45b9841247148598470800f0a54a2f8006852b481c1028dd9199e08145f8829507461dec0e48b95040a33946738609187a52143308a271456198c3bc86df1c02338438892f12426242c486890f01ba1fbc3d987b51bca1d4c96286a719b614ac248867d1ec6544c66a4295840a30f41d1809519b637943f690f703922e542af81b702ca081461e83a3290a031c1ce809519b637943f98825261632141d68bf10cc20a54134838f144e28ac2dc92fc9c03172c8e64dd9a562481c10280071c02481c9478c750746001c63b8609040a566c6ec90930ef619d431e85f10ef24d9484c8fc50e2231ba958d207040a001c9588e0198ae3804acf52b1800e4c6c1d180952586312c1ae92b10dbe1de298dd207251f001c10281ed07463e7494782090eed4bf61028cc5187a0e8c04a8cdb1bca1fb487b87790daa050c0e48205172a4a249078ce08b730e8c2dc821904520d52961c3a307564572958cc4b18d24a9616c8746a42f0e8c04a5207846e001a8e6c5651f8a4a928abc2b71fc5438e42b95309f5315947df4dd1867606da6dbc393072a30f26c5c40d010d35d61c983be9adb17f48c44a03843a55d24c5c569228e483246cc26b0732207a464c5930b9e4b0a36bc0dd0dad22ae1d8821d0abe39ac8e6835091231fec3ff881f10560b5ca9282b881c307ec07048398cfa04fa41bc3a9071d20462e887088f6f18aca7d474787361d1a3d2c5d1247d1d1e8ab953e8e1f009c010810e86ef0ddc16b952f0571195e0c083548a0f1d1c1aa40e181b20a8a01bc6db099e0bc2003c037000e09dc10280e1067b0ea433d91c1224903963898dba81c30384072918a86130c24667865719890c26184865706790c26695835f19e10af6176835084e308741d894c6827f08741d891348277134436e40e5806e0ea40038037040a4fa4086867b04ee0ed416581a1071e478c12a91250daa04ec09f819e81c3001c01b81c901c20e841d6820504e20af45158a27172a339c66294c70e26537410f921319c203742b291710c8a19ec892954f224e03948f142bfa1ee43cc8be42bd873609dc322867b224a449c8f186df017e036406881eb057a531c10f8221057e2adc17b8a44857f078c130802f071e0bbcaa7955c857b0e6c5d18bcf05b20d7c3898309106620e487987b7287d09c61d09331075a087489a82771b5226444c686450cf6449489391e302161214aa780e584c2451a070c3a100bb0eb48ae4007840a001c02e8bf128822d7c1cd8d7b21ee215c07083bf180503865af8be5006e0e846ba87912a0503161c988a480bb0afc01b83a9000e081402e8c85197a2e141cd855f018a3274452885721ee43cc6bd878525e2037433e8cb51aea497c252879c818b0ea49588b85197a081464283a91aea19ec89280c50fda54fc65786f101c224444008b850abe06dc0b28d7b01ba32ec65e88c9040a03144718c8504e2039435586030c0e329c25083e5271d09c664994df06be36dc7e240e58cfa32ec4648a09140a0eac0728fc505a656846f440e5997632f45048a05196a1c44072906506aa412c34e82250942493c83040e591e21cc4112834f04ca0e2404f95a1055103865048a05263a45b4978867d0e161c4c65a8c930aca131c7e283ab21c60e2c1a882251ec5031665e90f322da4bc43898cb519260eaca1a838907160bb41528fc503fa1c2202ec2bf000e00dc102805d283a43dc42b80c501c21c3c1cd8671283a200448890f710ae044498e867d077e34ac9788d6f094a52dc69140e18752516a062c3a9256250743fd87ef040a0314a9f9406818b039ca4892131aa2351438587130e22536c6a58fc507560e2c98f405d800e04440eb803707524ac401b8007040a2e541cd82bf07522f34062867b11221f4c471805c818b2f343418bcf040a2e541cd87ed0fe243cc413883723024ba43c094db0a7a1c2c1d5920711562f04372815125fa1d24185405d806e44940038205172a54fc5e086f10cf60ea434182bf179e) (ReplayFast.packedGroup 6 0x502c9dc83d308b610049b48e671d4226f2b00c1e50462008cadf55ff86f60d4aafec147035157eeafb8a790a4229d2afcc15502f6067aafbc5270a5a2a32932c1e524c9511692881ac85c30a0c17084b30cde11a46b780d50d8a171c092944507e1536ea6d8d7a9f9305547e4413d827a067aafad0f325e157ce9498ba0abe3385c7e9823f202557ae07393569b5f15646d755a1ab422afaaf2cc8b29ba326aaf0c55926b95406255950108b5571e05f81a8ab63159428b559f8a8a123aaaec0830821007600e801301b51fe63fc8576aa5f2eb42908baa85070a0c2b5879103ad3a7e92f8410931745d428a428185021942141ce9f05061ac4347868b0ad206841d28a99131526be4d5852d135d53968278e1d04964062605d4e51812148460554e58a5a149c60852f38b5e09ec9795479abbe49baa1dc5571dbd49be71895e11c8d47562c9841085070a0c170c66f2b150a0e14182e10d6215a435e848c9b5b0e740d54a738a9e422a335c3a70ef90b8625282e08cbf36b42bb42e18cbe0b8431a959b04ca49bc33585690506498453984889d2b0e5c377c3bf1d2a2162335c4ab08b6475436292610dde1a2c8d0866b22cd4b7e2ab878285c312941704edf872e3d823cbc3b325bd0b8632f8797050650ec2a794790d8a498433e868f1dbe3f6caae82e10dde153c2b487690912144c465838306f64e347d7846d017e0c840a385570f0a52f448554798ad21acc246543b8cbe1e5c14186330d8a49843478edf1fb6153caae863308ba47547d786ef06464e340cb88caa71b0e0c1bd831e9dbf4b4c11883b3031e232a539d1670ada23aa32fc4a50cbe566ca1d868f0d1615a40d0898b874e4e3232fd43b0d161a3c359856903420e9c3be865f28f2262c539465f874e068488d877d0e0a1bcca3c91a103ce3f6c95f865e93170e9ca1d86b3034211748ea940b1ade3b7c4c583e9004e036aa1dc569050612329dcc3a70d161a3ca0584691dbe571c1f8538da8f21df274fc28328cd26b61ce86f58aae3d82141c79105050b8649189ad092a3aca141c56b05061ac4347868b090a0b841d28a9903ae068437a4a9983c6579237ad479281519ae39287688cbf26f44d793b913490b8614186b705c10a0e14195eb094a2a64141856b2b6257cc0eb839f0786057c08586c50ca6022c0cf866b0cbe50ec37a82e729c91bd6190831d0dea4e342a2959f071e3a7c132538da71a121ca97860108160994af88194a8770b94a1d831d24ee3ebc23555f38ad60a0cad88a9903ae0e7c1e1815f276a1b14329808b033e547408780bb071e539617294e4ab630a0c35c8d6f2b6211a2af8c01705ce0564ab14a9995320a0aaf7cac326ce2b4272dc4cb1cb557b621990a2a57f068495f55eb8ce2562aaf4c54f118d0a0eae683a5050619c4252940b08d211bc382805307e1579e05f954cabbf577c854841b216d57960f382a4abc7577c71895e1883238e2aefc42708664272aeed0191c3a09147c855dba4ba11aaae8c65301153f262678fc8ab9b129417055c98312534aadbc5c50b920c7a9dcc54d26cd18762e383f08507187431b91fb05054b6e389871f1a4d0d0e96d8342a1f306e487c9530a53b155c7ac508b872e3d62793cf5521160cec7f442838c3a18dc255845b0c3a18dc25586c50ca6022c1ea84031e4e0e7cacd82650cbe4dac92593b105820a0a925c3ab075a459a793c56b0956187431b86c5090210041ea865301160e9c3b794e12b360c84ab081d68c3b56dc94e84ab2b923c9c92595c9095656dc35c861d0a9e0e9406e83c3039211bc24394ef017e151c2a995cd277244d4a7c951d028e5744aec8d7b297a1feaaecd5d90a5214bc5df55d9978a14845e555d18aea52f445955cd874a444ca9294f8a49712acadb856b2496121a6c3c3a51b0d572625595b708b657248dd86b926255726adb84ab08b656dc25586b90c3a5724a4695c6ab93495400a55c78032006cadfc3a726d21df2addc5571b5d56de3c484ab2b6e19bc36255b789561ae49018468a9c30b9c17494e0ab630fb48dd55ad83c60794131559b83c6566a0d9c5590365540e8298fd91e8e3bf4a819018ab57344c2998d269113149c2948888ab534a2452e55a781aa00ba72dc2e71cb54a162e792849f930b9c7e455a195f64a24581559f9f5e13cc18d84f0802b0054009810eaad30e9419053a3874a4e8a54cc15f2ad12a0e0a390e494e72a0c299852f14e52a0e541852d153143a687483beab37079412e5599a15e430c2138e3eab1f05b414b558780f2012c05847f98ff206da14bc559052e06daabacc4326ba2c6aab5c5550ae955a60dd819eaac3056c0aa93da88af02bc22b555d933a248487589a8aab31fbcaa6c39703593f6eaa68fd11fb6092c708554daa9a387c1208e14aa9b090c11f901aa887510c693852f1a3554be2d7956d013154b60aa815b246d39867308e6eaa4b01ec03e94d2a78744a49e1838eaa3f4df45a285331669547603d8073033d546e0fc825caa23156487e54fba9f634842968d18aa1f2db45b7853116ed541e7ec832f1e8d540e2f28812a9f714cc2978d10a9e722f43dc83c0a9d32b742948ae2a9bf06e4a6dd0f727e1510e29485211a4145f687990f704ee0ec48be46fd8152188ca2146ed8dda1bf2a6cc0d7299b129c237546d891a152c264954ea243))) (q (ReplayFast.packedGroup 6 0x23044418873106200141ff50d39fe60f4c1ea95e31c8e16642d084130c760f541eb856521a546a69ec8522a1a700c428a4ff387aa358420b8e188a4757dc550852315253e9e92785129cab0f541eb8fa69ac30f4c70b4d5f87a63fcc71a8d61082e10946af8e54a19338b4837c42f1c7535867f98e3507aa41bc6b08e54a0df3fcc71a83d307aa241c72a4ff39bba39546f5c3d507a637ac7188e39082a38fa6f5c3d507a643241ea83d32146106c8574ddd87aa0f4c4838d648ff315643fc457d8c66114a05bcddd07aa0f4c2be80b70922160483784171bd515f61ea83d307ae3fcc357857d0a9537761ea83d307ae377424886af0afe02dc2a54e359c6a0f541e990d2a2370f5481950dd87a640aa869d0d31c5a107471750d38852105c71b50c9885a108484e4e35886238d2855c2e5074a4bb2853c1df03c2207a841d0071fe941be6f685811bf940be1e984b908d540460e48990a00f0f541e990069bc702bc22c4ddd9bba16046f14ddd87a6429c6ee8ff2a00f12b47b94ffb815e18f27fac955040a28aa7f9c57f2235201e7f9880715453fce2908a97100f126405588069ee702ac22a4f6b8aae1e126f1c3d31bc639562be911a9c6b0f541e98437084a426a1f1c4e307c5384e82b85031e8d024608980909c171c1c90d4dff8e9a2fd26fac74d2505372e02c914d270536d61028ade9b4713ec7fa93ac9b3308fc8d44d6d981e1a0c5f04d698bde48d2526c5ef091d17b60ee85ec91df17fc39841a98fee06a244ec3d51ad90f8602c83e0908717cc1324841947e1c4452647b180ee012c12a80b08e4313ec2f387208dd317bc359863e8b7b14bc2a68dd48b171a0c759450f8ab23d82022c3a7260100f637488ef113900c6b0f875d0ebe143c11b8031007a162c12d82591fe640448038f870b761374022458b8ebe00c4b1245139c6a588471e403d8ebe00c4817875f0062104c01e85132c3900f63af850f20b210c42c5803d04b638a22c5c75f0eba41ba01ec73d0ebe587c287905909ba08dc24e83010b163d42018c50f0ebe00f40189059209a104c20e87b10a2616f23d8d0a104b23fea2dec5bd04b236d440545bd886e384c8f987b0806300f428782370826587cb0c875d0ebe00c4850804d04b60fc42de908321a6135439e858b03363daa2dec75f20b200f43af803121421074b144031807a143c3ae875f0b7a00c44208df51bfa368c21b825b1ad121063af90590ebe00f442084372099210640590aa8b170cbc1b788411086442c2c545bda1ba434c6ff843710163952018d61f0ebe00f420985131b320cbc28782372c321cf418085bd00620fc426a836f1087210c42088ef221647426cccf6b1ee6366421b880b1c1500c60189282807b1d7c6e5803ca16b015c026819e807b104c01e90c90f6242d2864c03d1016104c28991f2a16b11cc28996190eba17c41f8846109da43fc44f802108ea588a01ec4630ebe39ec287875f21923f8c85a850f04b61d7c8f2803d1f39479685a850f0ebe1d74b0f823723ca41bc39e941125054796287825b093942d6855875f2169432612c90c88a1f1d7c287962b00ae013420991e5219338a485ad03f084a4162850d0a1216a42ec21090c8a16b109421b90b4a143393c722841d1c791abe35790b5214210a485d562b88261d7cb15886d2c3958ae287962b0826012c018875f2c5a587278ec2ff06023c72b0ed0592c3a40fab16d61f0eba1d7c39e851320de3f8c7ce8f51065e58b2b15c75f2c4b42ac817843120b1588685084312175143e3af90590826143c85584372c4142ae3af8e289c6b38d4727841b215538d620b84251c69143e3af96250a1e4164b0ec417205d1abe35790ab082a4322357c3f3083a5872287c75f0a1e40fc0958fa28a1f1d7c81f8fa32c32589409385f1082618fc25991f70a1e4d44357846cac4b5864209875d07e25894b1591f7033a43fab16c239250558ae3af903eac5340fc6e5880aac4f08e47f156258ebe4164209841d2c41588e27a90ff0a8a13248c4865107120e141a7873aac4358843af904cac4358642f884a50c7d587e3af9024ac3b429c20b90b4a3a31ba42c691d0ac3714846e656198ebe16426eccdd919c9585e24c854f2c2b15642bb8ead22d9584e2ab8576ac23158495e560f8a8a160a923c70b0cbf155c32f50839f1e434c180908290db23ac39588f4808b0114923886d07c558361d18776a4370b9490d4dcf85d2553c6e7560b8f1a4ca2b04c6fb0cd5581e3379604a7bb0e8c9ee52178f1a485ab02c78924f5580e3108452ac030e4c1b48860abf3198c32855ad8cea1c0c3be51b184d646c4974556d8aaa14a42ba5501873606aaa46c07d27093a7e74f848aa8c3057ca30539787524e5a823c75b208d0bbe082956e82770bbc09d54458d2a52329dcc38d0116194c1c082a89b2f55b46cb40ed80ce03b29aac55f26a922362ad888ca647020c9914eb1872e5112755c5571d6215d2215ce310856391a170c39d03590a0e17086b31d561ac414184b30906116c9dc5225831248929dcd58b27713aae170828309665804359826704ca56b4345868f0d62540411195f92c063aac2345603805256faa80c6b12b161a4c8b39501277158063c49600a97b242c0a394bca963057ca58560185c21acc14184b30d621a4c347868b2c023f6cac583a708d2) (q (ReplayFast.packedGroup 6 0x11446ac49a3933e248c4b289a301ce231a11ec78d13b905c60b8823d04724a824e0c929269e270249fc52926b9085610a81d10ae2179c31b8491127e277e3c889dc927f153c49f89290b1625624e8c39d236124fe2ab8577116222cc87987ef26c2277c97489c0842b18dc49f82150f1a1afc2d08599094218ea49fc21503a2507c1e980051bc624fc4e884710f1a031c3b78a851cfa39ba6f1c3d507a6378a558c0ff059d18de0e88ab088af0f541e9863708ad371607f848a956f155c9ae4841956e210438f8aa8847b3f4411e901a84b7096c2b885e6922f0e7c72f425b84b619f46e2425b922e124412d4e35824a00fa709c0bf026137ae1e9867b08d12ade389884095274d2c8564a7f828e571a529c3a725fd245e2b885e70a9e245c24885710bce19f475949178b4e168448b8ab70d31245e6f583d507a62a4c33e8deb122e15c42f3800512fe156452995511161294e2b885e70a9e15dc0e88a7e922f15c40028e0712fe554442b8a532a62274448b81d69c0f0f541e98a929bd719f42d385a10d322adc6f585710bce155c1ea83d7263a24444008855036e0594ad88e069c1302ac0eb4e078ae2179c26d854f0af937ae2b885e70aae00141ea83d3132a25fc22986030f0a243c3da86a70ca611a26e2c54f1d652ade1ea8569021a1222558c3d3283e11aa549ca9308a9144e2898958952716842cc83d507a63fec2294a8186b60e4ca07450f8a9e0e5c2874a7f94fe256424a8a8094ff1264249893e94cf1b7c3bb4a2b9e6a0ef24eec9dd262a1b3a504c363078126e60028a5292ab542c1a74915817e0b82403c3b324d91dde1d486710eed179e4dc8ab70bce3fd44038a67072e255448a83d326c602fc0d387ef10b222924eec4bd04b5179e4aa80050bce29fa273d53f2596139a4aacab1122a169c2d085990b560f4c4038a67072e26e455b89dd1fea25541b483c110b21fbc0d380bf018e11c433d93c693bb201c5338397077e201c5338397122a0f4c42c885d0fde1ed40d380bf08e211ac8178653092251fc53f49b99372201c5338397122a52741e983d70aa213cc54949b9900e299c1cb89151372057c5498551293926e6016801b07a60f5c0b186f909e126461728d5e900f201c4c887910ce24ca24c8c5ab0b3216842d38aad137228240e4899103a252444aa4807937228244038a2b0736169c2d08599003616ac1eb89dd041e4f7455686990d06407c6e28f9705ea46c42a9854a937326e440393dd28b5291633891e29373201c51585a70b4216642d58a4513721e3455b836b0f222ab431e92e4948b201c515839b0f1a29149989010948b2adc1d68a2b148a0bdc808480785e6201a6eec791207535861cf92e69abf1bec550c3a706412a5e3ce8006951b0b641af871525a9245e1e9867b01ae11c248ac14711fa2a4c0a88005210629fa47ec3d307ae13ca476c2e511c30eac1a748d782ca1c2c28d480783a23fd22bec00511ae0f541e985750aee124422a95fb07aa0f4c248857d100d235e53c95fb2ad5201687985570f061f463858e548e771c0493945e787aa0f4c2608f728ae3074c2f38571097e006c1e9802908d24ebc235425b87a64ce2106c25b04191b9e0e5810e8bcf1b9c25485630b061b9c25483d507a611542f385a10b321e2c7fd46e78bce16842cc863b0d4b1e2c6c745e787aa0f4c2b884a908a515c6002857103aa294a2b8c4a307aa158c24480dd000a0e5c0e5897f0abe43f2291d35510ad144e4ca80e7141504b67099032816f158428b4005816e04b42898523000a0f4c1eb819d09e5144e1ea83d70d4a56c223cc3ad23250fd61d6913483eb23843e880f0825b0f4c88d812d07e904be2b08582825b144c002847904b2446c11b90191fb204b4402910b23f2066ca83412d87a6144c00284792056096c7c8812f20a208dc46b81f5050a39cc096941e88f315c4827412f894a194c04583d70a9604bc23c9052825f001409783d70ca6022c2b8854b0ac615942b485e7209d1a960cd80048bcf006c20980050cfa446c28982370b42166447e863b0b4216ac0cd819d0bce1cec324d2c303ad179e70995028ae3446c1e985708a270f5481983d30a26413c2b8c4192055144e1e983f5082616642d0863f0036008c00284bd01610fd68208415205500161fa80050a26106c86e451387aa40cc1fac3d307aa00141e48d5f082616842cc83f50c76144c018924f1caa46a21fac3d307aa00141fa83c90d7e144a1e4d5df084a10ec218909e800b0fd400285e70d7e15c41e445e787a60f54289457187aa0f4c86484e3882e108c71944db8df24f621face351bd50f261ea83d324dd001620985a107aa0f4c00283c92bc63e9c72343c987aa0f4c00285a10826358420b842f1f4e38ea002cd5f000a13e48d485990b42104c1e983d52bc6391c31d80310b32168420983d307aa578c723863b1c7200147268e4b0d9a136c39e8d610b760fd46f58ddd27b2245454b83c907ae1b9c2a588ed08f2441c33f8e4889b70f4c1ea85131c9635842718e07082616642d083d307aa578c723863b000a1d7c1ea8e391c9a140c0cb8e08800b3fcc72593d921a62a346b084db1abe2a842a68aa3122e16642d0841307a60f54af18e470c7616ec6f584911c720f242ab80310ae2393445888b70bce1b3443f87b5000a192c32486a4800b) (ReplayFast.packedGroup 6 0x194c6c84aa9a1ee43cc6bd878515470374542c67d1be104e60bd818504290016002813894f300146e74a77800a4e8a53ac00525e528fe00295be94630014a154a11800a5582505c0052a59280600293c293fb0014a3646ed800a1bb24f6c0052a8d279600291968433001410c49df800a553a4eec0052459275e00294189383001490649b9800a54224d9c005246d268e00293da933f0014982499b800a4f424c4c00514ed260e00293d492ff00146cb4261800a09821efc00507bd2516002894492ef001491e4973800a46f24a6c005243924a6002927c920300148b548fd800a4daa420c00526d1033600280cc902700148d54805800a46823e8c0051ec516be00285ae805f001401741298252506a3dbc079088610447e2851c841b012c1064637809e495a116cee106a608b22f3c047237516ae2ef88128b4f0014acd87b6824f049c74f45a18bea09649e0459980ca1094480457da2f20eea2b8cbe917d60d8c5fa45138b261cc226dc3970a9e43a222bc4991ec10f5600282a9054a02e48bb43d387120dfc18e425b8c8617c4b0c863e842b001406795a68417119c04cc8110ef900b60028261007d006e1b983bc800b15c42f3802d12520f542ab83d3003602641058005150a25fc297863714ea1fb454188fc841702643e8820b2426037410a420b803600b41054099803600b404c820b800a25fa04cc09924260374105821500360f4c2b885e70a4e14a454242158ae2179c2ab87831222215412d83d50af21244245420b8ae2179c00d83d314f22aa429982152b7502662d085ab07a61cc400d89290ae2179c12d83d51082026453c8aa90a66082c4a684950af222c49aa90f70af635eca0e816501ba144c8ec89b306da53ca105c0990ae2179c00d8a7907a62aa4299821526ae037422b820b1545115e00d809914f215c42f383d3155214cc4948557042a15d445e87b9116243cc42083272a624ba44d189d681331c4400d83d3000a2a1200dc3d3125200b412d85a70b4216641ea85ab003612aca77848b090e03742a38457200e026426d8d7b242643dc420871110ae267c4f283bf22260e4c51844db88ae096c00d84ab29de0f4c2b885e7005a266c26d82150a5256ea22bc3d504b6006c255848b01ba53bc22b83d3125200b44c48aa913660db4a6d44ad86da0f0200dc02d0ae215f400d84ad03ad136e1e9802d09b515f61e98e0689b7266c388898887a715c42f389290aae0f4c26d87ed1162153c1cb81ad0aee02fc248846a89b7001449485710bce155c1ea90f721e64b7c38588050af6059428d854f072e136c53c84ff1eb1136e2b885e71252153c1ea90f325be1c2c87b88050af6059428d802d0aae006c26d857d11661fbc87281471c12067a402d0f312e615c440285e692e715c42f3802d09b6260c2a689290aae15f44c488b31cae1fbc4bb90e52a7e051c4c88972934728048be8a3e933f54c449449158fde24524cacdd512b322f43dc8586925324a4803895892db0b94a1a4959803626e2494c01b0ae200b40eb49238e1636aa48fc7892895235e24c85788c6f43dc879857b11ae1e0a00dc1d10035144e2b28a008037006c016c1a11aed006e016891f27ba256400d85710bce0f4c2a7867b08d212446dc858b125100b60e4802d0a261e3431b45138ae2179c016855727ba144c50584990a9e15dc3c69217116222cc4fe90f30fde294ca9f89228a27006c28984911bd5144e9ee85710bce25b44ca85570a2606e487b88b11b0525b62b885e712cb12642a7858a805b15c42f3802d27ba006c55c899b0932153c6dc858b1421248e4f683d78aae4ba2016c73d0036096c016870b07ae248c09f8e551081248e2d093dd0b321cf431e8ea087af00b42b885e704b6169c2d0859907aa16ac0e480990a9e0f5c388935314010f5e2b885e727ba16842d385ab0b3202641eb85130d9f12642c543d79d5e1d2475b402d8e7a072401689230ae2179c2a785710bce155c2d085a70b56166404c93dd04b60f54245848f092215942bb8731116243cc75f92e90a2500b6367801b0742096c1d6827707ae04fc4b2802d1b920e3a016c02d0b5651ac17849658e7a16842d5873287af096c00d917101ba072439e93dd12ca45d42d083d50b560f5cad8873092cb16842cc873d0c7a25944b69213132925b6304906092cb484c4b246cf83921b3c2d085a70b56166412d801b07ea026439e83d526a61cc24b0cec122ae41aa367c01b04b6169c2d085990b5607241fa809912c21b3c75f49618392096c00d83f512474f742b885e71416585c4b646cf9fc20adc834420b84b60f541054637803609261d0958c842b15c42a785e6841712cc24540299c1e08ec124900c80473e4c70f82452035006e2b885e70a9e006c0e8941f0392085431b84910ae2179c1e98023123e258449185590d9e25643048577116e1ed410586ac8047008c014423daa7222ca014c1c90052277c4ca40238c6e12442b885e70ab215dc45987ef116243dc10a81d1283a27041d690f71af6037412d85a100460afc1678389286a08ca014c2150ae2179c2ab8637092215dc45987ef005222dc3da81d10036507c1e9934f13ca4b14105c65308e100a69a7899e80371e341d1958d047a15c42f3854f0f1a072400d8599042a082c0e88637092216840168023005249944d181710c7e)))) (q (q (ReplayFast.packedGroup 6 0x1aac32985b10efa0aac46086df017e1efc18590871fde3e0c0904a7b8922125ca778a7a9bc719ec1554d9593ea24d4534949112f1292e73e80e72245291e34191ca943b52ac98e4a0f89fe45b24fdc5271b9927c60f281e91b49278e1d9952293ab154470449cf872e4f9a4e3c4c5053d270e0a39310850f215c42c884b0fde0a1c17049bf90ae269687b90f3129125562908f58929335ecabb931c92770adc7cb49318a5e356248dc5590a9e0ef4758885710be02fc87b8855037215dc06e8491026123fe1c983951385229676b8f71060a3ca22f4c0c7034d04ae79a84d2821f168c2cd81e5004207a40f1802725ae566c2f4819d22ee4d140cd80af134a04ac6d2895506aa39ac864837b0e16043c18e88a521060e5447f8997141e28bc135941301ce3a3c17a8eae91ff54c442b90f322da25bc3c183690a7a36aa452c95d124a246c495839522da43b4452412b8336180c0f289bf12622574492893b06c60e5409589510a663fa47aa833b11fd04ae4ae893106c6066c88d812b1e7e05b44a484bb0ac2363435c846e937f26fc4f189cf138e0d8c4ea89d90256363c35c8d9093ab14cc24a907d0d7e42324dfc19b137e292c0f2812b205e39824dfc395033606740f281e3025626fc1b18f3f1bce3e247e88e6f066a215c143884a937f07a40f180c71cde39cc1b4874f142639e473d877106392696acd819b0bd20ebc4d28a350b4607942d6873312d526968bb89352b36066c0f281e91b4a0d5473589790e16532c4fa48ff877a23fc3ac49279b760f022f4d17725ae17a43b0875f0c6a566c1d781e503c606740cd832306aa25ac49386a5142628d44e3893114820e642ab854f08ad17a696b86392b3608dc0ce819b0bd1249e0f2835512d6291a2f4c1e5124e1d748128f5120b23f8c8388f0509fe17a2493c1e30646249c3b3498d860a3bd2493c1e32c3e00c450e8f1d1f390ebe8cb83af124e0dec0f481e30df60c7a493c927075e465c1d5837b0b4616b40f481e30e664ae40f2896b92d626346f18f3e931b0cec6f58fd092d7408c6f58f4e924f0ebc8cb83ab06f607a40f18927134a0c740ce959a924f0dec0f281e903c6249c18f81710ec225060f281e31f3a589c8124927924e0eac52585ad0b461ccc0f18f9b1f121d247c849278756292c493823907864092493c5ad0756168c39981e51fc23f443a48fd8875f465c1d78927075a25ac4b3896f04d60e641d589751282258c16c9177123607544c687f526c125060f281e3042607b47bc4927a32e0eb40108027075e074408783ab0b4616b449389410e660f0c0ea89d5137e27c4a0e920d12b927c616c87fb1002236448889e3252627624dfd489126125060e88927232e0eb40108027075e043c1d5801901b627544a089c7137e24c24eac019004e036c4e1892b137f039c6ca494183a20b644df87fb283a249490b921b128126fe46c921713a9249e8cb83ad004e006401589bf13d2249c4f8921713f6058c06d80c71cb927c61d583ad13e2168c2d68733241a283a4b0c67d12c1486e16c839904d6212c3f6953e93ab465c1d683af1386259c4df89d52a7e1fb487b941d03a22492906c71323cb0d7c81151d9873209ac98c519783ce07a41d1919682570064013812b01b546a68d48e0ca32f0e3c0e89196a3a7078caee51d19f323f7c11d8e24a37b1d7c1a851ab9f1246a611f8f78a3433e2470a823b1fa1465e00c8021004e036c01f4a9983ce07a41d08a992ba20e3a8c9c67b07522a628bec5a30b3607940f181711f123f4431f823b015638528bbc0a92b35441e2b19106a2d70d6c1e05157877e44d65f48856a237072c48d511380d6067a888c5631b19441e3ca8d8ca1fb059473a50e786ba0d9c51a4e5d82a2397286ed5a91469219e0c48866a1a71be487f50c98b4607942d6873106a91e8617f87a12281427e3af863ca1071c2c0f281e91b4a259c0c49105299626fa830c37b069d2676063899ca05f031c4f1501186b64a92806c0a503f609727e6c7071f993fee798877d0b8616ba4bfc21d0fb90c465a7871316450a8615093b9075a502413b839f07164efc4bf831106420c740f194311ff5401e2a385490a293fee37989de8cf30b441ef82ca854319e418883ad073e0f1c7fd82a128b13fee1d691111b0e449233cd113075a444413b839f223e0a8c101867914620414a7f4f73840a2ce233cc39f04ee0a8c1d690e70b9e4ec489489df22e201f41fa431184ee0e7c1d6831127be4ee41c74311875a09dc33c90f1073e0c441c7831b297119e633c8f729feb138c716402380463fcc12395649fe738347d3c24b1f113dce1d68653011644441cf9129009e29e27b1c5af1aee17bc2294f358aca53da77cd3e727513b5677e8ed509fa3be2798c27f2bf13b86a2a848b02ca3afe33e91ca9d3f1f6408f4e7d8ab24ea272ac0c727f64d82726d5ad034215a42a584c9091a12247268d7709d61df2726c48d091235dc2344e49880256c20fac1f50d1138261cb93c50781139e254922a853f15440a884e685370a6c14f838e9c0f17c436c85ae9bd70ccc1978fe09bc73d3c1988f309bab029c050802e9b9f24148e44885883e126c442923a800b02e402780049b931c1c87f4daba76e4d3a6cbc5ef23a535de32685f90b5d024602f8033012135662a6857497d3157c5544ab9817e) (q (ReplayFast.packedGroup 6 0x1d7c80c8351004e10a420e90130f6e4052013c10f13f2084c51c401980560062010c12706f600841db81e5021e078c0b8880d03d20db41b387bf237a28ba00cc127101a0084087801903c6009c3b983a7075224ac06d892506ce559a093c80d0042079408781e302e2049c18e83af0ec200ac4958367126a3e24810819d13190ebe01581e303ce07940878171101a168c11b859b0c7a1ae4152831d024e00844ae892b124a0db49c7431d824e203401081e5021e078c0b882370b46166c0f4831d063e051c3b0863d072e00ac3c786ef12a1049e406802103ca043c0f18171046e168c2cd81e9024e0e5c1d7831d063e051c3b086410f1e02ac78e836d0dde2aca1d7c02103ca043c0f18171046e168c2cd83af0c8202ac7078f1c875f20343c48127901a00840f2810f03c605c411b85a30b3607a431e863f22fa1d7c3b080ab06ce0d8418f8d5d145a284c89489f107620d544b789e902ca291a010c3af03a223fc1d781e5021e078c0b8880d046e168c2cd8021142e1c743b0893501561ba431f86bf024d24d608781e503c63c748e88301235123fe47f83af03ca043c0f18171101a08dc2d1859b03d20c7418f815f0ec218f432087910f1e02ac52b8a6f14c614bc8e948ff874e23fa490c63307e123fe1bd88ff075e079408781e302e2203411b859b03ce07a450b871d0ebe0d443df8a351e3a02ac37482cd1fa2084c4fa471d875e079408781e302e208dc2d1859b0c8229bc055836b1e390ebe8c9810f0032009c1d789cb01b624d4063871c901b2504087480989c20104404410f901a464c087480d901a00ac0e38920901b00ac4908961135220341d7496192c6157c0158921072e07941df885721ee43cc6bd894922da1e1406e89a10e1619f44b0868313761e3c3c484b3136a26f4741854f23864bc429989b1239226aa722c3a70e112a4e13594a0886742b454990cf08663912406c0d71019383e1b3836d145d090e09a803b01dd00a60148e0f1f0e090c7e7507d8ab24d6a817d0f307ad3fbe33e94669fc743dc8798e7525c245b27dbc3b5106d3c760f281e323413c160fe91e29daf087c08582ce931723d44c54ead8f1a0e8c10c41078d9219343654101820e040401789ed2b5d3aa631a82650096097a73dc349068a0e3a73cc13500ce1e7a077c067016a03ba0a2c2eb028939ce0428fb69cdb17cc7e2955c9cc33f144754809826a202272ec72505da0d4a705c5451fae509cab947638df21e24b0286690cba1de43b1837d0c363aa42d74e078992152a018c76700621db26f5c5c50b861dd26f1c039086247726ebc135066605d26e8cfb308d9373e4f683149b570e5c6cac54f23852ab633e8a44953b155c96343e380860f8a271c42509c52a661d88dd0901b0ea44064a7b83d2381a3eec3ab0fb929d61d38e0a93070e144c1420d8b920832333c667256d25de1d88976911313e4444430d8aca0c32534c9c114e929761c594e09193170c464437386e656924cfc5a3133d240e2538fc5120606940d1840d042a00bc527c3ed08d52916253925e94830bb436e4a2b892a12646074a27898e3922502c5652afd27669558ead25e126feadc8856935f132c279499d945615d24cbc0d7292d26164df83bc92f30b647004967a2a6122247fca99075d20360f381e31bc51aa61cb85590a1e0efc08a90fa8d33153ca1d45ad872e16a60a886ee86b30ea4522402ba32600aa139c39308ad00ae0888019004e036c01541bd8ef61df43b0879c8057168c2cd81e503c606f41bc802b08d6128434c402b92ce15a4088835904e64e842a581bd0b36006401584611d4e13ac3ba402b837a04441ac82732742259c1bc85690a96168c2cd81e5005616b40f185a909a63f5c34cc10f0c7e05c435445a98b52168c2cd80191f8a50a41f8869929dd06f61ac827306f206f453189cb14d2076624c81c38aae4d6a0dec27302220de41ac93a1037a44a41c883bf10be21543b981d90b46166c0f280190042078c087929b262611bc7e2863f0162124424f85791356149c4d841bd83b209cc1bc896706b20ed40de81c30382044408785a90b461a649d0859b03ca006401081e3091a123c2a584a11bae104431f80b1297e551424f89ae83b30de44b3827306b220341bd83b507664d340ec8a04901b0d6410288ff04e604444b393a10b360064894877325363f1454e89f1101a29024bac55102a20da4704496784e60d648c549198a9e43aa3dfd0e7142e0d84509471d83ca078c7328e6d047239ba387c4011b9d1aa64ce8e7a86b3363c0e5857f0b021e4c3c786a50222168c2d686a914d229bc4bc8d9506b245b4909891101ba200473a81650e3a1ccc86e91e11dc2295c2008a4f092e14c4863435983ca07a438587130e2228d41ac8a5c8d53072c3c781110b52168c35486990e1e37c238ec1e503d24412354c1cb0d4a0e5c1df885710b243cc3f786a90e161c745f489968e3b43cc978871d17d207940f4898512ea0d660c483b106b11aa68b687830a7a06b49a786a88e3b0d8c389916d0f0614f47588dab0d5302fc4b382b38cf63642139c1e703c60e8c15183ae83b316a42d182af0d32166c0f281d903ce16b40f1878b14c624645568a41040a1a0c513839305b20d6c1df885710b2217487982b3066e20d43eb87b529021c6438e827304d62a744ec8a7b0d52) (ReplayFast.packedGroup 6 0xf2c0ea856107a20f3c5178a59039615444bd855f10a2150c4888803123b4c745518d7a8797213c1e581cb135625f21e5cd8f135624742c089ab13ea072c4f5873d109e0f2c1e689810a6228444c98607092e25a24fac563145e26ac4f581cb130e14ac4fa4a358ac24782517cfc5098e06940d18a2d030e103495e4a2d83c644640134a198e0e449250bcfc5120603e471a46c78d8e284e37581e8942312ec337878f06f211a43ba8a0b80a644324f6ca0f13d927e63c78d8c851306842b18315021a37c41448697117e55724f8c78b262927ae0e586a513562662496c92d13d6039c4b849cb8abe21fa48ec1cb03a624724b4d0c3215e4804851495f87a20f3c4e548998ab64bc444c89f0909f074c254884f03962474273895f072e213c3c58999077e215c42c90f30fde4bc44c389f9130215446f281ad12d202fc4fec67b08dd27e61f293f72aaa051c3b79477034d27de372829e93eb0f441e6855b0e2254dc978499b8cfa0434741495f83aa213c0e5897a92970f949ba802f0cea4e4449a484f89ce1e4c427899b03a624da427c99b0952139c3c5855f03a6257c4de894b2c024bc4496890b28c2213c2a8894293e30f441e687110a11266e273878f0f26157c4f8899b14d527c62738be90fda12a44de85630f161e4c2af94911356297c4fb8a7129ba1c449788a372426242c06e884f0aa212246f88a5908061a5453a8fd7005e286405f9259073637ca4f6c3d1079e150c40181b6937b157c4de80dd037220044889519095253ba4f4c65326e9279606e8f3493bf43dc400885712220ef43a48782822b0f441e7854310061fdc0dc8115035927760ea8a5e93af02ac0cf49cba5b2150a4e0c0dd137b100477043138e2a05b4189498d931a226497849bb873e46920e2c3af038915f613583950af926e61d8821d059a26d61c488aa93670b9455049b184ee07a4a1991c0909f0f3c1e8884e9357157c4cd49a99552215a4d1c4a3233926861d8933293370e5c5549274931b14fc29e87110a0925de37c84f108d213244b9c66300551eae355912f26391e6669c852d1a851c8603f88e88baf4e34a6943f5809a113c2e38fc507e10cee1d58e6b266e08741c4870b294a0b32144c4a3091108367b98cd4839b0cec14487610be217d439e81cd1fc23f7c7ec8fd10f323baa0e6c33b05121d840e685f10bae1cf41068f032046415c83684e1047e3eb4713819b1e9d0836144833b0ec21cf410680711dea406481084e10f55083619d82890ec207342f785d70e7a08e411f833107ea25cc3908f91041a445c17295688e4301c48fa887710f6229c40b872104361b34341906692e7389470e8e050f3313841818da286770a243b081cd0be217d42eb873d067601c44bb8973047e0cc41fa8355033238943cc8e1c92e70cec3b081cd0c46164c4b98e1504763e2489293c892e717c42fa897292ef0cec0e685f1204617c42fa823f12e6389a19dc5f10bea3f841448761039a18842f885f50b261cf47e8833b12e706641aa896b07e90cee708806506763f7c7ec93ad09aa137492e95f0867709147c08065048a1eac7c284d509ba3df402b83f0851317cc2fa81cd06760a2470c433b839a1d842f885f50be640547ea903d04720cc47c683f5041a445c1aa82e5074a06641904289a02a08fc7ea41cd8c4618840e6897317fd07364cd86230c422634606861b0be217d42f785f30aae073490b8c090a9a15dc45890f721e60f5c5f081c916b2585473a8d7b02ca0cec06e912b051107362488a2b15b225dc24581cd17c203745ac92a707ad266e311862112e62ffc3c686230c422634606855712e62ffc30d85f50bde17cc8078d6d12ee485c604854d0aee22cc3f7899b0df654fc5f6499b87461de24c6c5ef0be6115a4b9c5ef0be6115c31186210c3617bc2f98c0d0aae25cc5eb953110ae217c879885507ae2f846c18977892228ac8c6848a92e70edc30d83a90cf606f21fac6210bde17cc1fa8cfb08af158c251848687eb188430d8cfd07ea1a0c646828919d617bc2f98557072e153c22b8f61163a12446e2479989f648148fa43f58be217d42f785f30bae1cf4835906920723f743b090db20a6419c43b84fb1cc50a2630d862119fa17bc2fa897307ea323430182890f3233ec1eb8683121e1ed435386ab0ca61264a6c8b1c92e707443108c450c3633f458e81c903aa2e7467d896f8abe258e24c935a92c317c43af863a803300647564101803204023b1c0190ec5257600c8dce920700644814005803200124a8c0191c99253600c8ffa928300646ea4139803204e249ac0191aed24ae00c8f6287ab00641ea421580320852492c01914f1240600c8a6891ff006451f48fd80324622457c0191421227600c8a0a908300644fe46ed80321bb2406c01911391f4600c89ec8f7f00644f242198032086238ec01913bd1bbe00c89dc8dd300644eb45af803227022d1c0191371166e00c89b2890b00644d143af8032266a18ec01912ed07a600c897283cf00644a641e580324aa20f1c0191201049e00c88fc821f006442040cd8032033206dc019115d00be00c87d0805700642d74027803200ba010c0190c9a17dc24291888033049c00c83a70041006600c812707020dec40681e5021e078c0b882370b46166c0f381e91e3a45f47e880ab0d7e1acc3209017059a))) (q (q (ReplayFast.packedGroup 6 0x216487b87ef1cea35ec121954c90331f9c589839b075a24f45a4805d1696206417b8b209033157c4a18af100ba2d2c2a7839b26622b741b581ed0c1256e43f68819116254fc0d682530aea15dc59f80bf086e12444afcfd7166d01761d1805c9287153c1d682771b720afc24884930fda2cdca9f867b26ea2cfa49ec3a3126f1e44ac647e78abe1f9c5788937168e075459689a92a6124de3f38af1073a15ac2a78937127a250c5a5879d12be4d9c14b95bb079e2c824afc5330a5e2cdca308b3e92872bc41ce854f127a15ac0d8878d03ad24f62af903b167e294c5a5852f26ce0a5cadd8f59164205943859231165924de2a7856b0fce2bc41ce81b1126e1e443c48b2d1696470c29785330cde2cfc94a8b36926f075c429c39f2b191f9e157894705422cb41cb83bf10ae216487b87ef1cea35ec3f3824317d22d1a121c00b048643923f3d54d0aa2286459f47cf870a50d21e8c7fb121645b473a83cf8e16059491843cba3da4852124c0bf267904562509486801f06847e2400d815204c2005c3cb0a9e003c006800b07a20f3c2ab937312be21d448587fb116615dc49b8249127a250c98e89ed1af639d48b681650e1625c45539293147a05d41d58a7506a61f9c51182d70f9e0e6c4298115056a03c24b8c3d1079e0f2c9b9890b12861fec98e85570a9e22cc2bb8d7b01ba19f453c4943927a092449b83cb0a9e0f441e7855710ea257c3fb894303923f344cc89710a6654044be814727ed250e1248937128607244cc4943926e0f2c2a783d1079e4dcc459956d0392261a49ec249126e0f2c2ab854f07a20f3c9b988b30aee124443a87fb121629640e48a63125b4c746bd867d131d09264bd89370796155c2a783d1079e4dcc459857710ea0724124892d130204540e8893d0a5a250a496c92d07a20f3c1e593731216272e2ab89c58e161e0a496c9370f1a1dac3108018849324dc0e4878d07960f441e7855726e61fec485839b073a1e0c38587670df625c44e28d7b04920744496497ba42e24de1e583d1079e4dcc42c89370b0e0f2c2ab854f07a20f3c9b988b30aee124443a87fb121625ec98e89ed1af619f452f898f81ba497a49bc1c70796155c2a783d1079e4dcc4598577092221d44af87f71216263c49b8499092a4d845358a51139a19cc94a8a7114ad263e1e583d1079e4dcc42c858692bf0f2c2a783d1079e155c2a14953a7c6367c37d81270e4e1d9a391c7270e4600aa4a6c0bf0ca6533244cc27d0fa10f360a390d287970f2c1e68a65072e226455a895312be154454886f91396281c1df885721ee43cc3c187850e1619f44ed898f1cea35ec0b280dd13ba2a7c72b84ff14860ec48958e5d0ed2350c114837d129927762638fa893b70f2c1e68a65072e0efc42b90f31396281ca1493e913ba2a7a4e5c3cb11322ad44af85511522581c55783cd14ca1be489289db12a654cc974495f87960f34532895f12a70f2c2af855b131e2a7c0e389cb12a51ba60d08591094a0de4337854b08d2133426780530b5e1ba24e5c3cb079a29941028a2903420e5c1df88590fde54fc7e28a9091330f2c1e68a650e7a226429e855f131e071c4a98a97040a28a41b489b79d62263605f837891330f2c1e68a65113226dc1b6898d27e20f2c4c783d1079e43cc43f878325e215443858713153e2a44ad98a42931b0f2c1e68a65113226dc1b68397281a0f040b2885721e6272c3c192f10aa21c2c54f954b152122661e583cd14ca2264521898d140e27ac4a98a3f0aa22a4453a8a29142e580454f4a3f87960f34532895f872e257a4f5c3cb079a29941cb83d1079e081477c83bf1452263c42b9601030243cc43f8a9f0f0615442b3870b23c22a424c6c3cb1132290c1e68a65072e0ec410e89eb12a60814514898d06d2263cab894530cfa4fba4f5c3cb131a071c4c7498d843a0f2c1e68a65072e22ac4c282e513d522661e583cd14ca0d8c38991090f050f360e883cb12a60f2c51f8a91079a2a7c401cfc50a8e28ba1e6c3cb147e2a444018899148629d4514839b242e2ad438883cd0392263c4c692f1242614ac48580dd14fa1fbc25093751c161224246864d17db100c4a54899879628fc5489217156a22640b68bec90070f2c5f683cf07a20f2c6ae887f0fda0814514839b035a02fc9a789db0a86200ca0e8a071adb19ec8a54d5d8796157c5f64a3f879615446ae87ed2a7e28fa6aec3cb13962fb26a1c55d07a20f3487b8895036e4a342824cd5899a4f32646c2d906be5172604c6770ef92ffe017955497db07244c74a3f947e28a2559c401094253b24f2c9e529bd272e1e883cf13952a8605292b1013e009a54dc4a126e900162638f352ae600147eb4a8b937e54c24c0c9810a5a25f253cc49124bd29c63c2867d29dd298e531898094df1034ad84a6987ca56b425089770806580a531c52f1331296652c8aa70a5e2a2a52cc5290a422a6a4f6c3d1079e4a644f64a5794be148452c4a4784d639fa51fc20503a2254a51cc67b224d28de07f890293eb19f407f8a4493d70da451449dd9cae290a4c9c3951eb1225e2a584cb0909214622790b6909f01e48ea851c8797075442783cb0d4a29c2427c85103aa225c1e683cb109e2944295898c92d3181c3a9485190a20f2c4ee489790a20f2c4278a5114be14ac1e883cd079e156c388889690a3) (ReplayFast.packedGroup 6 0xa9c3b793d2964326042a68bbe92f71cd45e58ba112f647945c94b038bde0b3a551d5f3179528a624c84951a6d288e6a58cb529222f1a4f5d43511610d6610e82bc86730ce41ac878f222126ae93d86e1133f198c0f343599546267c1ac8bc913560ce24edc36924a237924cfcaa304860ce425183590d4a267c4ed8a29072e0efc42b885910ba43cc4f58be90fde1f5c87581a70a7a051c3c2867d1be2037408e8497176e4dd41f284e70ede13da4edc397018e288c1df499f8946158c892867b1b2211a405f80d901a2174451486f11d164dd40d18397077e215c42e87b513b651144cf802a93b72fa44ed4a29872e0efc42b885914521fbc7914aa9872e15448744aa3867234945818d270396090c19c8bad2922326c2af8aa90fda2c8462a80c7073a069c0a38de51a36128c6c78aa31a2649643b793749547125c30389a915461eaa590c4a30ac6449433d8d9108d2511406c80d116423a2c01781a3133d2c8633d8d9101b251142518469224a346c886953f199a23fc201869708ad2c0e3528338936308a44c440958752025200fc01f08210d660e5833983ae0ce41ac82431a46206463790eb0a7a2c0a3bbc789075219c43bb93970dd626c2589d1470ddd2c0e33784a51ade15a4234805323764d4433e8e6895e314bc63343598672136c1ac4adda3de075a26dc66f1ade02fc26d46998cce00aa1acc339048619bc2ab835918aa4d6c9ae8491092a11a468986990c660f9c3c487750d821bac2d743598a9e4c543c48d270cde129440c8469175a1a649b393571d5633bc06e80e70cfa12342458c9b0a8e0d6413b827107624e0c16a46999a4e510c29983e51a250ce612183391a96348c1028ce107261a6463780c7152e43ac1df853d0aa2215c42c88e11a7e43cc3f78cb50df21e0c3c281a70e1619f40a38f3115ba13d427b8bc70a8a132c26483eb07da4d540158999081e118c1778026954f208c1c9826b2b8a236234ccd23040a33841c983a9152e0efc42c87ef0cf654fc7778d3e8673090c19c8d25154e1a6424884951a6e4c5433d93750f3a58246a085ad19c50ce612184990d320ce256ec1a1021a15a418a865b0ed2123c92c8e6c9107126434c43398486155c2a7935b0aee315445983a90fde4c5433d91250f3a3bbc37d8d1b2a7e3332183c39921e64c742f090f70e32377c19c8167060e07c60f781f111052b2e06e8796956b05d4557c32500212a9e48c8c708cef19dc332802a9543155c4704a9f8932153c3dd4a9181b20ad2504cdbb141129f6adc87ec94f34b6c6774a6ba5463422532c6070f55298e1cd81ac94bf125c3d549cba1e6272a52ccaa1270111b61f4846c91071eb44414a5798e61c4c6244a51892a4d6a521d3a9147f47fc9b0405b87d2016a3ddc5590f7639f23cac795259d28f631a876494532fa45df4a2393d6215a503c3e708d1002e0058e7881df002c07747af80161eba008c00b00211e7e005879e9107002c44148c180162302440c00b11011eb600587ac8f47002c3d149ed8c0e1d624f5cbe916e1276e5c18bcb17922edc34194e2939b3644971917e933736444cd917e9353448c6bd499b802a4b8a4ccce830996166a272c3d909c9263e4c7849918e1263e615858b18e11aa635484da930f12646dc42ed85da0a6a4c0cb830d9e2f22448d41d01ce09ac909870b112125f6adc88b092f72f2c3898ba092bf43cca3149478fde55342d4c0bf056b449433d854b0da611c42378e8b0ba23a9c00b84d284870ad41218acb0aae16a249ec707074e44b4242895091c343bc97445a983962d1a15ac2b5168e090c0e58aca87974d7c98a42b5927a0ad42b588e115e219ec89283cb165a1e7415683972c122cfc2d48b1291c3090c5658569127a2d242a7839d07962cb4a9886f511c2215a3f3c0bf0fcd24f615a8791165a153c1218acb0ec62bc440cc6710ad206848928379094a11a48a385d11d1603642d7890107e2100c92a476386f202fc89082e0856b4c541e58b2d15e20e742a782431596068415a8b492a621bd442b849121e615a497487850a96266c58142b587962cb4578839d0a9e512c33783a71626206487987830e163a547ac8151167e1d8c94a82b51695238624890f325d22c0c086848d0cfa1e121e5c24303922b2a15ac533166d090e1218b03056a2d2499089130f720f2c2c38b2c8797090c58182b516924c8448587ef11c20f2c589953f167e485c5a5839b0d064c543c98b470a9e3aac2c581ad0a66124405f895e8797090c58182b516924c84488885511c2157c98a867b0f261e34ac5893c856b002c9ee8b2d11c2034c5a382431606157c4a3854f072e3a541df885710b243dc87987ef1cea35ec3c281ad026a03ac07482b50076250c1e548e184862c0c2af8af104d6238459683952a62215c87b90f31096250c73a8d7b0f0a04dc06e80eb01d219f4005953110b21fbc1ca89471be22d1c74a854f242a06b43f280c90f4523861218b0315e209ac2af93dd16924c84341890f239620ac15d821102ca2d24581839d23620b5c19a88e1164125c642582d72869250e87b90f30672212a49ecb47169624c459f48ab85ca22aa40cc7ed10ae54fc0628b3f2c0e2d2a3f3c3691d61090e3f38b130736090c5a3881922ae2cb240cc24303aa2d1a121c7e716260e6c15789470a9e206459683bf10ae)) (q (ReplayFast.packedGroup 6 0x383c1e181c9224a36cc05f93ab1266118c52582d30a3637848f491b923d61c24402923e919309546c58e0f0336072485094551ad601e4ac380b1008e0a9c339864302e228ac820854f119214cc6f44a4b97c2292c5ac4d8b9c1e1e4470783c30aca09548508db3224a03640688a2f1c6a05f46c58d5d1ad64cb416991e923721c24402950d1375362e06c80d11aba05f46c54e858392539a6f4cbe10f762d62464cbe70f762d8a12ace0f07420f0c46490f100e607240cd93b5233653e439c8de9223e0a8c12a80371d0a0d543978676806f00dc87d51158e5e0d52878c80321e1433e33b90cea1e3232470783c321420e840e48565031a19cca7c807f20ce1acc73c418da76a00548788ab3080206340c49119033e54940b1418d8aca4ed400a911b1d2647aca64951b200e0632878d0f10312445c88c50f1a1ba4454891900724f236248789066a247167c03e8ea72a364d94892459fa76a3eb439c90750b3e447c9cc511b833e146c0b18d892a35446633d94f88e671334399511780fa419cae58ea6a22b159486e911500fa17242435115a1ba3eb424385fb0b9144261e9911ea1f7159428c8a6f2576533a878c5f11d4d0126026804909e501d603a80792579232640188c8a1df004c0fd8fad04ce17d412e48c9919243bc712c189014a3892877c8c91ff715940c4819f0cf638d47f88d5d02c607e48cf48c99ff63cd446484a521d3428486e8565091e17248f585fb28a23eb2520c4cd1481439e0fc8b36a1bb459c42148c99c1e1e444644e25813e38920c6c0370a2905160c681449f5b45cc753484390863a9a464ce0f078642841d0856521b6102c206848d21ba23240c480a51c4b06740a28d5c919347ac46480471aba133c99d48c9a3d637a47d688c90f6e066c71250dd9c06036471a8d5ca1b715942444a418e5a29027d6cde9054e0aa40fc81fb03fa204c7d6933a9d4f0994753825c8b93099412e85c90c31433e40983d4a193133c4098036a15b02bcae050a19fbe4c527ecce1d203208fc7ec5087a032413c1208fd8a107102c2f794eca0db15247d65069894219dc9ba506780fa01cc13250579f5a4722807c549006d3f3e2a78d711f9d3fee052809f1aba3f860d185652a693f7e3c68e0e9fbb068c8b44fd5a2ce46d428d4fcf96aa162c5b04fc78e7201ec206851a9f6f1c8c3b54037806e0e3a7d6c4cd006e508c0154c15893230527d4cb3316362cac6468b0c9f0f10ec2178e2e9f0b34b42978d1e838b159c0c181c49f0317c43204f7d88a6013422d4f73874a44526ddce350b35064e0c9818d1ab920161c2838d04f636ec40292669203159448085af081639e22a0c54112613d8e33e95569e47131c9bd4f1d8a662e62781cbab2a7e2e32770c78926293b06acb863524513ab6688953f19913a9e2e4863a9d3f09dc7db46afa14201343574e79894a121a714d04d1d82045c7144e0f88f6206470749958a9e2652736c6712c0939a687787829cc743dc8798d7b285e4c72707ce0f2629393659a953f161d0fbea9f8b0c855703641d4867b224a11c4a4a83ef05561c241c691469c3312146ae4e0f8ad6383c70c879c9c6b068ca9a4e199c6a146c39385651c6a146426686770a92468c2068e191aba166c23b8d8d0e7211ba70cce1903ad38d63ad91249c4b146423884cd0ced386606c8565034219ec892847124c647ca707c56b27c130261d486f7181135766ae80d1004d35c62ac8d709c0b32842978c989be707e48784dd5964e14bc58f4dcf958e14b456449c19382484a328c65100553716564852f15a135766ae80269b0b11ac6c2846e9b770b943978a769b4f3a7c2bc4da3996214bc65f4d8d890a133c91995b09b071884316802a8e4f102c393851a838b0ed40e247d98af21f6409046ed898e1bb43918d7787d613c26aec81301793536175834e8dbb133436e4d43ab3e56c25a5c189221d05f60c3817c969319c48934b478802489259fc2eb106d2c862b295b1239e1452551cbab0a5e2eca511c71325f9263e2638da682fb05f4013498192f64c524bec1c9067125ee19c82430f261e443c6897b12fa31bc0638d4b18de081467089811a9a07245118bc72662305c30481ed06d6406c7c48fc71cdd26066a68d0706be1cd4683916f204525f64bd833904861e343c889810756153c0e4897d093231c45e4839d269e1fb4adc8891196d25f62ab854f26b615dc4c7897d16e126064c083ad0a9e07245518c711a122f241ce8e71269d2a8e2ab854f09324d6c52b961516e126062a7898f269e1fb459f81c9130129ae38594a5059d25ee19c878d0f26090c1e1897b04ee0a840e48a6b19c22f1c6a6839b05ee341c138833c94d70a8413b878d0f220e8c535867b224a0cf409f8da92562399ca2383d494d7155c13b854f14d615dc24c8bc919c6353c46d8d0894d722c487982bf154525ee19c83c30f1a1e443c982430392288c2ab867b1642153c4bd8981064e29ac2bb8491093228a42348d4f07ca24c46a04a6b8a9e22c445990f70fde35ec73e80e301be27fc6418e752a0204d40ba814d155d25ee511855714d625ea590d1250cf6288c2ab958b1b0e2c842a78a6b168e126465b8d4f1a82039c2979356968f27ac2bb4a6b967e22c42bb8499196e29aca654b3fa1ee43cc73e8cb92526324259bc3d325820c8a596c1f9223e) (ReplayFast.packedGroup 6 0x25d46425173a76e54fa7d6c16b1f5a46628b7d5c32a6145a6262852513ed44be1b68bf0a25b339c0a88d4685570aac0a941e183be078442551299a7e54fc67051278aba43e2101c203004d1ea63d48010a2470db41dd4d81a5e21c44295890d0f6625a20d7cd81035d288e487882b121a20fc511511f8e42123215ec3b1043a079c15e417382e64a2200dc55f0e260d8c909878301ba243448982cf107e1ee4108801b067d44569789114a237085c42b5119aa7e0d9c92851179ad60374a75457d86b60b642be40e581ca031253fc39b2631141e5968a7f21cd06462b681910a0d445673a8d7b22da04d40758713156941fe2c0907e94131c4c50450fb8a2e146c26691312a9142961d4877d2b1647026c3cd8723813fd606e94f09b3f429486184311c812cfe2af88e0947b0ea4322494584ee0ec459f4893a8f20f247fa47659286215a365c4a914e10bb673a82ed1af51b2613e80268c6b215c41391be820f18d436486cb020e19a40f387650dd62514371465d874e1bec6cf82e50cd2197497d81e7147906a60d4889282e720044888172a1e309f47df4ea987120dfc19048998f1240ea080c21d1d5204046d488992b790dce1b988d8a1df1bec97d50e999ba485c6744a6b843a29aca1e50dda5b61c4467a50db9cae4bc45d350d58ed60d4c1a886350c364fca867ce57174d432638895baa15b41d49ad50a18922147a83ac49120db1fbc28f423d847a15e20ffc1ff04cd415e2e685d12c19401e0a6814901dd3fee348955a9fbf43cc87b8e7512920594a1b4fbf876246927d6c79f0f793b6e10e91df1b513a9e10e80ad2b813a4e9498bc49d0b03fc349932485a70b4c71a80268feb1fd49a742079f5e081c2794e73880239562b293549c4b043c9e64e0f8086488a153d1e9054d37d618b94d486b30ec41ac4d89874a4b22428c44310a1254e3c4895293770eac4dd47a18ea21e825a4c3a916911ddea5a8776930300dc4c0484f8886213a56ac2771b5129368a68e7292ff0ec44bf43e38b760f8a49cc3952b690a1e1ce82869257193449547a1848e1e82496c39d1ca924a61238df48ae7153c2b94843872e2382409c0dd1cfd1f8606e8e831f7d18161d486710ef9167e2a783971339147e48587fb12591466200856521ee43cc0dc81b701ba0594a1c89050cfa505428f43d5874e043c3bc42ed826a03ba155c7e100210a9e8dc8934806f383c1d08037075a0f1c7078037054209dc1d085651fbe19ec155833d021638d41ea4037806e4c5212fc5f30a2900de7078791006d09566ed90d4806f200c01b9314831b565c99640379c1e0f0c2a7803707420a9c6b5932d0312095472488131152063212ac255006e383c2a782a7265a565c17681890786547c9968d6b0742097c7428812854f383c1e182550a9e00dc1d08fdf05da1464200859f1fb605c4050819b014e24a4724851b099a133c0c682a723d5167e2008565006e46dc0c68e490a2a0624a6b418d8802383c0e482552b3e53bc06e84910319146612a80370a9e3f7c17686432a3e421a176cae115aa2b8c56d86830a5e3aaa151cf1704823bc212fd32d29ca52349c28081102507ee3418eaa8327124c2c5418d9ae2063201bc03726290636567858b157d00de7078193006e07ec1d5825f015e0e840e48803031907ee01b81931c1e07ec05783c307422acc2008e9323d6401c12e826503fa07e4312905683f742b47498ab2806f064c70783a1006e07240fd8073223107ee0e4825f074207ec03e911883f7210c0fd425f87420eac12f886700fa0894a7c8739054619dc9dc82ec84bf1cac0dd946506aa39741c482eb00fa089407090ce806f064c12f80731c1e0e841e1819b03924ed483a87392772447c01b425f8326383c1d083c31fbe437487781fb00fa36247d68edb0bea167c8fd85670376432428f41fb84ba099475381f90be24494803860483273cd40c98e2510063fea0c9c19322ce43a449c93528327097c712825d04ca07f40fd896103260d5212fce0f07420f0c28c825f0096159404f8d5d005a54d212fc56504be293492791248a3315941328519149b102c526451984ca09740fe896103f207ec2b2906d0a32145404191a31ab93f3e39682bc9f4754fc5604eb780ee066c7ea4de99d6e045c70e422f845e4b4c2fa86c28b5709042d54de1830e29ba12ac25526291cce399851a9b77121c31e4d8b82fa39225fec62b0055287e32685ef143d0a8e83a87390545292e7d1851a8f5b038c06f87ac945f4d9c5fe42559c1e428412a82ab054209dc1d0833d01c211e62b28dba855711e415082770aca28bc155833d1c6a087c6ae48c984524452409c5650a36145c6a183470bfe15249c542a79b42204c8dc923f0ef9095612a84a1054d121e20385f10a35095670782a704aa10042b283a10d6e01cc0e4819b090e53d4a7c4805833655e212ac2a704aa1004559912524fe116a35bc40121b50a9e7078255054e3a1406e90a10aca1adc24887910c8636cc05c80d91c6a1214013807d1fb63f3a35bc56504aa19ec6d9912508d20364517910c854f09546c5819b1192201435e86b71a8624ccac382a6900b23246c582550336383c1e185652142190c5178805224a36cc9d5893300ee0b4c537851b02e247a48dc854923d60a6491f480584aa362c2b288c9145e428432184910336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bdc3f6953f1a3a4c848d891cb121e0b5c0b2882b057608441a7835506f61ca44cf8eef2b5a119c4bb43cd81f60f342dbc1d1175d0f362db81d101f6333c69589b5079a33c24dac9b501f6300c66793a71a5618244aec1ed063d20b625c9374861f1b940a8953f227e0c3a2dbc1d101f6333c6958c9d073209ac25383cd19e21e7407e855f0d064c8473f91b12396243c06e82d702ca20ac15d8211069e0d541bd88c50ef23ba424543cd991a2a3468e88031a450c7e80d91451f110bf62538469299a42cc8cf821483df0d948c440ad815a12e409840fd993a159471a855d01ba35ec4168a9281f70c7c17e831f01f6342c63a83b703de339414794dd0cc619d46a580fd06c60d846a88c1b0df60c1e39193e30ed2188c01540fd863e31d407d8d0b03de3394a6e8d4b1f9a35142a8855f01fa0e5455583b9281a3ac442b816502d6059c06480c321e645b4385851b23a623d44d241ef81ca35441ad89791a96157c1ca8aab0772503442b885902d643cc4a187ef106a45b4137826d2a7e0c1c1e68d4481f703f407d80fd07620c7c63a8395179a07bc17291bd286a22ac6a888572246306a0f7c31f179a03f463a8ce503de0d9c4da8c1a83df0e540f78d510abe0ec447d9571281a215c42c867d02ca50d47f187ef1e6239741be82292a7e00acad68d4483df157cb0080c52ae250346a5885710b219f40b290f721e61fbc6bd916d2a7e03743858d4523c22ffc28d40fd863e0edc0f785b7179a03f487e4765a55a243a2dbc31f03de342c63a8cbb04d60e543b2953083df0c7c0f782fd838e2f320f7c31f18ea32eca98831f18ea09ac1ca885710b243dc42587ef104635ec73a8137049e03a407581eb03de0e9c53a8f1f23aa35120f7cc75072a09ac411824f0fde129c555811119ca376455382fd05f607b40f782f52a7e02a405f85b71a8a11ac77a84ef1c550c7e0e3831f13da312c4ae8397076e2dcc2af94dd18de27d4ab8835b06c60d8461e8c7717ba0a3c37d93e30cc619d401587230c461da24f6c95d01f6257418f8397076e2dcc4f68c3d074e0a3c455865317ba19841df8fbf0f9e215a4f6c55f077e215c42c90f721e61fbc07f84a7036e45b43c2953f02ca1c2c33e91b518d1257618f8c2d038e0e5c59f8b72831f133438e40fd851e03f42b484a703171234153848881f703ec2b68569062a129c246818f0316122410a915305de11ac1f4895c929b07b45af428f874e5824a7e424f849e253414745538a5627b218fc31f0aa6071c25380ff2a62215c42c90f30fde29ac5d18e57178e28dc2b28e3524be2f04244867d0d2a1a5ca9f840d0f022e5410a870b021e23fc6e98cd5126929ae07f84a714d62f1c51b925f178219f4a9f8781172a1c2c5a54a6b81fe4bc42ad8bcf0f0a29ac3c1867d0e163a0ca2391a9074e0b948779608a3532d7c5ca91a92a7e0bbc5e081e32725154e18f8397038e154a8eac1470cb1154e5c288e12a62154c2ad8857178e209c71a8a9301ba1572895c135224f053c077431f8abe0c7ca98885721ee43cc0dc878521f303745564bff9e6244ac1148bff29650c7e18f855f21f254c442b90f721e606e40db80dd02ca1e143c1867d0e163cc488791272c121bec33a89a52243129c741848b279a180401550f9a1f2037418f82af072e04442539121224e54c442b885921ee43cc3f78835214e06dc8ea87850f06019c33e867f1d0647b437c84f5028e069c06180c9060e03bc0b48d06a3db54fc8948a811a01449ea98885721e64a043c15121872e449c1d8953110ae43dc0db81651cba44828d4c367017e46a2890d0f30762129c3c294351fc619f4175822704523cc48905127aa62215c42c90f721e61fbc0db912719c24bc4673512782ca129ca9f91270f0a1e0c33e870b236b1234245912b1c1652ca893d12925e2351a890c2151ba600aa2d3ce350ab90c7e18f85651c6a157406e95312b3a215a2aec565094e291424482a7081a474218fc3970b4e15748b79121063e449a890c8e119250c7e1cb85a722420e9c53a82e5236a1bec4c89609063e051c32981eb2a6221643f788230356093c2a8826b195d46d6a98885721e647b49788cbca24303741cb85a70aba46d4890953110ae216487987ef094e3f8c3c2867d091a122c70588ea935716444d54aa78fde2a9c0d3499f88de374c4cf5121a3da448465751ed8aba2382890d1212a7d4796a9895f510ad477e3798cd49aef1c0c6bb51dd82962ad2897c3b7225d4756a5b8cc4a3a7044411b80a90b6e38528c9c15703c6085405e512fa32644bc67351d1842a11ba8e7c67511fd472613595311aaa093a8dec2e50df622aca2745a78b4e32d28dacc85187a0e5459f4edb87623b6a2d3cb3f1a9509ee8fd827b0de6169a8d4c2f32a7946961ca8bcf10c22f1a00dc39311b6006c1638984a34733ec0b68d34937f26fc1de41af90ae216442587ef10460b5c0d7519b83da2fea32ec7890cb936260aa8d88a333051c0a88991199d288e3418a23230144663b792faa1fb32ec63a8ce50afa342a74ece9d27193f7e48589110fde200487e94d12a010ac6158833e92bf257c7ef4a99872e44624dac9b515311f3e1c487cea32f16dc7105193a74e0da460e518da7ae2f3a8c4c6091b35027604e93408b6f1e8c2db517d82aa056c013510983f244228bbccbd195e) (q (ReplayFast.packedGroup 6 0x19bc14582c9196a22ac4df836d182d0b2629284c525e2242c44782c189ca11a2145c39d04d654c49f5885710b206bc0d590f721e6429c06480c32229089ea9883cd10ad081e26285250a0904de09b855f25e21e0c0ba870d05c61f920f8c693156105ae1d394728037027400d80fb8cde1e243ba86eb2c0e164425e837908d216bc06a89210d81006e0e881c7003631dc61e8c5716e6031407d885710b243dc3f78d7b2a7e03744818c688037074400d81f1199e339ca98880310ae57d4670401b83a2071c103830903e2027400d8a611a562ebc67882d90cde12f42af871323b2327453f87831c022434691883f098e4ddc1a0833f1aee08440b58c030d0e05c40f68f811f5505ae0b3816b0abe1c4c337878312161fbc1368399022208dc0548227034e0a2c0a68fad1c4d0a2e2af87130f06244440088db1af60dec06e940b1ff61952113c26d01920a2c8cb401b840e0c240f8801b05822f3a00dc1f1040e027425e82270cde0c241858687271e0b2400d8bfa861719bc25e869301fe200c76b848b24c24a5447442c1924e200c9404227840e089c686857d1979089e1038309044e081c64980e51709089e1cc83bb10b2429c42b90f710c20c7c46c8ba305b60b02103c1c7013a07c41cc830b040e34ac5e78cbd0abe19bc25e8623225e50344c28165044e055c8e84207861607c404e8207193a0ec433784bd06f204e40ab91d101ee089c16782cb0d1a1a441bf802f28151a1e859946e85fb03cc9b74207813a07c41cc83690cde12f417e868716be46940f69123098e4ddc42e8207177220747c88f8f0c1a10dc129468786d20e642af83c12ae2215c33e90f71af6037425e84690916480c36242fd85fa0272311c4bd01520874958938104ba47443158013041d0c2e04e81f107320c2c69584bd06f202fc06a8139284a2a9c0ab8859042a379c8cf912e861702740f8830b274e0da417e8c02861707c4185862285fb19bc1bc82fd0272055a342c37d20c1188e04e84bd0cde285c1bc84691a4604e494a90b31a2a14ac0ab82fd180616de0f68f9082af0bac0ab92d0861709ac193839910c2379c42b885921ee212c85382db0582200c5e342c1873235ec5538e7501d603a40648ab483e307440f88cdb0aa2333c3b1809c83e3071c1cc81f106120b046958d1d175e33c4372815105b21c4c185952910650b060f883090582351c89689d485830b0406280e510b216fc68042c1974632345e041f1813a07c46678cdb0aa21d8a15ec3b1015208749c089b91f9e18ac0f441f1838e07c41608d2b1a3a327415e8bae861f14c468a42bd8abe0c3ca9f8c03057a1fb2160c39905822f3c6a38cbd225a157c2a895010fda1fbc15e8859225e0ee2160c3690b6e0b048b98bc085830e642af83c122ee55c442b83b10cfa0afc4c282c1148916de1b483c12c0221643f7912883e3071c04e81f11a5634745d786e50aa205444468d232a7e1fb41e6c5651cc507c60f88bc112ea2f3a0f8c26b07320efc42b885921ee43cc4258823214e35ec98e82dd05b603ac07486870d0a07c4127431f8732446c6f3431d8cde12f48e843078f1219bc25e85910d8e1dd2164cb5f271e2e5215ed0f721e635ec73a80dd02ca4d24a538eda81f730f463b960118dd027607d809d03a234a210cc4a708d10826304836b063d06f617295b70c7a4bbc2f887dc8277157c98c40fda892242a04ec1c701f602740e88c56813b027407d85b6813b027407d80fd03a204ec0de86fb2c12513c331867507060e2417282e919e200aca6e8d230e461da42fa85ef01fe0b520dec1d101f604ec6018d2b0c1234ac1d3879d051e1de432986630dbe28741ea867d01fe129c92f95131a46360468a413b83a203ec09d86fb2c12198c33a91bd19e253741838d22827702a40e880fb1a561e7414788ab0cc633c41ea87130442484c13280dd160503f604e80fb0276074437d83a7193a1df41ce865301fa129c2af86831a464c2c50e94dd017e180c678899f0ed104ee0e880fb193a34ac07e8d230f3a1a0c388906b118a41c204ec0fb0b6e0f3441481d101f6333c1cc809d180607b409d8cf127ea0b644bc8d2328be200c68e413b81f6333c1cc809d027606f410491c5299906f61d8837d199e300c0de89ab0b2234748cc94a3032e397418e8f310c9a51120decc0303da3e241be83b10ee61dc4adc8f990fda0c0ca9f94a31a3a065c0ce882d06a6383412d824b1f2504ee6018ccf261a56e40f68f8907321fb4410953f1a3a1be477795ad1f32194c33183030522079ca518269288e1bf40f1409d81f6333c15e8cf1013a04ec966837f06f60b64054826704ba18bc3118211037a086468e86e124f61c2c33186ed1a4605b4a60928884330b642af953f0aa21fb47ef90f7036e35ec06e82d10cfa1e1c3858333052a1d9a0dec37f06f60df43b8875f29ba554c69187ed0dba54fc0158d1d1e62434c1649192813b03ec15e8cf1199e027409dc1eb21665374691813b1a3a1be494f413b85b20544a9f87ed0fe2377ca5d409d81520274133862f0c4606f410c876f0cc61d7c01594dd0276348c36e84cd07060e24aa987ed2a7e34748698a2d0dfb03cc8c942bd815208749c086fd04ba18bc859820f01aa0af4798864d08e10af615e802a90530f3407d81d1199e32741cc826b094e157c414868319e2) (ReplayFast.packedGroup 6 0x43e49ab418baa62308a025c1c70316012c46b81c918f9235e0e48afd11ae155c363949b193e258c61248d799422bf42a781a10ad623fc2ab8c990a5e4d749b38c25191644941d982e5100e369438286f30bfe29da16fd15126c1062e0e3818b009628740c5804b05be07244b28cd085bf0b7c01b818b009607246668ee111ad0b7e0c5804b05be28760e48b0c93eb1554674893f187d0bc636d82f085bf07240c5804b186a155c0ec8cd105be334c0d08a1d0a5e14a44fa8cca85bf062c0258c350f120b7a50ed35d1869235e46b8cd293eb3f1466649eda076057c1d290e6939722ccb0d49bf893257a24a3ce0720d1062e0e3818a925b56ac29485271a31248686e8a7885730f5c72b8cf28317012c49681c90a9e248415c8b33128e15ac0c5828e857324842a786cf1a5a23644c082b8928f00dc4a349b99a42314c94992f526c126de2ab854f26ba4d9c62d492d839224b24dac52126b924b602586c729360ae40c596088573155c2a786cf18b209ac9b0935b05721fb4248849519e643cc68b8e5714e20ce216fc55726c23d8c135935b05be24b215cc2e50f2e201c6d280dd0e1608443c191010571062e329855716622bac341826b256a39fc24880dd0ad2062a36ec67d0db9265e252868f1cf12616388871f164d00162508005144d24862b481a110322482025c1c7009523fe1d388fe82b3396c0ac814109e91a3e3478e070b5e049c1f5846888db085423648298cf60a3a2c4c3952a410ad613c80bc809720a402582b519121624a98893d927a30822c4c82900960ad464483b710ae217c8798855153a4b7c94985bd06721c2c63d95b319010ad6414804b056a2c241db854f0b12251e46c83388b13153c7e68183160214bcadd93670e16162457d42b59052012c15a8569034224642ab87f1124230ba49ec98111af14a4462cdcd116243cc54e48299052012c46288d71279236629490c891af0e5c2ab88e1162e29cc299852f0cde2c3c94a8b109053012c462893d11b206841db854f072e43ac41483bf0fe2217c2aa88550672235c7e2852f187124f60d085691632153c1cb90eb077e310442c8037128d2316462804b127a0edc01b83390aaa29cc1db83390ad614a42938f7b12f3518459e493d927a25e41db856b0f3a41624bcc3b712f214a429783391f9a060ca8f8aef080254c428d89cb10ad25e657b872516a124f60d0856912412316462804b056b20642b580370ad20e9c0d0867b224a4c5415a958b0de64d342a58a5d09a60e3c0aa8299166d23162a7804b127a06842b48921118a1b3c4aa852f1329255648c8c6a918b0edc7e688c5067124f60d085690a9e2484367893c929b31b42968c64927b43ac63c4921874e512c1bc940b0506179c58948ff8e0e40eca05879c91b32604462c555111b14a4539483386c24a3a025c04b10662234a4d8af8911b012c419949b130215541cb888d11c22c5a446c3970a9e012c419949b130215547368955162120ce02589810aaa1fc44c0949b07523b841cb854f0aaa1bd453984950a42335c5348cdc8097068402588330f4e2b9457c8395074e1bec2a795311d2a155c37a8857028e1244249856921e60c8457f854b05d20b9ca308a7109a51c9639295309067220c02546ed8aaa4d6a025c3b700961bb45838af90cba1e244a9854f15f640ec19c871f16021484add46ed80961bb458b8ae70f120edca98885f0ad21ba442a96070672586c58846ed8a9e1bec1d386ed15ea09ac1cb95311d2a215c0a3921910951bb61cb83b70cba1e244a9903b0dda0ce2025c04b1053153c1cb90eb077e30fc42c87ef131a5532410c26b1259012e1db854f072e3a5487583bf028e217c6af885505ce012c19c85552c363d8424886c7127a31aa025cd5f05ce0e0c37d83230306067c02585a28fe312641cb854f1ec11e9e1cb8aa08e4b40bc42b470d8e4a568a37ec52114e51bb62aa83bf1eb2215c29090f30dc3395c58f46dd81ba519a363c78914a5035e25e80d70ce637444cb469189821172346c4c108b51a2e09c815704291a1e25e948a8c4705ec5124505876250d2272c0dd06ed0f3625983cc802f005c0098194896712cc7c38d9e896710a421a84371c6510ae7209599084638da1e6c42b1c7d0b265b9894d172908b6116834e85170e143d340cd896619c47e480cd268e1a2c34788fe84f719c46f980a904f6364a113c6f10c09006e04e801a835f002c8f3409d81ae19eca66401b835e027400d83a728161c14379866f097a1b7cac58c692c1231dc2a882c9044e31ba0d7c1c7003602741d3940b0de61c1436f866f2c12562c25e93dd035e34ac68e85510592348c113cfc9097a0de42d79347042906be04e801b0cde5824ac5828b044e2f042a881af231a26da0d7c66f2b162f042a8839d074e06241e681af1709089e113809c879b0e9ca0586f30e0a19bc0f488c91e6223fa1a0c30b077d0c7e87b87cf1fc635ec11180dd042a02f4013430b8aa20e7442b885921ee1fbc6bd8e752a9a06ac03380c901864772145c09d00360e9ca0586df0cde5824ac584bd06160a2c940953322d90c2e5e78bc1178e0b8e2a882c88517027400d866f2c12562c1458d4723ca34fa145c09d003619bcb04855105160b8c5458cbc85c70e741d381af84d654c44c681ae851715441ce809d00360e9ca0586df097a))) (q (ReplayFast.packedGroup 6 0xa2e14594430a475184496428b8516349213dc4a729f63f2420080ab1e6a115407c80f504f514660c5855913ca15ac28c85230aca0d84253882901ba03e407a879d051e38d40dc8215004e198c87b846b07aa215c1f4840b2a621abc631452381ae15641b080dd0372200448883d68a33062c4f2856b0a32129c47f828f29f62acc20080ab143e116a28cc54f26ae03741b0c5650b4d062e02580d703162f243d38bac8517153c0fd418b8096035c4f2818b013a3f347e4856b094e1e74147855d0cc6037407c80f507aa0854013840b08d653b41f4867d132a543c31a95308317012c06b8bb11f9a153c55181fa81af03340c58c7d051605dc06b418b83160274145c0cd06c2320c1458c7d1842035c0258b790ab2485c640852103a24d7457c4361819a0a2c63e8c2106c2074457c4361809603345bc855926b641d49b0428b819a3084066828b1906012c5bc854f072a035c1b08c872c0e148c6404361819a0a2c641804b16f2035c2ac850f14e63a542498521028e31fc640831d8df24962145c0cd00962de43548af90a9e035c4f3828b190e1e2433784bd259e565c63d83612a610a2e02580cd16f21564a98850f10ae1244249851918fd035e38a81d1019a322463e804b16f21c5408889e70a9e0e5c06b85292ada4d5c14b88b302d21fbc0d68a1d0355035e0668c7d0b3e1c54644804b16f204444f3856b19061cec6408a0918f606240ab83a9262a1e7406b92af063a088c145473b8ab20c2c498459f8e2a03342cf81d118f9167e0668c8900962de42ac888d019a3224610804b16f2279c641859f100632022cfc54f0ab214bc49893570b3e0a5c459806706c61fbc5554715819a322457c87151279062e0668af90096062a38ac0cd1912012c5bc85590a9e4d843f687ef21e622ccab68c83252645b44988c7b0e16557c640418b8d522de2066c0cd2b12062a37ac1d11301148e29091c283170334a4d818a86c329ac42b430b8a9e1564458830b116509ee1f4802683172794066804b03161ceca578faf01524dfc0b28fcd14ea09ec37a95e484f72df413d8b648317012c066836103162792185d0f70fde3a542bd81b9225655320c5c6fb074e502c088852303160c2c37d83a70efa19d433187148317153c0c594dd191e26440a38e948317586c0c588b313221fbc541430b8a9e32b461589ff2a62215c535830a8e2b4f8c3918769005617cc28d81650deb273c2bd418b8a42586c14b88bd02da062a291c6fb074e153c64c8c9f0efa294c33a86630a46326c290961b29ba4d5cadd8eab1162322c06e870b0cfa44847f1452399324f8c53b8723005614b41e7c1cd0ed10d862a78b7d0df60e9c5c0940b16ca0e545c385570dea54c453984910926215c2908b7f21e629c45c1427b97062deca998e56824f182438a83650eb1033602580cd024e09ec9ee8361197e07442a7855916121264b0a857726b622c461890f7130213fc73a43618ab2074429483611f9a25ec81d43619b4614a429789811602258c614427b84f607441b08cb929ba153cadd8c95079e0a5a1b0c27b0ab2153c2ba88b121e60d84978898086c315642a78575116243dc4b685592b424d746159289184509ee2a785590aea22c487b827b2b7639d438581651caa48c48b38c951bbe3c9a13dcfcd03a2153c2ac857511661fbc45890f709f200dc9b395bb1af639d4385806702ca48c464789ef1556308a093c993024e2e0c2a788d91711049e0e88abf006e2adc5b240cd8096148c0668993024e2ad413d8cb90a4232cc53a94dd192909ee294852f195a29d45048c90824f3f347028fcd0ab2049c659854d0a5a32ac4f984c1015609ec64a8189033e051c87285190fd909ee0888cb30a9a2834535885711f654c41b08c3104f62f9a535c55921ee377c2bd81b91d6238240b38a1c93e7156401b89f314d630c2093c54f0a5e3f342998ca3024e02ac5048c8f0312067c0a390e51c121fb43a49528824f156401b8127185229ae4d6885714c3124428c4993971214a42978b831f9a2e02066c04b019a264a093d53118510336291804b024e156427c8fcd019a28346508cb30a9a56ec2ba9357052e22cc03387ef0b3e4394aa681351bae053c05a8aae93e700dc53540cd9b563f341d3855909f227cc64c854d12624d9c9ab8297116222cc64580670fde1f3c5308aab184a19c406682a895570e7417080c3035600ec8ee4a61806e298457e41279f922df45c483a71f9a2e042a6855726ce16f4add8eab16f622cc385867d05ca06243f783550b3e43941b6814716aa4b9ca189269044608943798027024e0a0401545238a462bec5554aff997e14a465b4afb95f614a42938521195651846594afb997214cc2978ca528c232b255acca10a52326a555c04b0a46264e4c98dab1942231464d49e5809611ea0c5c7b90315264e5be8b89170614a42a78dcd116622f43f787b921ca55342568147017e2d54884953116c9148e025899315563f34702856b0f3a0e9c414877b0ef2198c0878ab113ca30c4a9885650816148a558c1890e5f1cbc1aa86010a352aae2b5804b03ae29de2a788d693cb1564299852f1932323c651836313c929aea988c3094c34d74612499397123f345c0852f0a9a2df42b588290aae264c5b2496d875625b2516d4b50cb9287601d80ee8317062c64548d79d56) (q (ReplayFast.packedGroup 6 0x22c2189c2e52b210a0e2948f7a8457246415d41b5974e16f45cf41b399da15344908dae830f05b4189853f052d056ea6e8cf4810333b42978cf4802f05e42b58f5303ae0eb41e3856b02f2005c7a989cf032e0a0c0da815b01023f6c32184870c7a1c142e1866a810323d4040822b0a364db432a82e9289d056e2b58179002e075c1d68f53139e065c0ad815f02aa0a0c0da873512f6227436489e729ca04b42028642802f15ac0bc8f5303ae0eb41e3856b02f23d4c0da828303ae0f8c1d6819f02ca005c7e48fcd030e10cc2fd8fdb2af645ec16783d30a9e03740d982bb118e37122fdc56502ca23d411985f51316293c2fd80232b3e12447d780dd08b20f24a8f854f0aae06cc9ad8b6c886706d414194e52af64bbc7ec43e3875a0b9433692e71e3e06f4a1886f31fb600b44d842838ad605e47a98a2a836b15ac0bc8f53050606d40af89cf05be290c1f1856b03ae0eb40cb815b02aa22742b290fb081a1b221f1c3e3182214bc60c43e38a4253745fc41b58506067c0bc85570fba213c7e681650ad6075c16f8a430a9e257c3fc84910866415c7d783230de61c7492f80dd036a1fec40087ef12220f8c2978c151419257e0bc854f0506067c2ab87dd109e3f3416f8a430ad6075c1d681871f9205947a9895f0922293c75f83d389220b3c166859b07120f4c028911908dd293e47a82330bf653b24afd61312be22c2521cb5b0a5e2d8a427c56b02f23d4c00b47dd833e15ac7a983b105ca29d49738f1f031250c493b86f31f5e075c0de884f264611743ee810f131211dca22876f1bfa35cca7447dd845217f43ee4a2b926e075a4f3d5d90a4214a4a6e8d0488671244a438643092210cc22e8a2b15b1020647a89e70465005e00b956307060b9c040484f8792116442749cf85ca19b4492917c8103005c0ca95632a3a020490f42df8aae290c2a68d59139e22c445990f30fde0f8c5068a4f09320b7a527d29317a90f8e1f18bde94872b6c9ae8bd88c8356dc3204925834a43c2141c1790ad63d4c49282832b1924962b5817903ad23fe0168988909f302c56c935d17ad0f8e9b08ae285df0f8c8af8e0e837f029c0cf4179874e05e417281810cda4afc882827d045245f44274179837e1bec0bc9475062a196c3df8d5f293224941774179837e1bec1d383b5021a0c540bc817f11fd06fea1681be94631534b0d84c524a528be19c856b288614a4290854f1ef643ac63646bd8ef21af43be4a1d98a614bc62d4a0da5262b5a0dfc1c90ad61e74a14903b074e06fa36bceab2b764d5c36b8296924705944914a01892615da4ffc88d188527ce1ce93fb05c1016e02d802693df09f407980cf0179239e47a88e693cf17fc28d40a384ca099c10f802d014609940138a31140208848fe898309a238924ebcc4d26ce31e24e7ca2f183d264e07f8f348b2b164c2ca91ce92db11e479a45738942116a16fc2df0ae5224e98888b289c755bc01343c9a8f2224c1e484e320dd24f621090b683ff37a482040a3814607fa47fd4ff0d920e2498446c98d9253fa0dfc779037e0c52446c39d0a9e06aa312c6250c6200aa0dfc1a1037d213e1da81a123fa208608783209027088431282648e671ccc28b4805897a0e9c337940b0e0a1bcc0f48f31059e1b142fa810e8fbf03e407a8215149e009a3e4cbab1766153446c47158c1254aa37ad4811a3d05ae38a816b0dea012c06b816b026e1f24ac487df03a2153c121897b102640ec6a047df8a9e14640e882428f930e7c0e8824312f626045b89485104104de09b8715a7ba05aa09bc16b03a204da377c53318b904de0b586ef01ae56247e6854f006e156409b87150f9200dc2ac85190fbe2bba09bc0370ab220144098b5115ea14bc498826b073a4d9c9ab82971162212c07590f3026d204e2ac93a92bd61fec29787ef26c231e2402c0370ab214640fd86350fbf547c341826b10263cd23e4cb43148631aa38ac7150f922d0c5a28b350d06124c53247c98ab24ea487b88b10af2125424c8d328e2b15642cf46ef82d6035c025958903a24f7401b88030d5f153c2558dc50d9e15765e8852f178512ae2ab81fb159e4d745ba4219880212ac402845482d705ac363855d02d60ce425e856b074e513433788ff28161c143798379050608642d7884f0246122a31acaef0a5e2bda2aec55d02d5167e79a8ab301ba19f487a81b88abb12942b283a7289a19bc1bc846928160a0c71a80530de61bbc03983358172009a15dcb770a5e2dba0c5c4a508d105ae0c580d70aba0aec69283a70df6526c3be877918e209ac1ca953110ae2164425882305ae05aa15dc55d0316035c02586350b3e296c2ac83a70df6526c3be8c550ca609ac9908683256a242c4878e7f09261fbc41580eb1a260aec5348d1b0a9a0e748e58aab066a46c231acbad29361c945b845a781ba546492f459f8ab2210a287c4930a1d15760c589e51f92129c37d836101f203d48be8215004e0c8c02c846a8a3312643dd42ab8ab2290c598428b8d06291a0c5c0d70316146414582ab1a9e36ac29785331a82518469b42ab81ae27940c5851905161564088855d0a9e0e5c2878e95077e124c42b885921ee1fbc41181b90af6553407480eb02ca04d401d82ab09aa054c3ed87df0f3e1f240ef81db049e032a155c147055614bc4eb8d3885572a1c155455d9b56) (ReplayFast.packedGroup 6 0x198c1ea8229069e57240b293031759049e1d88179158a005c4298127062625ea0f9c08102f2153c2ab935d031e57bc9b381d11735063e5d981d115a102060c786c703e602041ce818f057a08ac68282e5076250d493a422b873a2534ac286a90ab2277c6bd80dd100a0abc00b88ab04550af6185808083e7063c3638081073a063c15781f30a5e1484296830b057a2a941a042bd8d5211b41d382ed03120af44e78433033d0bb67e482ed19fd11b600b88ab164d0c2e1ce82af0e0907ce354839d0a9e15642ba88b3214e0c2a040c18f2b0a07cc04089530cba346c1edd4dd19d90206ac2854f1a4211b4a7d83db1656005c4dc939501010f6eac2854f1a4211b4a7d88d907b6346a236d5bb052e4d9c3858165221e33b20f9c18f0d8e063cac281790ad607cca7d944303ae0f6e7e482ed898219bc40289ef01ee11b401341f38a9e56142ac935d0aea56ec9ab829711621c2c06e816521e6443c49084f912be4a4c4028b3281e343cc8b680671286059c38c826d01e21f3442687a31182150c1ed81f309ae17020c7c18f055e0bcc13f82af05d91f2e1d389cf13211c1693a83d38a9e1aa453581df12850bb6354854f072a1564a988e9510ae21640a7814b21ee1fbc2bd81b905c2429c077427f8d52153c2ac95311d2a215c42c90f70fde15ec0dc82e100ce04d406480c302a603c43e587da84f743cc87b82bf129209f413f8221043e043c8be8ea8831f063c13d82ed2b12347a176c55912c60bb40e88595237a03fc67694dd1a364f8c38e8a4485db5624595427b873a153c13d82ed1a3e07441d68b43002e4d3c45587ed2aa6340a176c54f0ab2258c17681d129f6264ca2142ed802e2d14a8f88d91156090c6ea8ff51e6909ee2a78559055e4d742ba88b1116643dc3f782e11b5a032413d81d114aa0bb213dc017168a4d9c4558b1e831f063c13d85210a5a1c1446283d303a2349468b895ba7c61bec1d385950efa198c39189379b061da2462c54f0ab24d3c9ad87ef2b1242846924705831e09ec29685210df6153c2ac83a712c61c140e883cf1a2616543be80ab01fe198c46287ed21e6269498e916d0cfa1c2c89048c58972384c17043cfa7c61bec1d38a530b2a1df4331802b0e460f3a382c6fb074e090c7e493e32b122ca42ca877d0cc600ac6c1840b0e0a15ca13dc39d0a9e15649ae857511661fbc1708dad0192052c13d43d3ab122cc213dc5590aea22c487b88b3055e429c243418f873a153c1e9852f031e3e140e883ad002e2d44455934f1ce2343a0c7c55912c6063c0e8827a831f14bc2b58f7b26fa16542008ab3031e2c821e9c54f0ab215d445987ef1b5a052c17080c9116243dc9ae82af07a623140e88a6d090d23164ad848687a7153c2ac8575116223140e883d3126e14140d949378ab2153c2ba88b121ee4d74944893687a713e41e9895f8ab2153c2ba88b30fde0e749ab829700ce429c55548c58ab2153c2ba88b121e64d7400b88c525e2090a462c54f0ab215d445987ef05c203246d688b121ee4d741e988c507620c4a4a6c39d1b2924de45890f70ab206dc0dc854f11661fbc6d6814b05c203241578a5b01dd1cee0a7873a8f5315642ba88b311620a5c9ab90a71096019c3d4492f93262ef2491c49114e1231e8be819e84f709eca2147dd894229c2282c2e50a0917ee3958b4a86270874ae4412785ca25fc4918e6a802f005c093815f2b161c1c9428322824f005c2b581270626547c2fd87dd1ef517ee09380170626547c29487dd04850c4e0938017074e10cc0bc82af0a9e57bc2ac857511661fbc1898b4512b62bdc44682e10296053c2fd43138a9e0e9c21985590aea0c4c45987ef116243dc44682e101924d9c462c2af163e24bc39dc14b090f39d40778d7a86274d9c574422b96362c7c497873a824f049c00b83a7086608ac2ac8313126e121c7e488c5109e4d6c24a84990e0a34f2462c017074e10cc093822b062624dc2438fc9090e14bc42785330ab24d6c24c87051a65213e38286ee890f156424386ab0fb315649b0935b0fda126487b8d4f2512343a355c6c918e5121e294852f18ce258c6a04313824e08ac16f8fc9002e0c4c38294fa86271aa411542df8d52510a115c127074e005c04481792bb20aec7e4822b018e4d8455187f3126e1f5c2438120824f0c4c2ac935d0626156442783a7126e371c45b887d1162049c7e4801701120b7c5ef8c7909321c14632860b087a0fcc72a42df8626156442783a7126e371c45b87b5024e3f2400b84330a9e1aac382864313ae0b7c304836521091aae0448bd5189a126430492c51b4e1f64355865301ba02fc33e93530b2a1474238484f8626005c1d384330ab21aa44db95748627049c7e48017074e10cc0bc854f08f624dc189823d090f125424c870517750c4e0bc8486824f049c2ac935d024e005c1d384330626153c627958f18e50c4e462897b17b631241b2908c824f0e9c00b808902f2153c093884f126e0c4c5e480c709321f62427c339062715549ae4127874e05e45b88b5316ee55b445a88bd0f661ee42568b6b126e0c4c5ba812716d11f767e487048ddf253429786ee8e0b159405384010b3636c2364c5210a5231b2189c39f0626005a2fdc29701de4d5a2dec54f26cd121e5b4936716ed10ce17289cf2b050f8e3d6827487a7153c2ac857525ba)))) (q (q (ReplayFast.packedGroup 6 0x153c07985270a52028ca308c6481e70bcc051817914ea005c06684d502d6155427c93570aea0a5c07488b1116622f40b690f70fde1ee4079953113fe0b84064815281e7028c0798a7502b103ce0bc82f3014629d400b816b09f203342a781b30a52149c0df80f312f106fe57b86a9040106ce2aa95eb0aea0a5c45e816d0f7255d4a988ae882f3074417980a31bba29d43838017019a057c0b5855502f214a429393e5037e06dc3fd90f70fde22c42a780a31bba0bcc00b816b0aaa049c9b0897882f3153c27c95eb052e07ec2b74161aa6235542c440a385e6005c0b584f900960584aec8dcd117a1ee405181792a6209ec3e4417985e6005c0b58555009607445398b6a82c30bcc00b80cd014605ac27c83a702c209ac1ce8179036609eca2195311d2a21640a388231e3e0aee0f5824e84f7074405141b382c20bcc00b854f02d6373445987ef05c202fc1bc81b283e71c5c3d441b385e605e40b0854f002e05ac6e688b30fde36b40a389b30dbe028c06681d105c202fc45e87b92a6222c487986f528d20f64518418783f64bc4696417982c2028c179801702d605e4294852103a234148b78d2082f3058417980170146153c0b584f91b9a0a5c45e816d0f7254c40e881b282c30bcc051801702d613e413d855503a2153c539818e82b30bcc00b816b0aaa13e40e88a73040103ce51f933e8147153c179801702d6155427c804b0146576446c8b7726ba2b42051c54f05e6005c0b584f9019a028c0798a2f1b5603de46c8b3281e7153c16f95ea81474f7417980170096033435782f3002e012c2b581d701e60bcc00b80cd01460b940b583ab01ee0e7427c856b02b222447bd415993d6373207bc2f3002e153c0b584f90a5255b414b88b302ca1fbc47692311b5a17fc0a39221136503ce1798017019a153c0b584f904f657ac46c8af681470bcc00b816b00960334357854f09f2028c07988d90fb22c9a079c54f09f215ac0b68161052e1f647bd40a389f209ecaf5829702da2ba2018c52926cd005e0188017014652c407b80a901e61c040bc898f02b2065207bc15f0e023aa407b821f259a0b2c1c19206815302a49bf40a3806229d4051801703e600c41d387070d7a3a12051c031002e07cc0c380f301520e9c81d958b1d7a1ac435c86690e6a0e0c17e80a282a706e40db8067026a054c3ed879f146605b452d41f38062005c2b581f281e70b9410e92b10cda4c7c01380f304fa36a2100cc5b1886058462a41f383a21e7481d41bf82ca20bc4444187900600c2093c5772ada049a0b0c529030d049e63c849915ed005e01881790ad6005c90b81d6802f00c4383815f002e058475e94ad1d520e0c17482e70402020638e859b05a100c609386c7010200c40bc854f16ee0aec9b388d916d20af45b8412782f202040188b6f0a9e2dd409381bf0a4214b40f98b70837f05e437d95bb0e161d9c3c6899516d5049e2ab8179010200c45b7854f074e2ddc15d893126ce22c445a8b6921e61ecc4e792e70dbe049c54e8b70824f0ec41898b4b0e2a2d4a018c1bf0f961bec093808105da254c3c4803129060d0462f42ed837e1f2c0938081055e0bb4ac4830b072e0d043828c4886831484a6e8c468617314c2908c5485db153c0df87cb024e1564040958905da1aa44ac857706163134574849313263112185c5590a9e15dc2488397037e1bec15783d30fda4394aa68147017e0c8c4ad95da85db314c62c852d079d06fe0408127037e09ee3648af10d5506fe04081270dde0e9c7e4827b05ca19b44e78925031206fc013427b8a9e020409386ef04f61aa44c9863484f702040938fc90dde156450e81d1109e005c2b2840110261ccc0b281b70ff22004248891114e108ae46c8c4e831f316c46c8c54824f15642a78575117a1ee42c381270f9615642a78575116202040c7822b2b12310a115d0f72512562462a418f824e153c0bc95890ad6235c0eb41278ab2153c84580810ab2153c2ba88b10a0a15642a785751162063c0938c5a831f15642a78575116216f4621812783a20eb413d80168103049c0bc80810a9e063c11586c702f2063caec8fc921d6371433784bd100a03dc8e842bd874e273c97386f305ca50c478f866d0762062446488fe84570e7494e418fab0a2eac0c78aa30a42254c5d6418fab0a155c9ae8ac50cde12f40c7830717364d9c5d9418f874e0b941d8866d139e4b9c78f94310de600b44c481e904520d442f886c4824f05e4040854f073a049c0c78995036a07cc115828f978614845e4422b874e1bec3be86630b2a294c2ab95311d2a215c0a390f31abe0ba401581cd138a1da20f9c95b079e2eea0dac52d1786155c2498f60831f049c0bc80810a9e063cac4952f2b12256c5d5852d1751063e3e58179031e56245cd418f82f2063c2ab8575116256248798e571759063e0bc93e30df60e9c2ca95890efa155c331935d00561c8c7558ac50ed219f42f980ff26a5049e0bc80810a9e15ac09383b7031e57642ae879d051e198c1ea8ab12a6243ac42b885f1b8a43cc42a9613036a124c749852f125d063e4ca812782f202042a78127154657640e883ad1b8a005c9a783130aae1fb44b190f317a24a4c5d2412782f202042a781f30aae4d742ba88b1112a049c56481d11755049e0bc818f0aae0ec417283a70ad6049c0e8879d0ef6) (q (ReplayFast.packedGroup 6 0x23840a541b58a5a148400b8cd71e6a338a0a5c3970a9e1564a98885710b23a5487b87ef0296053c2bd81b9035a03bc50d8f351441041e018854f002e06d44ca83970572041c5b781f117020aeea98826b10ae216474a884b10460bec12741f1897a55fc0f886930aca122caec88eb0c6602ac34886c508ce04c2083c557097a005ca9f815101fa14843f68e0921e60d6c1b387850cfa29145d08b5d020e2f2a0dac031132a0aec0da82bd9d2a05445e187a7170106d601882bb0726153c4f784a7057a2dbc1df81b510ae21645da90f30fde3cd496f82e1177e1c2c38f80bf173e11ac1f4815c857b54fc3f788591ae90aee00b82b9972214842968b931e6a2e3a0aad0f321ee153c0888017171a332c61a8a15263a35ec73a888d05c20e7433e8135029e03bc522826b199a250c0aa41078f12041a148c0bf14c508060b181a324910576a2383b10c46009a07bcb0f26c230da054c9c3121500c601881c7015206847e2897c806300c405480f702ba080424a82b90392581c337929518a2580463242018a9e15542bb88b30fde22c4879815d0062005c1008291131a298a148ca9d188105760e480f700621554054815d092a4d7448c852905224ddc68c4291ac0e02a20aec6ed01ef00c407b81c7015205740e48aea82bb005c57396012c0e2bda07bc031038e02a40e480f705720a44054818102ae0ecc24885a302ba0fb4aeb846a8523581c1488b272c022c6a15cd42d009503de0e481c70a9e00c405489ad2c0e03da018c555002e00c40e4820105960ae44fa82bb1a5a24fc62c42b985724fa415e42cb8a9e071c07b82cb11b22d42165c54f0aaa0e5c47088d916124fa459342bd92c6220c62142bb9232580463c42b98a9e258c3678883184900c62aa81c7039200c41008291057226dc2948d2d12c6316a15cc39b0a9e15541ad899d21d61fc42948c788523153c148956d01e62cca100c0a909f20802018c1c7039202a42a7855509f2005c10082b913ea258c0188c4085732c3458c839706c64a3a148d327116109ee7a2904109fa40c2100c1a10ad2381c37c854b03e6225c13d88cb06f60e14ad68eef12a20804331846509ee00ac05e819d03c6103cacf83df010d09ee2b481a10df207cc44b817f032e1efc92c84f704020dfc05e846312ce1232100ceef08c225420f9c15d11c906fe2938d3c83670d748d64179815620b41f284b9292619d44bb40fdaa7e1fbc459852f0a8227da054c0fd015207240bc804b073606cc2ab81bf18a64d849ad87ed092212548798a711a2106fe2ab854f12321fc44aa83bf094a215c76f90f3092a29c462e41b382f2012c1cd80a90392153c07e81c716022bbc595953104d615f42ab885710b229cc76f881f163e43cc24882d7076629c49c3951e82f350a4054c0fd015206cc0bc81c900960e6c2a78c9918a6155c13593610fea1fb416b82d921e633b49458782836702a407e81790392314c2ab8963285a347a0bcc0a901fa071c0e48b2a8153153c07e81c7076e0e5c19c855502f2012c054891901e6311c1df81810766215c74a8edf119643cc0a3849502064b7c0cf8c5d0e16188c4a040a982f2012c1cb80fd038e2c04577953104d602a442b884b03020ecc3cb882709c905e607e801702f2246461c80f327d2311a0bcc0fd038e005c58880f327d22c7a07ec1c70a9a03f42ab81792a7e1fb43f790f31166586c6ac85770a5a12444be81c9036629c424c81c90ace53ec0ac8d16836729c4594417982f250a402541798aae072400b8339161a26d461a40fd81fa16b402540fd838e0edc07e85550df905663c486e881fb50a419c40f39cae43b48b540a9963e03f437040a39cba4cdc1aa8353115208a41be8f3100561bdca3840178a9e02a417980a3002e05ac02586fb02f2149c29080f30f122264a418bb481e70bcc00b816b02f2148407981590152028c2aa84f9009603340d994af2b163af40f5865305ae47244e88bb083672eac3d3828e82f30bcc07981590152028c00b816b0aaa012c0668575117a1ee4a9881fb0d8e2ec20acc2f3002e03340bc80a9014605ac2aa804b03a22dac1cb88e102b105e605482f3002e012c55e80a905e6028c00b804b019a1b3c0acc6c716e9055614b816926ae03a40f995ba82a7537458f40a98a9e028c36382f3002e05ac06680a301e605540ac8521015229d44c881471b5a1fb43f790f310b254c437a40a982aa0e74179801702d6033405180f302b2148413581530df615540bc94af2962562c05481eb0ca605940db87fb10460a420bcc39d04d60f6ca988e9510b2051c41182bb064505662aa8575116222cc45e90f30fde1ee4a988dad028e264415c415581461bec179801702d60554293852102b222643c4948318b90566179801702d6055429080f30aaa13e4066815914ea0c2c4218c6a82b30bcc00b816b02aa149c1a0946129ba31120aac0a30d8e0bcc00b816b0aaa15d445880cd052e05b40a980a30df60e9c0ac82e513224c249e58155063d05660fd8c4c82a70bcc00b89e501e75624051c54f01461c1c07982f302be005c0b5804b02a614a429384f707ca2ef20a9c0a305e629d4079801702d615540258575116243cc86d40f385e6005c051816b14ea05e42a780f30a52149c0a981592a62215c87b928928c233fa0acc4f90a45054e179801702d6) (ReplayFast.packedGroup 6 0x19c006854f0ab215d445987ef11620abc0888017036a041c61a41b591661fbc45890f70a9e0abc088839d111a0b8401d8e7501ab04d406a41558a8a152442041078736298ca80814d0292035687b81e1090d0036033805b00622dac00680d516fa153c5d883d70b16242c24987ef175203c612482e081ab27bc5d88557094e041c2498ba901560f9499e8a9b2926115406a866301e2252c4cc41078a9e15dc45987ef05c228dc05f8bad267a149c5d4400d80ce016c0188b6b002e2e345d8854f0aae15d445987ef05c202fc253933d08d62ea485984931f1e07b40068b5681df057437c81f280cf016c4ca80ef00ce0e5c2a793eb2a9a02fc99e810680cf016c4ca815500ce03bc00b81bf120632dc0da8ce2837f149c0ef84a7037e033e05583e5267a2a6c22a80cf054e3a0c07841bf836a32a2077c06702aa265402d80ef072e156411581bf09721adc4708c2a837f0e5c2ac850f037d08ae1cb85590a4e06fc05583e50972115499e8405019e085426580f0837f238461340ef80b605541cb855911c203ba083cc630a4e285c638406780ce05544ca810700b5052e0a58d4f0a6634da0a5c529037d041e08389ef04560e5c0a580ab02f208cc6a783691235052e083814b100634da0a5c10713de08ac2a782af0a66129c51b8d4f02961be41278d08820f08ac293852913de129c13f80ab07ca2a6ca4984550cea198c08380f084ff153c1578d3d02961be41278cfc8457005c0ef880319c5077e294852719d205e466b406782aa265402d82af01de153c00b8a3700ce30ec0a58c4903be31cc1b485331d62092462f41df8a9e27bc37c827f03e6124c923815c80cf129c2a782af002e14a429381df029609fc1158c6501560f94033933c84ff129c2a789ef02f21be4622824f83e60574385899f25be02fcaac890a83bf30dc0bc8c4081df0e5c2a7855909aa044413f95311d2a215c42c814d029243dc3f788230af606e4aa680ef03be076c127423381560f9425c93f708aa10240f14155932a016c018815504663a540a381f583ea2f249fb90d3177614cc5e8423380620d840f88b710e4a2e0a0f8c3970062005c2aa85290a4e07c41198b9917122ef4a98933d10b202fc553423382f223845bf4155932a016c018815503ea200c5e441f58a52149c5e88179177505564ca805b0062055401881f1146e2dc20f8c5290a4e2ddc0bc8b6c82ab0e5c2a795311d2a21640a387ef2a9a02fc0aa88030aae3d8424884931fae2edc2948bbc82ab1be427a84f70aae15142a483eb1ec212444204107899200aa078d573080a078a033c455080a1a2a02dc10700b6019c078815503e2346c0fa8f351a2107d620980fb29f507c600b84f90a4e510c688863301561a4434690b3260e30046b5849e82ab05545028d1a82ab13e4183944281e3019c083805b005214b4290852f002e12f4078953f0fde147c07d8d2681e303c46644067820e016c01485590a9e005c2ba88b30fde019c6658c5314c602fc25e800d18021a1c2db4067820e016c01485590a9e15d445987ef2a7e016c08380290ab2153c2ba88b30fde22c401881548053153c0188017171a2eac78180fd0fde2ecc45987892c362eb42ab85771ab212442968ba9015618cca4f86912452101c20490b3260e2d5c119802880b7016c083854f0062019c0f88c9906c2346c0fa87ed21e61bd20fac3611a36005c6659501028e00c45d58c990ab2149c68880ab033e05940db880112221bd20f8c0670a5a14840f88d251e6a345a0f8c01703e21fb4879836107ae326a0f8cead2a7e03c679a8ccc80cf153c00b81f100ce347c0fd8c9880cf15642ba88b30fde005ca9f8cd103f6035a02dc1070a9e00c400b89ef03ea019c5d58ccb1a3e129c0788d1101563cd468d944307b63a9ca45805b0fda0ae687b90f304df283c73a405b94c6540405f8147033e06140bd805a81e3149c2498d1b155a3aca033c1f513de0abc083854f022200c400b852d0a4214bc137855900ce129c15c8f35199a315452d8d27073254fc3f687ef0fee43dc87988b31af639d498e916d0aee059433e86810cfe1a8434f870b1e62544c0788cef076239740ae802b01aa374a15ccead20da344a033c5590a5e1484157801719a231641cc953f0fda43dc6bd80671ce909be5d48993175907d615781070a9e0444018801703e215642ba88b1116643dc3f781f5199629546298a632a0203240a4848683eb041c2a78017006207c42ac857511661fbc45890f7055e0444a9f8c35142a223439d82e083e32eac78187ef0aae22cc6ac410789b6041a0dac1b5072e153c2ac953127d6215c74a81ad21ee43cc0f0814d0292030c2bd81b90f0613fc0758aaf242906d62be814b872e45ac1e9885680cf43cc03387850f0617840da884b0296250c16e87ea836b09b413781f48297250c42582db02e9041e0838dab029606d42d6839724ea156487b90f30af64b7c3c284ff0cfa291463341b5820e052c2d68397022206d40f882bb196107c654a83970a9e1564157953110ae216487b87ef0af606e40d59007035906d6083814b072e153c2ac81112a62215c42c8e9521ee1fbc0a681490af606e40d690a711c203ba0a5cdab002e052c61c85210a5a30ec79a8c3682970e5c2ac801702963374470827e829715646d583970222005c290852d036a))) (q (q (ReplayFast.packedGroup 6 0x156400b8c3f03a22b9c24c8577116e1ed43bd86530d5a5854064c6032b01016e0ef803100322dd40188019002e2d9c2a6817b157a1264a9f87ef1166584a00cc00d27ba00c4006817b00b6054c0678031001a05ec02d801902a6153c0648559168a236409c82430b3e547a0a9cac90a9e4d843f788b302a64f745e141538932584a067c55926c2258c9ae81530fda0ae47398d40803300349ee8019001a016c01880cf0ab205e413f815282f3016c00c8031019e1564af0936112c61fb415c8d4082a7258c9ad84951a65033e0ec8bc28033003402d817b00622b242a7801901934f745a140198ab20064121827f166a124c064401980321e340678b350c421dac3948152819f149c09c405d849e0a2a02dc00d27ba016c02e8031002e05e4067818701fa15641cc854d269e0a2c9ad87ef0a42124428f8d4e830f03f45e840cf80b625bc02d8031019e017424c854d137e08f406e8f352bb105e60bc8ce9172e14bcaf04179893225bc2a68b990a5e08f202dc17b00ba05e40c383990ad603f4145953f1ef61fb43f788b300b5061e00b8b190a5e07ea0bcc05d02f600c400b81f480bb033c0bd800d02f2061c0f8896f00ba09fc1cc854d269e0a2c3f6852121ee39f465b405d80ba003213fc78d074600642c8877b0cc618847db41f1830e15640bd80cf002e00340bc854d03e24d3c9ae87ed0a4243dc6718e7d00322acc34b80d683e3061c2ac817b019e258c0bc418782f6033c0bc854d006207649a787ed0fde43cc459961b1792155c491935a82f30034018801702f2061c0f8824f8a42090ca9f8e730fd907c61cc828a830f1e341d180190b221dec33186211f6e090c29081fa82f33e8c3f687ef21e622ccb0d82430aae1f72067c1870062005c0f8852d0a5e14845de8cd902f2033a0f8c18702f6003412793dd002e00c413f854d03e20e6411e80fd051612645e8427f8a9a2b1c587839d04fd093e0ef824e8517153413fc15102b5093e2a6824f092a08f2127c18702f600c400b854d0aae07d42ba88b30fde54fc0fdc139162d07d656080fd15a1061e0068017006205ec0c393dd0a5a07c429081f503f608cc2ac90ad2a7d08ce0ec8bba84572dfc3678bba83f728a483e8bb683eb39346e782430fda43dc73a81650e4e00620f8ccd7161e25bc5c741e1956e2b020efd3dd0019063e0c7961a836b023c305843c835f15d40c7c5bf1165061e006878d20b105ee0e8800c819315dc2c580c882f315342ac953f0fde22cc850857682b71564449857481370afc04d4157a19e2f2a082c189144d03fe29085291a9103ee11486d6819f1e6429785331a5d02b632586891062237a033c017187224c4620405b8ab215346ac961314c2547a014c68f13322922006c03108f6016c2a78067001a00a405684a501ba03ec07f402980b6019c01880cf005103fe337854f1af64d5c3fd8a1d0fde47c4170405b8a9e019c00680dd0062005c02d8c59176233442ac81791a3e200c0568d2516620aac9ae8c9f0a4e14a408581051a2e34b40f1831c80b7153c033800d01ba00c40ad805b16d602b457584991ae1016e00680dd137e056c401854f00ce00c42ab80ff015a0ce4a6e8139163635c446c852709222ccc594805b26e902b640180dd01f203d425380ad03c61f7c9ab84cb272624b207fc0dd158a03fc0ab415b80ce003406e8031002e056c5b58c3518a605e672c953e82b7019c00680dd0062005c4df815b158a2cac72c83ee82b700c4006806701ba03fc2ab815703721fec3ff87ef10562a4c077415785162df2077c0d72a7e3262056c4a701ea03e43ef81e307ca26ba033c0310ad6075c1cb800d01ba5444033854f0062005c0568b6701f60de43f38b76815b019c2a78762815705ec0ab4067872e003401880ff00ce2dd45508b6480cf03fc2a78031002e54c474a885710be051c879885500ce0af440185570aea07d40f883d71705019e5cb83d701ad016e4d5877314d10036018856b03ae02ac2ab800d00b6153c0338803031e02b42a7892d0aea22cc3f7898d05c1035648587fb116645b40db84ff0ae9033e2a79607176623644018bac815b19bc41640ab89b60032033c05b2c0e0036033805b02b6003407788031a4900360ad806700b602b40ad80ab001a019c02d84a7019e200c06a40cf894e033a06ac54f0222005c06a892d0df207cca1281791a26064c0ef4179873a156429381b5192e09ac34191b123964bdc0b287ed111a051c17d911282b7016c055800d0ab2019c088854f0aea22cc3f78179111a0b840ad8147017e200c25394cd1a4a15642ba88b1193e43cc0839393030d05e62ac854f0aea22cc3f78017139230d46128a632a0200ec9ab829701d206ba0adc111001a04e62ac854f0aea07ec06441079d060a9c48240ab80ce016c08380ab01de240c69240ef8a52149c69681791a2d02ae083806700b602ac056c54f100631540c7852702f23142055c107001a019c02d80170ad603bc3ce8803125a056c05583e509721174a498deb0c7a56f409c80ac82b7056c666873519de349c53c835f2131056e294815a81df27bc2a782af022205e440181df036a03bc385916d094e242c48a899e83bf153c2ac8d13037f032450041b58a4e537467540d59992149c4818ccc819322c487b8e7511661fbc2a7839d111a0b8406480d4820f) (ReplayFast.packedGroup 6 0x2afc974891110aa586c5648005223a153c46c8ad0815302b400b80a9019a03240678a191cfa200448890f71162586c978801729363522067c0c9015a033400b80cf14322d0a067c0170a9a2364a4d8b50819302b40548a9f002e28641798105019a02a42ac94dd25d21a0c48891cb10aa0594b0d8b1f002e15aca4d912510521bcc47688ef246102b606780c901c606f40568cb10a9e236465f911d000902b62ac854d0a421314add93571d5621d438d80df0159038e0de80cf0192153c24c80d70ab215dc32f8d711d6622c445980e301be19fc87b8e750a0221fc22f87ef0736540485387ae8193153c06794912bd61eec07f8491000a19ec88e9375019103feaf59491000a260401b80ff02ee1aa40bc40cf83c206f42a788d91612001406b911d019e2c020f0c55903c22c5c97481bd12222154b0d8b11000a153c46c911d163107860de81e10a9e23645a8800502ee447459885ad168507862a7855925d2242c3f7858b092200140efc67b052211ba0ecc3a5124a273c1728f1f0cda080a0e1cd21000a54fc4c087ef139506fe2d48a62837b260400241b989f215ac14141b58bea0d520d9c569035f573458941938a42271a0c3c4f917860a3c4e38b9682f70df4aff41799a3e1484692416ba1ee43cc7f18d7b222e4c720adccd11412331a0acc30504a5027604e800482a713e40ba409b8aae153c04d414b899e362a0a1c2d9036504e61cd945e826f0e7c0de41278712361a006c5690019041627c813681f7068c4a240f783423a7a078c0d719090336179816a8187050c17840c181a20ad2054c2f30199019e0268443221a13ac03c81e50a9501760d08d8c80b70e5c4ed40198aca0562006c1a1112d001602e817b0a9e0064018800d000a4f741d195ad1006016c4bd8b71048631c462f87790ef612641f284a10de2198c4958d712b2a00aa02dc00d0032155c9ee921702f6153c0028127116243cc97880050032003490b854f02f64f740188557024e22c487988b3002e01743f78067015243dc137805a80cf2d9c5b6824914c5017602e806702f6153c00c8031001a00149ee83a32b5a200c639897b16e2090c63885330ef21dec24a85192c2a1bc43318c2b14ae03ec015405d93f622c48798067001a001405489fb116a1ecc45987ef116243cc29380670a9e00c4002801700ba4bc402dd0f7251205ec2a7800d000a005c57b8c4113c2016c627405d96ce2ddca8087110c0e01744b4405ba67e0e6ca808a63075650d4755814d0292030416b867f00b502a69ee92f118f101761818758800b00349ee801902f601742a780670152156400683a3000a4cf405f82e10fda1fbc87b88b30aea030c4b18e7d15fe03c4ab6897b2b1903c615c8d4e81870ae412140a9803205ec054806700ba156400680c312c64d749ee80c99006052a061cb3d0a9e236407b40a983be019c00b805d02f602a4078855914a20e742a780c90a66056c2ba814d116222cc87b90f30fde0b84061810512ae4a4c88a8b2526622c1a082c05d0ab205ec064853314a204e207bc803048503262ac8a510a9e2d440c980c881e3156452880f0815300341d1805d0ab229440bd80170c864c3405480f081931564528854f037e2d42054c55914a202a429980c902722b82054cb5101522b8a078cb190a6607ea064c1ed0c1a4cd2054c60b2271017600693dd00b9019e006921700310176033817b001a0064018921700ba2b3c5e8854f26c21fb43f790f311664a4cab68ba5020a2f2202ec00d0032485c033817b0062032407b8557073a153c4b180f10486017405493f681e3153cab688b30fde03c207bc031001a00640bd8067002e16e42ab921701920e8c4b18ac1157607b499595ad0c7a17c407b824327ee065c6dd40f78e22493202ec55725d24a4c0a9805d03120cea033c00d006200640bd80f701fa019c2499217019214cc2bc88b121e6155c94992e900ba05e40a9821d2a160cea0bcc031001a00640bd80f701fa124c90b80c90a6615e42ab88b121e64a4c02e83a300ce005c85981792b1a087419d81970336062427b93810b9223c44d041798062003400c817b01ee03f490b80c90a66153c255815392c62afa07ecacf092a070a07bc233158d019e0bd800d003200c400b92170746190c986806701ee0324299932b156e2aea064c557019103de78e81e08193258c5684067971e2d649958bbc80bb258c561401983be006202dd0f71af60f8c42540198032016c635800d00b600640bd8aef093200c45b78559002e30e42a7839b0a3215dc45888b3116e43cc3f787b5035606b40a4814d0182017463690f321ee003402d801918520eb40188b6f02f62bbc4e98d7b263a4a4c3d6867f188e09d44b8405d96de1e34b05865322da0324356405b83be017402d85590a9a00640bd806701fa06bc2ac854d0c6a054ca9f40678032016c0bd805d0ab2153400b8c41187e2b9c033852f0932146445888b3116e035c3f7887d26ce58544ec8c33030e30ec9988e7317a605e407b40fd81fa31e20c3d0f71cea0fcc2818e551875033e290839b0515017600681d10032153402d80cf00ba15342ac839b2a7e0a2c3f687ef0a4243dc87988b303723dac2bb80dd0cfa124424c925f18e105e624c852d0369054e24c935880bb054c1cd805c82a72bb41cd852d0515033e006878d0746)) (q (ReplayFast.packedGroup 6 0x34721e6c005195d0f2e0028d468763001469a4373800a2f1a1b3c0051a950d860028bb886a300145d14341800a2e5219dc005175d0c7e0028bce863b00145e64313800a2b32187c0051a290c2e0028d28860f001469542fd800a30f217dc00516290bc60028cda85db001466742e7800a339216fc00519cd0b760028af285b7001462542d1800a315a165c00518e90b260028c68857b001463b42bb800a2fc215ac00517c90aae0028bdc852f00145af4291800a2fea147c00518050a2e0028c128507001460d427f800a2b7a13ac005181909ce0028c1c84df001424d4255800a2d3a129c0051975093e0028c9c8493001465e423d800a3512119c0051a1508ae0028d50842f001469d4205800a2ce2101c005194d07ee0028c6083eb00140ea8ce483e30e742f4415b800a33940ad878b19d106de00281cb19c9056e0ad800503a633920adccd1162e157c0ad81b706da2fcc1cb8ef9190e09c45458c3e836f001439e855f19a233941e0885721ee43cc0db878325e205943858ce3146a001466e8ce503a60014668855f19d2339458b839702b6154477c90eb190e30fc1388bf303c344d4256405780ae27320efc78b0b0507660028b2f16460d6c58a41cd83ce195a0e1ce6124b9006e002801a837f00145e39481170906f60028ce1172a537466241b9800a074c00d419387ca4dd43b784f0831f063c12a8ddb211e1d2486f418f8dbe22b46ed90d70e9e42420c3c0051a560c3c68e4179879a12cc0bc8d9f085a42a20bcc4392bd9055e0028d2b199e1b9468e413f9c2a405c08c8e6e820b045c75740ff800a315c98d8cce81df406480d9013085e03ba07ec005059103be00290192036404c77a886309be456a071c0051b6d035e002912f1a56333c1b58c0281ab001458a8b2f06d22d3a067c0cf20361d3c82740cf8e9a1d2c80c40cd8ac6152a064c005280d028e0028204813b0d7c10b40978826025a04ac0050129026e0029280812b466c625404b90460dca018c0050f124bc46954017800a001c59740058062001400b804b23de001400b8031054215ac414404b800a027400b8031054211ea01bc0fb03b1001604e803727ba00dc01880050ad62b7201bc0370a9e02540518031000a09dc07f83ad09aa012c90b81c9013614a487489871731026e2a7804b0062026c46c8b98814703fc025921711b22c6204ac00501c600de2ab804b0062153c01b809516223374051849912c630e46dc81c91721028e5888ccb1106337201bc54f0aae15d445890f3009600c400280ff006e09dc72b80a3075a026c0e480d71715028e025854f0aae15d445890f301fe395c051800511661fbc01893e901922b045cb88831e05032601883b104ee026a051ccc11616220c66340958a4203fa025c09d00960e8c01883ad22ba025406780ff0a52012c0188005006e153c33d914b039202fc53187ed21e60ae40ab4095809600c40028277006e0eb407d912501ae0cf43788703043a4034040404b813a012c06780950062001407f85290a4203cc0518777223a2c7c4418d02814703cc0188b270a9e1aa40c38ba723de343a04ac095019e012c2a78031000a00dc3bb911d01fe148467680d502f21c7c24c865e812b033c018856b000a00dca218add01c5012e04e80cf000a012c04a911d006200143bb80cf01fe149c29080a316861aa49f480cc814703fc002854f0aae00c43f88b3527d2128456481df0fde032204ac031000a1ddc07f85270752028c04a8eef0df2302433281e71d221da449b8677039a345a051c031000a1ddc07f85270a4203ec2a783b10aae2cac68f8d11262a449424c875b0aee511c45888b305721fbc5d595010302051c051819f014e3572025c0cf01fe001401880ef00961484294854f03721aa40c38bc523de3522077c0cf01fe14a400280310096070a067c09d019d012e1d4912501c656b437881e90095033e067854f0062001407f8dcd11661fbc53180bf1ada00c42a78a63017e2d2407140cf819e03fc2ab8a730062153c0c78dcd116222cc87987ef1cae298c67680bf1ada0012067c0ff006213e406780d78746001413b8177224a19ec9b291c11e0a48841ac8708819f00c42b593ec8153537458d404b8ce2181413b813f238100c60028031103202a2018c0cf01fa012c05480e30061012e088804b020a06f2025c0d70a9e155c054804b093215dc45987ef01de061e2ab8272820b035c054804b031e32c207ec0ff01fa038c00240ff813a06f207ec0d70152012c04e818f1601037e23483ed0019035e06780d7022202a402580df1aea21643f78005006e02a42b4804b0342153c0df40df800a02a40258819022200144c080df01c715ac1e540df8a9e1b3c0c78d1e81af027400289810a9e236405485570096035c1c988e1103226045a8818f223a2d0a06bc09d000a2ccc88e80d5813a00144c0818f1655033e0e480a9813a02a2064c55901a902a6054856b015b4f740eb40a9819e032405480ad170e155c2a780d716ea09ac9ad80fd018e27cc24889e91775035e4c0911d11b22f42067c0a901920014066cbc30a9a260489288d90dbe2f44a4d8186819306f406480ad0152001433d9125223a1b7c4b28b890a9e55b43888529116a1ecc54d8969045503260de80a9015a001489286df12ca035c0c98b80815b06f40548557159e) (ReplayFast.packedGroup 6 0x17200cc8190365003ea1481c90342072c00780a303223f1402a818d09560a3c7e880191f663e240b8823b07ea385200cc1c9038e01540c881cb001e028c0d0818300323f1425580070ace13e419d8201033e03bc3af8a4a867701540d081830e4e159c2a584cd002602f42348471287e4eacae940bd8cea25ca02ac183032250a405e8013014a3f540cf805504b902f60c1800f039600640d08fc52852028c0c8833b0ace38d41a1920f000e017410085a3033e0dec1c28eb7013e009c70c80bd06ba11943be87610dc50d760838468868742d41e3837b0b450cee20080af0c7215ca173c7ef2a7e0f6a0c8c1832852159c0d083b30ada1cacacb9225168e040c0848477067602940cf804f1b09003e0079429038e072c0c887891d81003e0e581c7092a0b9c00783d685cf50a40e381cb0322124c0e4846d12a61e2417d857d2022299c16e4191839211b41cb849303060d6c34183bf10ae43cc41387810e16146c0c8916712d61252147c28f057645cc14542d7841a2a641ed426d880e2a641e94149815e0a3a040c149049e09ac0e3846d01460bb41cc869b097209b416b82d907c60ecc3cb938701ba020419c426d84d646c429e87f48293071c23680c701460bb41cc82af28520ce418a93e902ca0f8c16c855b235e395c38f835d121624341a187ef103e453c9a781a704da14fc0a6814905cd145e2b181de8a1f0e4c0ad45058a02107c7234501885611f421a841d1c7511f621c8437127910ae215959908761094858447b89f613f47bb4479a4ba4ff41e3d2e3221a1df21c6c36d265d0e260e9835b86b62b3c0e5847a86b711ec0ea838908f62cc41c9855f06b62d441b49601281a249c8b9824302ca1c2c51a8b4286b711ec3c5838c850f0d6c16c81390aa20a1c8b5438d9b1e11ea1c4c3890abe0e345a8815b08f6255c5048397164a0f1c570836d11f6249ca0688570e161c440b290f721e6090c6bd8a35168615447588e09169600ec05a9115160d0f1e1e38af502b60e345a88a09164a0b941cb919521561c1c0a393eb0cb22d0a1e3c38108f50e360ad804508f50e2659881d508f50e065f490e286e70dcc185878d04550dce3c9878b1a590cee3e88a25004d0c2625a81de85a7273c97340c38186152a166c4a913790aa63c784e6854f06248eb42a5857a07b416f427987be0d7416f42278f1a12ca112c9cf1e3d08861d1877c82572a6c09541fd8946158c4d182a7091905f625195171b21042e00e9153134501f63a8840e807f05f41c081d1021611dc1c681a30a8e06941d6808b078e194c23e82cd00fa009c01f802d2766014c73c81fd0442099c927877c83fb075411281fd04e908966ab878d0c8507f64838d5a8217042c0dfc03f005a0e341c0808b0ca60a949d2417d834607442cd808b0ca60e341c08013005a0a9425093bc81c3068c2a38549034a009c0be807f0a2d035638983ca818308aca639491049102062ad910280a3074418980a30101012e0bb83a106820c7c9ee91250cf60c747f880c123d246e43848803037e012c13c805081834f7418e867b1fe2199c01880c100961594169404b86e606fc8b4804b07a900c633d83ab074253e403d8223233e419c018834f03fa29ea028c2a50552014405f89130f72242c3f780d107364a441ea804b077e0cea025c90d0f6602ac013804b013e088ca0b408186820e6c0bb831f224a1b7c33d83a1229609dc06891c1054a07ac040890b121a20d43d9930f00960d443018a5881030e84322867b229603640bb831f262a03544bd808106a2035e646880307a9020613b83ad043a03ec7e7808081ab395c3bf883906a1012e89286df02ee0c7c025835106be54ea025d1250dbe05dc18f867b00960dcc8b4871107aa1d4c2958a9b06c1012e98a83c3224a1b7c9ee831d02ee0c7c33d83a1031200c4385875506d60a5c7f8804b090e11e456a404b8d061e0448588030fde54fc1ea40318cf64494311835306aa0e24093821d04460384a7c8d5c800b0014184803101460952018c031000a0c241b180a309290016018822501aa12e400281d71406035c025822701a9035e124836901e1012e018822501aa075c07183bf10ae216441380d706d20af4063804a81af035c17e4225814600c412a836d04fe0b949d081d707663694aa08225092613ac16e83a5232a508c08744ebaa62215c42c882701af2b2c49c403188da00c405180d6806311b401880a3061100c623684b90062280c0eb403188da028c17684b909d600c4113c819097100c6127846d067650743fd88010fde2444a9f83cf262a449411380310e06240419c44eb849e11b416880c700961fecae68797283a0cea272c63d22f6544a173c5ed0a1107d6227804d07e106de3a8849e82b7056c0db8b9682b707d40ad8d8f05cd0016002912e89b700148d1420d800a083226bc005110913060028db48623001418844bd800a166225cc005152d12ce002945a800f001400344ab800a4fd2184c0050611127e00287e8893700146834499800a253a24ac0051645124e0028b04891700146164487800a2e1223dc005169911b60028b2e88bf001429a443d800a14e2219c005151d103e002853a881300146494407800a33121f7c00519f50f8e0028cf087bf001468643db800a34c21ebc00516810f560028bc087a7001468043cf800a))))) (q (q (q (ReplayFast.packedGroup 6 0x484c12182fb121624447e682a10fde20041eb82dd1cea15441ce81670356449c0d641018942064a02ec12f00ba0402097c101039211b41cb800f000a201c3858232820307242368397001e001411e405d830208ac17d81c908da0e5c007800504aa0174b008219265d003e09781c902021254007812f08da06440c582fb00aa03cc121418b88da0e5c0c5849303420ed41d2827727621beca049401038a0ebc12181b3106609fa0d9c277074a07e451e867923c5062e236800d0456210a080c10108da04bc1cb818b03233b84007418b8456003447093e9092504060e4812e801f003c0808492801f04bc115800f001a0b741ce81c911c211b2080c10127d204ba080c49505ba04bc0e4846d2a62215c02a90f31cae090a007c12f001e0724236818b020228b413f82fb1532581c1eb418b8d360762007c2dd073a04bc0e4849305ba09ac115846d09d61254007890b121a243c489881f107e20ac3dc83bb065a0cac19481390dba5012007ce57001e0ce209cc7650f0d04be0eb958903ae4f7411340e38f1e04ba056c1b30811026e1cd839705d9025604a8406803300340ec801901364f748c5409b8cde4f7405184ab015a04e404d87891dc2247c2c8883d06f60dfc36f86eb031607a4798802b0c361b0424884b701c60aec14590110521038e08880e30772217440e87d710ae20ec13682d7011e047c09080dd20020b5419c82110bfe1c7c1269065067e0a3416c82fc831712ac147825304da084c1178fd08137028c02a93dd0956026a09cd3dd014612acb0380550137026c07fc735204502b69ee80a309560f8c07f9607060e1c4c02a8735103202b207fd3dd05da0f8c16c84ab079e064409c8ee101fd02b607f85b91f5500660ec800d015a50b400c40d581aa0f4a071c0e307360bb200cc1a10cde044440c856900aa12941bc818b00325734a939351003a014c335915322ce50949c44253881203c42458287079902b60ec8111015a00320ecc00d27ba00340ec801b08da0e5c12a8005092a282411e831283b3006c24a878904a6294c0ec425380361b1c17d82d90f12006cb03883d052a0f5a11ec46d062208ce997822b8ab60154121400d801a08cc115836700360d6c72b89130f7208f400682330616028c8b5815a847b08ac1b381c9001a08cca6e831c8457006c1158055063a0d6c006823305960dd4129830b077e028c42b815b13ba377c8b9823c84a70dd402a831d06b6001c129800d04660edc1d680a302b60bdc1b942cb863a157c1ad8007001a08cc16580a302b629fc1b942cb801a08cc051815b05b20e4c8bc916a845708ac00d835b01ce015418e422b80aa0c742af822b0616006c1ad8ef90146143a115c055076e0c74006823300360d6c00394f106e50036115800d0507006c0eb422b83a20d6c003800d063a0e140ad83bd04560a0c073941d24261fec38587110fde25eca9f955f04790a0e12983bd0456003418e838502b64cc414183a306d60fd4165842b84ee0cf21fac28503da4c347c443bd800e0edc39e837281ef0e4c07b400d870a056c1cd81c706b6001c0e4830b077e21643f7953f047a1e5c15681f300190e16051801b06b5049e3e88d4d004d03de0638aa6802f0e14185808105a203dc0e3801708da12e441491250daa1d6c892867b075203dc0c09337024d0e16185808105a2523c07b4383ab2611c21bbc42b0a0211f42828e3886bb099c975825c8687165c289433b9e4a3e4a186c60906d61d52128c29706d60c7a11dd05b0d3e4172104c1ed0411086619c870b2a89061e02a83388307179492241578c3e2ff20a2c58129d90276078953f0799017623683d70476054417d40558396027402e819d0392003c0e3815704320bb404e805d0206001402a937103220f3c0a281511282061c784415782ae027612887970432072400781c7000a0e5c04e82fb05be101c25c871306f24cbc05f853d1d6102761288797001e071ca1481c9030602741248409191a0f3204ec397000a0ef404e88590b7e0f4a04ec397077a215c42c809d0fde07020c1c797001e01540c18567098e478495e840b0caa13c2128c7970392003c10c856703423a940c8405d830601740cf41c1aa7e0f2a0abc3970432072400781c7000a01540c181a1077a21643f7815705f654fc18641578972129499c405d8382042408181c9001e08640f1815700ba06420abc1c9001e08640e38005020604240f180dd2852060c02e824f05da055c1e787472a7e1fb4413837680bb072400781c7028e040c08481e3047612e402a818300ba013c9b1423b800a27541eb4219838e072410c80a308da08ec2b688af210108ee10c800f038e060c24a8311047622bc0cf423b8392071c00782552852124c002823a8433072400781c7000a0154a1482510f2e40040ce838306f6028c190846d0926095424a83110dbe0f0442b885b1d7a43cc3d983d723021d5c1ad853104320812128c0891f92003c0e39429020612144a080a503920bcc00280a3041a1304236849304aa12b4306885d103a0944108821313c61252186c30d07ad08ee1cb83b910ae43cc8c087811fde0d6a0d9c0f1079a3234124419185da0f8c1e78c8d060d063629e90ea80ab003c0c190b500aa1004724851b099a01743cb91311a8501560c190b500aa40041bd80ef90060f1a02ac183216a) (q (ReplayFast.packedGroup 6 0x1e0c3c283db034e080c385867d0df2200c0a381f3067213dc27a80f309962664025859b08c655bc0ae405b80360814065820d010e024cb00805b0762200c1ed40cb803608340fd83a90196021c0499601018a0ec442c87ef281654fc1ed95ad0de22402065c01b041a0e4c10283b709720efc42c911d05cd03062af90f721e639d43c192f102ca1c2c51a8338812703040498b3c8183032c68c8217072e030469e83bf10ae21645f487ef177a0a2465588e10a7a4d3caa68c65017e0aca060c21701822ef406a80d318c903560658d190702085a065c1d5042d03060e582168127074c10b408f891201e40179125003a374c6a98840810f19bc3c480870d86186c31380870f1220f4a2586eb06fe1942043c08f0d36441c00c8789107a512c043875d06fa0dec86a408f8f121db474c86f70b5d021e37b8a128097021c0258ceb03aa0fba025c3ef00961a9467f404b8e7a012c622808f01260f0442b90f325e233e41f783a90b0219ec8928be91b2211a45ce80d90ba224240d083c71b924732049c3ef0096311439e8cc306da2fdc4f6839719ee0efc2a888590cf61fbcaf38d90811f012c98a8c4480971cf458e953110ae216487987ef25e233e40258cc31f9a379467b404baa62215c87992f119f2023c5ce804b0b4e536a047d53110ae43cc978805519f1021e0e983ee8097128c1f7403f91ee090430840318062024c043403180620744005803f01260724025802d0f1a08dc13c831f07be0924073821327fd012e049804b010f00c413b82370679012e01f81c90062024c02583410f221e34243800d0d0608dc128831f203e18248db901a8097012c3c8803e809700fc0e883ab006208dc049800b001a5244025867d010e080c047860b092e030404e880312f6032c3e988e302421ab405f86530705032e7f19435057235ac1a383450259030611b87ed0f9e0cf2043c1d1001652440498031039208dc078839b094205ac3f6809d1fae382c524404b801a524498e890b0fde0274025820300a319ec54d404b8c16297a018c1c90062024c0e8800b007e0a5c060842b056900c601f878d0096014401f81c903a2024c0788791001a0f0c33d82491fe2003c89286df006225ec8b48d81079a2a6c1014031a24a07242b288031c6a49ac0188086809700fc3c680510392024c0e8800b007e012c060d491015b1e44006404b8096003c18f40879aba061404f822306aa0d3c13280870db20e2c3af85f124221cc2028c27700a236a4958821d201a166a028c03f03a2002c1e181c901260e8400780510c8a006434d8177224a19ec1ef80c123c6452ca6e821f12f609848e6409383a20176051800a807f00fc003869b0742397c00c403f83a2002a016c73d001600b425c803b8d360062016c1c9001f1cf400580a3001e0d041a8835f0e2603fc005800f06a2028c06b8340801f1cf400580a3001e101c00c869b292212e420483a3075a00b424d803b01ba00fc6bd92131f8a1fec2df80d48077159400580a3080e0064a4884091e6a0fbc40183d32a7e1b9429887ed053e0afc26190e0805b028c20380192922102434d800707364bc48b4890b12220f4c3f78801250e00b40d380bf018e28e416d402da5e224343d984f9028e059c26d801195361dbc92c400fa9e21cf400580a301ce006434d8007001e03c40568a8d100625ea007c00b0e7a006434d84b90746028c007855f0e2606f43c1890b121e24443f787b5100239d40b2801105fa379440182f080230eb406e80a304ee45c4807867d1c92538c106400f80161cf434d84b9075a236a005c0e9012600b4008805d001e40ec1eb80190626125412a83110abe1e0c909890b121a24443f787b3100239d4005839d262a0b72005c1650aa212640d681ab007602d40a381ef001609fc3e38853105e124c10286071b36032c19591b081d30044074802c812700b4008809301d34f7425940938022245c0164011802200b602e81d68023003c02e812f092a0044249802d0626095417d8791001a4cc413f860906d656e43f6953f07ae024c13b867b2149024e13f809305f500b60088493025e125402e8313001e04e4172866d073e0b4c1d5869b139e089401691fd05420b941cf88ab021e09fc09b958304523f6a049c95d05b90046007825500ba0c4c00882fb0f22003424c855f25d21a0c485890d298a472c3f7881b0f6603ac074816502761c440b48153028e05343cf87bd02ce0814049819f015e09fc1b5860902b20c320b3c7111b020c0c2a941538e22157c974890b0fde54fc1eb890d0f660e6c0d380bf267a08146c085530dbe0be489291b105b904eea9f818a8023004409cc79106b5004602e8313025e125409c800f09321a0c1e894c523961fbc07580e9002229d41eb401187560b940b2834f06a617fc2a881ab028e053c09a8d6100224884192815282730b941d583750abe1a0c8e58165069e0d4c108870b027104be02e8313001e0954193812f02ce0e8c188855f29ba288c97486832426090c13f890b121a472c3f7883f02760bec7e683d70aa206441ce850705b906462a8816525d224343d9890b0fde288c13f81ab035a051c05f882f165a081416e860723620cac6cd413b87360b641af82b10275062e121880307ad059e1938018825f0174189800f09260eb4193825509320c44a6e88db22da) (ReplayFast.packedGroup 6 0x67c100914d0c021edc0cf856309d903d602c8a4d229a070c6e58009043a03d409c81cb010a04ba09cc009012904de2ea8059229a18043db8dcb03860024526821d01ea0b1c16180851bea067c09b81c7025d04de8a680850016072c097c40108fe3a8a092c4d10e3903d621f86c501ea0e24006411b825e03d68228139047501160228059229a175430087b7246601f42cd404580b245340e18401008902ee8ef80bc808b175402c914d023618043db80852466011407a813d004d011602c914d149a070c004813f2466120424181250ca6037421f808503d6002c2c18137004a02ec081931709a61b4c36d8769031e01145688b09166653148e4868315ee4fe41ad41378dce002a092c5d500b2453409f8601010a48cca4a80b9024a009c09b91ba823701648a6811b00b245348b3813b068a46cc00481c3087e021452681eb004e02e405d8e7b028242cc4dd83190ed2063c237865325f22bdc58491c91665053628685110a95050605c829b08dd04fe02c914d07ca070a09dc2c50692459a004c059229a04ec85980a3019a01648a685d50c021edc004807d828204f2004c5d500b2453430087b7038610fc03e8e03010a009c08185d500b2453430087b7038610fc03e8e03010a009c05d813b2166028c2b1858305e60f946e5813f0222104c11b8a4d029a065c1f083171bea0b148b3832728824d0c241818f12f60dbc4228849108e221c3e188d302a639dc0048e1b1c3e1a84711415384de185c8208f6709fe43320a6c19f0a1a065446e89b2827701648a681c3087e27f403ec11100b2453430080850baa01f405c8027277648cc09bc4d109061a6203ec059229a070c1f28059229a175430087b700fa119c09b819f063619aa09bc059229a175430087b700fa04da09cd0450d421a8c8314137822202141078d5d053a0a643008085033e3f74100924b046a463a097c6c51be2003203ecdcb00b245342ea86010f6e070c21f810503fe104c11b8a4d00fa386c70f875108ce04bc710407d9b9601648a685d50c021edc0e1843f020a07fc2098237149a04dc8218eb50ea2017c0cb8efb24721f043e1918511aa01f421e861709aa138427c84672092411423f88dc826f372c02c914d0baa18043db81c3087e04140ff8413046e293408b8eb90ea2119c75d812f8d46185c468888704dd041680b81051c29046e0a09232821f01c440a410b8de24e4207fc17908ba00ba075c02f0c8605e2065d01b0196405a06ac1070e3a3a0a065c6a1203d032600d805c815b17ecacb40958036002a049c9850485023e22d8377005d012e1e4802e808b0f0c1e2838e801f028c047803105fa0d04063804b048a04441d1878d0f220114152800d0192003c07895b9033a1f4c3f6811b0242379406e8491092e0bc401795ad02aa55ca047c04b05e60dac018878d0549012e0e480a3009600c4155404b85760a14025809506be1e34139404b85760bd417f80ad052e0aec1cc855f23620ad4063829714fa069a022c791048a091c11c8e1f1c224bbc32186750b8e50fa017c0eb005e032c02280d500962ea4049830f165203fc3c785811a2e524464b85631006344c388921301ba12246f886970d2a023c8a940ff805e032c6c7830e808b032c017830f008a072c5d440eb805e032c0e5830e808b032c01780451a2603545948d110aa20c3c0778d172922325c2518be90fda4d3c7568c51074e09dc33d8f7301d503be2b089f88097032c01786a5061d0116065802f061e011448587fb12390116065802f1a2203bc02580d5165215443f7934f1d5a314402280930e22484c0738037192d011601780cb0fde3ab4022830e81df13142af80cb005e0c3c38f928902da05cc3fe867d229e14241f9845681ab00bc06581d3061d032e0ea81d10392017401880cb040a08341b093dd000e00343c68093005a52441019331041209d2065c03103f5016e44e8322805f0e5c06a805b019603bc049802f01e7034c25d866f277a1e3c41e8563035d00be01780cb00b62cec5dd855f14123be40258ca917d2215c25680c5181e22ac0ad40ef8d4a016a074c4a302fa11bc0858df081af449433d83a901ae11ba017c0d5005d035e23480d91d160f1a017c02f0196016c0748ac701ae2bb44f881e1012503a602d8397077e215c5f48397077e21643f7885721e6016c074954d0dfe00bc1cb83bf10b21fbc02d80e92a9a15445da84a30ac621743eb885721e6032c1db867d091a037408e869f0cc23f14079833881d302fc0638d910cf62db2017c0cb005e016c1db80e916b20a245f0868301de2f5c1ca953104d6238442b83370ab6209c02583392b9e2a4a077c02f00b603a45ac828917c20e5c1df88e110b214f43f7954d017e36ca017c0cb00b60e5c074858710ae216442e90f30fde208c3eb80ef0ac6128c07f8ac716da37949a780c7176a14f40d388e10f0a051c5bf867d091a115c79880dd02fa046c3298089052607ac01788eb0e42098a017d0ff081600ba07fc05b0946158c06583b7030e016c079d2f103be024a077c58710ae43cc065805b076e27c433d809325e20ce407780d91b2103be02d93150b0219ec1d480eb81de11a2074c39722ae016a06bc38100b503560e5805a8197074c02dc01b040a032c063820d07260edc02d84b9077e43ac42b88590a7a154487987ef01ee))) (q (ReplayFast.packedGroup 6 0x3e4c7c68f8b1f1206dc76e810f1f2200fc2288f931f121d442268f8b088e3e342ee81b71dba066479081fb00de098a087cf9109fa0664790403f9f2200fc7c681731f1e12947c48f91007e3e340c18f9302ce3e2c2e38f9d12c23e6c0b98f8f009a1aec7bc85eb00e20cc408791f9043608dc0948d6912763a3a087cf91007e3e340c18f9302ce3e2c2e38f9d12c23e6c27d81731f1e013435d8f790bd6043a01fc2551f1e128c12a8f8f08ea3e5c03c8f911b3a00fc208847709f2015474782651f26202c7c59421148a3f14006800b1f3a493c7cc8f8909ba16ec3a784330796088c3af80e71f360f342f086cd0cfe0b3c44085a1114e4902132c2551f1e11d47cb8f9103663e2c2308f950d3a1294006403f84aa3e3c23a8f971f2217cc2fe86011f263e6c7bc81b303361d147c58f2108c23e542d8869d007e3e2212acf911b3a04ec0a98f8b10163e4a129c5371f2509467c7833b0385093627e819b1e4108f611e8f9a8453067476e41d18a6e3e42022cf91030a3e441298045046e09441f98089049a074413c808e83a30934022823704a607447cc8e9b03aa074c114833883a301947c88f890e9e098209cc5dd0e960992022cf89008a3e6412a8f9104da3c8427e874f03f6226c8b08276808b04e47c582551f2209b479084fd049a094c03283f3011236742e886d1008a13bc22585f10eba3e240e9870903963e3c46181d1074e3de493886552882045c74742559f2209b479084fd049a095413cc5811f3909b6136819704ab01947c88edd006a025c3e0918504f23e64270825484f3094c04483f3011e01940e8c7bd22c209e40e8427f83f609e627c88f084db04e47c5844b095209b213bc0651f22065c79084fd03a109d6b0780b684db3e4412684fd1e42094c0448f931f12099c3a8824b22ea09cc7bc826d11aa1f0c7c1826f832e3b72136cf9111723e643ad8f9c849b094c09c8f8b00ca02247c88f89049a112c7c9826b8ea209aa126cf9d07e63e4404785c70ebe074443b918503f6080c3a784d5049a3e62135c5dd04cb07ec131ce9703d109860fd889b22c20742126c6d10499094e1298f9082733e4409c82539f3612f411ec7491f1104e61f9808907b211647c881390e7a1d747cc81e189ba42248a181ee82730fcc04483d908b217c422a81e1097e00e40328f911b3a08f411b86311bc6025c7cc87bd0f821b448b091850056094c43881e904063de42f184d51f2e1c24326864f074e04e4904904684a73e4427c84fd0e6e3c841a69344847b0fcc04483d908b23e4474d8f9909ba4224435918504a907861f9808907b2116401c80651f220784432886b10de45848c287c52416025c2c78f9b046e17c411e82531d123e6426e825583de1d3c7c4425387e602241ec84591f2245849058f9b046e115403286b51f2e178c0f4825189fa3c848ba91aa847b18cc3af800683c30fcc04483d908b23e448448f9903c21cf43ae84bd1f3507861f9808907b211647c890891f3211540f08237045e08f2126c0c90e1108f62e28f910c7a3a6c7cd84fb241621dc8c2820309aa03249b241e19f2242247cc803900ca025c3de916124163e6c7ce81e103a2178c27c8e868477129c00542358bc617ac7cb88a91ef108ce23a8f96845f1afc7ce422b8182215a114c4bf01c5089e0ea800a844b07dc4cd421d835e0872111c225044603cc1ea4225844e08945d5422783aa0f52112c3d5044a074c5644225978608945b7953110ba1f5c42b90f307aa158c87580c70a7a1e1433e8df101ba04740d783090d962f149788bbe844b0e5c1ea83a9077e19ec4f8885710b2128c6c88469178a43cc3f780bf01b20f1c978954d177e14f4365422383a60f5205dc0bb0e5a02f210fca410179087608d86ac81b717dc06d4219837a0d6a10bc1a5034625020dec1bd02362b8a10ad02d206a059c8274213a056060c813420f85da218416f420d8826183a102c4130c25080e209845e83f7104c21e41f588260f720f9c41322c907be209840e83d3104c1fe41e188260fea0ecc41307ed074620983f8838b104c30b41c3882609ba017c431005d06f6305802e836710bc01741af892e00ba0d3c42d005d065621b802e832314ac017418b884e00ba0c2c425005d060e211802e82f310840174177883e00ba0b9c41d005d05ae20d802e82d310640174167882e00ba0b0c415005d057621d802e82b310e40174153886a00ba08dc607005d016608d8058807f177c01f41278766049a0a5c3a708f10506012814a8247048c2f3406980d2060a09fc5c703e904f690b8338827710a401741398ef639143ba4137800e002a097c12d09fa13ec7a7411b88f63db428190d681eb17c484f407d9e8604b427f903c80b33d7485b84ff217d011625a808e801301648a681c3087e01142ea86010f6e00240988085149a0854233811b00fa11fc2a54009808a00240058df101ea04bc9cf86010baa04bc01580090016158c02c914d038610fc2c180f5008a372c0428a4d03d61e6c35887951ade0334589880d017e13440c78d5d16122ccc0b08af6825f002400585630baa01648a681c3008a18043db85a50c9a152c03e812a81eb01140048059229a070c21f85d501ea453430087b7010a119c098956f0016009c2b1854b09a224d46f840f58baa01648a686010f6e04dc09c856301ea) (q (ReplayFast.packedGroup 6 0x1607b83b3000a00340e3800b0302072402e84b927d21e5c081810901ba04dc02a897b013a047c2b48e5d033e049c08e80bf017a05bc23841278302067c2b48491035e049c8a4816fa16a0802093c10902064fa402a83b3030239740d0822d04620bac32b812709a61d7c9198f7c823f022408f81af015e2504175822c813b1f4c3ea90f30fde520404e40f7800a071c09b805512f6072400584b90302164c2ce8729039a180403e40638ab639a2002c16f0222072434d801900ba026c0eb808703de00140318186800b075c02e800b01364fb404381ef000a0ee442c87ef013a54fc07b8819059107be002820f030d06ce1788de505f904be0d980450c3101f6097807c823316e408c416ba30e0832022c1ef0c5605ac251804483df05ac0f9904c830b3b343a18eca82d705ac2c081ee82d7170c2e2862b0c5e08843ce402f805e428c7178185213500be0fa802f02d642ba0face3702ce38fa099c133206507ce24881ef8b8e170c23441ed894611a20f0cded02b237da0ecc58101fd07465be8a4716d507167a48f4502a63d1a0d9c6b30c8500d601a902b2082069c70e41238246023200bc24f002e075a0c5c11b03221d620b7c1c7001505360c8811b209d01ae047858100d605340c2818b21b105a6ae893bc829b38f4860815d2175050625194ef23ae36846c741339c3a05ac8154131842a084c0b481b3206504967a884fd207d04660f6802a8227389c08b904a81db158487b87e11af502d605381411281025e039808e8123166c066812508ad023623386b901fd0216023941a80d7393c72981831c7901a603487490e823b12034cecf0e9e3b1a032d55307bd018e1839169079d01863c8945680bf0a2c9988222808b001c11d4039902e228a01ac035032a04ec70b40359c3600bc81440338c8e01a42f282b7245d00ae7c8803f1c1a000c39e802b02ba06540c2802f1f263e3c7c68f8b0be608bc8e3402b80563e2401f8e0d00c63de40328f8d0c02018479080030e7a3e443a787491f3202347cd402b80063e4411e803f1c1a017c01580351f2600fc7068f911b3a11047c58de31f324844478402b806a3e4c2f88003007e38347c882371f121d3c11f8f991f3a3de42e286d11d361ae40158033288a35aa01ac1d1000500ce01f805f1c19000e01f8e0d006a3c847c4804504ce000c193832f1ef223d402f4003807e38347c480451f26092c7c8815d006a3c840308003012e128401a8f21008a3e4c7c487bd221623dc7bc803f1c1a3e440ae87c1230a07ec27e8f8d04ce35ac47a824b0f8623540e2806b1f1e03fc351833b1f2a120c34a85cd08ce04c40f38e0315c5000e01f8e0d1f1201147c9824b1f22057401a8f2100c2000c01980391cca3e2c04184fd1f1a10fc7c784671f2a1a8c0e288cd11a623543f188470f8605bc1b8836f24e20e4c08b947c8107489c0fd406b807e38347c480451f26092c7c8815d006a3c840308f9b11760ccc0fd889b11461f8c3e281750006025a022cf89007e383401a8f2100c23e440228f9b117612f41998f8d00d607ec22084451136228c7c58f8f22161f8c3e280391b32375c0ba858f1ef23b740998119022e02147328e8f009e0cd2035cf91007e38340228f9b097a3e340ca802f1f1e3e2c23184771cca3a3c089846308c2364411d40459f1200fc7068f91008a08dc11f8f7900d606140178f8d1f1621b4901406b807e38347c48045047e3de411b85f11f22367424e8083088223d46b58f8b069600e40f08f990b8a1b444c1923f09aa070a022c03f1c1a017c01a8f21008a01ac01f8e0d00c205347c8406b9f2200fc7068195030a00bc12d8f8f1f1a3e2c35a846308ee480c7cb8e651d1e21b401980b5022602447bc87bd056e03b2022c03f04ba01ac01f8e0d006a3c840308f91008a3e340a6c4411f1600e40f080971f321f048c2827e81073e4401f8e0d006a3c840308f8d09fa0982035c03f1c1a3e446ce81851f1a484447540359f2200fc70680351f1600bc01c81c303ea3e4201ac0351f2600fc7068f911b3a01ac0ca81851f1e3e340418473117e227a035c0351f2600fc706844100bf01147c64035807e38347d3806b11aa00d402f406b80d6076401f8e0d1f2205741f286031b3a18540e285b30b623e647ca93cf08c205347c788dd08fe0cea0ecc03f0c06177c2ed8f791f36099c8ba4035807e383401a826e80bf222c3e1806b007e38347c8815d0c06025c02f8e8f03b201947c641d9887e120c128406b807e38347c8815d1f1601ac0ec80390b6a44f489d81f283b300fc7f9406b8c0600fc07f8e0d1f22057422c85d9046500fe01f806b08863e342278f930bba04a47c88f890ea207ba087c6a309ad01ae7c8806b007e043c2248252821f01ac7c6803f021e114c0ec8f910bc617ac7cb8f7904b23e243a78f9924fe3e720fac4df04dd07667c681d910ee46147c58129007e3e4411484df040501ae7c58129007e3e440fa8f8d00d607be0ec81ef10ed076609481d9007d01ae01f810f1f1607d42298f8d0bd63de412c819b046a55e403541f5807e11247c98f91033a3b740db8f8883df46140fd41c383de450c0fa41299f12043c27c806b1f1e00fc7c881291f1a112422184831f263e2c7cb833b0ea216d42ec820d11a2066644381c2825309347c8410f807e3e442288447089a) (ReplayFast.packedGroup 6 0x128c06e84830e720744039931513e244945d986df05c6088c54d812f011d00b6002867b03fa03740e84019833655f200bd1870c2900462548004801f45fc002400d80d60012005c643008a18ea003c02b234208e41228e10800b0254002803b000d00160038061000e1a6c8c580050031001e00b800707860724008839b01020034088800b063e5244124800f079654fc3f695b900c9003e01882bd05e6200c4bd94dd07be4cc408c8272801702040038017078a0724018801105e60034088802d0016200cad6897b001e012c0c8814d036a18ec0cd85f306ba42cc099404b89422a6c1f28101267a1dbc08580d50c6e4962007c0070222200c4bd801700620044179800d0b7200ac07e800f29224bc4a8a87112046243406e80f50f66406c0c58609094204040aa82b480170204003801700620044179800d0222002c4bd916904460b24a4883cd00be4cc4104400b8312002c2508ab30802146c397804b0efa11a493580da8103005c3c68006802f032408880170222075c051800d0192026c3418007269a0dec00283e30102068400882f3022206bc02a8569224a29a4548897b11ba08040a18149033d026e064800507c6003404081a100220bcc04d8007022201542b4897b252e09a406188368147003406480810752001c3ce800507c60684008811100aa15a44bd8e570ab6242c95a87ef0ca63bbc1e785a9252100460648007001a044405182ed00620bf43c682df073a00b400283ab0682224407893312b721fb447c81f10366051c40185b912f600ac388800f0022062a064c00702224e7402a897b01920edc04d856900aa00141df88590fde215c87983b70f3a06c40068e570ab6018ca40840701a6037c3c2870b2a7e05fc32d810d0cfa0f4c075848f055a23a43b440eb855a4962069c1b1001a520418a80de818302e48b140ab839e100479a8109021a06ec0a0809703da36440be80531c3100de0558223262a157c1e7878b1a4200dc4008911018245b201bc3cf01a606e45958d1f292232643c58d211cea35ec06e80eb006e33b40b68d1b059a06bc08d878b0ac637c4251812f1bde035a075c3cf0ac60ea44d184a3224a19ec2348d9100a620441e380c5a28e101412b40c1a5e21c4c68d8ced0d96013a056c0ab015a2caa05bc55f1be22fa433e87d3226e2ae409040ad84460f3c05686a51a4102b606381af135203741e7811b150a1eaa055c1cb079d025e26780b680af18a435c86b3050223f2027c00b0946006e0c4801b2baa002c0c4801b216a45fa01ace4b1ca2054c721401b80160624027960f00364acc206872b29da515409780968037002c027960f006a062405582e50036015c433872b270e05ec0608479033a07643b08e9c80af002cb078189036a015c1d3819d0181006e05581890036002c02784cf004e583c2668035220e055c02b819d018a0304886817b0a1604c202bc2e50016583c01a8189011e0764285817b08f1006e00580ab15620b9402784cf004e583c01a801b0aca062405880ad033e03ac02b80ff025e19040a2850b02f5015e02b890924ba02e42eb8df12afe23ca075c14b01d502ae005804f2c1e00d400d81890f161e3c0da80ab016203ac1e392e3075205f4083821903fe04de0ae81531c35041e70f9043032a413a055c00b009e00d42678027015602e44e640ab8016583c3c7878b006a15940c49455091a142c99b835502f6041c9cf926b0ef90176620929118d9013e0c48a6f0093483c0d281a3004d00d6aaf81890016131c5379611015648440d2802703c601240cf401b83a6002e00d805503ae200c00d800b019200d40448189258600c41d180610206397c0da800d035e04c4205804b0efa11a423880bf1266011c09086e3229a1f5490887ef1d4207040d9404b8ede087a01ac03500aa006c09b806103ad00d602580550aca062402784c714de006c0cf81bf09da00d2027c01b03ae0f1401a90b5078d012e02a804b00361922025c1890036159402581871006067c484805d0ede11c402782008097062400d85652b624af4267819f00ba12940b181b5216a012a0c3ca410816061c1e280bd0ef906d63218045024e06d431d4187800a0a0a0c0c19502e604ec716416f89c2460a0afc8091f1d055e09786b90502055a09ed079027e41ca093c643008a44ca08fc11f024e37bc0ae8d62824f06540a98d66823f07846b24103809a0f1a07bc0bd0cd503160e9819d25ce0c8c1bd87b12b91030617280c108f22ac40c4908125ce3c7c0e985810f62534c1aa838701c6493c9088130818315840c4815f098e13d495e908100ce13ca05dcaf70206090c1138aeb01760e5c0608aef001603dc55e855f141225d45748ae7018a2b94470878f06b5031607b8abd0abe22ac5a58ad30e160e32060caf70206090c1138aeb00163f3457380c510ae030402a8abc8177089c081824315ee047c5778aeb0016072c55e897514122b9c5749159156202ea08fcaeb001640ec57381cb157a08ac06241038206089c575410395ee1c441cb806281ef072c00540df890e0014204409d8e3a53ba002c1c9013a071c00584b9000a19bc3cb84a501bd02760e48087001a001438681c7026e0ab404e808100ba3c8c04d8181027a0684031870b0cae05ec03e8a691cc1027660483a90efa199433b81cd03ce550a040c08105a1)))) (q (q (ReplayFast.packedGroup 6 0x294019844d024e025c4a080172b6213342a4851b029201c44739225298609f41a584f907ce48fc79f902100de04e2038c44d1e663f9c7f6806f021d00ce00b8057033606e402e80a5029204fc02788e71fd23f940c18fea802f066c0dc805d00ae02940a4813f00ea005c05a803302e6060c0809092806702d400b85eb00e201d40ee819b0372017402b80a52b6213340a4813f012e146c0ce84f9089a25040f48127028a21cc01980b71ead00ce27c85eb00e207a443b918503f6113409f81390e7a01c41f3846f017203447d78033212a043c740403384221c243b88f1f208e032c757901d02e200cc80f40b7816604fc78581350f46010423780b71f4902d600b85eb00e201d40cd81b900ba015c0528149027e067427c806d03d221dc192918503f61d4405a832f242a3bfa05ac0a5029204fc7a4406d80ae06e402e80a5009a00e200bc05703720174052804d002e00e6a0d80de802f02d403a8057033606e402e80a5029204fc04b819d09f211344a0812700723d747af87510bbe09042d8801703f500e6059844d03ba052409f84f900da0cbc01c8f0f026a48543f287a3008211bc7de80b781a23eba01cc75111ee00e40fd40b58372017402b80a52029027e270874b02d6080a03ac1b900ba015c052819b033a027c03a9076814b013403c8443016101d602680b509f20294058807500f204fc8868f5b1e1a42dc40790b8814b110c4288f5b0b563c3204fc057009a01740cd819d09f20fcc03885eb029204fc04f8f551eda0904052844d03d2049c7b288791ede23542d886a3040902967b68f5507e6052404d804f24ba44340bb88a506463d942b8805f0ed9027e02b819b07e6052409f85eb00e2067427c901907fe0cbc108887710f60c9440b8175248604d4151409d826a019e8ed81e880bb017402bc06500ad0176032809f014a066c093805d012e11bc01380b901bd017605780b5013e0794405812701de013c052819d012a026c0dc808910060124061806724ba133c28580bf0646009c3b4818f017203440818391016a123433e805d1f522ecc69681af016d01761df885710b243cc3f7805d01da1e140c68ad080af049c234401b80ae55ec00d8127013a17c432a866a813b038c04a81b9024e02d428a84cd02fa1c3c04e8fc70185027604e817c80af006c05a81970a3617c4399401b9006049c04a801b031256c40a2851b098615243858057033a11541ec846f0cd61b7c05f81471382088c2a881a909d1015e55881891f9202d4abd9081105e250402b863c8287067407f4127816a038c0af81670032131caaa90ff024e152c0ce811e803319d433d80e3012a06e40bd8549099a02f406a840b01d6008438e8a1f0a3600640a1406980d20614761417da106002a093c0b50016049c12f417b837202d46f081bf0a9505b6023800e82cf1dbc064405b82be025404d81b90ca602d40b38ac5176601843b788030cf619d40168bab16d62df42a880c7269e05b43f687f3173643cc4128713191a1e041498b8d0cfa07ac02d80d282db006ca778a410e39059e0af8095037202d40b3839700c21dbc3b988030cf6198c56480bb0aa254c442c87ef2a7e0b840d58ac1017e051c007832106463ebc174925d015e03dc312957c82cf038c04a8167100619ec1118a3b16e9059e05a80610ede057c04a8653072e0efc42b885910ba43cc3f787b5100619ec11185511bca54fcaa681ab16ee2d9c05f8147043a26cc00783e916d225b48c08b6482bf02d408440eda1e64c7433e80ec82af0e5c0aac3bf01b6215a0a5c14b02e604ec813414ba062059c81440c1a06641040b0902a800b030400240ab8156001205bc0b70009025e04b800482935844002414584ea0012076c0ed0009050e112800481230244002414185520012074c0e9000903be077800481c7038c0024133a33a0012066c0cd0009046e0be800482330b34002411193e20012086c1fd000904260ef8004820341fc00240fda2220012079c9cd000903c6508800481d7115c00240df9346001206dcbe90009034e6f880048193363c00240c39b22001205ac5610009028e2b1800481370754002409583960012040c4b1000901ae257800480cb128c00240638f160012030c5830009017e2c08004809715fc0024045800a158c1f5884080771c4403140379ed23c540af90d0806300142518675140d00b600280f317620abc25186830a2e2ecc01686530cf607f45b580dd237e20ac413890f11c61e04353873f02361d14273876f20a900b6002802d067203cc5d88683055e128c2b18d9108d2292402991b9006214f401b93bd1f8a0fc48dd8f34806f0014251805301e6158c52491b9017e38d428b80d1004e200c95983f10e1647ac05a8781297a4202018c005094611a46c88053005a0ce407982af0ac629248dc80bf1c6a145c5d892e912161fbc01880d1004e200c959803707e247ac2a880b52bfa4202018c00501e60abc2b184a31b2229248dc846900a600b419c8bb10d0607449de80dd1f8a3cd41f8402d800a03cc5d88683158a0abc251856309f2156c0168d9108d229248dc91e90062268c2fc803b03a24ef43db8e290f16496c5d98711022500ee00289a3094611a42b1931513e244945d991a70dbe019c17182231536047c7454031800a03cc1578bb10d060ce42ad802d1b22) (q (ReplayFast.packedGroup 6 0xc30185730019000e01f80af013606e40008339000a00cc248802b000602940cd807d042e03340268e8d01d500fe0198491005606e404d801f00020ce4026804302e606440a9903506ae23ac0cd803e808700cc248802b009a007c0dc8001209e05dc819835711d6066c750803f92d60d540374005812a00fc0b68004807f06e404d801f014a000419c8043007e3012021c1b9014a00cc248802b0086085c6e0804d035e06f2021c02b0066066c04d81b900020ce403e8043209e416435186a1009641440389052808700ac019819b013606e4000833900fa049402580430d461a8403a84fd1e9a01c47a54075a06e40e4038c5cd0c9a17dc47e403f872e2d84a3e80dd01bd00160198491005600fc0018004807f00ac0dc80b100f204c2002c00100661244015819d000a4064809901b1dea01c42da88630e963a848aa9021204a233c73380cb040a176480f4005800a00fc020c03d1512003a002c19d0066124405080412ae613dc4d784c90a8a11a401385cb000a24ac246404183d6067404d80c9007a003c3b780bf06463c045f58aa917dd00ce015819d008201d40088032808740d427e8f48808300cc0dc809b089a110c0cd800104f60ce2019c065013606e4000833900564104821818320620d5c0cd904b09fe0712015c1b9013602040158041010600ca020c4f923ee066c032827a805713e48fb84510056066c13d402b8336113c021807f08a202bc27c91f700fa00ac31683428057025c03e85f1003e18f439e84df08d211ac544802b0082070a04bd02709fa3d02041c1b90922026c00f844f027e171c0268803226601b419c819b00f901fe0dc84910136007c6df807f089e04fc2e3880b009a200c8998339033604b203fc1b9013601fc040c001067101fe0198449015e40ac80c801f03363d1c03e81351d360bbc82a4033892200cc03bc00123ed010e0ce8efd033a3bdc0dc809b027611240ce80010672066c76a4003846e03fc22982170142029c0ce807700863bd477f87510482091c001807f1dd501de04d81b900020ce411b9019209e421c123860100ee04a2021c0ff033a01d40219013203601c44318609033221a2021c0ff0142114c00080a7042e0204816804309be070c39e8ea1019e17f4910905e810308dc0db8241048e3f4c7c5807f8c0201de7da85cf007901d682090292086405c0db8efa80e3404c80d849f1de901be59381af1a1d01b62f9800a80d7020407c813280cf026c023c1b9067100a604a8ac4803f05040358379005206e400f80f1026601cc0df80a3132d00a6077801f011e021c064812f008d007e0778029010e007a014c1b9003a454c07480c90246034a00fc095037203bc33980d101b2028c07e801f0346009c03c807f023e04bc246401f88d2028c00f80290a95017630e8e35001a10340134057800203fa026c0a30211011e051911f01d500f60328468803f030c066805307e2165c2c9801f09a500e62f7800a806f00dc863403382960302017c04701be11a403987390b8606fc0484017805e060401780171c62058471c4017805e05e40d3909c800306e40ce819b00ba015c05281490a3656c404b8549099a005c019800100da11344a0812700e200e47dd8ff710a23c3447394c306960104193922504fa24a43d290b88073017402b819b037202940a4806d089a025c4a0812700e2000401980172b6213342a4813f0a36067427c803911ce530c1a58327244a09f43d28323007a3ef47718fc10ea205ba01ec03d1e1e42f417f809c807b1d443d082471e220c045fa40399ff23bb47bf8751228246440fd400180ae06e402e80a5009a00e427c819d0336015c0dc805d014a052409f80170066000403b80752b62133404b851b013611344a08127028a02cc01e90051e72400c7fe85b100de1774351806703d221e446a820d06ca081201ec0831ffe3cec04c85850b1a178c8049131208e1cf480581fb0606138401e4099826a01bc0338fb910e621dc8c281fb04060d8c1b289a7029e1e8a041c7510bba07ec44d88a122c223540f4806f1e6e3cf435185b1041901de7788ed31de601bc135818280eb00040cd81b900ba015c05295b1099a052404b819d009e219c342844d1282049c0388f1f013101c67d780d108dd0006019819b0372017402b80a52b6213342a4851b0e16052409f8097009a067404a84f909b201dc47394c3069602c47d88027064e489413e812701661e94191807100ea1d442ee81fb113645840f4800100de020c3d08f8f1e5e3cb435185b3013d020e76889291db101d627c80751e363b9c3a7830113822e6203ac0751e563f2c03781350e9e020a03ac2ff00ea3dd404ec74f09c2337a038c0711eda3c5c7e1807580de04d403a407180e23b9478c8247060237fa038c5dd00ce3ca47b880411251019e037809c8067005c02b819b037201740528149027e067427c803300e23fa47848f5520ee4214473813500de1774193806680e3066c0dc805d00ae029404b8033128202cc00b95b10a92052409f851b07b2067427c8071027a3fac7858f5709b2239c09a806f1f4a0c9c03ad21503b601045574071833606e402e8057014a025c0198941002e56c426685490a3605240ce80711fca3c1c26c88e729860d2c7d0922504fa1e94191907b0e9613841828cde80e3066c0dc805d00ae) (ReplayFast.packedGroup 6 0x2e02680190e6a01f403f874900150106026801900821cd4034404180320d640358d7d1af21d3c6bf403d8032004409385d300cd005e0178031002200f407580d3080602f400b93790b3500f638e8017002215cc07f840509060fa423384e2805f006402681b1006200440418063007a037c0698f35009603341f480591d1a01040c7401b809a0004200801b005d00ee0648019009a00142af867b0752449401e80c30ba2036401d8a9b023201ec38892f12a2a243406e8051229e037c069804107e6101402e82071aba082c6c48be28077006433d80c301b200f489283a900ca0f1c046880300f61c44a8a81911bf6037473380d2807315440d592cb09d1007e00f803901d5009e629808f0075006604a8019072e009c0aa8018804f013400c8027072e01b404283bf10ae217487987d701122ddc02a8075009214f406e87850cfa034a044c02700da02140328dbd011901b600c804d072e00941df822310b215443f780752a9a2ddc05f867b0185010e01880cd00ca022405e840309a6010c038401f803e01b2048c01f02f900e600f8038811f06e4056402d837200b2005c1130015023605180d68113007c06a4087837203a2042c1af0015020e0dc811a8103007c086407f820a002a03ec1ff001501ee0dc897a80ef028c7034075a1d6002a00ac1b9002900760dc801c80e7028c52e407183724ed2037c1b903ed01ae051880c80c706e49de40619bca002a02fcd530015017600f91e880b3007c9004055818e002a028c0e70015012608e800a808b045c005403b803e347a015c01f1a0500a600f815a804f013400f801902ae2f4200cc019003e0dcc0644019813600640268027001606e41d4867b01860014a4880db017e301c65087ed04e2478c67a81f929ba334c19c929110063482013c04d0032316c013800b004a036ca548d20804f002c00f8c5b018e06bc032949101b626a465087d30fda03740908de501a60224690803901fe047c0224019809a2eca003c003000d002e00c80650016009c1f585cb0b86050c27b400b803e06e40148065000a0064005835b15360134ac5802b03424ef4401824303222b4458c8ae3072e2a042ad88e1164e09c4584402b814606e454d80650055009e0648063004d00a60dc801f00320d6c0268025005219d40134029814606e4032802900573f1406b80e88053007c6f68dc30d3e1a8c6fc80391bed009e0dc80650cf6009c0b480cc804f007c0dc800b019219ec05d83950ede006403284c90996035401383ed0b360122013c00f0c6e13da012c01f0192019499e803115360f9402881930ede042c27b863701a9006601380950052009405180650002006401e80c3017e0364068802b02320172015c1b90016088c56085511d620da40888ad0804b028c0dc8065000200649de803d0186046c0158053091200942a581630a1a067a013c1b90052009c0328019007a030c08d8f35141619aa013c0c900ca00047e4801901860364068802725661034047875f003500a604a80a30372002c0648065048600a4111803b157a0424892867b15a21b7c171403b83720e5401d806315a100a60dc800b0192036c42b95310052018c05d40298052028c0dc80650212449433d803d018617440298a0b008203742cd921301f6024a020c0a300ca123424480c50e3900a600f80a30372002c06d88572a62019408480bb224a19ec01e80c30ba203445248a0b0cfa47a4a6291cb0e1203740b28489080a1474463400b812a06e404d8029048601345998ac525e2545448680dd229e028c0dc800b0022026c026802904862ccc388855b091a12241f9820716562a6c3318040801706e404d804d166600a40058242809b018c06440298372026c014804d02322b12026c0ab0053013c0dc809b00ca0134014833900aa200c0938ac51656030c01e80db0aa202fc50587ed05c2449457540298372026c0548028809b06e404d80290372046405482428017007c0dc835b0e7a06440a69059001617cc09780ea8097028c0dc801f0022030c066803d0236292401591e9004a04aa024c01f03720254093897b021a0374a3e803b15a1011603280448087024406f403f802200fa00bc1a3002d01060088bec807f007c2724033a186017c86c402f80224d0a015c1b928f5008e03280a3091204541f48e4900f60122010d0c502ba390a00bc4d1019900262e68934800f00ac0834005800e08dc002801f212e00fc0048fda800f002411b804102e208dc020803d000a032400485f30d724e6c2248006800b008c07580df0192019411b801708de374c0078005011e365c1f48091143d001606481b900ca08dc011801708de049c4bd800f1ba603ac06f80731f3e066c010800500b1005e0328095037203ac06f8033002e021401794028067019404a81b901be014c019808f283601cc1f380910e7100ce0dc80df2a0a014c04a801f01d6028c2e385ef01ea18fc4a380cd012247a49da8fc709a5008e06f80c900ca08dc0d281a30cc2194c237803d00a6009c035807b00e6007c070808f12f6171c07a807c801308dc01980090046425c0439202804708dc004802300ca028c01e846b0b860184046810925dd008e03b8032801308dc0048003004500fe0dc80a4801300cc00480408067037c45480ea802f115400b402b826e38740ac9040800b))) (q (q (ReplayFast.packedGroup 3 0xc032805b01850016003804d003d000e01d80030032026c00280470ba6021c03280df01a6454c009801d00f2003c079805f00ee0022002c04d0032001403288031fc20244000811f009e049c02b800d019a030c041925d0816143490884cd1416014c07b8163002202140058029006a1b9401380e50055004600c8f8f006e004439f802080233c4c7b390cb101200ca005c195008a056476440038076000c0268019005e06c4329801100160204038808b00de0054066800f267a049c021931700ba03ac02c8ea080170134064802f0ede198c32980310022005c093803d01be034c01f89350082002c1ac808b00d5) (ReplayFast.packedGroup 2 0x2e341ec84c307361b940a880388013001c03280190136000c0238005004a088c8b48551098a14945c680090cfa1dfc48587ef111e01845b591250cf61b7c1604009800a026c00183a7004a03ac069802d00e6100c5be8f31113a2082003c5870032026c42b90f325e2011c3c1853d10b21fbc1cb81ad017e)) (q (ReplayFast.packedGroup 1 0x1c2c00482a71735002604d8003000e011c4018223024e47c4554400780321c44000c0650006026c00c8009000e001440180010446100400d81150046) (ReplayFast.packedGroup 0 0x9500ca0064001809b00021c4c0028007008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43007 : (runProg 6 (evenMask 217) (s43007,get4 s43007 0) p43007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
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
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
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
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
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
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h31 h63 h64 h76 h80 h88 h92 h102 h103 h108 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s43007 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,Z7610,(R u1 Z3 1)⟩,⟨Z924,Z4400,Z924,Z924⟩,⟨(R u103 Z1796 103),Z5366,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3668,(R Z7709 u92 92),(R u65 Z128 65)⟩,⟨(R u93 Z1088 93),Z4576,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2021 103),Z5514,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u63 Z2792 63),Z7024,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z340,Z3866,Z340,Z340⟩,⟨Z1322,Z4819,Z1322,Z1322⟩,⟨Z2205,Z5688,Z2205,Z2205⟩,⟨Z2988,(R (R Z7235 u24 24) u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z544 76),Z4227,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1487 93),Z5228,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2481 80),(R Z6166 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7494 u108 108),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3527,(R (R (R Z7640 u24 24) u88 88) u92 92),(R u65 Z26 65)⟩,⟨Z969,Z4445,Z969,Z969⟩,⟨Z1825,Z5418,Z1825,Z1825⟩,⟨Z2662,(R (R Z6824 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨(R u76 Z176 76),Z3730,(R Z7740 u64 64),(R u76 Z176 76)⟩,⟨Z1140,Z4676,Z1140,Z1140⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5539,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2846,Z7097,Z2846,Z2846⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3986,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1356 u92 92),Z4843,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2243,Z5735,Z2243,Z2243⟩,⟨Z3023,(R (R Z7308 u24 24) u88 88),Z3023,Z3023⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4258,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5252,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),Z6378,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,(R Z7513 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R (R (R Z7660 u24 24) u88 88) u108 108),(R u1 Z43 1)⟩,⟨Z998,Z4494,Z998,Z998⟩,⟨Z1847,Z5440,Z1847,Z1847⟩,⟨Z2678,Z6857,Z2678,Z2678⟩⟩,⟨⟨(R u14 Z249 14),Z3767,(R Z7786 u64 64),(R u14 Z249 14)⟩,⟨Z1186,Z4771,Z1186,Z1186⟩,⟨Z2075,Z5587,Z2075,Z2075⟩,⟨Z2887,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z447 65),Z4022,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1383 u31 31),Z4884,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2302 45),Z5839,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3055,(R (R Z7333 u24 24) u88 88),Z3055,Z3055⟩⟩,⟨⟨(R u80 Z758 80),Z4316,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5293,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2548,(R (R Z6470 u24 24) u88 88),Z2548,Z2548⟩,⟨Z3355,Z7536,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,(R (R Z7676 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R Z1038 u88 88),Z4533,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z1962 102),Z5468,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2764,(R (R Z6920 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z303,Z3825,Z303,Z303⟩,⟨(R u29 Z1267 29),Z4795,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2152,Z5638,Z2152,Z2152⟩,⟨Z2950,Z7205,Z2950,Z2950⟩⟩,⟨⟨Z505,Z4040,Z505,Z505⟩,⟨Z1418,Z5204,Z1418,Z1418⟩,⟨(R u109 Z2409 109),Z5994,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3089,Z7366,Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4357,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,Z5330,Z1736,Z1736⟩,⟨(R u49 Z2586 49),Z6546,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3417,(R (R Z7576 u24 24) u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3493,Z7619,(R u1 Z10 1)⟩,⟨Z931,Z4404,Z931,Z931⟩,⟨Z1800,Z5375,Z1800,Z1800⟩,⟨Z2646,(R Z6772 u108 108),Z2646,Z2646⟩⟩,⟨⟨Z141,Z3692,(R (R Z7715 u92 92) u108 108),Z141⟩,⟨Z1102,Z4650,Z1102,Z1102⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5518,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R Z2810 u39 39),Z7055,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z344 103),Z3881,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1329,Z4823,Z1329,Z1329⟩,⟨Z2215,Z5694,Z2215,Z2215⟩,⟨Z2996,(R (R Z7241 u92 92) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z548 76),Z4232,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1493 93),Z5232,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),Z6242,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u126 Z3301 126),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R (R Z7644 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z980,Z4451,Z980,Z980⟩,⟨Z1829,Z5424,Z1829,Z1829⟩,⟨Z2666,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u76 Z184 76),Z3737,(R Z7748 u108 108),(R u76 Z184 76)⟩,⟨(R Z1145 u88 88),Z4684,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2061 103),Z5547,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7102,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z386,Z3996,Z386,Z386⟩,⟨Z1362,Z4849,Z1362,Z1362⟩,⟨Z2248,Z5743,Z2248,Z2248⟩,⟨Z3034,(R Z7313 u108 108),Z3034,Z3034⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4270,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5258,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2517 113),Z6410,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3323,(R Z7519 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3586,(R (R Z7664 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z1005,Z4500,Z1005,Z1005⟩,⟨Z1854,Z5448,Z1854,Z1854⟩,⟨(R u49 Z2687 49),(R Z6865 u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3783,(R (R Z7802 u64 64) u108 108),(R u14 Z264 14)⟩,⟨Z1193,Z4777,Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z5598,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2891 u88 88),(R Z7152 u108 108),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u14 Z465 14),Z4026,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1403,Z4890,Z1403,Z1403⟩,⟨(R u109 Z2324 109),Z5847,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3062,(R (R Z7337 u24 24) u88 88),Z3062,Z3062⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4325,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1659,Z5299,Z1659,Z1659⟩,⟨(R u113 Z2552 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3375,(R Z7550 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R (R Z7683 u24 24) u88 88),(R u1 Z100 1)⟩,⟨Z1042,Z4538,Z1042,Z1042⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z5489,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R u126 Z2771 126),(R Z6952 u108 108),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z314,Z3835,Z314,Z314⟩,⟨(R u93 Z1287 93),Z4801,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2161,Z5647,Z2161,Z2161⟩,⟨Z2970,Z7213,Z2970,Z2970⟩⟩,⟨⟨Z525,Z4195,Z525,Z525⟩,⟨Z1426,Z5210,Z1426,Z1426⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6026 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7375,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4370,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1751 102),Z5340,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2590 49),Z6578,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3427,(R (R Z7581 u92 92) u108 108),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R Z7631 u64 64),(R u1 Z18 1)⟩,⟨Z936,Z4412,Z936,Z936⟩,⟨Z1815,Z5397,Z1815,Z1815⟩,⟨Z2650,(R (R Z6806 u24 24) u88 88),Z2650,Z2650⟩⟩,⟨⟨(R Z162 u12 12),Z3710,(R Z7721 u92 92),(R Z162 u12 12)⟩,⟨(R Z1117 u24 24),Z4655,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2030,Z5526,Z2030,Z2030⟩,⟨Z2820,(R Z7084 u92 92),Z2820,Z2820⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨Z1341,Z4831,Z1341,Z1341⟩,⟨Z2233,Z5710,Z2233,Z2233⟩,⟨(R u63 Z3005 63),Z7262,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨Z557,Z4236,Z557,Z557⟩,⟨Z1500,Z5240,Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z6258,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u126 Z3305 126),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨Z35,Z3559,(R (R Z7652 u24 24) u88 88),Z35⟩,⟨Z985,Z4460,Z985,Z985⟩,⟨Z1833,Z5428,Z1833,Z1833⟩,⟨Z2670,(R Z6841 u108 108),Z2670,Z2670⟩⟩,⟨⟨Z190,Z3758,Z7770,Z190⟩,⟨Z1160,Z4696,Z1160,Z1160⟩,⟨(R u103 Z2065 103),Z5568,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2868,(R (R Z7108 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z402 u88 88),Z4002,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1369,Z4855,Z1369,Z1369⟩,⟨Z2256,Z5769,Z2256,Z2256⟩,⟨(R Z3046 u127 127),(R (R Z7320 u24 24) u88 88),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z724,Z4290,Z724,Z724⟩,⟨(R u93 Z1590 93),Z5264,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6426,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3328,Z7525,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R (R (R Z7668 u24 24) u88 88) u108 108),(R u65 Z67 65)⟩,⟨(R Z1014 u24 24),Z4515,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1863,Z5454,Z1863,Z1863⟩,⟨(R (R Z2731 u101 101) u125 125),Z6871,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨(R u102 Z283 102),Z3795,Z7815,(R u102 Z283 102)⟩,⟨(R Z1198 u88 88),Z4781,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),Z5604,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z7174,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4030,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1408 u92 92),Z4898,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5863,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3072,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3072,Z3072⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4332,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5307,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6502 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3390,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u1 Z104 1)⟩,⟨(R u29 Z1056 29),Z4543,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5495,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u126 Z2775 126),(R (R Z6974 u24 24) u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z323 u39 39),Z3854,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1304,Z4807,Z1304,Z1304⟩,⟨(R (R Z2183 u108 108) u110 110),Z5658,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 Z2978 126),(R Z7220 u108 108),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z534 u12 12),Z4203,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1438 u12 12),Z5216,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R Z2456 u64 64),Z6070,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u126 Z3197 126),(R Z7380 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z901,Z4374,Z901,Z901⟩,⟨Z1762,Z5347,Z1762,Z1762⟩,⟨(R u113 Z2603 113),Z6618,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3454,(R (R Z7587 u64 64) u92 92),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),(R u65 Z22 65)⟩,⟨Z960,Z4427,Z960,Z960⟩,⟨Z1821,Z5405,Z1821,Z1821⟩,⟨Z2654,(R (R Z6820 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R Z166 u12 12),Z3722,(R (R Z7732 u64 64) u92 92),(R Z166 u12 12)⟩,⟨Z1127,Z4662,Z1127,Z1127⟩,⟨Z2050,Z5535,Z2050,Z2050⟩,⟨(R Z2835 u127 127),Z7092,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z366,Z3955,Z366,Z366⟩,⟨Z1351,Z4835,Z1351,Z1351⟩,⟨(R Z2238 u108 108),Z5714,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3012 63),(R Z7275 u108 108),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4243,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1505 29),Z5244,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R Z6290 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3309,(R (R Z7509 u24 24) u88 88),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3569,(R (R Z7656 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z991,Z4474,Z991,Z991⟩,⟨Z1837,Z5436,Z1837,Z1837⟩,⟨Z2674,(R Z6849 u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R Z7779 u108 108),(R u65 Z221 65)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4712,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u102 Z2069 102),Z5574,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2877,(R (R Z7112 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),Z4009,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,Z4863,Z1376,Z1376⟩,⟨(R Z2267 u12 12),Z5776,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3050 u127 127),(R Z7325 u108 108),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4296,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5272,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u49 Z2529 49),(R (R Z6454 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3339,(R Z7530 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u65 Z71 65)⟩,⟨Z1025,Z4527,Z1025,Z1025⟩,⟨(R Z1868 u108 108),Z5460,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2758 u38 38) u62 62),(R (R Z6889 u24 24) u88 88),(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩⟩,⟨⟨(R u102 Z292 102),Z3810,(R (R Z7822 u64 64) u108 108),(R u102 Z292 102)⟩,⟨(R u29 Z1255 29),Z4789,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2140,Z5614,Z2140,Z2140⟩,⟨(R u113 Z2934 113),Z7185,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z495,Z4036,Z495,Z495⟩,⟨Z1412,Z5198,Z1412,Z1412⟩,⟨(R u45 Z2386 45),Z5978,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3077 u64 64),Z7362,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z830,Z4350,Z830,Z830⟩,⟨Z1712,Z5320,Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R (R Z6530 u64 64) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3399,(R (R (R Z7571 u24 24) u88 88) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R Z7699 u92 92),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),Z4568,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2011 103),Z5503,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u102 Z2779 102),(R (R Z6979 u24 24) u88 88),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u103 Z333 103),Z3858,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1311,Z4813,Z1311,Z1311⟩,⟨Z2189,Z5666,Z2189,Z2189⟩,⟨(R u126 Z2984 126),(R (R Z7229 u24 24) u88 88),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u76 Z539 76),Z4210,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5222,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6126 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z7489 u24 24) u88 88),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨Z920,Z4382,Z920,Z920⟩,⟨(R Z1787 u39 39),Z5356,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),(R Z6638 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3460,Z7599,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,(R Z7612 u108 108),(R u1 Z5 1)⟩,⟨Z926,Z4401,Z926,Z926⟩,⟨(R u103 Z1797 103),Z5368,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,(R (R Z6736 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z129 65),Z3670,(R (R Z7711 u64 64) u92 92),(R u65 Z129 65)⟩,⟨Z1091,Z4578,Z1091,Z1091⟩,⟨(R u103 Z2022 103),Z5515,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u63 Z2796 63),Z7039,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u103 Z341 103),Z3868,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1323,Z4820,Z1323,Z1323⟩,⟨Z2209,Z5689,Z2209,Z2209⟩,⟨(R u126 Z2989 126),(R (R Z7236 u24 24) u88 88),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u76 Z545 76),Z4228,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1489 93),Z5229,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2482 u108 108) u110 110),Z6182,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7495,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3528,(R (R (R Z7641 u24 24) u88 88) u92 92),(R u65 Z27 65)⟩,⟨Z970,Z4447,Z970,Z970⟩,⟨Z1826,Z5419,Z1826,Z1826⟩,⟨Z2663,(R (R Z6825 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨Z179,Z3732,(R Z7741 u108 108),Z179⟩,⟨(R Z1142 u88 88),Z4680,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5544,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2852,Z7099,Z2852,Z2852⟩⟩,⟨⟨Z380,Z3988,Z380,Z380⟩,⟨(R Z1357 u92 92),Z4844,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2244,Z5738,Z2244,Z2244⟩,⟨Z3028,(R Z7309 u92 92),Z3028,Z3028⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4260,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5253,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2514 113),(R Z6398 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3319,(R (R Z7515 u92 92) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R (R Z7661 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z999,Z4495,Z999,Z999⟩,⟨Z1848,Z5443,Z1848,Z1848⟩,⟨Z2679,Z6860,Z2679,Z2679⟩⟩,⟨⟨(R u14 Z255 14),Z3771,(R Z7797 u108 108),(R u14 Z255 14)⟩,⟨Z1187,Z4772,Z1187,Z1187⟩,⟨Z2083,Z5588,Z2083,Z2083⟩,⟨(R Z2888 u88 88),(R (R Z7121 u92 92) u108 108),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z4023,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1386 u31 31),Z4885,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5840,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3056,(R (R Z7334 u24 24) u88 88),Z3056,Z3056⟩⟩,⟨⟨(R u80 Z760 80),Z4318,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1642 80),Z5294,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2549 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3357,(R Z7546 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R (R Z7678 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R Z1039 u92 92),Z4534,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u102 Z1963 102),Z5469,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 (R u102 Z2768 102) 126),Z6946,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z305,Z3826,Z305,Z305⟩,⟨Z1278,Z4796,Z1278,Z1278⟩,⟨Z2156,Z5639,Z2156,Z2156⟩,⟨Z2961,Z7206,Z2961,Z2961⟩⟩,⟨⟨(R Z510 u78 78),Z4190,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1420,Z5205,Z1420,Z1420⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5998,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3099 u108 108),Z7368,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4358,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1737 u38 38),Z5333,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2587 49),(R Z6566 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3422,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,Z7620,(R u1 Z11 1)⟩,⟨Z932,Z4408,Z932,Z932⟩,⟨(R u103 Z1808 103),Z5376,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2647,(R Z6778 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z147,Z3694,(R (R Z7716 u92 92) u108 108),Z147⟩,⟨Z1105,Z4651,Z1105,Z1105⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5521,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u103 Z2816 103),(R (R Z7056 u24 24) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z345 103),Z3882,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1330,Z4826,Z1330,Z1330⟩,⟨Z2229,Z5698,Z2229,Z2229⟩,⟨Z2999,(R Z7242 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z550,Z4233,Z550,Z550⟩,⟨(R u93 Z1494 93),Z5235,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2494 49),(R (R Z6246 u24 24) u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u126 Z3302 126),(R (R Z7502 u24 24) u88 88),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R (R (R Z7645 u24 24) u88 88) u108 108),(R u65 Z31 65)⟩,⟨Z981,Z4452,Z981,Z981⟩,⟨Z1830,Z5425,Z1830,Z1830⟩,⟨Z2667,(R Z6836 u92 92),Z2667,Z2667⟩⟩,⟨⟨(R u76 Z185 76),Z3739,(R (R Z7753 u64 64) u108 108),(R u76 Z185 76)⟩,⟨Z1146,Z4693,Z1146,Z1146⟩,⟨(R u103 Z2062 103),Z5548,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7103,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z390 80),Z3998,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1363,Z4852,Z1363,Z1363⟩,⟨Z2250,Z5744,Z2250,Z2250⟩,⟨Z3035,Z7314,Z3035,Z3035⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4274,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1580 93),Z5261,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),Z6414,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3324,(R Z7520 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R (R Z7665 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1009,Z4502,Z1009,Z1009⟩,⟨Z1856,Z5449,Z1856,Z1856⟩,⟨(R u49 Z2693 49),(R Z6866 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3787,Z7805,(R Z270 u38 38)⟩,⟨(R Z1195 u88 88),Z4778,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),Z5601,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2892 u88 88),(R Z7155 u108 108),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u14 Z466 14),Z4027,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1404,Z4891,Z1404,Z1404⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z5853,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩,⟨Z3066,(R (R Z7338 u24 24) u88 88),Z3066,Z3066⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4326,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5300,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3382,Z7554,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z4539,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z5490,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R u102 Z2772 102),Z6953,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z317,Z3837,Z317,Z317⟩,⟨(R u93 Z1292 93),Z4802,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z5653,Z2170,Z2170⟩,⟨(R u126 Z2973 126),(R (R Z7215 u24 24) u88 88),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z529,Z4198,Z529,Z529⟩,⟨Z1428,Z5211,Z1428,Z1428⟩,⟨Z2435,Z6030,Z2435,Z2435⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7376 u64 64),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z883,Z4371,Z883,Z883⟩,⟨(R u102 Z1755 102),Z5341,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2591 49),(R Z6598 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3430,(R Z7582 u92 92),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R (R (R Z7633 u24 24) u88 88) u92 92),(R u65 Z19 65)⟩,⟨Z941,Z4422,Z941,Z941⟩,⟨Z1818,Z5398,Z1818,Z1818⟩,⟨Z2651,(R Z6817 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R Z163 u12 12),Z3715,(R (R Z7722 u64 64) u92 92),(R Z163 u12 12)⟩,⟨(R Z1118 u24 24),Z4656,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2047,Z5527,Z2047,Z2047⟩,⟨(R u103 Z2823 103),Z7086,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z354,Z3886,Z354,Z354⟩,⟨Z1342,Z4832,Z1342,Z1342⟩,⟨Z2235,Z5711,Z2235,Z2235⟩,⟨(R u63 Z3006 63),Z7266,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨Z558,Z4239,Z558,Z558⟩,⟨(R u29 Z1501 29),Z5241,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),Z6262,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u126 Z3306 126),(R (R Z7506 u24 24) u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R (R (R Z7653 u24 24) u88 88) u108 108),(R u1 Z36 1)⟩,⟨Z986,Z4469,Z986,Z986⟩,⟨Z1834,Z5431,Z1834,Z1834⟩,⟨Z2671,Z6842,Z2671,Z2671⟩⟩,⟨⟨Z194,Z3759,Z7772,Z194⟩,⟨Z1161,Z4698,Z1161,Z1161⟩,⟨(R u103 Z2066 103),Z5569,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2871,(R (R Z7109 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z406,Z4004,Z406,Z406⟩,⟨Z1370,Z4856,Z1370,Z1370⟩,⟨Z2259,Z5770,Z2259,Z2259⟩,⟨(R Z3047 u127 127),(R Z7321 u92 92),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4292,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1591 93),Z5265,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6442,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,Z7527,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R (R (R Z7669 u24 24) u88 88) u108 108),(R u65 Z68 65)⟩,⟨(R Z1015 u24 24),Z4516,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1865 u108 108),Z5457,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,(R Z6873 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z285,Z3797,(R Z7816 u64 64),Z285⟩,⟨(R Z1199 u88 88),Z4784,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2133,Z5605,Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z7175,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4031,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1409 u92 92),Z5193,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2382,Z5954,Z2382,Z2382⟩,⟨(R Z3073 u64 64),(R Z7344 u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4341,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5314,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6506 u92 92) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3392,(R (R Z7568 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R Z7688 u92 92),(R u65 Z115 65)⟩,⟨(R u29 Z1057 29),Z4562,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2008 103),Z5496,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u102 Z2776 102),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z329,Z3855,Z329,Z329⟩,⟨Z1307,Z4808,Z1307,Z1307⟩,⟨(R (R Z2184 u108 108) u110 110),Z5659,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨(R u126 Z2979 126),Z7221,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z535 u12 12),Z4204,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1469 29),Z5217,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2457 u16 16),(R Z6098 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u126 Z3199 126),(R (R Z7382 u64 64) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z902,Z4377,Z902,Z902⟩,⟨Z1765,Z5348,Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6622,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3455,(R Z7596 u64 64),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R (R (R Z7637 u24 24) u88 88) u92 92),(R u65 Z23 65)⟩,⟨Z962,Z4429,Z962,Z962⟩,⟨Z1822,Z5408,Z1822,Z1822⟩,⟨Z2659,(R (R Z6821 u24 24) u88 88),Z2659,Z2659⟩⟩,⟨⟨(R Z167 u12 12),Z3725,Z7733,(R Z167 u12 12)⟩,⟨Z1128,Z4663,Z1128,Z1128⟩,⟨(R (R Z2051 u38 38) u39 39),Z5536,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2840,Z7093,Z2840,Z2840⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3982,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1353,Z4838,Z1353,Z1353⟩,⟨(R Z2239 u108 108),Z5732,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 Z3016 63),Z7280,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4244,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5247,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2510 113),Z6350,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3310,(R (R Z7510 u24 24) u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R (R Z7657 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z992,Z4490,Z992,Z992⟩,⟨Z1838,Z5437,Z1838,Z1838⟩,⟨Z2675,Z6850,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R (R Z7781 u64 64) u108 108),(R u65 Z232 65)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4768,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u102 Z2070 102),Z5577,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2878,(R (R Z7113 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),Z4010,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,Z4864,Z1380,Z1380⟩,⟨(R Z2268 u12 12),Z5780,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z3051 u127 127),Z7326,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 Z755 80),Z4298,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5273,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z6458 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3341,(R Z7532 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z87,Z3616,(R (R Z7673 u24 24) u88 88),Z87⟩,⟨Z1031,Z4529,Z1031,Z1031⟩,⟨(R Z1869 u108 108),Z5461,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2760 u38 38) u62 62),Z6903,(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩,⟨⟨(R Z294 u78 78),Z3811,(R Z7830 u108 108),(R Z294 u78 78)⟩,⟨(R u29 Z1260 29),Z4792,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2144,Z5633,Z2144,Z2144⟩,⟨(R u113 Z2939 113),Z7202,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4037,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1414,Z5201,Z1414,Z1414⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z5982 u24 24) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3079,(R Z7363 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4351,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1732,Z5321,Z1732,Z1732⟩,⟨(R u49 Z2577 49),Z6534,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3412,(R (R Z7572 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R Z7702 u92 92),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z4570,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2012 103),Z5509,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨Z1315,Z4814,Z1315,Z1315⟩,⟨Z2197,Z5667,Z2197,Z2197⟩,⟨(R u126 Z2985 126),(R (R Z7230 u24 24) u88 88),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u76 Z541 76),Z4211,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1484 93),Z5223,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6138,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R Z7490 u92 92),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨Z921,Z4394,Z921,Z921⟩,⟨(R Z1788 u39 39),Z5358,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),(R Z6646 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,(R Z7604 u64 64),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R Z7613 u108 108),(R u1 Z8 1)⟩,⟨Z927,Z4402,Z927,Z927⟩,⟨(R u103 Z1798 103),Z5369,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2633,(R (R Z6752 u24 24) u88 88),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z130 65),Z3689,(R (R Z7712 u92 92) u108 108),(R u65 Z130 65)⟩,⟨Z1095,Z4580,Z1095,Z1095⟩,⟨(R u103 Z2023 103),Z5516,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u63 Z2802 63),(R (R Z7041 u24 24) u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u103 Z342 103),Z3875,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1327,Z4821,Z1327,Z1327⟩,⟨Z2210,Z5690,Z2210,Z2210⟩,⟨(R u126 Z2990 126),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u76 Z546 76),Z4230,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1490 93),Z5230,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),(R (R Z6186 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7498,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u65 Z28 65)⟩,⟨Z971,Z4449,Z971,Z971⟩,⟨Z1827,Z5420,Z1827,Z1827⟩,⟨Z2664,(R (R Z6826 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u76 Z181 76),Z3733,Z7742,(R u76 Z181 76)⟩,⟨(R Z1143 u88 88),Z4681,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5545,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R Z2861 u64 64),(R Z7100 u108 108),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 Z381 80),Z3990,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1359 u92 92),Z4845,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2245,Z5739,Z2245,Z2245⟩,⟨Z3029,Z7310,Z3029,Z3029⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4266,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5254,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3320,(R Z7516 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3583,(R (R Z7662 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1003,Z4496,Z1003,Z1003⟩,⟨Z1850,Z5444,Z1850,Z1850⟩,⟨Z2680,(R Z6862 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u14 Z258 14),Z3773,(R Z7800 u108 108),(R u14 Z258 14)⟩,⟨Z1191,Z4773,Z1191,Z1191⟩,⟨(R u45 Z2084 45),Z5593,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2889 u88 88),(R Z7125 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z455,Z4024,Z455,Z455⟩,⟨Z1400,Z4886,Z1400,Z1400⟩,⟨(R u109 Z2318 109),Z5843,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3060,(R (R Z7335 u24 24) u88 88),Z3060,Z3060⟩⟩,⟨⟨Z776,Z4319,Z776,Z776⟩,⟨(R u80 Z1648 80),Z5295,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2550 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3359,(R Z7548 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R (R Z7680 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4535,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u102 Z1966 102),Z5470,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z2769 126),(R (R Z6947 u24 24) u88 88),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z306,Z3829,Z306,Z306⟩,⟨(R u93 Z1281 93),Z4799,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,Z5643,Z2157,Z2157⟩,⟨Z2962,(R Z7208 u108 108),Z2962,Z2962⟩⟩,⟨⟨Z512,Z4192,Z512,Z512⟩,⟨Z1422,Z5208,Z1422,Z1422⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6002 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3100 u92 92),(R Z7370 u108 108),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4360,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1749 102),Z5335,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2588 49),Z6570,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3424,(R Z7579 u92 92),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3496,(R Z7622 u64 64),(R u1 Z14 1)⟩,⟨Z933,Z4409,Z933,Z933⟩,⟨(R u103 Z1809 103),Z5377,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2648,(R (R Z6794 u24 24) u88 88),Z2648,Z2648⟩⟩,⟨⟨Z148,Z3707,(R (R (R Z7717 u64 64) u92 92) u108 108),Z148⟩,⟨Z1114,Z4652,Z1114,Z1114⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5522,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2817,Z7082,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z346 103),Z3883,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1332,Z4827,Z1332,Z1332⟩,⟨Z2230,Z5699,Z2230,Z2230⟩,⟨(R u63 Z3000 63),(R Z7258 u108 108),(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨Z554,Z4234,Z554,Z554⟩,⟨(R u93 Z1496 93),Z5236,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2496 49),(R Z6250 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u126 Z3303 126),(R (R Z7503 u24 24) u88 88),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R (R Z7646 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z983,Z4454,Z983,Z983⟩,⟨Z1831,Z5426,Z1831,Z1831⟩,⟨Z2668,Z6839,Z2668,Z2668⟩⟩,⟨⟨Z186,Z3741,(R Z7758 u64 64),Z186⟩,⟨(R Z1147 u88 88),Z4694,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2063 103),Z5566,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7105,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z392,Z3999,Z392,Z392⟩,⟨Z1364,Z4853,Z1364,Z1364⟩,⟨Z2253,Z5747,Z2253,Z2253⟩,⟨Z3041,Z7315,Z3041,Z3041⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4276,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),Z5262,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6418,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,Z7522,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u65 Z65 65)⟩,⟨(R Z1010 u24 24),Z4504,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1857,Z5450,Z1857,Z1857⟩,⟨(R u113 Z2708 113),(R Z6867 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,Z3793,Z7806,Z276⟩,⟨(R Z1196 u88 88),Z4779,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),Z5602,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R Z7156 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z476 14),Z4028,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1406,Z4894,Z1406,Z1406⟩,⟨(R u45 Z2330 45),Z5854,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,(R (R Z7339 u24 24) u88 88),Z3067,Z3067⟩⟩,⟨⟨(R u80 Z811 80),Z4327,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5303,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6494 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3384,Z7555,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R (R Z7685 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R u29 Z1050 29),Z4541,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5491,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2773,(R (R Z6959 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z321,Z3842,Z321,Z321⟩,⟨(R u93 Z1293 93),Z4803,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z5656,Z2171,Z2171⟩,⟨Z2975,Z7218,Z2975,Z2975⟩⟩,⟨⟨Z531,Z4200,Z531,Z531⟩,⟨Z1431,Z5212,Z1431,Z1431⟩,⟨Z2440,(R (R Z6054 u24 24) u88 88),Z2440,Z2440⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7377 u108 108),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z894,Z4372,Z894,Z894⟩,⟨(R u102 Z1756 102),Z5342,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2600,(R Z6602 u108 108),Z2600,Z2600⟩,⟨Z3451,(R Z7583 u92 92),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R (R (R Z7634 u24 24) u88 88) u92 92),(R u65 Z20 65)⟩,⟨Z957,Z4425,Z957,Z957⟩,⟨Z1819,Z5399,Z1819,Z1819⟩,⟨Z2652,(R (R (R Z6818 u24 24) u88 88) u92 92),Z2652,Z2652⟩⟩,⟨⟨Z164,Z3716,(R Z7724 u92 92),Z164⟩,⟨(R Z1119 u24 24),Z4657,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2048,Z5529,Z2048,Z2048⟩,⟨(R u103 Z2829 103),(R Z7088 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z357,Z3946,Z357,Z357⟩,⟨Z1343,Z4833,Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z5712,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3009,Z7270,Z3009,Z3009⟩⟩,⟨⟨Z564,Z4240,Z564,Z564⟩,⟨(R u29 Z1502 29),Z5242,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R Z6266 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3307,(R (R Z7507 u24 24) u88 88),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R (R Z7654 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z988,Z4470,Z988,Z988⟩,⟨Z1835,Z5432,Z1835,Z1835⟩,⟨Z2672,(R Z6847 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R Z7775 u64 64),(R u1 Z195 1)⟩,⟨Z1164,Z4699,Z1164,Z1164⟩,⟨(R u102 Z2067 102),Z5572,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2872,(R (R Z7110 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z408 1),Z4006,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1374,Z4861,Z1374,Z1374⟩,⟨(R Z2264 u12 12),Z5774,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3048 u127 127),Z7323,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4294,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5270,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),(R Z6446 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3335,Z7528,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R (R (R Z7670 u24 24) u88 88) u108 108),(R u65 Z69 65)⟩,⟨Z1018,Z4525,Z1018,Z1018⟩,⟨(R Z1866 u108 108),Z5458,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2747,(R Z6882 u64 64),Z2747,Z2747⟩⟩,⟨⟨(R u102 Z286 102),Z3799,(R Z7820 u108 108),(R u102 Z286 102)⟩,⟨Z1200,Z4785,Z1200,Z1200⟩,⟨Z2136,Z5612,Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R (R Z7176 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4032,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1410 u92 92),Z5194,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2383 45),Z5958,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3074 u64 64),(R (R Z7346 u92 92) u108 108),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4342,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5315,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6510 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3393,(R (R Z7569 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R Z7697 u92 92),(R u65 Z116 65)⟩,⟨Z1065,Z4564,Z1065,Z1065⟩,⟨(R u103 Z2009 103),Z5499,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z6976 u24 24) u88 88),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R u103 Z330 103),Z3856,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1309,Z4809,Z1309,Z1309⟩,⟨(R (R Z2185 u108 108) u110 110),Z5660,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z2982,(R (R (R Z7227 u24 24) u88 88) u92 92),Z2982,Z2982⟩⟩,⟨⟨(R Z536 u12 12),Z4206,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1470 29),Z5218,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6118,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),Z7385,(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z906,Z4378,Z906,Z906⟩,⟨Z1773,Z5349,Z1773,Z1773⟩,⟨(R u113 Z2605 113),(R Z6626 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3456,Z7597,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R (R (R Z7638 u24 24) u88 88) u92 92),(R u65 Z24 65)⟩,⟨Z967,Z4430,Z967,Z967⟩,⟨Z1823,Z5409,Z1823,Z1823⟩,⟨Z2660,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u76 Z172 76),Z3726,(R Z7734 u108 108),(R u76 Z172 76)⟩,⟨Z1138,Z4674,Z1138,Z1138⟩,⟨(R (R Z2052 u38 38) u39 39),Z5537,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2841,(R (R Z7095 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3983,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1354 u92 92),Z4839,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2240 u108 108),Z5733,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3017 63),(R Z7291 u64 64),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4254,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5248,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2511 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3315 u127 127),(R (R (R Z7511 u24 24) u64 64) u88 88),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R (R Z7658 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z993,Z4491,Z993,Z993⟩,⟨Z1843,Z5438,Z1843,Z1843⟩,⟨Z2676,(R Z6855 u64 64),Z2676,Z2676⟩⟩,⟨⟨(R Z244 u101 101),Z3764,Z7784,(R Z244 u101 101)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4769,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u102 Z2072 102),Z5578,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2880,(R (R Z7114 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z441 65),Z4011,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1381 u31 31),Z4865,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u45 Z2297 45),Z5783,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3052,Z7327,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z756 80),Z4302,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5274,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z6462 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3351,Z7533,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3617,(R (R Z7674 u24 24) u88 88),Z88⟩,⟨(R (R Z1036 u88 88) u92 92),Z4530,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1870 u108 108),Z5466,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2762 126),(R (R Z6905 u24 24) u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z300,Z3823,(R (R Z7831 u64 64) u108 108),Z300⟩,⟨(R u29 Z1261 29),Z4793,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2150,Z5634,Z2150,Z2150⟩,⟨(R Z2942 u125 125),(R (R Z7203 u24 24) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u76 Z500 76),Z4038,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1415,Z5202,Z1415,Z1415⟩,⟨(R u45 Z2395 45),(R Z5986 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3080,Z7364,Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4352,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1734 u38 38),Z5322,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2578 49),Z6538,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3413,(R (R Z7574 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R (R Z7705 u92 92) u108 108),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),Z4571,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2013 103),Z5510,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2787,(R Z7016 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z335 103),Z3861,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1316,Z4815,Z1316,Z1316⟩,⟨Z2198,Z5668,Z2198,Z2198⟩,⟨Z2986,(R (R (R Z7231 u24 24) u88 88) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z542 76),Z4215,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1485 93),Z5224,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2470 80),(R Z6142 u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),Z7491,(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z922,Z4396,Z922,Z922⟩,⟨Z1789,Z5359,Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3463,(R Z7605 u108 108),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R (R Z7617 u64 64) u108 108),(R u1 Z9 1)⟩,⟨Z930,Z4403,Z930,Z930⟩,⟨Z1799,Z5370,Z1799,Z1799⟩,⟨Z2645,(R Z6757 u108 108),Z2645,Z2645⟩⟩,⟨⟨Z139,Z3691,(R (R Z7714 u92 92) u108 108),Z139⟩,⟨Z1101,Z4649,Z1101,Z1101⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5517,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u63 Z2805 63),Z7054,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z343,Z3880,Z343,Z343⟩,⟨Z1328,Z4822,Z1328,Z1328⟩,⟨Z2212,Z5693,Z2212,Z2212⟩,⟨(R u126 Z2991 126),(R Z7239 u92 92),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u76 Z547 76),Z4231,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1491 93),Z5231,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2491 49),(R Z6190 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z7500 u64 64),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R (R Z7643 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z979,Z4450,Z979,Z979⟩,⟨Z1828,Z5421,Z1828,Z1828⟩,⟨Z2665,(R (R Z6827 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u76 Z182 76),Z3735,(R Z7747 u64 64),(R u76 Z182 76)⟩,⟨(R Z1144 u88 88),Z4683,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5546,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7101,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z384 80),Z3994,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1360,Z4846,Z1360,Z1360⟩,⟨Z2247,Z5740,Z2247,Z2247⟩,⟨Z3033,Z7311,Z3033,Z3033⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4269,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5255,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2516 113),(R Z6406 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3321,(R Z7517 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,(R (R Z7663 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z1004,Z4498,Z1004,Z1004⟩,⟨Z1851,Z5447,Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R Z6863 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3774,(R Z7801 u108 108),(R u14 Z261 14)⟩,⟨Z1192,Z4774,Z1192,Z1192⟩,⟨(R u109 Z2110 109),Z5594,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2890 u88 88),(R Z7126 u92 92),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z459,Z4025,Z459,Z459⟩,⟨Z1401,Z4889,Z1401,Z1401⟩,⟨(R u109 Z2321 109),Z5844,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3061,(R (R (R Z7336 u24 24) u88 88) u108 108),Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4322,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5298,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2551 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3372,(R Z7549 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,(R (R Z7682 u24 24) u88 88),(R u1 Z99 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4536,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u102 Z1969 102),Z5488,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2770 102),(R Z6948 u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z308,Z3830,Z308,Z308⟩,⟨(R u93 Z1286 93),Z4800,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,Z5644,Z2159,Z2159⟩,⟨(R Z2967 u62 62),Z7209,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z524,Z4194,Z524,Z524⟩,⟨Z1424,Z5209,Z1424,Z1424⟩,⟨(R u109 Z2421 109),Z6006,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7371,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4369,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1750 102),Z5337,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2589 49),(R Z6574 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3425,(R Z7580 u92 92),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R Z7629 u64 64),(R u1 Z16 1)⟩,⟨Z934,Z4410,Z934,Z934⟩,⟨(R u103 Z1810 103),Z5378,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2649,(R Z6805 u64 64),Z2649,Z2649⟩⟩,⟨⟨Z160,Z3708,(R Z7720 u92 92),Z160⟩,⟨(R Z1116 u24 24),Z4653,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5525,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u103 Z2819 103),(R (R Z7083 u24 24) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z347,Z3884,Z347,Z347⟩,⟨Z1333,Z4828,Z1333,Z1333⟩,⟨Z2232,Z5702,Z2232,Z2232⟩,⟨(R u63 Z3004 63),Z7259,(R u63 Z3004 63),(R u63 Z3004 63)⟩⟩,⟨⟨Z555,Z4235,Z555,Z555⟩,⟨(R (R u93 Z1499 93) u125 125),Z5237,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2497 49),Z6254,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u126 Z3304 126),(R (R Z7504 u24 24) u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u65 Z34 65)⟩,⟨Z984,Z4458,Z984,Z984⟩,⟨Z1832,Z5427,Z1832,Z1832⟩,⟨Z2669,Z6840,Z2669,Z2669⟩⟩,⟨⟨(R u76 Z187 76),Z3756,(R Z7769 u108 108),(R u76 Z187 76)⟩,⟨Z1148,Z4695,Z1148,Z1148⟩,⟨(R u103 Z2064 103),Z5567,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2867,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z397 80),Z4001,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1368,Z4854,Z1368,Z1368⟩,⟨Z2254,Z5768,Z2254,Z2254⟩,⟨Z3045,Z7317,Z3045,Z3045⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4286,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1582 93),Z5263,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R Z6422 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3327,(R Z7524 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u65 Z66 65)⟩,⟨(R Z1011 u24 24),Z4514,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1860,Z5451,Z1860,Z1860⟩,⟨(R u113 Z2720 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3794,(R Z7807 u64 64),(R u102 Z277 102)⟩,⟨(R Z1197 u88 88),Z4780,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),Z5603,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2916 u61 61),Z7170,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u14 Z477 14),Z4029,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1407 u92 92),Z4895,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5857,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3068,(R (R Z7341 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u80 Z812 80),Z4330,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5304,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6498 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3385,(R Z7556 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u1 Z103 1)⟩,⟨(R u29 Z1051 29),Z4542,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z5494,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u126 (R u102 Z2774 102) 126),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨(R Z322 u39 39),Z3843,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1299 93),Z4806,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,Z5657,Z2182,Z2182⟩,⟨Z2976,Z7219,Z2976,Z2976⟩⟩,⟨⟨(R Z533 u12 12),Z4202,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1437 u12 12),Z5215,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2446,(R Z6058 u92 92),Z2446,Z2446⟩,⟨(R u126 Z3195 126),(R Z7378 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z900,Z4373,Z900,Z900⟩,⟨(R u102 Z1757 102),Z5345,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2602 113),Z6606,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3452,(R Z7584 u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R (R (R Z7635 u24 24) u88 88) u92 92),(R u65 Z21 65)⟩,⟨Z959,Z4426,Z959,Z959⟩,⟨Z1820,Z5403,Z1820,Z1820⟩,⟨Z2653,(R (R Z6819 u24 24) u88 88),Z2653,Z2653⟩⟩,⟨⟨(R Z165 u12 12),Z3719,(R Z7730 u92 92),(R Z165 u12 12)⟩,⟨(R Z1121 u24 24),Z4660,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2049,Z5532,Z2049,Z2049⟩,⟨(R u103 Z2832 103),Z7089,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z360,Z3950,Z360,Z360⟩,⟨Z1350,Z4834,Z1350,Z1350⟩,⟨(R Z2237 u108 108),Z5713,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3011 63),(R Z7272 u108 108),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4242,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5243,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2508 113),Z6286,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3308,(R (R Z7508 u24 24) u88 88),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,(R (R Z7655 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z989,Z4471,Z989,Z989⟩,⟨Z1836,Z5433,Z1836,Z1836⟩,⟨Z2673,Z6848,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z201 1),Z3761,(R Z7776 u108 108),(R u1 Z201 1)⟩,⟨Z1167,Z4700,Z1167,Z1167⟩,⟨(R u102 Z2068 102),Z5573,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2874,(R (R (R Z7111 u24 24) u88 88) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z420 1),Z4007,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1375,Z4862,Z1375,Z1375⟩,⟨(R Z2266 u12 12),Z5775,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3049,Z7324,Z3049,Z3049⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4295,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨Z1606,Z5271,Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,Z7529,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R (R (R Z7671 u24 24) u88 88) u108 108),(R u65 Z70 65)⟩,⟨Z1019,Z4526,Z1019,Z1019⟩,⟨Z1867,Z5459,Z1867,Z1867⟩,⟨(R (R Z2755 u38 38) u62 62),Z6887,(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨(R u102 Z289 102),Z3800,(R Z7821 u108 108),(R u102 Z289 102)⟩,⟨Z1254,Z4787,Z1254,Z1254⟩,⟨Z2139,Z5613,Z2139,Z2139⟩,⟨(R u113 Z2933 113),(R Z7181 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4033,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1411 u92 92),Z5197,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5974,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R Z3075 u64 64),(R Z7347 u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4348,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5317,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R Z6526 u92 92),Z2575,Z2575⟩,⟨Z3395,(R (R Z7570 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R (R Z7698 u92 92) u108 108),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),Z4565,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2010 103),Z5500,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u126 Z2778 126),(R (R Z6978 u24 24) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z332,Z3857,Z332,Z332⟩,⟨Z1310,Z4810,Z1310,Z1310⟩,⟨(R (R Z2188 u108 108) u110 110),Z5665,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u126 Z2983 126),(R (R Z7228 u24 24) u88 88),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z537 u12 12),Z4208,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1477 29),Z5219,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6122 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7386,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z907,Z4379,Z907,Z907⟩,⟨(R Z1786 u39 39),Z5353,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),(R Z6630 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3458,(R Z7598 u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R (R (R Z7639 u24 24) u88 88) u92 92),(R u65 Z25 65)⟩,⟨Z968,Z4442,Z968,Z968⟩,⟨Z1824,Z5412,Z1824,Z1824⟩,⟨Z2661,(R (R Z6823 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R u76 Z175 76),Z3729,Z7735,(R u76 Z175 76)⟩,⟨Z1139,Z4675,Z1139,Z1139⟩,⟨(R (R Z2053 u38 38) u39 39),Z5538,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2843,(R Z7096 u92 92),Z2843,Z2843⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3984,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1355 u92 92),Z4842,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2241,Z5734,Z2241,Z2241⟩,⟨(R u63 Z3018 63),Z7307,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4256,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1527 93),Z5251,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),(R Z6358 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,(R Z7512 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z997,Z4492,Z997,Z997⟩,⟨Z1845,Z5439,Z1845,Z1845⟩,⟨Z2677,(R Z6856 u108 108),Z2677,Z2677⟩⟩,⟨⟨Z247,Z3765,Z7785,Z247⟩,⟨(R (R Z1173 u24 24) u31 31),Z4770,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2073,Z5581,Z2073,Z2073⟩,⟨Z2883,(R (R Z7116 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z446 65),Z4012,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1382 u31 31),Z4883,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2298 45),Z5838,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3054,(R (R (R Z7332 u24 24) u88 88) u92 92),Z3054,Z3054⟩⟩,⟨⟨(R u80 Z757 80),Z4314,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5292,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2532 49),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3352,Z7534,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R (R Z7675 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4531,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5467,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2763 102),Z6918,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z302,Z3824,Z7840,Z302⟩,⟨(R u29 Z1266 29),Z4794,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2151,Z5635,Z2151,Z2151⟩,⟨Z2946,(R Z7204 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z501 76),Z4039,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1417,Z5203,Z1417,Z1417⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5990,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3083,Z7365,Z3083,Z3083⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4356,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1735 u38 38),Z5324,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2579 49),(R Z6542 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3415,(R (R Z7575 u24 24) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R Z7706 u92 92),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),Z4572,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2020 103),Z5511,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u63 Z2789 63),(R Z7019 u108 108),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u103 Z336 103),Z3864,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1321,Z4816,Z1321,Z1321⟩,⟨Z2199,Z5669,Z2199,Z2199⟩,⟨Z2987,(R (R Z7232 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z543 76),Z4216,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1486 93),Z5225,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2471 80),Z6158,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7492,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z923,Z4397,Z923,Z923⟩,⟨(R Z1791 u39 39),Z5363,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6706 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3464,Z7606,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43007 ok43007)
