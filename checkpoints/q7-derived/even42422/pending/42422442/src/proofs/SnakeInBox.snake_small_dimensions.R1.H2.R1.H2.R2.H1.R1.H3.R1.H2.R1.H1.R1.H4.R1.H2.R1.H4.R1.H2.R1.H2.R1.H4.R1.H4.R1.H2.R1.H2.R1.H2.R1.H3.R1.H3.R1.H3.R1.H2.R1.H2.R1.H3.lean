import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s39802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13798700558169410289718) (lf 1130531061630828592) (lf 57349)) (node (lf 8117414155484147122316) (lf 954852741401444376) (lf 7231871364596804927524) (lf 8117414155484147122316)) (node (lf 2056363) (lf 6420241642551826022428) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 8265060175009817395246) (lf 1826971) (lf 1826971))) (node (node (lf 110511187370117) (lf 17249067201) (lf 1130538762775740532) (lf 110511187370117)) (node (lf 7181017131) (lf 15033172035) (lf 8781532981377116962864) (lf 7181017131)) (node (lf 97926681115943860034904130) (lf 95668115193886) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 7896125303430559924288) (lf 1892581) (lf 1892581))) (node (node (lf 5436219405) (lf 3506477) (lf 9445840926023005159432) (lf 5436219405)) (node (lf 35737416622125) (lf 1144030862041055299) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 8855446048566051340318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 1062934733338279944) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118208171548823) (lf 3342691) (lf 7674728318260832927758) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 8855220865286147522584) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 7379481350381815316524) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695729) (lf 1130517865612050452) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1335431) (lf 17249001705) (lf 1130534360702631992) (lf 1335431)) (node (lf 532511) (lf 864780749122306076) (lf 8707745998485074772004) (lf 532511)) (node (lf 12685058221) (lf 7822203199355556839452) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 7822284277342989189172) (lf 15101305045) (lf 15101305045))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 9445372551661757775880) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 1080958476085649452) (lf 9445795912016963928112) (lf 90671650296583557193433100)) (node (lf 1026937276696404100) (lf 7895981169550786134046) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7852630117) (lf 8265096218100487585864) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801122323) (lf 3391803) (lf 8560027917512914272268) (lf 46732801122323)) (node (lf 131953275027628) (lf 7526974227183351070744) (lf 131953275027628) (lf 131953275027628)) (node (lf 8707854109071898132676) (lf 117659421818926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 792718755963994124) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1253401) (lf 3408241) (lf 8560036929110215540756) (lf 1253401)) (node (lf 105015642742935) (lf 7379562404179991855128) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364884) (lf 7822284272944942678060) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363537) (lf 1130531059885998102) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 9463472261) (lf 8658002029) (lf 1153029265336860699) (lf 9463472261)) (node (lf 1368227) (lf 810737553727979550) (lf 9445804912619148918820) (lf 1368227)) (node (lf 12953575599) (lf 7822239228152575868956) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 8855446060660679245876) (lf 17114603743) (lf 17114603743))) (node (node (lf 918820095354028164) (lf 3277077) (lf 9445471630853560107016) (lf 918820095354028164)) (node (lf 6936768500368374268044) (lf 900819991971561526) (lf 9445804923614265196600) (lf 6936768500368374268044)) (node (lf 4899512329) (lf 7822230222052832739358) (lf 4899512329) (lf 4899512329)) (node (lf 9003074085041038983332) (lf 8265105231896812109908) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516071190661) (lf 3424585) (lf 7674728317161321299980) (lf 99516071190661)) (node (lf 29140480991253) (lf 8264852997332330070040) (lf 29140480991253) (lf 29140480991253)) (node (lf 1958111) (lf 123157516910646) (lf 1958111) (lf 1958111)) (node (lf 13503521126143666995246) (lf 698139315632504846) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3825410057) (lf 3219847) (lf 9002947938064399990804) (lf 3825410057)) (node (lf 1405158271937314840) (lf 8855355973274968883224) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510272597) (lf 8855392013067104190508) (lf 6510272597) (lf 6510272597)) (node (lf 9445818464107209818288) (lf 1130517866685792292) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 2617368583) (lf 9445881521099734106302) (lf 1130538761970434152) (lf 2617368583)) (node (lf 1026919682161262724) (lf 1144003926154002462) (lf 9445669805729839185958) (lf 1026919682161262724)) (node (lf 106115691389105) (lf 9371846795140289593372) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345474257) (lf 8855355989767643299894) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 783713206178758790) (lf 3490079) (lf 9002839845076273135624) (lf 783713206178758790)) (node (lf 97318524510375) (lf 918844280247222339) (lf 8707908152260916215888) (lf 97318524510375)) (node (lf 128107132035209) (lf 9371810767442782191646) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 698139315229851656) (lf 16577781927) (lf 16577781927))) (node (node (lf 47830836387863) (lf 3178841) (lf 6789140487533087719438) (lf 47830836387863)) (node (lf 134702322458773) (lf 7084324427007554584600) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 116561923440716) (lf 15101206733) (lf 15101206733)) (node (lf 140203773452463) (lf 1071941932995690510) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 221203) (lf 734172511369134104) (lf 8707691947592964833302) (lf 221203)) (node (lf 516139) (lf 7895918118056491204636) (lf 516139) (lf 516139)) (node (lf 778333) (lf 7379517380278345973806) (lf 778333) (lf 778333)) (node (lf 7852564533) (lf 1130531060959739942) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 155655) (lf 16577880247) (lf 1130534360165761072) (lf 155655)) (node (lf 105014031999119) (lf 1080947480969371672) (lf 6789194542823244169252) (lf 105014031999119)) (node (lf 4362575925) (lf 7379472334386467536924) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 8265105211006091182126) (lf 2056395) (lf 2056395))) (node (node (lf 900803497552822404) (lf 17248952545) (lf 5239505895649074839560) (lf 900803497552822404)) (node (lf 11611234443) (lf 17046986878) (lf 8560226095687728234544) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 109961766567966) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 7896161332227578953792) (lf 1925351) (lf 1925351))) (node (node (lf 663601) (lf 3244337) (lf 8707502790911056789516) (lf 663601)) (node (lf 62126769446959) (lf 1080987066810892384) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939107644646129676) (lf 98967589650476) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 1098963530357309448) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488019) (lf 3260777) (lf 8707908115977032499214) (lf 100615985488019)) (node (lf 93696104730988573316399126) (lf 7379508360984463310872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704818709) (lf 7084360466799689891884) (lf 5704818709) (lf 5704818709)) (node (lf 70926084153425) (lf 1071941933398343700) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 729663413244969092) (lf 17248985273) (lf 1153022670079524920) (lf 729663413244969092)) (node (lf 4362313753) (lf 918820090991370268) (lf 8707800041680603316260) (lf 4362313753)) (node (lf 1564735) (lf 9371729701549977747484) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 9371810779537410097204) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217674763) (lf 3178761) (lf 7674512142180183867400) (lf 42334217674763)) (node (lf 90673421238059478307602444) (lf 918829986596020270) (lf 7674728341350577111096) (lf 90673421238059478307602444)) (node (lf 1646727) (lf 6641611579735509680158) (lf 1646727) (lf 1646727)) (node (lf 7852564517) (lf 8855446071655795523656) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840616371656237074) (lf 3350935) (lf 6789194529629104635916) (lf 83418980840616371656237074)) (node (lf 1466419) (lf 8855139800492854706200) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 100067638165556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 1130511268005314572) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1677910025) (lf 3277173) (lf 8707655917696434176020) (lf 1677910025)) (node (lf 9076653869361651925158) (lf 8265006119719660945432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9371810775139363586092) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 1130537656955863062) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 10000375941) (lf 1711438234393477180) (lf 1062963871671484496) (lf 10000375941)) (node (lf 29140078338053) (lf 864777994370547742) (lf 8560081975002093977638) (lf 29140078338053)) (node (lf 12819292319) (lf 9371765730346996776988) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 7527136373262611120182) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828892453707908) (lf 3277079) (lf 6789194527430081380360) (lf 918828892453707908)) (node (lf 8707709974640019669132) (lf 900825483422752832) (lf 9002947964452679057476) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 9371756724247253647390) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 8855446079352376918102) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108525670533) (lf 3391821) (lf 8707800028486463782924) (lf 117108525670533)) (node (lf 64325255864357) (lf 95667712540696) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 112163071557696) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 1130493675953225742) (lf 16175194347) (lf 16175194347))) (node (node (lf 84122774184073) (lf 3441021) (lf 9076861015148939018260) (lf 84122774184073)) (node (lf 106115288719513) (lf 9371900836136794882072) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510272537) (lf 9371909854331165917228) (lf 6510272537) (lf 6510272537)) (node (lf 7986913395) (lf 1130533259848810532) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11208302727) (lf 2105473) (lf 1071986464089030764) (lf 11208302727)) (node (lf 10847144912193109418018) (lf 11677491246) (lf 9445795906519405789222) (lf 10847144912193109418018)) (node (lf 141300197695665) (lf 8855355975473992138780) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 8265105215404137693238) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5435940877) (lf 3260709) (lf 8707745983091911983112) (lf 5435940877)) (node (lf 131403519221927) (lf 1144024264971190339) (lf 9445795929609149972560) (lf 131403519221927)) (node (lf 15772262603) (lf 7822338308443889827870) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 1130493675550572552) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47832447049751) (lf 3342681) (lf 8707601871202370748430) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 7895981166252251250712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16175079633) (lf 139651667968076) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 1153006726288506894) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 10939990040) (lf 9445615753738217619478) (lf 1269899)) (node (lf 1548467) (lf 94568469331996) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 9371765740242601426990) (lf 778267) (lf 778267)) (node (lf 16443662517) (lf 1130534359494672422) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 548883) (lf 16577781975) (lf 1130538758212337712) (lf 548883)) (node (lf 999903581552459918) (lf 734173611149213724) (lf 8707655926492527198244) (lf 999903581552459918)) (node (lf 4094074909) (lf 8264916049926136627228) (lf 4094074909) (lf 4094074909)) (node (lf 794717) (lf 9371954891426951331886) (lf 794717) (lf 794717))) (node (node (lf 1006739467) (lf 1157564758318907584) (lf 6789032397843495747592) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 810742501865848876) (lf 9445669811227397324848) (lf 8633859947400709554314)) (node (lf 125908377215173) (lf 123155906297886) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 8265105220901695832128) (lf 1925283) (lf 1925283))) (node (node (lf 82814444134824463330082835) (lf 3359031) (lf 6493920523659648335884) (lf 82814444134824463330082835)) (node (lf 7583703085) (lf 5829873772398985314328) (lf 7583703085) (lf 7583703085)) (node (lf 130305886871749) (lf 116559775957036) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194667) (lf 1153059502443986952) (lf 7584194667) (lf 7584194667))) (node (node (lf 118209782210711) (lf 3244397) (lf 7674521155976508391444) (lf 118209782210711)) (node (lf 105015777091735) (lf 8264952076524132401176) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319301) (lf 8855247897879028072492) (lf 134704470319301) (lf 134704470319301)) (node (lf 111225898279995991998988336) (lf 1153059503249293332) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 2483101701) (lf 1153056760913526968) (lf 1044942876092203076) (lf 2483101701)) (node (lf 6510092317) (lf 1080953531236483100) (lf 9445669804630327558180) (lf 6510092317)) (node (lf 8523358271) (lf 7822230220953321111580) (lf 8523358271) (lf 8523358271)) (node (lf 6510338135) (lf 8265060178308352278580) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217805837) (lf 3326217) (lf 6789077433839769534472) (lf 42334217805837)) (node (lf 95119232770189) (lf 900818892459933748) (lf 9445615772429915291704) (lf 95119232770189)) (node (lf 1892567) (lf 7822203200455068467230) (lf 1892567) (lf 1892567)) (node (lf 15638241477) (lf 8855392030659290234956) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516071190675) (lf 3522881) (lf 8707655913298387664908) (lf 99516071190675)) (node (lf 16308936883) (lf 6420178589958019465240) (lf 16308936883) (lf 16308936883)) (node (lf 14027415695) (lf 116560312827956) (lf 14027415695) (lf 14027415695)) (node (lf 1067481769849749676) (lf 1130531059214909452) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1677910025) (lf 3211639) (lf 8560117993903508357140) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 7822320290746845429784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 8855337969871575646252) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507057660081) (lf 1130494776941264932) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13221666949) (lf 14093889002893308969054) (lf 1130537660848177232) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 918821190502998046) (lf 9445525690541763067942) (lf 10773348923200854310916)) (node (lf 17114325151) (lf 7896071240443822080028) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 9371810780636921724982) (lf 1843297) (lf 1843297))) (node (node (lf 9961448981879698046982) (lf 3440925) (lf 8707655911099364409352) (lf 9961448981879698046982)) (node (lf 61026184060967) (lf 954868679756505152) (lf 9076843027138708570180) (lf 61026184060967)) (node (lf 15638012101) (lf 8855256897381701435422) (lf 15638012101) (lf 15638012101)) (node (lf 16040927463) (lf 137999715434523) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822122132367603810436) (lf 3539277) (lf 9445777877827245113356) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 109961363914776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 131954281152576) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058031) (lf 1130504671069667342) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 828746454143238280) (lf 3359103) (lf 9445471638550141501462) (lf 828746454143238280)) (node (lf 12953526453) (lf 9371954879332323426328) (lf 12953526453) (lf 12953526453)) (node (lf 5704851481) (lf 6715425586424339398702) (lf 5704851481) (lf 5704851481)) (node (lf 16443662515) (lf 1153011673150554139) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1171591) (lf 70927023743073) (lf 1108015258624950299) (lf 1171591)) (node (lf 100617059360903) (lf 13422362659) (lf 8560118009296671146032) (lf 100617059360903)) (node (lf 1153027620231151792) (lf 8855392004271011168284) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 876645) (lf 9372026953419035902006) (lf 876645) (lf 876645))) (node (node (lf 401423) (lf 3211559) (lf 9445669789237164769288) (lf 401423)) (node (lf 131403384938639) (lf 1080976071694614604) (lf 9076861061328427384936) (lf 131403384938639)) (node (lf 1679437) (lf 9371864810638310735902) (lf 1679437) (lf 1679437)) (node (lf 1621357445551800392) (lf 1130500272620437512) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 84023517546408279848181778) (lf 3473755) (lf 7231916388498450808846) (lf 84023517546408279848181778)) (node (lf 31339772796967) (lf 6641611576436974796824) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353737) (lf 139652204838996) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946225) (lf 1130494775867523092) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6241361941) (lf 810731500307120152) (lf 8707908120375079010326) (lf 6241361941)) (node (lf 1564851) (lf 105563585773596) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 7896071250339426730030) (lf 1827037) (lf 1827037)) (node (lf 1103514964915290292) (lf 1153059504457252902) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204357) (lf 9372058511608756486326) (lf 1130511270958104632) (lf 1204357)) (node (lf 6509813789) (lf 774704902311346204) (lf 9445525689442251440164) (lf 6509813789)) (node (lf 499741) (lf 6715398554930970476572) (lf 499741) (lf 499741)) (node (lf 6241820701) (lf 8855256909476329340980) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476770955) (lf 3260675) (lf 9445363544462503018504) (lf 11476770955)) (node (lf 26941055082509) (lf 918828892922937388) (lf 9445777897618454413360) (lf 26941055082509)) (node (lf 125907840311429) (lf 6641602572536254922782) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315726437) (lf 9371954901322555981888) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013723795) (lf 3211577) (lf 9002677717688710758412) (lf 12013723795)) (node (lf 132503030849709) (lf 6641530511643681980440) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323533) (lf 100067235512366) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194605) (lf 738675560435449868) (lf 7584194605) (lf 7584194605))) (node (node (lf 7896026205551489900690) (lf 3260783) (lf 7231862348601457147924) (lf 7896026205551489900690)) (node (lf 135802102669463) (lf 7379517368183718068248) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 8264961094718503436332) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363565) (lf 1130500273559961622) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 4630618117) (lf 140753864818872) (lf 1071964473856475204) (lf 4630618117)) (node (lf 794689) (lf 10940039198) (lf 9445777891021384646692) (lf 794689)) (node (lf 4228243487) (lf 9371756723147742019612) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 8855392017465150701620) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093893) (lf 3522833) (lf 6493992579054663139336) (lf 112710479093893)) (node (lf 103915728511117) (lf 963869282075697204) (lf 8781713129760258621496) (lf 103915728511117)) (node (lf 5436416069) (lf 9371729702649489375262) (lf 5436416069) (lf 5436416069)) (node (lf 15906676901) (lf 9371909871923351961676) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136283283) (lf 3227973) (lf 7674674273965792755724) (lf 117110136283283)) (node (lf 1482805) (lf 7379409281792660979736) (lf 1482805) (lf 1482805)) (node (lf 16040730767) (lf 139650057355316) (lf 16040730767) (lf 16040730767)) (node (lf 69826572574823) (lf 1130534357749841932) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 204821) (lf 3309943) (lf 8560172037099036901396) (lf 204821)) (node (lf 35737953558553) (lf 9371846792941266337816) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577716439) (lf 8265060173910305767468) (lf 16577716439) (lf 16577716439)) (node (lf 141303419117745) (lf 882795697320525860) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1006706695) (lf 14093884494345342271550) (lf 1062977065811017832) (lf 1006706695)) (node (lf 125906229502117) (lf 1008893184392323102) (lf 8707745999584586399782) (lf 125906229502117)) (node (lf 70922862534705) (lf 7527172387765978988572) (lf 70922862534705) (lf 70922862534705)) (node (lf 794705) (lf 8265042165009354391606) (lf 794705) (lf 794705))) (node (node (lf 96217938911367) (lf 3359007) (lf 9445525674049088651272) (lf 96217938911367)) (node (lf 61026049777679) (lf 1080969471201927232) (lf 9445795923012080205892) (lf 61026049777679)) (node (lf 15638012041) (lf 7822284265248361283614) (lf 15638012041) (lf 15638012041)) (node (lf 16577847527) (lf 698134917183275016) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230220957885309060) (lf 3375445) (lf 6051198666989325418510) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 123155503644696) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965257) (lf 117661166649416) (lf 7583965257) (lf 7583965257)) (node (lf 17114718443) (lf 1130517865209397262) (lf 17114718443) (lf 17114718443))) (node (node (lf 101165338640520) (lf 3473791) (lf 8707655918795945803798) (lf 101165338640520)) (node (lf 516157) (lf 6420178592157042720796) (lf 516157) (lf 516157)) (node (lf 1549291054145634328) (lf 8264952088618760306734) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9224480056519836713138) (lf 1130504672680280102) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1122313) (lf 8657969217) (lf 1130537662861443182) (lf 1122313)) (node (lf 8486322024707295297670) (lf 14228414548) (lf 9445561724836340236336) (lf 8486322024707295297670)) (node (lf 614467) (lf 8855446047466539712540) (lf 614467) (lf 614467)) (node (lf 942183) (lf 8265042170506912530496) (lf 942183) (lf 942183))) (node (node (lf 3288440841) (lf 3326247) (lf 9076861008551869251592) (lf 3288440841)) (node (lf 8781505959783715651726) (lf 1008922871206674467) (lf 9445804952201567518828) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 9371900839435329765406) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 936833943771676680) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615582834835) (lf 3162467) (lf 9002803819577788989454) (lf 100615582834835)) (node (lf 30239992635415) (lf 7527055291976643887128) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150867) (lf 131956428636256) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202545) (lf 1130504671472320532) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 846763051944411276) (lf 900809545872900120) (lf 9445795897723312766998) (lf 846763051944411276)) (node (lf 1466539) (lf 117658213859356) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 7822320302841473335342) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 1130511270421233712) (lf 69826975031351) (lf 69826975031351)))))) (node (node (node (node (node (lf 155653) (lf 13798732086115580952630) (lf 1062946279485440048) (lf 155653)) (node (lf 1302559) (lf 954846689523949592) (lf 7674593222366639472676) (lf 1302559)) (node (lf 2056347) (lf 6641602571436743295004) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 8855355985369596788782) (lf 1728715) (lf 1728715))) (node (node (lf 83572078723204) (lf 141304358904033) (lf 1153055653616320539) (lf 83572078723204)) (node (lf 3154468875) (lf 16107044899) (lf 9002893910262034235440) (lf 3154468875)) (node (lf 97926090784102505085681668) (lf 98966650126366) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 8265060184905422045248) (lf 1925349) (lf 1925349))) (node (node (lf 401417) (lf 3359023) (lf 6051171644292049518604) (lf 401417)) (node (lf 3288719405) (lf 1080981569252753494) (lf 3288719405) (lf 3288719405)) (node (lf 100344237589254090412032012) (lf 9371954882630858309662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 1130533257969762312) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834823) (lf 3178857) (lf 8707745986390446866446) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 9371729699350954491928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089988771796639890) (lf 7895990184446622285868) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 70926084186193) (lf 1130531059751780372) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 1204363) (lf 17249001657) (lf 1130537659237564472) (lf 1204363)) (node (lf 794655) (lf 864776894858919964) (lf 9076680879959936892964) (lf 794655)) (node (lf 12685058205) (lf 7895990175650529263644) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 7896071253637961613364) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3482023) (lf 5534689829625983565832) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 1144008871808360492) (lf 9445804919216218685488) (lf 90673421238059478307651620)) (node (lf 1026937276964839556) (lf 8264916051025648255006) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315693637) (lf 8855392028460266979400) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801155093) (lf 3473723) (lf 6494001588452941152268) (lf 46732801155093)) (node (lf 1080969475564880044) (lf 7822122132363240767512) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8117504253868195217548) (lf 123156980039726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873069) (lf 1130500272888872972) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13745439023113) (lf 3457393) (lf 6789194534027151147028) (lf 13745439023113)) (node (lf 135802505322663) (lf 7527136356769936703512) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098995421161226388) (lf 7896071249239915102252) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419363505) (lf 1062934734277804054) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 10000343173) (lf 1711438234930479196) (lf 1153059506470518852) (lf 10000343173)) (node (lf 1400995) (lf 810734798842003486) (lf 6789194543922755797030) (lf 1400995)) (node (lf 12953575583) (lf 7896026204447548293148) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 9371954894725486215220) (lf 15101321375) (lf 15101321375))) (node (node (lf 918828891447050372) (lf 3293461) (lf 6494001586253917896712) (lf 918828891447050372)) (node (lf 8707709976289488486564) (lf 900819985864613942) (lf 9445831945212029468728) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 7896017198347805163550) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 8855446078252865290324) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235077) (lf 3162443) (lf 8560172032700990390284) (lf 117108257235077)) (node (lf 64324987412517) (lf 8855148807692109463576) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826959) (lf 131953610063926) (lf 1826959) (lf 1826959)) (node (lf 13503584177088541540398) (lf 1130484879860072462) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 204809) (lf 3375485) (lf 8707908119275567382548) (lf 204809)) (node (lf 106115288719541) (lf 9371864807339775852568) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839167561) (lf 9371900847131911159852) (lf 5839167561) (lf 5839167561)) (node (lf 9445818464106941382832) (lf 1044925283906158628) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 2617434119) (lf 9445881521099733975230) (lf 1153049058358591592) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 1144001175226966046) (lf 8707908129171172032550) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 7822338307344378200092) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942032) (lf 8265096208204882935862) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1006739465) (lf 3178789) (lf 9445561702846107680776) (lf 1006739465)) (node (lf 97318524510351) (lf 954873077803057219) (lf 9445777915210640457808) (lf 97318524510351)) (node (lf 1044949476249731208) (lf 7527172388865490616350) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1892519) (lf 1130484879457419272) (lf 1892519) (lf 1892519))) (node (node (lf 47832447000599) (lf 3211609) (lf 7231862345302922264590) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 7379472332187444281368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16174948557) (lf 117661435084876) (lf 16174948557) (lf 16174948557)) (node (lf 16040911023) (lf 1130534357884059662) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286299) (lf 702645109250031640) (lf 9445561710542689075222) (lf 1286299)) (node (lf 417835) (lf 8264852999531353325596) (lf 417835) (lf 417835)) (node (lf 761931) (lf 7822239238048180518958) (lf 761931) (lf 761931)) (node (lf 7852433461) (lf 1062940781927301158) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 548871) (lf 17114783975) (lf 1098975076504469552) (lf 548871)) (node (lf 855771350710796430) (lf 1143997876691820568) (lf 7231916400593078714404) (lf 855771350710796430)) (node (lf 4362575917) (lf 7527046286976412385308) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 8855401021365870575662) (lf 1663131) (lf 1663131))) (node (node (lf 109961364447366) (lf 17248952513) (lf 5460866824533992112136) (lf 109961364447366)) (node (lf 15772000427) (lf 17046683715) (lf 8707800048277673082928) (lf 15772000427)) (node (lf 117111747322053) (lf 112160789856286) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 8265096213702441074752) (lf 1990887) (lf 1990887))) (node (node (lf 10035389090457404407816) (lf 3375413) (lf 9445372553860781031436) (lf 10035389090457404407816)) (node (lf 7583703087) (lf 1144037461594194016) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114897932) (lf 105564659515436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 1130537656016338952) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532435) (lf 3309929) (lf 8781713106670514438158) (lf 118208171532435)) (node (lf 101717107957927) (lf 7527082313574408159256) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852433429) (lf 7527082324569524437036) (lf 7852433429) (lf 7852433429)) (node (lf 62129454063665) (lf 1130534358286712852) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1089541) (lf 16443580601) (lf 1153059505665212472) (lf 1089541)) (node (lf 6509797401) (lf 954848888547205148) (lf 8781587017975575740452) (lf 6509797401)) (node (lf 4362592311) (lf 6715425576528734748700) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 7822320306140008218676) (lf 14832738461) (lf 14832738461))) (node (node (lf 3020136461) (lf 3211529) (lf 8707529810309797806088) (lf 3020136461)) (node (lf 97318390292645) (lf 1008901984982138926) (lf 8560172056890246201400) (lf 97318390292645)) (node (lf 15503909065) (lf 6715398556030482104350) (lf 15503909065) (lf 15503909065)) (node (lf 6778560549) (lf 9371954905720602493000) (lf 6778560549) (lf 6778560549))) (node (node (lf 83418980840614172431630340) (lf 3375425) (lf 7231916387398939181068) (lf 83418980840614172431630340)) (node (lf 3691421747) (lf 9371648634557661675544) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 105565196386356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994218402152652) (lf 936833944040112140) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3825410071) (lf 3309941) (lf 9445525680646158417940) (lf 3825410071)) (node (lf 9076653869361651925142) (lf 8855301930079440338968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839151127) (lf 7527172396562072010796) (lf 5839151127) (lf 5839151127)) (node (lf 132507057856689) (lf 1130538756467507222) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 11074117765) (lf 1711431637323710524) (lf 1130533262801600592) (lf 11074117765)) (node (lf 55528894341157) (lf 900809546275553310) (lf 8707655927592038826022) (lf 55528894341157)) (node (lf 17114325175) (lf 7379562406379015110684) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 7822284278442500816950) (lf 2089183) (lf 2089183))) (node (node (lf 1171471) (lf 3326231) (lf 7231916385199915925512) (lf 1171471)) (node (lf 8707709976289488437388) (lf 918839882200645667) (lf 9076734940747651481668) (lf 8707709976289488437388)) (node (lf 7047028745) (lf 7084369466302363254814) (lf 7047028745) (lf 7047028745)) (node (lf 7986864231) (lf 9371954913417183887446) (lf 7986864231) (lf 7986864231))) (node (node (lf 117110136348821) (lf 3440973) (lf 8781587004781436207116) (lf 117110136348821)) (node (lf 64325255864341) (lf 98966247473176) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843418185) (lf 116561118134336) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 747682759824424974) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715094462613) (lf 3473789) (lf 6493992586751244533782) (lf 101715094462613)) (node (lf 12953526455) (lf 8855401009271242670104) (lf 12953526455) (lf 12953526455)) (node (lf 5839069209) (lf 8855446056262632734764) (lf 5839069209) (lf 5839069209)) (node (lf 7852679251) (lf 1130534359360454692) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 1122439) (lf 8658083953) (lf 1130534364192292972) (lf 1122439)) (node (lf 10847144907794593103878) (lf 12080930868) (lf 9445804913718660546598) (lf 10847144907794593103878)) (node (lf 869299194305118384) (lf 9371864809538799108124) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668560) (lf 8855401025763917086774) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 122889) (lf 3309861) (lf 9445615746041636225032) (lf 122889)) (node (lf 105015240155279) (lf 954875276826345539) (lf 9445831958406169002064) (lf 105015240155279)) (node (lf 13758980235) (lf 7896125284738862252062) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551800420) (lf 747682759421771784) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 47832446984199) (lf 3359067) (lf 8781388847497343172622) (lf 47832446984199)) (node (lf 9002857884217955877012) (lf 8264916047727113371672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 117661971955796) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 1153059502846640142) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286173) (lf 774702703288090648) (lf 8707800033984021921814) (lf 1286173)) (node (lf 1548459) (lf 95667980976156) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 7379562416274619760686) (lf 680011) (lf 680011)) (node (lf 16443547861) (lf 1130537658029604902) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577781943) (lf 1153018270220419099) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 711654507528044572) (lf 8781442902787499622436) (lf 8191210140077751713934)) (node (lf 499765) (lf 8855211860285916020764) (lf 499765) (lf 499765)) (node (lf 6510321693) (lf 7379517383576880857140) (lf 6510321693) (lf 6510321693))) (node (node (lf 2885804043) (lf 3162371) (lf 7231754255613330292744) (lf 2885804043)) (node (lf 1417261) (lf 810742495423397932) (lf 8707908134668730171440) (lf 1417261)) (node (lf 117111478853765) (lf 131951999451166) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 8855401031261475225664) (lf 1990819) (lf 1990819))) (node (node (lf 10134659219) (lf 3408183) (lf 7231790286609372577804) (lf 10134659219)) (node (lf 7583834161) (lf 85772107743256) (lf 7583834161) (lf 7583834161)) (node (lf 112713566560397) (lf 117659287601196) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742797) (lf 698136016963354636) (lf 7315742797) (lf 7315742797))) (node (node (lf 118209782145159) (lf 3309933) (lf 8707538824106122330132) (lf 118209782145159)) (node (lf 135802505339063) (lf 8855247886883911794712) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 9371756731943835041836) (lf 117112149942421) (lf 117112149942421)) (node (lf 111225898279995991730552880) (lf 1130493676490096662) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 4630585349) (lf 140753999134904) (lf 1130531062973005892) (lf 4630585349)) (node (lf 532505) (lf 1080949679992627228) (lf 8707908128071660404772) (lf 532505)) (node (lf 4228309039) (lf 7896017197248293535772) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 8855355988668131672116) (lf 8523620447) (lf 8523620447))) (node (node (lf 95118293049483) (lf 3162383) (lf 7674521149379438624776) (lf 95118293049483)) (node (lf 103915728511141) (lf 900818886352986164) (lf 8707800052675719594040) (lf 103915728511141)) (node (lf 1761415) (lf 7895990176750040891422) (lf 1761415) (lf 1761415)) (node (lf 15638241445) (lf 9371900864724097204300) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108257235091) (lf 3547567) (lf 9002803818478277361676) (lf 117108257235091)) (node (lf 12282388627) (lf 6641539518842936737816) (lf 12282388627) (lf 12282388627)) (node (lf 1827025) (lf 117659824472116) (lf 1827025) (lf 1827025)) (node (lf 1080994217999302828) (lf 1062934733606715404) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3825410071) (lf 3228023) (lf 8707691946493453205524) (lf 3825410071)) (node (lf 1515577) (lf 7896107267041817853976) (lf 1515577) (lf 1515577)) (node (lf 16577650899) (lf 9371846803936382615596) (lf 16577650899) (lf 16577650899)) (node (lf 141303419314385) (lf 792723704772952100) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 13221798021) (lf 14093889002893308969022) (lf 1130538760359821392) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 954852741804097566) (lf 9445561719338782097446) (lf 10773348927598900822020)) (node (lf 9371810785588483047582) (lf 8265006121918684200988) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 794719) (lf 7527172402059630149686) (lf 794719) (lf 794719))) (node (node (lf 96217938911371) (lf 3473693) (lf 8781442887394336833544) (lf 96217938911371)) (node (lf 61026184060943) (lf 963875879145463872) (lf 9445777908613570691140) (lf 61026184060943)) (node (lf 13490495625) (lf 9371765731446508404766) (lf 13490495625) (lf 13490495625)) (node (lf 16577798375) (lf 138000520839195) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230220957885309074) (lf 3178833) (lf 8781713105571002810380) (lf 7822230220957885309074)) (node (lf 93091568025196665124454420) (lf 112160387203096) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7583965261) (lf 139650862661696) (lf 7583965261) (lf 7583965261)) (node (lf 17114734831) (lf 882790748645785614) (lf 17114734831) (lf 17114734831))) (node (node (lf 84122707067016) (lf 3383707) (lf 6494001593950499291158) (lf 84122707067016)) (node (lf 12416622745) (lf 9372026936926361485336) (lf 12416622745) (lf 12416622745)) (node (lf 6510157849) (lf 7084360467899201519662) (lf 6510157849) (lf 6510157849)) (node (lf 16577880275) (lf 1153059504323035172) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11208417415) (lf 70927023743041) (lf 1108015261108060268) (lf 11208417415)) (node (lf 127005875364007) (lf 13423108168) (lf 8707691961886615994416) (lf 127005875364007)) (node (lf 1153027620231119024) (lf 8265105201110486532124) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942181) (lf 7527172407557188288576) (lf 942181) (lf 942181))) (node (node (lf 663567) (lf 3227943) (lf 8707908112678497615880) (lf 663567)) (node (lf 7010555477762724118670) (lf 1080976068271767619) (lf 9445831971600308535400) (lf 7010555477762724118670)) (node (lf 59928551710789) (lf 7896161313535881281566) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621357445551784008) (lf 1130504670667014152) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 84023517546404981246148614) (lf 3490139) (lf 7674638246268285353998) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 6715398552731947221016) (lf 31339772698647) (lf 31339772698647)) (node (lf 1080987069898653896) (lf 123159664394326) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084202601) (lf 792714901499109396) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 85837127663780156267462668) (lf 819738699561877528) (lf 9445777883324803252246) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 109961632350236) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 8265006131814288850990) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 828759098861748272) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335429) (lf 17249001717) (lf 1130517868027969592) (lf 1335429)) (node (lf 253977) (lf 783715955829489692) (lf 7674674287159932289060) (lf 253977)) (node (lf 12953559221) (lf 7084333436405832597532) (lf 12953559221) (lf 12953559221)) (node (lf 761933) (lf 9371765743541136310324) (lf 761933) (lf 761933))) (node (node (lf 13624254603) (lf 3285391) (lf 6493893499862860808200) (lf 13624254603)) (node (lf 59926672416805) (lf 954857684640227372) (lf 8781713125362212110384) (lf 59926672416805)) (node (lf 1026937276964864197) (lf 6715389548831227346974) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7852597349) (lf 9372026958916594040896) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161207443) (lf 3277113) (lf 6493992581253686394892) (lf 14161207443)) (node (lf 132504104607919) (lf 6715317487938654404632) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306960629957) (lf 105564793733166) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 1130493675819008012) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7896026202252887867526) (lf 3285391) (lf 7674584206371291693076) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 8264961083723387158552) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 8855256905078282829868) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363561) (lf 1130504671606538262) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 2483200005) (lf 2089211) (lf 1130534361507938372) (lf 2483200005)) (node (lf 303139) (lf 774708756708950046) (lf 8781713118765142343716) (lf 303139)) (node (lf 8523341871) (lf 7084369465202851627036) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 9371900851529957670964) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552835717) (lf 3358995) (lf 7674584199774221926408) (lf 112711552835717)) (node (lf 130304812916909) (lf 1080962874132160564) (lf 9003074058645175894072) (lf 130304812916909)) (node (lf 57729796874309) (lf 7084360459103108497438) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 8855446073854818779212) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321931657349) (lf 3260741) (lf 8707691942095406694412) (lf 86321931657349)) (node (lf 31339638579237) (lf 7526983234382605828120) (lf 31339638579237) (lf 31339638579237)) (node (lf 1958091) (lf 105565330604086) (lf 1958091) (lf 1958091)) (node (lf 69826572574767) (lf 1130537656284774412) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31337759285257) (lf 3342711) (lf 9076680871163843870740) (lf 31337759285257)) (node (lf 35737953542169) (lf 7822338305145354944536) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038103) (lf 8855355984270085161004) (lf 14967038103) (lf 14967038103)) (node (lf 9445818464107210014928) (lf 1130511269615927332) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1543577607) (lf 141304358953199) (lf 1130533264412213352) (lf 1543577607)) (node (lf 810742502000967812) (lf 1008895937332641822) (lf 9445615762534310641702) (lf 810742502000967812)) (node (lf 8657575993) (lf 7822320292945868685340) (lf 8657575993) (lf 8657575993)) (node (lf 1056865) (lf 8855337975369133785142) (lf 1056865) (lf 1056865))) (node (node (lf 10671480967) (lf 3408159) (lf 7231952413996934955016) (lf 10671480967)) (node (lf 91276186993368266130636814) (lf 1144019869408149568) (lf 9445804930211334963268) (lf 91276186993368266130636814)) (node (lf 128107132035269) (lf 7896071241543333707806) (lf 128107132035269) (lf 128107132035269)) (node (lf 1958119) (lf 1130480481410842632) (lf 1958119) (lf 1958119))) (node (node (lf 1237015) (lf 3424597) (lf 6051207674188580175886) (lf 1237015)) (node (lf 134702591025317) (lf 131951596797976) (lf 134702591025317) (lf 134702591025317)) (node (lf 7584096337) (lf 123158724870216) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485231) (lf 1130531059349127182) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101165338624136) (lf 3506559) (lf 9002803823975835500566) (lf 101165338624136)) (node (lf 499755) (lf 7084261378811794538524) (lf 499755) (lf 499755)) (node (lf 1549285556453179416) (lf 8855247898978539700270) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 2007157) (lf 1130511269750145062) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4899151881) (lf 8657838145) (lf 1108016358136594459) (lf 4899151881)) (node (lf 1400875) (lf 14362001475) (lf 7674728336952530599984) (lf 1400875)) (node (lf 680003) (lf 9371954881531346681884) (lf 680003) (lf 680003)) (node (lf 942187) (lf 8855337980866691924032) (lf 942187) (lf 942187))) (node (node (lf 5435924489) (lf 3375405) (lf 9445795890026731372552) (lf 5435924489)) (node (lf 8781505959783715618958) (lf 1008922875703066708) (lf 9445831973799331790956) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 8265105202209998159902) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 1130517864806744072) (lf 16175145189) (lf 16175145189))) (node (node (lf 118207768879251) (lf 3195235) (lf 9445525677347623534606) (lf 118207768879251)) (node (lf 65424633258023) (lf 7822203197156533583896) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309199059) (lf 139653010145376) (lf 16309199059) (lf 16309199059)) (node (lf 62129856716849) (lf 882786895388696596) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 990878240020267148) (lf 900803493190197272) (lf 9445804904922567524374) (lf 990878240020267148)) (node (lf 1466523) (lf 123155772080156) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 7896107279136445759534) (lf 1827027) (lf 1827027)) (node (lf 13798732086116386390102) (lf 936845489918836784) (lf 13798732086116386390102) (lf 13798732086116386390102)))))) (node (node (node (node (node (lf 286725) (lf 17114783987) (lf 1130533260654116912) (lf 286725)) (node (lf 2080563215) (lf 963853888912908312) (lf 8560036937906308562980) (lf 2080563215)) (node (lf 9224227824150015983770) (lf 6715389547731715719196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 8265096203806836424750) (lf 2056403) (lf 2056403))) (node (node (lf 900803497552822404) (lf 141304358904001) (lf 1153059509691744372) (lf 900803497552822404)) (node (lf 7181033515) (lf 16107462768) (lf 9076680886557006659632) (lf 7181033515)) (node (lf 97926681079912863791333380) (lf 100066161770526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 8855355995265201438784) (lf 1990885) (lf 1990885))) (node (node (lf 663561) (lf 3408175) (lf 6493893502061884063756) (lf 663561)) (node (lf 62125695688749) (lf 1080981565829988419) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827885064449117683724) (lf 9372026940224896368670) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 1071941932593037320) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879239) (lf 3211625) (lf 9445615749340171108366) (lf 118207768879239)) (node (lf 93696104703966975552176150) (lf 6715425574329711493144) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 8264925065921484406828) (lf 1744981) (lf 1744981)) (node (lf 70926084186161) (lf 1062934734143586324) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 1335435) (lf 16577798329) (lf 1130538758749208632) (lf 1335435)) (node (lf 6510092319) (lf 900809546141335580) (lf 9445615761434799013924) (lf 6510092319)) (node (lf 12684992669) (lf 8264925057125391384604) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 8265006135112823734324) (lf 15101304989) (lf 15101304989))) (node (node (lf 3020005387) (lf 3514795) (lf 6493920521460625080328) (lf 3020005387)) (node (lf 90673421184014633310388236) (lf 864786796906020910) (lf 9445831940813982957616) (lf 90673421184014633310388236)) (node (lf 1761481) (lf 8855211861385427648542) (lf 1761481) (lf 1761481)) (node (lf 7315693605) (lf 8265105225299742343240) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801187861) (lf 3506491) (lf 7674593209172499939340) (lf 46732801187861)) (node (lf 131954281685166) (lf 7895909108658213191704) (lf 131954281685166) (lf 131954281685166)) (node (lf 8707800064226900869260) (lf 131953073193006) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 1130504670935449612) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 31337759301653) (lf 3482023) (lf 7674638249566820237332) (lf 31337759301653)) (node (lf 135801968320663) (lf 7822284261949826400280) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 8265006130714777223212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507191877809) (lf 1130533258909286422) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11074084997) (lf 1711438234930479164) (lf 1044949473161969744) (lf 11074084997)) (node (lf 1466531) (lf 819744752982736926) (lf 7231916401692590342182) (lf 1466531)) (node (lf 17114341567) (lf 8264961085922410414108) (lf 17114341567) (lf 17114341567)) (node (lf 1827031) (lf 9372026952319524274228) (lf 1827031) (lf 1827031))) (node (node (lf 918828892453707914) (lf 3326229) (lf 8707610875103090622472) (lf 918828892453707914)) (node (lf 8707655931444491223180) (lf 918834384642531382) (lf 8560226106682844512324) (lf 8707655931444491223180)) (node (lf 7047094345) (lf 8264952079822667284510) (lf 7047094345) (lf 7047094345)) (node (lf 7449944167) (lf 9371954912317672259668) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136316053) (lf 3293515) (lf 8707745985290935238668) (lf 117110136316053)) (node (lf 64324987412501) (lf 9371657641756916432920) (lf 64324987412501) (lf 64324987412501)) (node (lf 1958031) (lf 139650191573046) (lf 1958031) (lf 1958031)) (node (lf 13503584176538450182190) (lf 1130485979371716622) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 466969) (lf 3391869) (lf 9076843000750429503508) (lf 466969)) (node (lf 101717107974297) (lf 8265096191712208519192) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839167513) (lf 8265105209906579554348) (lf 5839167513) (lf 5839167513)) (node (lf 9445818463007429755056) (lf 1130531060825522212) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 9597689991) (lf 9445881521099197104318) (lf 1153059508886437992) (lf 9597689991)) (node (lf 1368103) (lf 11544059948) (lf 9003074048749571244070) (lf 1368103)) (node (lf 141300197744817) (lf 7896125283639350624284) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709958095056) (lf 8855392018564662329398) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 122893) (lf 3195173) (lf 7674728314962298044424) (lf 122893)) (node (lf 105015240155303) (lf 1008916278633300040) (lf 9003074071839315427408) (lf 105015240155303)) (node (lf 12175328511995280900106) (lf 8265042151815214858270) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908841) (lf 1130485978969063432) (lf 1908841) (lf 1908841))) (node (node (lf 47830836371475) (lf 3277145) (lf 7674584203072756809742) (lf 47830836371475)) (node (lf 9002857885867424759972) (lf 7527046284777389129752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206729) (lf 123158993305676) (lf 15101206729) (lf 15101206729)) (node (lf 17114718383) (lf 1130537656418992142) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302683) (lf 734173610880778264) (lf 7674728322658879438870) (lf 1302683)) (node (lf 11584834534455200006170) (lf 8855148809891132719132) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761883) (lf 8264961095818015064110) (lf 761883) (lf 761883)) (node (lf 13724904574675183108148) (lf 1130533259983028262) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 155659) (lf 17114783959) (lf 1130537658700693552) (lf 155659)) (node (lf 999886538786652302) (lf 1144003925751349272) (lf 7674638258362913259556) (lf 999886538786652302)) (node (lf 532541) (lf 7822194192156302082076) (lf 532541) (lf 532541)) (node (lf 9224371956932425629850) (lf 9371909855430677545006) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 109961364447364) (lf 17248821441) (lf 5534653800828964536328) (lf 109961364447364)) (node (lf 11745452171) (lf 783720904101576748) (lf 8781587024572645507120) (lf 11745452171)) (node (lf 125907840344261) (lf 116558836432926) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 8855392024062220468288) (lf 1892515) (lf 1892515))) (node (node (lf 1204243) (lf 3391797) (lf 5534689831825006821388) (lf 1204243)) (node (lf 4362477613) (lf 1144046257687216240) (lf 4362477613) (lf 4362477613)) (node (lf 114912724082885) (lf 109962706092076) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 1130538755527983112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615985488007) (lf 3342697) (lf 9076861011850404134926) (lf 100615985488007)) (node (lf 101717107957911) (lf 7822230218754297856024) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 7822230229749414133804) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991999184944) (lf 1130537656821645332) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 872488965) (lf 17248886969) (lf 936856485035114564) (lf 872488965)) (node (lf 532509) (lf 963856087936163868) (lf 9002947946860493013028) (lf 532509)) (node (lf 4362592303) (lf 7084360458003596869660) (lf 4362592303) (lf 4362592303)) (node (lf 1008927826794610844) (lf 8855337974269622157364) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 5167620109) (lf 3260681) (lf 9445399573259522048008) (lf 5167620109)) (node (lf 97318390292621) (lf 1080959575597277230) (lf 8707746009480191049784) (lf 97318390292621)) (node (lf 14430052487) (lf 7084333437505344225310) (lf 14430052487) (lf 14430052487)) (node (lf 15906709733) (lf 9372026963314640552008) (lf 15906709733) (lf 15906709733))) (node (node (lf 83418980840616371656237060) (lf 3408193) (lf 7674638245168773726220) (lf 83418980840616371656237060)) (node (lf 12282405043) (lf 86871619387416) (lf 12282405043) (lf 12282405043)) (node (lf 1712331) (lf 109963242962996) (lf 1712331) (lf 1712331)) (node (lf 1080994218402152620) (lf 1130517865075179532) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 204823) (lf 3342709) (lf 7231952420594004721684) (lf 204823)) (node (lf 9076626847213796245654) (lf 9371810764144247308312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376054807) (lf 7896107278036934131756) (lf 6376054807) (lf 6376054807)) (node (lf 141303419347153) (lf 1153006726825377814) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 13221601413) (lf 2089087) (lf 1071971070926241872) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 900806791725080606) (lf 8781442903887011250214) (lf 10773132750418740527108)) (node (lf 12819226783) (lf 7527136358968959959068) (lf 12819226783) (lf 12819226783)) (node (lf 1826975) (lf 8265006136212335362102) (lf 1826975) (lf 1826975))) (node (node (lf 2080497671) (lf 3375389) (lf 7674638242969750470664) (lf 2080497671)) (node (lf 1433647) (lf 918839888039215168) (lf 9445669822222513602628) (lf 1433647)) (node (lf 12101532530700077006856) (lf 7822239229252087496734) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449927719) (lf 9372026971011221946454) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136283269) (lf 3457357) (lf 9445669791436188024844) (lf 117110136283269)) (node (lf 64324987297813) (lf 100065759117336) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 117660629778496) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735783) (lf 1130494775464869902) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715094462601) (lf 3506557) (lf 7674584207470803320854) (lf 101715094462601)) (node (lf 12416639129) (lf 9371909843336049639448) (lf 12416639129) (lf 12416639129)) (node (lf 6510256201) (lf 9371954890327439704108) (lf 6510256201) (lf 6510256201)) (node (lf 16577896691) (lf 1130537657895387172) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134610055) (lf 8658083937) (lf 1099008061853302892) (lf 10134610055)) (node (lf 10847144912192639614982) (lf 12215148598) (lf 7231952435987167510576) (lf 10847144912192639614982)) (node (lf 9445602264933595545776) (lf 7896161312436369653788) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589652176) (lf 8855446061760190873654) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 3288457225) (lf 3326245) (lf 8560226073697495678984) (lf 3288457225)) (node (lf 131403519221903) (lf 963882476215304259) (lf 8781713156148537688168) (lf 131403519221903)) (node (lf 1925323) (lf 8265060166213724373022) (lf 1925323) (lf 1925323)) (node (lf 13282160193960349040712) (lf 1130494775062216712) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 84022336846697872777953286) (lf 3391835) (lf 9076536752677232869390) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 8855211858086892765208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178579145) (lf 123159530176596) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202605) (lf 1130485979774369812) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1946329101) (lf 783715955561054232) (lf 9002947939163911618582) (lf 1946329101)) (node (lf 1548443) (lf 98966515908636) (lf 1548443) (lf 1548443)) (node (lf 614427) (lf 7527136368864564609070) (lf 614427) (lf 614427)) (node (lf 16443547829) (lf 1130538757541249062) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1106053) (lf 16577650871) (lf 1153018272033013808) (lf 1106053)) (node (lf 253981) (lf 10940022812) (lf 9002803831672416895012) (lf 253981)) (node (lf 4094009373) (lf 9371720694350722990108) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 7822239241346715402292) (lf 6241820749) (lf 6241820749))) (node (node (lf 5033287691) (lf 3187075) (lf 7674476113383164837896) (lf 5033287691)) (node (lf 24741897609229) (lf 864785690951942188) (lf 8781695110963702595632) (lf 24741897609229)) (node (lf 125908377247941) (lf 139648580960286) (lf 125908377247941) (lf 125908377247941)) (node (lf 1089999768121016482) (lf 9371909865326282195008) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 12013707411) (lf 3424567) (lf 7674512144379207122956) (lf 12013707411)) (node (lf 11216124835161333678124) (lf 6346382606463792283672) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130306155323589) (lf 123156845821996) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194661) (lf 698139315498287116) (lf 7584194661) (lf 7584194661))) (node (node (lf 6715326495144419672198) (lf 3162479) (lf 9445408587055846572052) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 9371756720948718764056) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319253) (lf 7379517379178834346028) (lf 134704470319253) (lf 134704470319253)) (node (lf 111225898279994892218925104) (lf 1130494776001740822) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 1409392645) (lf 135256306679992) (lf 1062957274601717828) (lf 1409392645)) (node (lf 794649) (lf 1144003926019784732) (lf 8781695104366632828964) (lf 794649)) (node (lf 4228309023) (lf 8264952078723155656732) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 9371864822732938641460) (lf 6510338079) (lf 6510338079))) (node (node (lf 112710479093899) (lf 3260687) (lf 8707538817509052563464) (lf 112710479093899)) (node (lf 97318390243469) (lf 918833285130903604) (lf 9002947957855609290808) (lf 97318390243469)) (node (lf 126458200129670) (lf 8264925058224903012382) (lf 126458200129670) (lf 126458200129670)) (node (lf 16443613413) (lf 8265105227498765598796) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339626131) (lf 3178821) (lf 9445525676248111906828) (lf 99516339626131)) (node (lf 16308953267) (lf 6715326495137909162008) (lf 16308953267) (lf 16308953267)) (node (lf 1958097) (lf 123157382692916) (lf 1958097) (lf 1958097)) (node (lf 1957999) (lf 1130533258238197772) (lf 1957999) (lf 1957999))) (node (node (lf 1677893641) (lf 3252619) (lf 9445561709443177447444) (lf 1677893641)) (node (lf 35737953558581) (lf 8265042148516679974936) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134423) (lf 7822338316140471222316) (lf 14430134423) (lf 14430134423)) (node (lf 141303419314353) (lf 1130500274499485732) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 7231862348606289805445) (lf 14093889002893308837950) (lf 1153035862406725659) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 954849988058832926) (lf 7674728331454972461094) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 8855301932278463594524) (lf 1581121) (lf 1581121)) (node (lf 8657838173) (lf 7822320307239519846454) (lf 8657838173) (lf 8657838173))) (node (node (lf 10671480971) (lf 3490077) (lf 9002803816279254106120) (lf 10671480971)) (node (lf 25841409253391) (lf 1008911880586788928) (lf 9003074065242245660740) (lf 25841409253391)) (node (lf 15638077641) (lf 7379562407478526738462) (lf 15638077641) (lf 15638077641)) (node (lf 1908967) (lf 138004682096667) (lf 1908967) (lf 1908967))) (node (node (lf 7822230218758660702340) (lf 3244369) (lf 9076861010750892507148) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 116558433779736) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 112163608428616) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 1130511268139532302) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 101165338640532) (lf 3408255) (lf 6789194535126662774806) (lf 101165338640532)) (node (lf 12953526425) (lf 86871887822876) (lf 12953526425) (lf 12953526425)) (node (lf 1549291054145634376) (lf 7527082325669036064814) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16577880243) (lf 792724804284579878) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1237127) (lf 70927023611969) (lf 1130538762238869612) (lf 1237127)) (node (lf 1035923583015338118) (lf 13422362691) (lf 8781478938181588418608) (lf 1035923583015338118)) (node (lf 1153027620096901296) (lf 8855401011470265925660) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 827459) (lf 7822320312737077985344) (lf 827459) (lf 827459))) (node (node (lf 5436219407) (lf 3260711) (lf 9445777875628221857800) (lf 5436219407)) (node (lf 8781505959783715651750) (lf 1144026463994478659) (lf 9445840978799563292776) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 8265096195010743402526) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 882790748243132424) (lf 16175145191) (lf 16175145191))) (node (node (lf 84023517546408279848181766) (lf 3318163) (lf 8560081961807954444302) (lf 84023517546408279848181766)) (node (lf 65424767508519) (lf 7084333434206809341976) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 131955757547606) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 792718756500865044) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 103914386137229) (lf 864780748853870616) (lf 9003074039953478221846) (lf 103914386137229)) (node (lf 1564827) (lf 112160655638556) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 8855301942174068244526) (lf 1810635) (lf 1810635)) (node (lf 69826975260759) (lf 1130504673351368752) (lf 69826975260759) (lf 69826975260759))))) (node (node (node (node (lf 1138823) (lf 16577896681) (lf 1130531062167699512) (lf 1138823)) (node (lf 4362330137) (lf 810733699330375708) (lf 9445561718239270469668) (lf 4362330137)) (node (lf 12953559213) (lf 7379481341585722294300) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 7379562419573154644020) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476787339) (lf 3293443) (lf 7674485120582419595272) (lf 11476787339)) (node (lf 59926672416781) (lf 963864884029186092) (lf 9003074054247129382960) (lf 59926672416781)) (node (lf 954875284611965060) (lf 7084324430306089467934) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047258181) (lf 8265060189303468556360) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 3309881) (lf 7231862344203410636812) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 7084252369413516525592) (lf 132504104607917) (lf 132504104607917)) (node (lf 121509793800333) (lf 109962840309806) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 747682759690207244) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026205551489900678) (lf 3342703) (lf 8560027921910960783380) (lf 7896026205551489900678)) (node (lf 135801968418983) (lf 8855256894083166552088) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364932) (lf 7379562415175108132908) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192074449) (lf 1130511268676403222) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4630683653) (lf 2056435) (lf 1130537660042870852) (lf 4630683653)) (node (lf 319523) (lf 774706001822973982) (lf 9076861023945032040484) (lf 319523)) (node (lf 8523341855) (lf 7379517370382741323804) (lf 8523341855) (lf 8523341855)) (node (lf 15101321431) (lf 8265105214304626065460) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552966797) (lf 3178773) (lf 8707601867903835865096) (lf 112711552966797)) (node (lf 130304007577741) (lf 1144013269854871604) (lf 9076861034940148318264) (lf 130304007577741)) (node (lf 44535120437257) (lf 7379508364282998194206) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 9371954907919625748556) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339658901) (lf 3293509) (lf 9002839847275296391180) (lf 99516339658901)) (node (lf 31339638579221) (lf 7822131139562495524888) (lf 31339638579221) (lf 31339638579221)) (node (lf 1663119) (lf 109963377180726) (lf 1663119) (lf 1663119)) (node (lf 69826438324271) (lf 1130538755796418572) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1677893641) (lf 3449251) (lf 9445615752638705991700) (lf 1677893641)) (node (lf 1405154423445291032) (lf 7896125281440327368728) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16577650839) (lf 9371864818334892130348) (lf 16577650839) (lf 16577650839)) (node (lf 9445818464107210014896) (lf 936838887815544859) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 2617319431) (lf 141304358887615) (lf 1130534363923857512) (lf 2617319431)) (node (lf 1026919682631049378) (lf 1080953531370700830) (lf 8707800042780114944038) (lf 1026919682631049378)) (node (lf 8657575985) (lf 8265042150715703230492) (lf 8657575985) (lf 8657575985)) (node (lf 8657838161) (lf 9371846809433940754486) (lf 8657838161) (lf 8657838161))) (node (node (lf 11745222791) (lf 3440927) (lf 7674674271766769500168) (lf 11745222791)) (node (lf 91277957943850287122169894) (lf 1144019866924638272) (lf 9445831951809099235396) (lf 91277957943850287122169894)) (node (lf 114912455598217) (lf 8265006123018195828766) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 698136016694919176) (lf 16040911015) (lf 16040911015))) (node (node (lf 17044108140563) (lf 3408215) (lf 6125057700878335901710) (lf 17044108140563)) (node (lf 134702591025301) (lf 139648178307096) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716473473078755400) (lf 131954818023496) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040943791) (lf 1062934733740933134) (lf 16040943791) (lf 16040943791))) (node (node (lf 237595) (lf 3539327) (lf 9076590800270807924758) (lf 237595)) (node (lf 499739) (lf 7526983236581629083676) (lf 499739) (lf 499739)) (node (lf 1549291054145536024) (lf 9371756733043346669614) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 7852679253) (lf 936839992360697894) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 9740205143286557491204) (lf 17249067249) (lf 1130538762373087342) (lf 9740205143286557491204)) (node (lf 3154485291) (lf 15033172003) (lf 8560172052492199690288) (lf 3154485291)) (node (lf 1613893) (lf 9372026939125384740892) (lf 1613893) (lf 1613893)) (node (lf 942115) (lf 9371846814931498893376) (lf 942115) (lf 942115))) (node (node (lf 401421) (lf 3391789) (lf 9445804897225986129928) (lf 401421)) (node (lf 8781505959233624260750) (lf 1080980469741125716) (lf 9445840980998586548332) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 8855401012569777553438) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 1044920334828765192) (lf 15638241481) (lf 15638241481))) (node (node (lf 87421443301511) (lf 3260771) (lf 7674674275065304383502) (lf 87421443301511)) (node (lf 34638307581975) (lf 7895990173451506008088) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 139654083887216) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186217) (lf 1130511268542185492) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 990895282651873428) (lf 918823944382414872) (lf 9445831926520331796502) (lf 990895282651873428)) (node (lf 2056371) (lf 131951865233436) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 8265042160611307880494) (lf 1827019) (lf 1827019)) (node (lf 13798732086116386390070) (lf 1130517867491098672) (lf 13798732086116386390070) (lf 13798732086116386390070)))))) (node (node (node (node (node (lf 548869) (lf 16577880279) (lf 1071953478740197424) (lf 548869)) (node (lf 86441664369572064459407374) (lf 1080953530968047640) (lf 8707610890496253411364) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 7084324429206577840156) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 9371900848231422787630) (lf 1728667) (lf 1728667))) (node (node (lf 109960357789828) (lf 141304358772929) (lf 1153059509825962102) (lf 109960357789828)) (node (lf 11745468587) (lf 16107044931) (lf 9445615768031868780592) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 105563719991326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 9371864829330008408128) (lf 1876131) (lf 1876131))) (node (node (lf 5436219401) (lf 3457327) (lf 7674485122781442850828) (lf 5436219401)) (node (lf 4362477615) (lf 1144031961552699459) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947084) (lf 95669054717996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1130534357481406472) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782161559) (lf 3228009) (lf 9445669792535699652622) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 7084360455804573614104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852433477) (lf 8855220876281263800364) (lf 7852433477) (lf 7852433477)) (node (lf 62129722499121) (lf 1130533258775068692) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1335443) (lf 17248985321) (lf 1153022668266995739) (lf 1335443)) (node (lf 237593) (lf 900805692213452828) (lf 8560226089090658467876) (lf 237593)) (node (lf 864795044384964764) (lf 8855220867485170778140) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14832804045) (lf 8855301945472603127860) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740957888523) (lf 3547567) (lf 6789068426640514777096) (lf 24740957888523)) (node (lf 90673421238059478307651596) (lf 864786790463569966) (lf 9445840948013237714992) (lf 90673421238059478307651596)) (node (lf 1892553) (lf 9371720695450234617886) (lf 1892553) (lf 1892553)) (node (lf 7852564549) (lf 8855401035659521736776) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980732527781374738436) (lf 3522875) (lf 8707610877302113878028) (lf 83418980732527781374738436)) (node (lf 131954281685164) (lf 8264843990133075312664) (lf 131954281685164) (lf 131954281685164)) (node (lf 8707854109071898132620) (lf 139649654702126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 882790748511567884) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1677910037) (lf 3195253) (lf 8560081965106489327636) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 7896071238244798824472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 8855301941074556616748) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419347177) (lf 1130534358420930582) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 13221568645) (lf 1711438234930348092) (lf 1130531063778312272) (lf 13221568645)) (node (lf 1351717) (lf 864780749256523806) (lf 7674638259462424887334) (lf 1351717)) (node (lf 12819292335) (lf 8855256896282189807644) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 7379562420672666271798) (lf 17114587351) (lf 17114587351))) (node (node (lf 7527046286980775231620) (lf 3162391) (lf 9445480638052814864392) (lf 7527046286980775231620)) (node (lf 8707709976289488486540) (lf 1080963977066709046) (lf 8707800059272789360708) (lf 8707709976289488486540)) (node (lf 5436416009) (lf 8855247890182446678046) (lf 5436416009) (lf 5436416009)) (node (lf 7986815079) (lf 9372026969911710318676) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339626117) (lf 3375437) (lf 8560226075896518934540) (lf 99516339626117)) (node (lf 31339638464533) (lf 94568200896536) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065159822) (lf 109964048269376) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203907735787) (lf 738675560569667598) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3825410057) (lf 3416479) (lf 9445777882225291624468) (lf 3825410057)) (node (lf 12416639157) (lf 8855392002071987912728) (lf 12416639157) (lf 12416639157)) (node (lf 6510272585) (lf 8855401020266358947884) (lf 6510272585) (lf 6510272585)) (node (lf 1990771) (lf 1062939682415673380) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10134560903) (lf 9408965512754617893054) (lf 1071986461069115419) (lf 10134560903)) (node (lf 10846928735012479320070) (lf 11678277678) (lf 9076861025044543668262) (lf 10846928735012479320070)) (node (lf 141300197728433) (lf 8265060165114212745244) (lf 141300197728433) (lf 141300197728433)) (node (lf 140752589668572) (lf 9371900852629469298742) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 3288457229) (lf 3227941) (lf 8560172030501967134728) (lf 3288457229)) (node (lf 97318524477583) (lf 1080973869248479299) (lf 9076861048134287851600) (lf 97318524477583)) (node (lf 1679563) (lf 9371846796239801221150) (lf 1679563) (lf 1679563)) (node (lf 62129454243913) (lf 738675560167014408) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 47830836371463) (lf 3293529) (lf 8560027918612425900046) (lf 47830836371463)) (node (lf 9002857885867424759956) (lf 7822194189957278826520) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174948553) (lf 131955086458956) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762366017710) (lf 1130538755930636302) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269907) (lf 711652308504789016) (lf 8707745990788493377558) (lf 1269907)) (node (lf 1564861) (lf 9371657643955939688476) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 8855256906177794457646) (lf 778315) (lf 778315)) (node (lf 16443662549) (lf 1071947981182058534) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 286739) (lf 17114783927) (lf 1107982275759226928) (lf 286739)) (node (lf 999903581552459926) (lf 1143997876692082712) (lf 8560081973902582349860) (lf 999903581552459926)) (node (lf 4094074925) (lf 7895981168451274506268) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 8855446057362144362542) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 141303419248833) (lf 6493884492663606050824) (lf 1138699)) (node (lf 15772016811) (lf 783720897659125804) (lf 9076734929752535203888) (lf 15772016811)) (node (lf 112713432342661) (lf 117658348077086) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 9371900858127027437632) (lf 1990891) (lf 1990891))) (node (node (lf 1543675923) (lf 3424565) (lf 6051198665889813790732) (lf 1543675923)) (node (lf 62126769446957) (lf 1144046255204073539) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082829) (lf 112161729380396) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1153006725885853704) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532423) (lf 3195245) (lf 9445804900524521013262) (lf 118208171532423)) (node (lf 135802102669491) (lf 7896017195049270280216) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726246480931749908) (lf 8264952087519248678956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111225344864161882050265136) (lf 1130538756333289492) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1409359877) (lf 140753999134952) (lf 1130517868833275972) (lf 1409359877)) (node (lf 794653) (lf 1008895937198424092) (lf 9076734923155465437220) (lf 794653)) (node (lf 4362592287) (lf 7527082315773431414812) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 7822338320538517733428) (lf 1826911) (lf 1826911))) (node (node (lf 5167751181) (lf 3293449) (lf 6493929528659879837704) (lf 5167751181)) (node (lf 130304007577771) (lf 864790088998453300) (lf 9002893914660080746552) (lf 130304007577771)) (node (lf 15503794311) (lf 7527055295275178770462) (lf 15503794311) (lf 15503794311)) (node (lf 16443580645) (lf 8265096220299510841420) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657363) (lf 3473729) (lf 8560081960708442816524) (lf 86321931657363)) (node (lf 12148170899) (lf 6346391613663047041048) (lf 12148170899) (lf 12148170899)) (node (lf 16040730827) (lf 112162266251316) (lf 16040730827) (lf 16040730827)) (node (lf 1080994218401956012) (lf 1044920335097200652) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 31337759301641) (lf 3162487) (lf 7674674278363839266836) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 7527172385566955733016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986667543) (lf 8265042159511796252716) (lf 7986667543) (lf 7986667543)) (node (lf 141303419347121) (lf 1153059503383511062) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 11074183301) (lf 70927023792239) (lf 1130534362313244752) (lf 11074183301)) (node (lf 10773348927599370608674) (lf 918823944785068062) (lf 9076590809066900946982) (lf 10773348927599370608674)) (node (lf 17114325167) (lf 7822284264148849655836) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 8855301946572114755638) (lf 17114587295) (lf 17114587295))) (node (node (lf 3154370575) (lf 3391773) (lf 8560081958509419560968) (lf 3154370575)) (node (lf 26941189316623) (lf 918839882200670272) (lf 8707908145663846449220) (lf 26941189316623)) (node (lf 14027399365) (lf 8264961087021922041886) (lf 14027399365) (lf 14027399365)) (node (lf 7986798631) (lf 9372026976508780085344) (lf 7986798631) (lf 7986798631))) (node (node (lf 6641530511650192507012) (lf 3490125) (lf 8707908114877520871436) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 105563317338136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 123158187999296) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 792718756098211854) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715094446217) (lf 3539325) (lf 8707601875600417259542) (lf 101715094446217)) (node (lf 106115288703129) (lf 8855446045267516456984) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510256153) (lf 9372026947921477763116) (lf 6510256153) (lf 6510256153)) (node (lf 16443662547) (lf 1130538757407031332) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11208351879) (lf 8658083905) (lf 1130537662727225452) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 12886237248) (lf 7674674293757002055728) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 8265096193911231774748) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 9371954895824997842998) (lf 843877) (lf 843877))) (node (node (lf 5435940873) (lf 3162407) (lf 8707800026287440527368) (lf 5435940873)) (node (lf 131403384971407) (lf 1008918477656555596) (lf 9003074085033454960744) (lf 131403384971407)) (node (lf 1663115) (lf 8855355976573503766558) (lf 1663115) (lf 1663115)) (node (lf 1621353597059760200) (lf 792718755695558664) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84023517438318590189256710) (lf 3440987) (lf 6494001589552452780046) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 9371720692151699734552) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 131955623329876) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 1130493676355878932) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 4093878293) (lf 810737553325326360) (lf 9445669796933746163734) (lf 4093878293)) (node (lf 2056381) (lf 100066027552796) (lf 2056381) (lf 2056381)) (node (lf 12765570287955020955674) (lf 7822284274044454305838) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 16443416757) (lf 1153012772662198299) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1138821) (lf 140204310421687) (lf 1153059505128341552) (lf 1138821)) (node (lf 4362330141) (lf 774708756574732316) (lf 9076590807967389319204) (lf 4362330141)) (node (lf 499757) (lf 6641611578635998052380) (lf 499757) (lf 499757)) (node (lf 761941) (lf 8264961099116549947444) (lf 761941) (lf 761941))) (node (node (lf 9597722763) (lf 3195139) (lf 8707493781512778776584) (lf 9597722763)) (node (lf 59926403964965) (lf 900814494413422636) (lf 9076843016143592292400) (lf 59926403964965)) (node (lf 117111747289221) (lf 6420241643651337650206) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 8855446067257749012544) (lf 1876069) (lf 1876069))) (node (node (lf 14161191059) (lf 3178809) (lf 8559955859918876213260) (lf 14161191059)) (node (lf 106114751783085) (lf 6420169582758764707864) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 131952938975276) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 1130484879725854732) (lf 7584194637) (lf 7584194637))) (node (node (lf 7895918115861830975622) (lf 3244399) (lf 6493992585651732906004) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 7084369463003828371480) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 7822239236948668891180) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107241) (lf 792718756635082774) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483134469) (lf 140753999036600) (lf 1130533261996294212) (lf 2483134469)) (node (lf 6510092313) (lf 1144000075715338268) (lf 9076843009546522525732) (lf 6510092313)) (node (lf 8523341879) (lf 8855247889082935050268) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 8265096207105371308084) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049477) (lf 3457297) (lf 9445408580458776805384) (lf 95118293049477)) (node (lf 130304007577765) (lf 954862087988478004) (lf 9445669815625443835960) (lf 130304007577765)) (node (lf 1646665) (lf 8855220868584682405918) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 8855401037858544992332) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108525670547) (lf 3195205) (lf 7231952416195958210572) (lf 117108525670547)) (node (lf 8929043885775664726162) (lf 7084261376612771282968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712271) (lf 131953475846196) (lf 1712271) (lf 1712271)) (node (lf 69826572574827) (lf 1071941932861472780) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3825410069) (lf 3277175) (lf 7674728321559367811092) (lf 3825410069)) (node (lf 31339772813337) (lf 8855337958876459368472) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164759) (lf 7896125292435443646508) (lf 135804116164759) (lf 135804116164759)) (node (lf 132506789224625) (lf 1130504672546062372) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1105927) (lf 14093889002892771967038) (lf 1153059507275825232) (lf 1105927)) (node (lf 99517413499013) (lf 963857187447791646) (lf 8560172046994641551398) (lf 99517413499013)) (node (lf 4362543153) (lf 9371810766343270563868) (lf 4362543153) (lf 4362543153)) (node (lf 8657838161) (lf 7896107283534492270646) (lf 8657838161) (lf 8657838161))) (node (node (lf 11745222795) (lf 3522845) (lf 9076590792574226530312) (lf 11745222795)) (node (lf 61026049810471) (lf 1080969474624847936) (lf 9076861041537218084932) (lf 61026049810471)) (node (lf 14027399305) (lf 7527136360068471586846) (lf 14027399305) (lf 14027399305)) (node (lf 15638257831) (lf 138005219033115) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230220957683957892) (lf 3293521) (lf 9445795892225754628108) (lf 7822230220957683957892)) (node (lf 134702322573477) (lf 117657945423896) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223433) (lf 116561655005256) (lf 6510223433) (lf 6510223433)) (node (lf 16175194287) (lf 936833944174329870) (lf 16175194287) (lf 16175194287))) (node (node (lf 828746454143238280) (lf 3441023) (lf 7231916392896497319958) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 6346391615862070296604) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12691792315561036808216) (lf 7822230230848925761582) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16309182643) (lf 1130500274633703462) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1368199) (lf 8657969249) (lf 1153059509154873452) (lf 1368199)) (node (lf 1035927981061849222) (lf 13691543628) (lf 9076626843361478115376) (lf 1035927981061849222)) (node (lf 565315) (lf 9371909845535072895004) (lf 565315) (lf 565315)) (node (lf 827427) (lf 7896107289032050409536) (lf 827427) (lf 827427))) (node (node (lf 106505) (lf 3309863) (lf 9003074032256896827400) (lf 106505)) (node (lf 8781442908838841073806) (lf 963886874261880899) (lf 9076870070726705397868) (lf 8781442908838841073806)) (node (lf 59928551710733) (lf 8855392005370522796062) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789404873) (lf 1130511267736879112) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 87421443301523) (lf 3514795) (lf 8707655914397899292686) (lf 87421443301523)) (node (lf 65424767508503) (lf 7379481339386699038744) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 139652339056726) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 1130500273425743892) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 121506572181645) (lf 864774695835664408) (lf 9076861016248450646038) (lf 121506572181645)) (node (lf 2056383) (lf 116558702215196) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 9371810776238875213870) (lf 2056413) (lf 2056413)) (node (lf 69826975260727) (lf 882802294390292528) (lf 69826975260727) (lf 69826975260727))))) (node (node (node (node (lf 1204359) (lf 16577896633) (lf 1130533261190987832) (lf 1204359)) (node (lf 6509813785) (lf 819740898585133084) (lf 7674728330355460833316) (lf 6509813785)) (node (lf 12953559197) (lf 7527055294175667142684) (lf 12953559197) (lf 12953559197)) (node (lf 761885) (lf 7527136372163099492404) (lf 761885) (lf 761885))) (node (node (lf 13624270987) (lf 3318163) (lf 8707502788712033533960) (lf 13624270987)) (node (lf 59926403915789) (lf 1080958479508570156) (lf 9076861030542101807152) (lf 59926403915789)) (node (lf 1026932878649892996) (lf 7527046288075924013086) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258149) (lf 8855355999663247949896) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 3359035) (lf 7674584201973245181964) (lf 1220629)) (node (lf 105564995961004) (lf 7379400274593406222360) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886822541) (lf 112161863598126) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 1130494775330652172) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551422750854) (lf 3375473) (lf 7231871355800711905300) (lf 7896026205551422750854)) (node (lf 135801968418967) (lf 9371765728147973521432) (lf 135801968418967) (lf 135801968418967)) (node (lf 990909030104334484) (lf 7527136367765052981292) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074417) (lf 1130517865746268182) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4630814725) (lf 2056427) (lf 1130538759554515012) (lf 4630814725)) (node (lf 1351843) (lf 783715955963707422) (lf 9445795905419894161444) (lf 1351843)) (node (lf 12953575607) (lf 7527091322972686172188) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 8855401024664405458996) (lf 1843423) (lf 1843423))) (node (node (lf 774704907278172292) (lf 3195157) (lf 9002749773083725561864) (lf 774704907278172292)) (node (lf 130303739076749) (lf 864791188510081078) (lf 9445795916415010439224) (lf 130303739076749)) (node (lf 7047028805) (lf 7527082316872943042590) (lf 7047028805) (lf 7047028805)) (node (lf 15369543845) (lf 9372026965513663807564) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525703317) (lf 3342661) (lf 9445561705045130936332) (lf 117108525703317)) (node (lf 64325255864371) (lf 7895918115857467949080) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040681615) (lf 112162400469046) (lf 16040681615) (lf 16040681615)) (node (lf 13503584177088541573222) (lf 1153059502712422412) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3825410069) (lf 3187075) (lf 8560226080294565445652) (lf 3825410069)) (node (lf 1405158271937331224) (lf 8265060162915189489688) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1108007568553951382) (lf 8265096202707324796972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8892402629997261095088) (lf 936838892849070116) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1543626759) (lf 9445881521099734106334) (lf 1130537662458789992) (lf 1543626759)) (node (lf 1026915284114751620) (lf 1080950779504255006) (lf 9002947947960004640806) (lf 1026915284114751620)) (node (lf 96718788228421268288241712) (lf 8855337961075482624028) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 141302345490641) (lf 8265060179407863906358) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11745353871) (lf 3473695) (lf 8707691939896383438856) (lf 11745353871)) (node (lf 91277957943850287122169870) (lf 918844286085726280) (lf 9445840959008353992772) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 8855301933377975222302) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023655) (lf 1130481580922486792) (lf 2023655) (lf 2023655))) (node (node (lf 30238650343447) (lf 3424599) (lf 6493992582353198022670) (lf 30238650343447)) (node (lf 103915996881045) (lf 6420241640352802766872) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 139651399532616) (lf 14027432137) (lf 14027432137)) (node (lf 17114718439) (lf 1130533258372415502) (lf 17114718439) (lf 17114718439))) (node (node (lf 253979) (lf 109962102112323) (lf 9445525681745670045718) (lf 253979)) (node (lf 516147) (lf 7822131141761518780444) (lf 516147) (lf 516147)) (node (lf 1549291054011318296) (lf 7084369475098456277038) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 7852679221) (lf 1130517866820010022) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 110511187370119) (lf 17249067233) (lf 1153059509289091182) (lf 110511187370119)) (node (lf 3020251147) (lf 15033720928) (lf 8707746005082144538672) (lf 3020251147)) (node (lf 46734412161093) (lf 94568603549726) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 7822338327135587500096) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 663565) (lf 3457325) (lf 9445831918823750402056) (lf 663565)) (node (lf 1450033) (lf 1080980466318344259) (lf 9445831974898843418734) (lf 1450033)) (node (lf 59928551661581) (lf 9371909846634584522782) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 1130531058946473992) (lf 16175145161) (lf 16175145161))) (node (node (lf 100615985504407) (lf 3309923) (lf 9445561706144642564110) (lf 100615985504407)) (node (lf 65424633159703) (lf 8264925054926368129048) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 7084333445201925619756) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 936833944576983060) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 990895282651873420) (lf 918817891968114712) (lf 6494001601647080685604) (lf 990895282651873420)) (node (lf 1400987) (lf 139648446742556) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 7896125293534955274286) (lf 2056415) (lf 2056415)) (node (lf 13798732086116386258998) (lf 1044931880975925296) (lf 13798732086116386258998) (lf 13798732086116386258998)))))))
set_option maxRecDepth 524288 in
private def p39802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9aa4bc113032d525634086830ecd524e446866aa9231adc28f8732a91f1934108548d84462cc298bd31705bd51fe494898c91fb51fc47e548b8f4620e2128c23b006e0a7c128546582260552a2fd45f28ca441c07e9172a913025c07054878c8a1832a42c0970185520e04b8028a9034d0420287d5066d51fe4e389d4a677079499d860ca8e304dca38547da8fa2f3c1118b42a8fb086c11a8d00a8f70904a3cc6e104f14ff69fe8227165208545a14b278c42188c251420f8c9a083a336d3f9164d19ae33685f10cd551de3129410a8eb2774493c3e51266249aa39c38313ae24564de8914964f51cc5938215168151ce10d822717c551c63149300a8df51bca38823904462cdaa38d46f168208845d4546f843608d41198cdca6fb11349be41ff83c607fa42ec85d28db11043b3415982b251ae11c8235045e2c72a34c6430cc9519ea338233044208b45885467a8ce2c7410a8b36a8cf086c1138bdaa8cb03c4072912ca8c7025c060546183d2078c06049a79382269aa2fc0f301fe0424882545d84860a24014545b86ea09b2a2cc44108d5515e0108694a8ab01442d0545385da0c92a28c8e91353266c4d4544f865a1012a26c2410dba1a52a25c6dd00d209d2a24c9c1115524264da8908a88f1bb4a22c26b288725e44c1495792ea255aa20d023068e3e32a1fc9c912b726f44ad543d808e1282a1dc695107a1f4c306543997e608bc6ad543780a21282a1acc79042a3402a19c9bf112550c611d936104a950be216845ea85b1034422542b8c22210aa14c4770909509e01b803f222550962fc860b0a45508e1ba8d3ca84308ec128541f845a089c5d5541d80ce0212a0dc0f7020a040c8965419882621123e7c83d0f9d505e23b869d09761212a0ac1b90b122f12a09c4e70a45504631f86648f9f1f3c306540f868e1a7c01d8252a81b1a7425f86eea8170ef4a04c8ef137e245aa03c287013a0382064c64f08a22192062c0c5002e032298ec44926395016313848b0a45500620b871d1091178e0f2820e8a171904a0045058a0a178c28554038c361c5c98554019076221c9ffc44510c94ff6594821b17c94fee11a822f10ee2ca29fcc235045e088c58853f7a7ee3a644358e96a7ef21e44378ece88eb2f3c43c8ba882b30564593822d17510566113823318a5054e0a9801902b111ce23a83e708e50236046801501154fd6033808aa7e7014424e53f18136143c06153ef9076201443185fb0fb14d2618b9348a73b002c000939ca7db113c43353eb8d62126a9f4c7770d8a1bc29f3c69f04a14f961208274a7c309049f053e384821b8c13a53e1872a09da461c44b10c1227e44f88c2a7bf16442cb860ca7bb1b5c13b53db84821b5c13a53d98d8a1dcc37853d7900219cc3774335866a10129eac7ef10694f4e26a93d18daa12d29e7c32d07514f360288154a79701442cd8154a793239448c489b913625942ed53bd801200049de83bca72f078c9cb53c78226066a433c83b10cd4f164cd891aa78708fc0298028a78315e430653bf8946157c25053bd825622fc48c53bb8d6e146c24d53b98d6e146c25153b78c4e18329dad3ab0ddd22fe4e088bea767260c4cac9bf132926ae44f89aaa76314b429993af8b6a18329d6cf631ec218329d5c8e513094ea635f8053093d4e9e4ba893ca74b1edc192535f8b120024000935ea747258c472c9c111c94e862d485daa73f0ed45a548ed822a1012450c8a111d902860f480a0a6bf176c9af8963138202b445f8126a73b176c9ad8486a73726249ccc99b12c94e5e30683ef04014e5631184e70ac2148a9c9c537272314d417c538f848209e29c6c11303294e2e2b5866491ab189446a5389884a07f29c3c149026e00a29c2c133028600a29c1c5371ff54e0606f828705f107f631481fca6ff189c2cf537d8c9a079406f8210a6cb078c9b2537b9076192c3b28864a6f309043718278a6ef107c2385375883a11ba9b9c629027e169a9b1c1e326c54dc649d936f933623024c8c9b513214db64e08936a6d71b8c13b5369932226d449c5367938e23f29b2c62b26c7107c0ff5361927a25d4475535f80160004241935d8bb64d6e49b89c112c54c0e315930290c320ec43053598016000434e84850dde4d5e49b89c113094d56382872ca6a727443c85351921e26f44e4534f850e0bd29a6c8a5139927464e889d3133d268e0a684970b4d228e45189a2a66b105499a534ba60e270a673c21519cd4d2620e846aa60b0f3c982534787624d161fc82fca68702e40ff534184860914202533f81960bf2991c42b2645233e4e388cea67b4cb422f533b8236083a486c9c712194ce605d825705914c269848794a66f1c6415353358c3e4cce38c8848a6630cb4997c28708421012996c9c512594cae211813d26014ca6119822d163d4c9e0ff81fb08460552992c2df07c60e0a991c32b07054c8630f8846a63f05140ed531d83ca05fc107531b8d76128298cc8e312f326fc477493193ba117c453c8a71261225644a89790cfd4c5e42b931593b2241e4d28906a6270b7c4cf890393a6240a988c11300514c3e0f28210a61b15e42d0530b8f222124984c9a1138b271c4e248d993a623624edc9db11c325dc470530793a62742982c41b08d54c0e0f180bd11ab10940ff48a5914a23520fec1e3027e07f2980c1e303f9) (ReplayFast.packedGroup 6 0x24a446589af0af216d425091cd00a2016caa749afa45e48ac36592270daa169c25b8077096a16a491687c9100226bc4df89170982487c358864528aa489c03b81c72a8e548c9065585a44e169c03b84b70daa12d4ac1c8152ad955fe91380772afe545ea8b8545241a03b48b2557fa44e207491788272462169c260921f0d6248acabf958186de55b2abfc84f0d96489c03b86d50b4e12dc25a85a90ffe26dc4cd899927b61c0416687690e8551562a385f509ce127ca2a93ea801f1b2c3818801136226ec4e0892912f6232c33f800f02e555f63cf8700931f27044c7557b89ce1832abcc7210a4d55de353858d0fc9502e1ba940b28b5265e4da8996aaeb0a7435184ff2aa155ce3a0957191f224a44ce556f801a05b248fc9d3123e0f92ab1c8c9133622b22d3d5150b4d4e86222888508e14dc608781a70b1200f409549b9837a162c2ed45a7a44e4e8485d84d90b4e20ac0468087245a06840e681cf008e01048e6919b243e447c4dc935fa6e2556a2d3c4d90116486c2d386d509b212d42de922f0b5206840c381c92336021cab680472406487ca9086cf08ee259a2d3c6d509b212d42d491cd243606cc04385a7008e010c020921f2336447c9af95628b4f0dbc1b985a6aadb09049b5556baabe0752a98c6cf28b61f24400953111f155a640a83aca7bb072404449b98056011ca7d921e8b4f480c12093dc8b47168c2f985a692cf162401e85db12c6259c4e08975126e26e424386731001559e01580470086487c8cd86a70696163424389ab0fc95596ab1919b0086020aab1c10f0b1205cc2ed88cb125225a2ab0c0430111557e0218086aabb06e48cd555b8072043c2c481ed024d556631481faaa9752248b254f9807a1624087848702e624d4a51c9bf118d4e869138fc11f7e4e8434b86d52946071c90d882b245a06f435394f92336487c88f805109a2128407184b50b32164c8b286450a7a1832a7cc6a10d4e48a4aa1921ea9471b549d0869729f220ac91686a10d4e48a490f84d12a86447c07c94a3241953e690d954b0daa4e8433b866f01d6040c8b2920d29f2551c901807d115e25d447b945b04da48bca90881d096a48b426886a7243d555e1b9826caa830134aa05549859a1d02a9fc4e70a8d528e3d58700a74354fca7c94a3243620ac91681c32a9601f445588b1138224a449b8969274153e602e80592a92480aa51d54b038e01f4457897511ee53e4917945b2946480aa2dc23d28b553e6458892912d222ac4e089372a96207491693a1a74253eca7c554baa96539aa90c37506e65484917555585d601f2aa9c9370b1227044b185deaaa31c0c38f473f909e1cfa107c20f2911553e8cd810f02e5553607b911eaa971b547e08fbf005600cc017921f23361ac4268849f0942147428984b50b26521aaa4d1652a8f0b9c9ed55458d1a00a21c6c38d0809528ea9f93db05ce528aaa1c6ad009a1344aa0c51f093d54fe081920caa7b270449b94faaa77196c2ee42af85c60abc04e8290aa73061c0ec55378a221832a9ac8050d290e8e3258866873b0e741d18404aa6713443805531925226eaa97c9c112f619faa96c24104ed26ae4d5893ca9f31ac490f53a18daa4e84268921f08ee00cca7c53a1896a4e84a1bc585286d54ae16882cf245615148b25529847a0174a2dc6cf28b5549e1cb8276aa4b11dc0198486a78f072c9e3552388ae0efaa90c5bd239950de2c3858b243e50dc8cd5449851e1012401d449126d1ffe40186790ffd547e01994faaa3b08148b2551b8dae4f82a8cc3cd16ad545e17493daaa2b545403590baaa2b03ac0389164aa27114432785e2aa23262c377550fa8165362a86c6c906e65364a219504855b0ae41568404aa1717f429055098d1e1d9a242c2bd018613c428f921f00661212a83d5050dde48a434e82bd243e147c06155058d321bbaa81c0672176540603694a381d64592175c02f2336044ca73802b1f823efc08180eb241a459404b8029048a090ca51840504120baca4454a3857207d4a5154ff85a209aaa7ec23d0d9219faa7dc4770d4e53e62c38486a87b134ca1e54f780ee53d626994f0a9e715e42df54f1808e021aa77c7cd0d761a52a76c589090d53ae02d8173000601f2a74c37f29b1539e018802d223d53964c5807d29c725d445754e18dbe0ebe03584b4875b0eb41f883aea9bf0104a4254dd80be08140b754db80be0244009540f8476503aa6cc23d29a1535e11e837504da510c37854d5803200540ca54d3802a065aa68c6c900c609b2a67c23d021e06941b9826d02e6533647a836d933623221b4c36d07d20da2a65c621299318f4332536b80ee4daaa63c1810c9216faa62c13f0c521682a61c5690c7e19a2a60c67f0ff625ec4e089b0a97f192c3a9885ea6f7113c9bd54bd881a105c6c454bb90f621bc6bd54b98082020c0cec01d018506660ce801f0331230e40788c2a96f08fc025825aa96b044c0a754b38ae252c6444866aa95f18843324733804602d4993472f8e661a0c39754ad8c3602bca00871d054e52ae4e588ff934a23faa54c81b2461529e13e82dea94b164c30654a3812e02faa50c3ed07ce190c108439381aa00a21c7c393071e1012a4fc449089a09e2a4dd49b175608845a1549d8e324c2a4f2d49d13ea08844f2549d843608cc523549b843608cc66f5499888e)) (q (ReplayFast.packedGroup 6 0x24a44df898d1152245c378807d077e1da448ed4e708aa0af419348cb8b5e232a29dc0770dc642ec8e6805b2436071c29d807d102f539c1209437241a42ec7df80eb22ca0b9ca44949f041d14ee00786e500ee1b8c25a84e3048242ec90d81c7286e48347e08fbf116222bc4948975131a24740ec885b0cde1b14379922b0ed20ba42a0853b28f20dbc40b83bd0ece0ce4341870524521df4918881b245a0d2c8cd8051294a054c0aa84a30c56045c306485b916224a44c693d8902f003c40b885b0eb248c4a26877d0d6e48a2a52c59929494f6600786ef2a0a1a6c914922d29de1c1491593d929510bae03e950105d5232e1bb81af27ae24a446553d78d8e4f5aaa5c23d05b209aa243c477090d54c611e826c900308f436495568e130dbc40042af8e120abaa95d5150406033caa5552785d2548e0398241074a51e2a8cc6c9047a09b447c892927af26344dd93d6a9d7003c265824126d62e3c1b79519239a24a40d888cb9162232ca75551993762634007836f072e48bc36393d6aa2f016c367956317094f2ea0686ef243e1a6c916835d27952e3e1208b8ea9ff09049b58397245e16bca8c46cf805e1b3aa7bc8292461533e06b8028a90748aca3fd3e928ab26244cd891b2a4550de08190baa82b0124a415227847a53fa70ac241072e4daa4b7c241074a4daa4afc5ef12be26f44b74b8f872a4daa545c09b0c1926be34e86c50eee1bb23a1c6e12a4d1c1e383860c8d9f06d403e45a78e0a1caa22dd47f1161022e3c086ec8023200c03e400fa44e169c25b845b105a20ac918800f239a01d400890bb0ffe07348cd8089008e487c2d1866b0cb65052008cfc108b6489c41285a7096e1b5400791cd00ea20b4260921f0d621c04a5f84b50b5220ac916922f0f92022c3679231047a0044906879f0f5648ac9148703109e1a8454594c08023489c2d384b70daa003c8e680750982487c25a85b50c8a1d0a007c45b244e20ac9168825245e1f2404586cf0b4e12dc03185af06fe20044dd892911962e148cd800f217601ac3ff400f935e483422d9227104a48bc045837f0d9e018c415922d0f9216bc40089bb1252232c36a85a7096e13040d8921f02e61ac400887010f3e1eac91592290d42003a5c2c10f034e05ca4d7c08b00c6116c9138825245e1b3c11e837f105648b43e485af100226dc4cd88f52a5609ba3ffc1cf2ac11d0e91386b10b4e12dc7e08fbf01da03e48b2911f0a7a0134306851d093d16ce2a1860c84ef01d42de84b48117116c91386d50b4e12dc901824100ee09dc2d990bb079a022a2d9c45b244e1b5403b824104ee0e5c2d384b7096a19149f085bf098217cc30185790afe487c35884a127d61a54380804d2af1116e91386d50b4e12dc90d8743240608f422d806b096a16a4a9085b30d2e1ac435786ad243e48b491484770b0e1ffc91787c9135e1b3c40089b1138225ec49b867f0e2612224d7c02b010d1ffe3a192032436489c2d986af245a1ac490f85870b4e12dc36a845b00d612d4a9088152abe13a22d9c743240616cc91786cf2436489c36a85a7096e116c03584b52a4216a411e87ff104e48b43e48801136e266c47a826d04d201848b2854524560b4490687b50e011ffe3a192030b6648bc367921b244e1b542d384b708b601ac25a9521047a48c44d7919b00862e143ff826d00c64f748e64b85838a486a4d7d2310e86480c2d9922f0d9e169c25b92270daa116c03584b50c8a486ca9085a9047a3f040df8999239a1ffc136806122ca1514915885f109e35140c38b5c8fff16cc917921b0e86480c91386d50b4e12dc22d806b096a54842d488f911de24a44df89bb122e1ffc1df884f08b248acabe920c9333018ca6745b38b4e12dc22d806b2abe169c25b9227103a48b4a1b86d508b601ac25a88150b66486c3a192032a4213a4023943d093e16e631385a089d348b490d919b06d2168c1a58e1488b71d0c901921b0b4e12dc91390bb00ba266400a8075239a0dcc22d922f0d9e16bc26088c5299e487c916919b0d62166c250445b9332008400a90bb244e1b542d384b71f823efc260921f0d62128424f862708b616cc2dc88070c1a13a434a445b9332005491390bb0b4e130490f86b1096e128424f8627103a48b44109231243601d48e681af0e86480c1b98fc11f7e139c22d85410cc618342c9919b06d2075c1a58b910b8e2e3a22dc05d047a48ac366826d11de26fc48b845b077d266685d87432406486c91386d50b4e12dc7e08fbf096a071c2d495210c8a266491688c5245e16f42d988150982487c35889af23360da40eb834b170926be02884a1093e1664abd4999a4361d0c90192270daa169c25b84b52a4216a485d81c700ba209c357881d246248bc260945b243e23e44778929137e25a44dd89170ffe0efc4278875245617642a2858522ca1284071804d223d231602e95308e87486c91386d50b4e12dc1208077096a16a44d7827504ee0dbc40a922f0e8648b43e4899923360da40df834b29ee466c916921f0b0e168cabb8b8d135a061c49491cd118a4dc24ccc0772abd1d0e16692270daa169c25b88270d5e48c438087690eae48ac365884f0ffe1d0c4db899b133126be91380772176545c90d90bb2afe5614ac0922f24561b2c91687c9244e169c260921f0d6201dc0e386d5096e12d42d488011376) (q (ReplayFast.packedGroup 6 0x1bbc90f869709a650f42c285db057716a42d794e1245d034608d806b04821b8c9eb936b04ea0ba417380d1096a19142a38603102a16fa068c67d27ae0904371811b00d609d4173916505ca0b349b5836f239a486c0d9808109a6487c15d922f075616bc1998029011e08140ba88c9133622d406842bb801e1a7412086e3023601ac13a82e924561b14173916505c20b349b5836f239a06cc7e08fbf073a0aec3748983137e081445942bb801e1da43b58773245248c415d8467064d22ce45988c72ade034233ec11b00d619f440b921e8cfb4f5c12086e3023601ac13a82e722ca4dac90d8083001e1a7423b836f239a06cc08d802b00864f648cd867d29f2162413c95670b5e24dc916922f1382206c40789632462282c43685dea7b311dc08d800f0056010c020919b223e043c13c94db286624d29ebd21b241a1b8c12091cd0366046c035936b04ea0dbc9e5922b05e203c48b253cba8fe003a998c03d04f142ee35b95409377111c998497b808e022248ec9771249246e19c8154919701a40b748af925223e244bc06701050e2e1c5840490b708f49f482d12889205e02380828e8720a4a9d92308e67139c2934677847a0b443bb94468ceb510c376453b83360064041451d807a50349ab8278890b01a404343a1a8b60baea2186ee841318ac399416f84821d0a08dd0bb001e132c85d848524060174007848524061b2408d90bb0cea466c0b791cd0b6a16ec104921f0a3a262c4ba88af03860baa104c00f03860e820b7d0bb04121214901800f0d9250dc90681b10742487c0b786ef0de2541434d8769245248b4a2694e70a7601f20b7c00f2176046c24292030d9206c411e85a91306262c4df8975118e23bc457826b00fa0b3400194e72a5605ba33ad0bb023608242429203001e1b242d481bd0d9e22c44948969131a26ec4dc85dd0dde1bc491686730cea47342de922f0ff621c4a7b4675a176046c10484852406003c36788b1125216a44b489b9245a14ee457897511ee53a440f922e890b082408d85a929d642ea13cc4770d3a53b2104c11b286e483485d820900ae017402d8059240647348b282410dc60b9c13c819101ee522488f4209a43642ec0e3800f0236082424285b50b7a16ec91786c70742487c28e898b12ea22bc175451d80a2003c7e08fbf0dde541434b869b245248b42cd84a3277254da242d21b001e046c85d91cd119648bc24284ad00ee480ca9088151a79121608d800f243642ec8e688cb245e121436f81c7286e483428e853b0d8a1b24915920305d2205413c453b801e0e849ec921e8a3b003c85d91cd119648bc36f81c71306262c4df897511de22bc400807d102e480a242d21b0482480ca90881514d9082690d90bb001e046c2d4919b0d9e22c4457892912ea23dc10485bd245e516c9eb839bab02480a157c8912461082608d85a92176486c0e3800f23361b3c45489bf118e22bc4ba88f7286e48348e688cb1002545c087922f24060dbc0b7824100ee51e4173951c823742ec007839b090a147491786c70236072c0898075171e4f1c901836f047a017413688f9125226349e5411b890a0e6c85d8b8f24060174a1b920d001e42ec8cd81bd0a3a48bc36383a1243e1b3c4588929131a1bbca8292290de21da434d922d289a447c33b88af12ea23dc1cd8485171e480c13582cd04da0dbc33a88ab1382225c03a802f1f823efc29d819b0332009c086811902361934009809122ca14f4104860d0b2e0aba29dd437241a0f54192451d890a0e6c1cc851d2336540c9e3451d8736121485d800f0dbe01d440f93e1245a480c34d86c900ba1bbc22d86ce890b42ec00791cd00b614749018485245e16bc1bf9518890b545400791cd0dbe0e6c28e9203286e483436490bb00b606c41d0921f0a7601f401594e710b6260c4df88ef29b20dbc40f922d0d3608f413582cd130a270449b897b000e1b7ca1b920d2176003c7df80eb22ca15141079489012e48ac2288485103248a43e3870329f9216e0079507004a4f6229dc00f0d9222c4457892912ea263447b86ef29d21a6c917881f2459147685d81b129fe0e6e85d800f2436071c29d80750736480c364805d10b648bc36f851c90b742ec02e800f0d92071ca1b920d28b60dd4a6b88f911de1da449489bf131a22a448b950500fa0efc48e92288a3b003c1d0921f0a3a262c4ba88af2aa9147600786ef27b21a6c916881b246219ac32d8a7e874300cca72940c873714ec03a90bb001e1b9412086e3096a138ca80805922ca0e6c8cd811300a200a404b954c873714ec3718075048250dc90690bb2a0201648b282e704f20e6c1d0836f0a7a150c007885b245e1b1c37284b509c6486c0e38fc11f7e4ef415789891336246c1de834b01ee48b488f86bb2952013428e84a2855f003c7e08fbf0dde5414378869b24521da491682af2952101428d82bb0e5d4ef67e08fbf0b0a4ef41a593df2459540629d90bb2436071c175800f10b648bc36386e50a7601d437184b509c642eca1b920d116224a44c695050de248a43b4944d2a9952a63e7860d2923046c2c1544d857a524242dc00f0dca14ec03a86e3096a138c12090bb2436071ca1b920d2a46549c173922b22ca1b1402c885b2aa914ee85d921b038e003ca1b920d239a016c465922f0a76480c36483731002543447c88ef2452) (ReplayFast.packedGroup 6 0x189c4d149218c564d0a127c23b049d095611d8254849b08ec12642538476094a0f9c1dd03e5120623b8480890711dc241448988ee122248ec3b52645081e0ef820684df08f41374267847a099a135c23d04d509a611e8268922312fc99848d79266235a45cc9331171225e4bb8896921f25dc4a748b1925222c2432c97510c91f664ba87d891f326944a648b7934a22da477c9bd128123564de890e9127271c449485f938e217a464c9c7129122664e988988223274c08848c793a62442460c99b136d22ee4da895489cb26fc27247ff937e1ffa33fc9810cfd22ce4bf867e913b25f433f45ef92e217ba44cc96b0bdd225e4b985ee912725b42f744e592861392432c94509c90f9649283e490c7248c1f2485f92420f92088c8bb0221004e44c80128fff224c00947d9913a004a3a1c1e32ab11c3631294688cfb0904a2542518d4a09422edc83b297d16ae01d94268a8711049a4453b90764ffa28ec07327c113a60f188d4823b079c08e43a5907a1f62148c24305210e6e41d885e872320ec431437d907621920fcc1e303f107ee0f181fa8403078c1004263847e098a130c23f04c1097611f825c84bf08fc12f4337907e1c3215dc245066d096e11f825a841b0794106421383ca084a105c1e5041509de20c932084231b7c13b41f180e6546a0d5c06f2a8d032641d80c8823701dc9bc40d18a2e127a047c1770051003e00781a12aba07c408d400f801e03440d5821106fa034404786e304ee046c03384b50b762e3c00786e51f7e3f0415d88348423023c371811b00ce12d40c3956c8357034410881ab2436046c04781cd00ce3efc00780890ffe011c020919b243e447c2c484bf03da2ec4aac8b1e86fb487c25f8b5085970734033897a8357023c00792030d92046c03381ab0112011c021921f23360abe25f851c8357023c2dd85bd1f7e046c0078fc1055e0aec90f84bf03550abe1d9800f0dca20d2108c0d10236023c03384b50db648ac34094e1245e003c90186c9042212fc90f8047093e139c16591650a8e018416c863f0c960de490d837528b623e44778929137e26344ce8917077e115446487690ee60aba1bcc06705d7073404442cb8236023c033804729c2003c3728fbf1f82150c15d8085039a20d2108c0d10236023c03384b50db648aca70922f001e1b247df82cb22ca0184175921b06ea0e84a6b945b04221da43b988ef0c7e192c91889bf122e224422a83be85d7019c0e680890032066c0cb8391291d0b2e068811b011e019c25a868129c248bc00786c90a8614f410881ef24360dd41d086ef130a270449b82cb010a010c505919a8597023c08d81c90356466c90f93bd287908467df811b001e3f0434d869d245a0aec90f41ef839a4fd2068c11b011e019c7df80d12406090437181ef0086044c0e48029094a525ca4f864d01aa08420f7c11b01a2480c37181ef001e134c90f84b72336162499889371382258c2ed85a90596487c8cd8589011e046c00786c70d8a48bc91588cb2a460e943b284e90f9a2062165c51d001d034625b811b09a6487c0d580d103e3010c0f8426d8d9208f4175826c83e3046c44b808e81a312dc007811b09a6487c36480d083df0e6c08d84d3243e12dc252836f0236023c033853b0357003c364808f02360724068c51d2335023e8e681ef243606ac0f7921b239a034408d808f00be45943718275241a0b2c03484b50c8a151491581f1001e1ddc3628fbf02363f041bc921f057648b434d94550dd50de600784bf27950b2e0f8800f03de486c08d91cd01a212dc047805f22ca1b8c13a920d0a8a520a13ac06904820b9c13a42c5858a0fac16542e58bea151a15dc0470d7650f424f85970b2255ea068c11b03de034400784bf243e011c04784b7090907c6ac0808e83df47340d6800f239a07bc02f9165011e046c12080690dc609d4173920d05e248ac3bb88cb245e16bc36381f1011a12dc269921f0d3a4e743748587131248b44cd89650e8507c6047811b048247340f7936b06de01a400588cb245e16bc0e7919b26be021c00786c7023612dc2698967243d07be8e681ad239a046c04788cb245e16bc120936b06de01a40f782bb096e134cab2921e83df023c08d824126d60dbc03488cb245e47342d7800f039e466c33e94f5243d023e8e681ad02364734901808f05c9024ea7d935b0bbd023e049919b0086023c093c06b0105024e08d808f00d6046c9af8082811f003c031811b1166134c90f869d08ee12dc364823d1f7a073c040919b021e1624998803d127a24d449d8975137e266c4c58893118e2304009955b024e023c88f81eb03e207bc05f809322ca0de491482bd241a151433b922a86f3003c364800f0236134c90f869d096e151491580958ed61ba2049c063040a537404a809302da16b42d5837906fa17bc1f2891d12e52e16031823d170a5334a6848b3823622cc0e7919b26be4f5e0358086a6bf046c02380411416487c9af911e9417046c007802b008e487c13cc4bf04f123263a088b58ce21baa459c08d02350aee15d811b00d6003c3ff80892336011c90f867d88ee1a7425f94f885cb47349018063001e486c0688373096e536447788f5137e266c48b88c903660efc15d822102e90aee15d811a81a3473408d800f243606cc0689203047a1b241b994d111f224a44b4898d281a)))) (q (q (ReplayFast.packedGroup 6 0x121a881c01301fa4a7a45ec01301e24a7a3ffc6bf04c10b5620e846b01530fcc16340138152463445e91c905aa499c0348013096e1ffc8388087011a4b5c0228041247a455411d80912ada25540c383cd23ee4af402f834722051ffe3ff92e6a2b71384887c7b70e0141c602384dd010d0d0635f825e80270b54933867d25ee01a445e91c900264554020808709a6136426b92d725e24b9c36287751f79004e16a92672ada0dbc03488bd239202a48c68091006a0d0426b8955010e02342d48047008a06840c392d7247a47dc23b823b00be043c0098172868302a48c680e925cd0b5616a92f109b20d024e3c2b504bd0d061a080670152456c8c6434185aa4bc48ae88bd239201ac36a84d9138e12d496b86450b1216fc2bc8d5685ab1b248ae80a9231a22f48e482d5247a011415792d70d7e097c15a910e85ab1b2403082ff20e200ec34f9167124a094c149840f06821bbc4c189792a6209ac21982cd05b20b5419092f7123e1e9447d92e701fe0a9a8b3c6c92769458e022825aa2c301aca78515d896e02a48c6806b22b7021c020910f81ca4552881c03d08ee043c4b593709287019c0e48082917b1ffc973804300d641ca44fc06b1f811ffe05480f323191e2632685e2891b4dbc47440a980ca440c8e4848d25e206ac93389c725ae00f42c48789008a010491e91550d56136404681a101524af41a3825311d24dbc0f6812c81531aac2c4803d08ee08f40f791f7021e018c4a188bd113e4dbc3ff88eb127650840548488938f011c26f8086891b12348aa89c72206472403282af25ae011c04384dd01fe4b9a881c0430f1301943c492f11f83136404349c78d861b2413a92668f1312343c4910325cd1e260329072891b01040328087091a134c96b448d891a48f40328041010e12dc88792e70f12271c7e092670d8609d2246c0650082021c25b910f25ce025c15a80c304be1a04246827525ae271c9335159827a108c3159300a21f019483ac04120e7135c0434fc1807e1a7c376898526da2394a14942109e20a4ca6f47898f164a7c032877525ee0bb4a44878925fa1da404b804120ea41cc041945308ca119c1079341011d271e3648fc10106456488789c6a2b326144c1936d12f224448e481cf03924af440091f6a21f1dd42a292f6a20703fc8aa4fc1808a010c020923d239245544de8483127e1dd43c4878b11424bdc97e929f281e0bb4a1392bc923700fc24382530b0a246a7dfc8ab115223944bc8253284209aca98840f068209f4219885f12f7244c1c1452b80ba1b3a292c5250bea14aa4b8c7290f7d253e17886dd271d19c6178897089073efc4de439d83660efa170c00f1f8212dc8ae8069245a3d1c7a484d909a61b8c8b391630d3a120c8ad91032ada4f94166897b129e19644b982e122d64fd4362877503aa1ba4338855d131213c427c939922d2511415e85af018a0e748b6510380d24f82241c4d322c613648b384b709061964a6c448389b2459c5c7916109a6458c34e8069096e020c4b7802b0082010c8b69103221e456436384fb26da16240df89850906156c37454db879211aaa6cc1a103924f9c8ac54d791fe218aa68c78b0eea484aa66c32d06c552fe2fd86030a8d52b69ab866ea93f0474014548f930a1ba2a41c7ef0fda128aa3fc2d30e81254e2cd84a28d131a2439546718d8a19c21cec1f5073919c64a988bb132a261c3a086710dd151e69ab86e8a8ab110c238544d88862592a25c62b264d511e27c9416a2bb3f0426c915c8907177c9ad8482a88b19640d685dca8870b3419054378c46198aa19c44b0809509e23487a30649502e34c877f0dd14576007940b01e64572a05cfc109a601ac25b800f245a459c8b1940b22c24f849fac1cf27ea4562a05c6c9281a0abc4c2898322b24db44bc89bd220624dc0e4915b1003018c400510f9222443a9ffc35d0b394fd632c81b927cf554c48853e1926e25ea9ecc37f0b5e2e12887c9bd221d4f2e327930ea77b1a74377539d8c4614829bcc69d04d94dae34d86ee937b00e44de535f8d4e121a9a4c5af242d4d1e02393438d62127a99bc06b01114cc64bc8266a64f107c98053238886082a990c449041548d62a384e701360302918c32f02393f067e0806b245f01040434fbd8b123ef2916c0f3001d48ae199811ca45318ac0fd46f38bfa199233ec2e90cf91bc624f849d0d761682337c6f30cde1bc290fc6430419486e35b8732a41b166c98d520380d64f428e6c64f042513ae27580a080270db4009519b888e4d1a8b2c64d0419447ea9887d911ed3f064bd800e9f7f4d5c4e34fbd938e1a7401e898526da121a505c061059e274e364826a938f1a7437649c18db612d24dfc78b0ef648d24dec4fb282d26de4d387e4936b1a6c37949a58d6e127a4d1c11312cd267632c8d5a93372234239498d911e11ca4c0c643261d25fe43f866a92fb18940fd497b81e603fc881497780ce021a457c8af04d525d6a08863f05c925ce17489718dba4f924b6c64d08a24c3a4b5d36f0025259e0cb819b08922596326930e92ab1b8c25a494f81e604248af494d8d92535a4a4c1e3264d19de364867681171a64045485b8d92216a1d0c6c90741251602e940a928706e4aad4941882e52b249ec417266d24de020808292671b44abe48c586ea2312494c7712ae9249611d93e69247) (q (ReplayFast.packedGroup 6 0x158ca9f5635845e088c5ed5633845e2882b18c4e70a51588e43c9622ac5f04f41b4562d8d6a1cb4347c68f0fe1098e35e826285f72034323839085ef0bec1f982f6ac5719140bd85beac5304fc3a1561588465852b13c87d101a176ab12c88318bb1d5462e5623ab922122ae9c13f0b3d32260c281d898bb113c1be4c598c4a4caa60ecc1d2ba6322260ecc89183a316462e95d9083e588aacac445110e586a62ecc5d19123074aca9623842a317aacacc892bb2316262ecc5d1912565462c8625260204bc09d936307aa266c4468db32aba19aca998441064215bc061801d010e067c0ec559b84fa0c0c4a04d818fc60d42630c581023930766448c1d18b3088c6ad4c1d8ed256546448c5d1b023184443850b2bee1c64af4866b0c460314397937b0a72085462c8c1d015e033c8844c61ab363182b10d5ed05be240c47d561f911a5572acdcc5d19121da4aca8d810e3221acb0f959aac3b1104b0e561f8c4a188c062872f042a3164057888d22ad587620f8db387aa36caaf8c3d52be136ce446846e9b5b0bfc4cd4d81842a302420f86252bee36cc44695332b4a36542208d81019e1cecb03955d1b59581e31d843d0ff2581aafbc6252bed586e20d83cf08dd586621e863b10ad585e27780a0ac2b04f40fc56138d72097aaacc4152ab21f8c46b89cf2bd554263459508ac23186c424560f84fa5442b06d4ab1091582e18295a0ac131f5408a560782d221644ed8206ac0b247c47d82a2ab2b5654644560387a211bab00c64b0a7557fe239846f08820c82afec56f0cd557ee4459584abb3223caec54c38c42530aafcc88126f557de44395f58c82199aaf9c11f03f157c620f846eabdf110418d8470abdb09f418282a6abd71c7430d884aabd3190443f8666a803186ca0055e78c4a56e2af2c4e70a41578e19595e18fc65602461c87d0eaa230aa4cc27129311c8e39387230d29577e3ed8276abbb10c442a55db911257662b4866aa9b710fca6d499b87aa266aac8c88b2b21575e20987e3108d317662e8c88ab1b4d4c3c885e72b1a2682aeac73b28054e8618e93a098bb3174ae9c2211a8d574639d8856ab9f0cb41b355cd9386236410355cb8d6e1282ae4c8971399571e99e8846ab8b117c9968848ab87553428055c1828a1682adec6252b7956fe38b8500ab7b13a49808049016604bc01455818826560442355bb8d76127aadcc63f2b6f15a433255b58c821992ad9c57d0239563e1ea846a9d3b0b1c673ce9d05813176aca8c5d2b1e10744468ce7088a5692673d59518ba563c630c88d19ce3184ad8c6252b31563eac795ad888a220420e95a587aa11baac7c2231d553176ad295ad2b62150c4358c5c9d3b1ae41304dfd827a0d9a62ec63b087a08541118c5d1bfa4c0c39d830b1d3a154cac755b187aa5652ab7c41d062e55baad6d5a52b5a5652ad7c4b10d2956b61118ea92b570c74ad4c88b2b4f0f5423955a5ab3a08545f955a3828a0d9aad0c73b26a5567e2c1951caa831a14aa0559d8c4a566e44695998c7e199aacbc5532805565610d8b50ab171894ac55593911a56461e88472a71b01d49c6558f8e2e4d4e9a98856ab1b2324283558b911e530aac4c6432639561e38b8e72aaeb1fe41959574ab0b10fc1e5846eab034d441a8557f8af21672abec3f3058555e60a59300aa9f02c4aa75575a8ea2162ab7c44108e1559e3129326aacb1fe442a5563911a5552ab0c32b123d557631e8666aa9f11fcaac954f0a09556ea228500aab3103c30a80b12aaf04940f955558c42199aaa9c1f32a9f23e4469554d921e2732aa3c2c105161caa4d2c05113495506347872aaa77013c12d425d8d6609729b1c62526c554de31281feaa6710fc1e4846e8717111c1c582fcaa571aac94f55278d66548e022825ea4071364901518da7920d248c65521807e4f249b094faaa3b01240ab81e303ee1832988c06d2621045608a82ba929f01bc4a7551b8d9201744e99531065610cc431c2df120e218a401c6410721004601981c7002253ea13cc02f0d9e200c13c535f8b1a4d7a338c06f0ce15466a71898b2a2f1b24377551586e608146425511923e23ec15355078096097aa81c91f13862112a80c6b12a65539635f94e492371aac48d54ff8c924c3a3e8c7d1057553f602786bd06c20982a7cc04d093953de34f929e8e171afc02984a285231c2c14854f5806601f2a76c69f0d8a1ddc8fb929ea9d71b1437754e786b60982a72c053094112362468252a9bb01f4a719510a9b30b644e95487899e0342a29c6b109b60342906c0512419034602680d0a88b23e42f754278d624bc22d9c53d0b65489e3669226a7eb0d6413053c986924f229f0c6ab28514f263548252a76b070c03e538f8f6e136c38053718daa1c02973c32d0755004e00992e6a5fb094c8c6d3c907791236246812aa1f32d6c4358b5c8027004c87c853723194bde1b98d3ca5cf4b9c009810521f14bc6268849ea31b03ac8c652d78a9213ec2928d0ea57b51e4a14529f806e0a64a10526780c60dcca98523d8be216fa916c17b023947de472948ea39315e4a43516d807e1aac8b4834722d724fc4508252a207440c12951698b12121a8b3c7ef0b4545561a3940f22074f241e048bda78a0f02009c013117a4632009c06522064554020808700264a7c26b810925cd4576355942126c2) (ReplayFast.packedGroup 6 0x3ecc7ea80370d3e1b2444d8a730dde29944c280b126da50a42698ff6814f029c4ef83ed07ea11ac0af49df951a3ffc47390390d9f12fcb3a967a82bf078c0f2946703ce07a40408028814f3c840f381e9014e057c36781cf1eea07b4014889b83c62852367d6571e41057e5468fff1e421804303965f1faa05bc8078b8f0b7e057c25b895482bf59c444d966e814f2a347ff88e703ce07940538197032a0dbc1ca83991faa403c0af96772ce209b4b37805d130a3bbc9b6967282bf0794b3d815d894a3072053c1e703d23e5c367815d014e00a41208fd482bb079c2fc860703d23fdc0a88f750b3e16240d38a01005105460f381e30bf2181c0a893ff029d029e7cb8a8d1ffe1b2447386cf2cf63c841ff81e707da07a49e1802905823ecc01b80a713d206c42698eee814f018c11e81e303ca27e44ef8a25152e292c053815d02be447ab3dc4b7097e13147fb8ffb2cf31adca1846cf951a3ffc79086cf1faa597eb2f9677899612fc7779675808e3fdab2fc6c92ce23c84377889b930a4db4b3996568d9f3e5c7ff86cf008e010c46596731fee3dd4807893b097e16240d385af11351b3e7ff8f9707fe18041fa86071dde1b3c0b785bf12aa138c9c9965e8d9f016c26596710056014c0288fb31eea1b3c45594e311ca262c129834d201659bc40f900eace7011c0218ff712223dd2b38c69d0d3e3fdc0298fb2acdf1b1c37754318a2a127a546c1e703d22a34a188028aa8b071c03e54319e4208fc1f683ff0582078ca12ca6501562852631c1e703d25512546cf212cae2a344738ff7008a010c7ba83ed07fe0b0479081e30bf2181c2c4859f2cde3feca1284fb18c650c2b37c6ad0f5213849b856618b123582546c8e71e420ffc1f6805305822a32b2fc1e903ca038cb30565b86ea34a2546ca8d008e3bbc26d80fb1ff52a360238eef151a1ea428a872e951b3fec263903891cf2a344738f212cb6597c7fb566d8ed61baab2fc0472cad596e4738f2120062a3430581e30bf2181c23e84ff0a52596c14f8fb3009e3dd42cf858918c702ac631565b8bf2182c23e852911ce3c8480184ff151a0fb41ff82c72862595e07b8eeea863078c605804303da3dd296bd431285140e60f28c1c9fcf14dc7ae48e791ce2a34b2b8f01008a0fb41ff82c7207240d47998fe725ae412429b80e71eb9595e47380f91e6540e6799804701ee3c02473ca8d07da0ffc163860b0bf2239c81c965b2cda011c29496572cbe135cb38565f853a597ab2bc5f9008e010c30585292cb60a74b3784ff1b56595c25c85351efd59be023966f2ce30404816566f8a72039c7a9566d951a239c81c83ed07fe0b1cb2d96670a7259a60738edcaccf040477c53aba7560942b2bc1e32cad596e30585f91db2011c02280430a523f9c29a965b1e2a3c9c2fc86070b3e16246da5663820e3caa81cc0f911ce40e40768f12a073041c29c8f2a9f131c5c6c8499393264e9ca1448e79f122a3401596632cd2599c14d86a52842239c4c8966d1e0a011c81c566dacce1a9414d83ff07ea1c0c3b8871f2cda011c9c9965aacdb0ffc1fa966eacd30fb41ff82c707ea0be430585f908fa14a4b34966d2cdf3b6408093931df159b6022966b81fa3c62b34c6a300560a6ca1088e7132259a4b2f8f36acd31a8c23e87030ee21c7c29b965aaccf599c02980471dcd599e77a80451f71598e1ff83f51f12041c07c93931e55593629b904c9f133e24b3181e903ca039cb2680e11db9593607c8f8987da0ffc1638a8d2c9a3e247f383ed07fe0b1cb33566387da0ffc1638a8d2c9a3e247f396632ccf078c0f296651e260b4c6008215192d598e2fc860b151a011c29483ed07fe0b1cb268f891fce07a40f2966304a2239c4c8892901ce03847a95663808e597c7dc4f899fce3cdc30581e30bf22fa4b318f8900a214a4b2f9038acc707b479b564d951a0fb41ff82c70c16079c0f185f903d24f0c02785292c9a40e479b8f8909fe0a74b2bc1ed181559362fc860b03d2079c9e18529151a01141f683ff058e1c0c3b896571db259349f18f1cacaf0a74b2b965f89fe343ab2bc0f91de9593616886cd00ba55ceab9826a951b59745464fe7acce59347994a8dacbe595c1f683ff058e079c1fa81e90052090417a96651fce2a34b3396631e65599e14c829d1f8d3f9eb3382d3059e3f9ab33c60b0c0217e43038f4b05a24eb2b32c1e903ca0382b2fc3ed07fe0b1c801965f1e4159860708f4eacaf0fb41ff82c72cae400c790965d2cbf3ecc14f965983ce07a4b2f5657acba0fd41f683ff058e595c2a282f32cb2079c0f496632cc200a2b31cf1d1e263c64167829b15195986b2c829d07da0ffc1638a64acbb079c0f4965cacbf2994014565d847e00a2b2dd65b09fa13e4793565b9e5613fc816565987da0ffc16381e703d23ccc014823f1f8e0a64532565783ce07a4b2ac241005147de8fb8924aca72494b28c8e52c9f26143754a8d83ce07a45468028ac9b0a6c78c564b81da14dc7895635847258d2390c7210e4a1a52b24c6b70d6a1672b23c649102a06442df564584860904179409f8c52027c04b860d07de07fa8b3c14d22cd590e0c5818f005159062bc859eac7f112432481910bc558f6224817f041558ee3248181041958e632481810bc558de05c82008553180c2fe85be854b0aa41ed82a4aa7f))) (q (ReplayFast.packedGroup 6 0x2394243942904a624942c283392a3a02bc7994f0198c63c048244f2f98c641241fd84d520b227e481a84b704f23c0602c8fe680af015c0228f0100963ee202bcc6320920fec02b84d520b1015e1fd8c632092015c1b0c4d71e01015e4fc90350d3a08fc1fd84b703ce078c0f480330052015c03a82791f463e140d8807d11564db4243951f0b0a0d8483649f998c6412426783fb87f627e40388f5c891b1aa41a6848c93f327e481a8c6320923cbc0728f3293f3079460e89f909823c027e1c373231927e603583fb87f641644fc9035097e40e24fcc9f91e02021c0238f0113f327e47dccf3318c6412429b80e31eb927e61fd905918c641240f28f2f206a27e40208f01098630724fcc3fb20b2318c824853520d21b1479790350d3a079c0f181e9017e3f04014853705263f8c11f8f5d1f8e018416c803f13f13cbe026851728c1239e1ff83ed03c607a406080c500960b0a1fdc8e707f648bc78043fb91ce0fec7f18c632092514c81a83ff07ea14dc29a8f5d20d20bf416c84c11a390fee631904911ce514c81a83ff07da0fd42fc83fb0c0e1b5c9f293931f821edc02580490e023f1c7c286af20da0dac2d2834d0b1a34c2473cc63209214dc7978f010daa239c3db81e52a0240d42608c1c9e5f239c3db83ff07da0fd404693ff1e5e0b242b98db3064d3cbe3db860b07fe079c1f683f50bf207a429493c30d624e3c16486d10dae3c6617e832098c74f8c7978f331f7201346318f5d07fe079c1fa81e91f8201ac7f180291f86400c1798f189f873f0c7dc8f2f1e6601349f184d303d2079c03580290d0e152463186010c16151c49984c520b13f0e7dc93e309a640e27e0c1e703d2090403b80289f7315242fc860b0a42318c7ae8f2f1e66518402080ef1e01318e7dc8fc71e5e3ccc2a4860b0bf207a40f28fc320063f04149807118c6038481a8521059a0bb4173803f0d5651848348fe300821b34780805d13f327e4a1053e3820a3c02631cf2f1e6601342a48fc320063f040f381e903ca01c4070802918c60bb418c90692a0241643ba8a849f873ee47978f330a920ffc1f682ff05863f0630581e30bf207a406280bf009a14827dccf2f1e66152430581e70bf207a40258fb927861484a304fb980e23d740358f011e5e3ccc2a48fb9056a03b48014fb98096182c0f185f903d2031c1a085209e5f3cbc07d8f009e5f03a47ae85490c1617e4051852700ca3cbc47382ed05ce41a47f18fb9206a13ec9f190591f863f029f1c6cd0eea120e25d84829f87010c7c28fb9206a17e4303859f2cc13ee603580472cc6134c343849e9e6f539c13083590b413cbe0f481e500ca0382795c6990dd93c9e0f181e51e3b353c5fd821719213c5630f841910913c4e03b93e29db323fc497496b92d604aa54bc6ad0e01057e053815f1e4203dc0728eef00ca3d3a0afc10301fa03c476c80651e25029e473815f1e56029c26ec6b7008e1374a1840a79e56029c1ff83ed07ea2a5c11f82410582299478a82991e3a599429c82f49e3b090478e83f52c8a3c4c78cc2cf14cd3c560f18a15047e02ac78c4a9782be029c7e180452cd6057c7e183ed07fe01141608f370086029c54b82991e292a5e1f683ff02be3f0c02282c100862a5c05381e303ca3cbc7938fb9010254ae25f8c1c9f733c9c2fc86070b3e06e42c48b549e6f078c0f28c7f042a2fa2797c2992a552a5e54b8f2f01fa029a54bca971e57592c7dc8f2b1e6e029c33880e71ead3ee60538101014e592c79b86712cb93cdeb34860b0bf2057cb2582412cc6148c05383ff03ce0fb40f181e91f723cdc7958029008a0b045f49671815a343a79bc0a702be592cb3482412cc63f0c02181011e5e3c9c25d8f369f87079c0f480289f734ffcb3882412cc63ee4b3984bb1e5e0a647e156738482598c7dc81e703d200a402181011e6f3cbc79b8f150f161b147de566982be592c36b96692a5959c67958299001d3ee67dc8f26acd30fd41fd920309b202341e69667830e1b3ab2fc04303a9592eb2b964b014e0404b2f566383ce07a40238028acbf592c053965d81ea3c4ab2cc6910e613ee614c8fb8acaf0ffc1fa81e903ca03842a282f4ac97057c0f381e92c9608fc0228028ac973cac0af80a707fe0fb4160800f053259640f180431efe54ae0f68be8a7ff0114b2e511f869234224efc24113bd226e160872e8d9f20541d5415f82be029c367889a93bf1ab41fd86070e0a1a54415882507491b3e0af89df014d057e0af86cf152f239c546c6ad0f521b54525c4d50e01289635686890e0127e698c826a8d9f029c79780f91df9057e367853502bd1b3e367815f82be029c265889bacce3b62367c15f09961b3c0538ed91e0a3b9c3bb86c50d3e5944a7b46cf82be029c3678ed90a6e59a2367c1e903ce4f0c05384c301f23c9a0afc0a703ce07a4367889b1db23bd49e18ee729ee53b44728f05130a057a44dc89b014d277e07b96628d9f029c34e81e703c61b3c37782af130a4db4472889b1db23b8401c952b090e53ec77385851e12013c1b0c36102ad1b3e36289df130a1b3c44d815f8cde1e2c0af49df8d92079c0f4936d11ca244444d8ed91dd63b84a9582411dce013c014489b81ee041cb258f2a8d9f3c1407b8f3682bf14d477c40a79e42595c5468fff1e42239c1ff83ed0d9e029c11f82410582) (q (ReplayFast.packedGroup 6 0x1ac49c7516980ba53628aec03f22b9078601e916882230784088486588f22192272c47909c9413631d904ca06310dc81850158c7e40529f1c63f0bd1202e325880a9ea7188c7a9507580d641d29f0c03f27c14f6e30b95d6a7871b54a8053ad8982547a9afc03d26bd4e4620b95eaa70718a4abc534788862602990d33d283124860f18920a5e3107c0fe521b8c9a402a4a9c6bb12a50d060298340a39b137c9a3495580ee25528b5c4432c7141b63218666a0d34c040ff8097270d41660a48200a09b10f442a50318c6e5592816c64108960e4280ac4e70ac2151a805c44d01be084a803d21b0a453ffe21295bc9fef203c1d54ff383224c822f4c6230ac2198a1bdd30710ae214c2f4837b123d3f7660e84511ead25ae2b480918a8e17d43314035812200d44b54fd58c86223c3344f978c9e11441c84f858be217ec7bfc7ef2b813dd60bf8449074d3d763a980c89eaf4c3c60e480b8ebe202c1cd4f5389ce15842934f47989602b47394f41901a20ca793c80d07353c26037947a9dcf3b9c2a34f0580a25294ae54ef588a230723acc7590d293bae2b187329dcf01c4a444861889e1d544304ee188a2193c06483910e9a54d276ec45123990e1e288851b0c190e161c383df07092bee1ee85ee93a701744e94a8d8d3a51e4a8f491ba6da239448d495380a2254a04ac69901291f36901864509b21ac4a1e93470c4e15e4abd46758d621344978807709424f44303c62709ce47221ffc34d04a50fee33a826a85e30dcc136415f8a2a1caa0a8c15107f6057c77c8eef05e203d476e415f85e20ffc1fa93910c0e1f349ed87cd02a20fec777815f00ae3bf429a8f050eee1b147e08f4100923bd477084bf1f791f360a883fb05e23b7402b8eeb00c23bac0af8eef1e8214d477a8f050cae2a3477e46578d3a12fc33b460782be015c00a8f5c85e301c4b2b853705e20fec0a88f051dde057c0f18ef90ef63f04015804d0092012c77a8ee11dce12e42c486ab22ba121c57d829312724db478480c51176261427889af0aba3bf432b88271e1d0fee7a381e703d201acb2a806b2cae01ac0538f4700ae3c9c7a984b728c2147c1fd81e903c602fc14984f11eba1f3413c86069ea73d1c9eb42798d5609e27a5c19f03a93d1e00a8041014d3c9e0f181e9057e02fa13cc03f04f10fee7d98ff7007e0fea57dd35f069a45aa3e6d02d01ea3d4a303c00f01ea3d1a28cc03f0d5650820b7c6d50c1505460b781511e96057a0a8c16f1f82181cb2b851902a1181e0a880710a310bc60f481e505e201bc0704519820e3d5a1fdc05703c607a406080bf09e20a4c15f8fb30d5609e6a149361284107c626d967882a3054413c805702be12dcaa18ff7097a3dfc7fd415182be054403a8f9703620fd40b78fc107fe01c417980211faa017413c86d500ae1ab430090592a8601f47fb88ab11524db44bc94fb202a402c80387050f2e1d9c34a87cd104e0e420a8c16f1f823f5402e827900ae079c0f181e9014e00a41fd90592a8608fc7fb8fb30d5607c47a581511f2e06c403e88ab26da23949f0942109e241b20a8cffb07da18041fa85f902a211ac33286591e4d05467fd86010bf2181c0a881cb0b3e3e14332865915f505460f385f903ca065c0a896411eea3e140de8a0083e31ab425e8ffb0f521464395416f802a029c02681031fee130400a80a70092040c7ba804b1f6601347fb827900ae07c40b7916d1fe507c6081801504f2015c5468ffb01de4f8a0b7c82d02de07c27bfc7a90a322892305c7a9152d09e613c84cb04f2057c02b84b721761304818427984f2040c7ff4279a7064ffc0af938304f2182c7e0804d205a3fdc07685371ea5182e0af938304f2182c02b81e703d23dfc9e18f41001e41347fd8fdd0d3e3d3a7bfd6571fee03b47a94f418d6e521a305c05720d20054a304279a706057c02b8279002a01c47ae93ac84f34e0c9ff8f410d3a4e0c0af860b1faa3fec02e8f4b009209e47ba4f4b9eba015a305d65701da3d2c3058f4f80ba19da7a0d38302be3f040248f4f01da50c47bf85371e813d3e7fd853701d63d3aa18d3ff01da182c36287771f794ffe2a28535275b3fec7abc0ed1ead182e30586010bf2181cb2693aca7074e0c0af804d0a9201e40f284e318394f8eb2b8f4ea7074ffc0af943100ae078c0f48107017e4e0c9b093e2a86351840af53ff82be015c0839058a7c713c428c851f1ff6505c7fb538380ae0a4c15f89251f6541660f181e920b141b614980c6a0d3146428f902ca0b300ac01980311fee3ecc28f82bf018d412627890398d3a50a281ac4cf2cf14056366922704d60b647a7500f899e3e8e28a93a893bf012c7d141f1a02a0fd4300882b201e07c47cb86d707fe17e430380771e263f044ef80a705f216fc9c9804d00924e0c7c285af0cae198c2ce8ec086c3013c1b0500380a60d827f3c2bd0a3203124d5c9ab2aed3f8e29b82fc9f8f061c0ea4fb98f561b5c54b4fa38d720afc12f4f859eea16247fb4f5d8a325182799c3cd2a593cbe0f181e5145e085452d4f0185fa0c92631c7ab0d5a4dc24fcc1e503c619b21fdc1e703d21a440144361856e584a02bc3fb18c641241b089f9206a015c7e3803f07f612dc78093b51e5e3e1402b8fc718c641241fd84d520b227e481a86ab007e12dc201860b03ce180430388ab26da) (ReplayFast.packedGroup 6 0x5e1e23e8508af0b0d0429255658e5e559475d564bac9636941888e96a6ff122c9bf5783a7ee224493c57818d6a1cb2bbfc28d2c2d5df6121824105e95dee27691c8aef3105c1888719127a5ddea558844aeeb0d8cbb1825eaee71ae439648598ff22162139c32d0fda1fa41395449907e5122bb8c75d0ec61a52bb7c18d031200a2b96c0df24364f0403982f2acc720f4b3156ff8092012c1b453c1ae5a0be2148c6272781027604e8290a20b5bfc88280e301de44b2b1bc62b084658dabb6c5810c195dae32696d4aed309941d3567da706108c0f1862b22b22484104967d2a3956be2a384ed2b5d541ebb1950706c55d9e2b184e70c8a3b9abb2d40129565d62bb1c3630d7a0d9ab6bc64d2dad5d86211814706d2012c0fc575f8e765d7ca4a92a2aebf1c6439d92a126aa4a8abaec417054e52ac425575b86ca1014123827b0545238630d871710950f9647083e4aeb302bc38e82a4aeaf09f49c84507854e544448085ed121e141abaac61d015a5632ba9c8691eb95d06ba0884885bb10ec48182dc827304e41b35733888a5ccaba8c8812dd55d3ea7386071b895d36440961aae971114442961aae931bfc41c574788761cec16f574588864c3aba1c6270a415d062f08856ae77110cb9d5391882e4e44a559544ae7f10cc21d8e6eae7b193498e573b81962592b9cc44326095cde4458320ae6b18142fb859eae6722143a9558d8aa60c2c21d873b2b195cc6a44801528c558aeb158d4ea7df0fcc12193ef2db105f60be9164ae5f26444c3572d8ec654b4179549983065262b2ad6551a9d5caeabe846cadcf108412b96e6ae53110c23746dd8dba1d9ab93cc790e763092b92c5fd2e4702cc05057218fde4efab8fc39322c95c762b187c0874b15fc40387e907495c6e3919719ad121a52b8bc141010d5c5606488232c815c4e19683a6ae23154c283570f834e42b2b86c64d2e17178c036930eae1310840a380b703f15c1e0418937008607e2b82c9c32e074c1c81857018bf6178a107c1e5041e082a8b9c3930415441684d910501f645cab7fd09b211e03a486656fd861635e2b7dc041010900d62c58034adb3192c405875906f95b3639d87170aa64d4ca0187910c5e0f6c4cf930f12065b629f2c355080901be0bf806f1ee91b8632685e32d9a4c3a037c3ab0dc24f94037820aadf30cb440783a8adef019c0cd4385922a0e12b7ac44508dd5bce00c819aade30be417986dd2ddf01a4a9656ed896e1bbab75c80f1f2d5ba62c392b0a9cf18dc803532f889a4cba393c72729cd5b9e05b82c0adcb056c2f156e3817a18ac39956e190fa1d4ab69c32d2d7a26ec41e96d2adb75b6c0cd56df96b20ee46a056dda8a21f92b6dc32f02260d8a992c64f01923e5c2f1930f0e6a1fcc0ad80cb26495b6606582dead7724042a696baadaf0fc419796d587264c3a8bdd13501c645eab69c32d1376111c41f8272ada306040ea56cf8fde05141b45579884255e41b156cd82ee0e4a9e5c45127953b8606487471dc10a3e1479688ad971f6cb5356af87e60b223a9c7532d5d5b26032806d03a55b1e2a6812d88fe1412094c12d000604a2430c2452d091d5618c8287089e1d5443096750dc24d3ab62c18124355b0e27f92a8ad833c4c1d656bf907e0a2c20256bd884209643f68364ad7711fc487850486f71914a9f42dd86f60b72047c17d011d5ae60328086ad6f1c6413e82a2a7970e4c9e5567f817a59fab5ac2590fda0da2b59c31f0f815ac60bb95b28727036c1c956af8c960df24bbc1db12ee0752b56c57929895aae4e28848a99f0374a6756a983ce0cbc997438985b60f8c1c4569181b25a42b53c25702820da2b52d26123de0dcc95b5637828e58dab51d489002a5212b50c2c90f5e0b02b4fc64f26394da69b4871ead3b04d40a38028ad37189cb265699885a10bc65a5697860e0c4c70756958dba01cc9f2569387f20fac1b2569181a600a2b47c5e32676066a1d2c331074926ae4d5935ead1b1c646dc53ef86621fa49f7568b8c36187c633568989da0cdab43cd012ba233b2b42c32f00515a0e9c18e8aad03189c24595d30b3959fe3158200acfb04d4014567b861a3452b3ac2f52cea0be2b3cc04d09c559ce980967303fd59de217842b199d59962169664aceb01bca9656738092030ab35c1ff26020124a42566990fa3d72b32c42b1bc9598e1988404acc355e41b5565d880a4d041458694acaf008c0cd5655860e348ab26c48b0a41592e189830d1b955906327845110cd4cce30b93328ec31d8434a562b862635e2834c62920d1551638e9544ac2321f49bd54058abe5012b05c425017a0b1aaf5c7350191271e02589c6a707108c9c155d78e2e154c98495d0aba7180c29055d18e2e5842ae0c1450b4556f61a0825f008a138aabdc48b0b4509ce34a880904e60ea2abcc3f9059155de3ee952eaacb1c649504813858a0b241438324901320244098694aa8b02bc15355358e921d3c34a551d88464c02a80c6450a8d539e210831904b20a1c161474b8e961d4434a54d98876582a4b5c63f12d52a362658a8c9e571b24795409f83c6027aa3dc05d2a894f9e25f93e6a6f312fc9bc4209802e0822803c43b2ba13f062739006812b1b1404a46759f8219d2a30c69b2cdd0ffe35483fea8631604b1553ff8af2574a6fec4231bf914ae265852aa71f))))) (q (q (q (ReplayFast.packedGroup 6 0x3404bf0845f125624b498389c52d0e4c0c8ac862b1946331438c93db1092506467a85e10fb60f3409f95dd261a333c3fc8cfa90a74df457793f705ba5b541d9968d045a10c4206831308be24ac4969307138a57444298bbf202e4c0c9c48eaf27b60f4c7185017881a4fdc1d9843108be24b44e295d112560c8c80b95651b71405e0f29159202e348a5dfcaef265a4c0c5df4853adaa0564612972729ce214c3268c730fe60604a798c6f07a64f6c61a56d587663a5c11682330862103463c8bcf2daa1134b1c96fd13ba229cb15845eadfb5f141e68e6cadab103421883b32d2e117c495892d260e2714326931d1cda5f14b1c83e703fa3b0c9ed83d31c810b7616e92a32d195b3635a87f085bb4df416e8d792d1a08b4189840d2f3e2feab46caef1a9d0b7657782dd26a7353c951c22119212dfe315813b300d0b769be82dc926324c481842dd95de592c5bf8d7927ee5a34191822d081a5e0c326931d05ba4d4c950872f2fe24564951873b2e9d4d4e38c8ebb2f7645646c742dd9822311416e8c2496ff2bbca378d7926a65b34185937d16fd5b365778159265a4c0c5df946f27ee4df438b861b0aa62dfcbdf873b2df94d4e6bc8aef02b24cb49818bbf28de4fdc224937d28de2dfcbe9935296ff37cc1198b7ea6a75f04b664bbf9d0608cc5df532d95de51bc9be8aef2c964fdcb46832304662dacbaf8b7ea0b310341da93db265a50ba577d821302255bc6bc8aef26a65efcb6a930307aa21acc0b90590e760c2c2a9861b0e2e5bf6ac695970f2203941ed9312adab0f54336535390d60f241e198170cda5bf439d843b260641642a987172b2e4d4c209863b19894166676821b177d2bbe6bc9821302255bc20e844308e20bfc1e5982907aa4c0cbdf844307661074577905907a2376282cc44310d65b341e88e3095df4c0c4358413303a0cac5778b7f155605d4be48e051c124164a3886492da92bbe195930310d65b345df8aef02ea3abc326905928e25b52c14c3d530295b96a39864d2dc96086c088d79083a11bc221956f303260a4c10930325e221ac69a8d231ada3594b0a86170e2e028cac655a38fde568ac14d56f08e60bfc20e846f0886104cc10979fa60621ac691979f1ac960764358de52f3e397ac08d81107aa11ccc0e8321088211bc20f9820b04f6074c1058258dca20e2c11d4ab054960865fd82151921607e65a821518496076c0883d5303955d613e9574b03b603c2395811b0226062c0dc16928e560665ac821b1921605e65a821b16fd6046c08981596b2089c5fd42dd8e761c6413e82dd11f6267caf680ff0f21604e0c2806503b15ee609e96152c36541e1f8950683a301040e8433d83ba5ee419e81f2acff1094b3f5811a8aa603e9be8320b01b4c0c718580b87ae5b7c93c50598c52109405b9058b013110cad2550388861e220b8c43702e10a56207829506920ceca8157d1887e5f4213fcf7505ce58f2052c27f014a0a9ac03c0b903f506460c8921aae9f37641da8de4a02f11549fb873b25464c1c80b97f125423aec38c8d8f0e324f6cba78dbeb00b10344245803809a5212c00c80710221c8abffc629239105f61c9817d00515ff62c0811d07fa1832a1dc6df28755fee13e840f10bd515620f9454ac171ca4b0557f98fc633d2bfbc41310955406bcd9500afeb005c0118154afe702dc1004845938a21141a1d36710be0d0c15156b78e32105c4e296b70bca2122bf8d3550e0a5f2ab5bc27d082e4d9c42f833b2d6d5a366d28e9727ee3a646f983232ebd3aee75d87172d193aee75d8dcaafdf19340f193410c562484273933b2ed55fb629c837cafd714e44b657e98d721caabf3c02500420382bb4c3e306525da416d57e5901a53cabf1c80f10cd558621995608faf1f5c2c082baafc333741898d00869f0cac1a747bd8eae1ef2172c5f105c95f7e223934eafbb135c04257dbafb604040839098afb7453407c90f090b3008c06041758fc6185c091958082e318dc42c400982ea00240b857d98f8a14e43de57abaf5609dabebc4132ba15f563ef952eafa75a5c1858e96afa30f2c236537588864dd2ac7c4432b1d5f3e02080c0af9b1c5cac657cb8d021d9abe4c16328e55f1e19983aaaf8b3b3c8188ec8af87056c0ea42ed81920bb44b654d78daa1a5219ec347067a535c15057b9881e5ee2be0c42d08763a62bdfd73f1bca10dc70857bd8896203c4408390af7736641da8da485df079441d84510c9e25b406482fb0bc65c2c0cd8119080a0276177809caaeb10cc39d86372ae95ee646688d3123e23fc1f1833b054151ce21b87f928e640c2bdbc2c10d725eb2bdac2c32f67012cbd8c6b304c15ebe89a94b724315eae3f997aaaf5b011413056c1902a061cb6057ab8fb620cabd4c64529e536060928d80abc3187c09295e08fff014c3ff57a78636110423657a588820c5c23657a38032007c04157a18fd61a52bcfc5532ba95bf6b7e8d22af3b009400d80c0a2fb012c02483628ec344e486e80e322f91d6e3ad8760ade75e5cb7980c2af3712942b9579988160a9abcbc01d002a030abcac0410909169631385290c061692bc9c4232f1d5e46bba804506c55e3e09e95072c295e36282954d28015b7eb6f8d4eaf1755b417e419d8082067404357899e1621047814ebb8e3a3aea275c28d016a13aa14bc2971089) (q (ReplayFast.packedGroup 6 0x1c5c058878f1342233c9b389c503e60a941a688e09ae3170c6998d7517f2344c38b954e9a7361f46b8847f310a35f469c87170fc64b526b8cd6f1ae234c438b886b257e48fc1a492fab10b11fc2e198831aea56648b58625192608545fe58838e2e21ac96c55219aaa355c87c952131032064ac48c1caa431114aca95f708de34b45f9841d2ab2343287cd16b18392d565aa8d5d1aaa1c5cc3d8d5721f235644068d5f10d64b6495f923f2a424bea87cc5c516a135ae20d984708dd2d56c3d988121f235bc5aa87170b9635ac4068d7110d6071495f50f988fe17442e18b5b16ae1c5c40690f925b162065a985d11ac161fe5ad8d6f0b9618842ce85791ae961f6c23961ab0f71884c3d550b8c46542c331587b8b3a17ec33358798c4e55fac3bc3eb07ce1bf429b978b05fa20544aa5875887e0f2c235532188120c3c38c9320b0e71884986587187aa222cba4586f802e005404095648e0f5924395883f0e0d5f2619597c8b0db1594a08586ba6fa58d2c34c3b508bd51d613e9475200d619e21e8206adf30f1cb7c420983c60822b6ac4352da9619620f9728ad6304ccb58568b8c225a2ac31c62120d90ffe01d83feaeff035cbbf428f8eba0a3ac30c031001d588e206962290c3108cb4e886106d5617e21b8dde9bd310c4216842b1bd16176c2e85d30b9e355ac2ecb550b9a2d42c17c241305d616e20b8846ad9f0f4cb67432f82620cbac2cd10501da039c07a9094b0af17fc3048546ad27254cb495089820e0404844585580ea12d2c29c01d002a02fac28c6e30d290cc61228330ae33013424f433187f20cc4b8c53b3a7661baab8dd71b1aae17046ac571b8b9a171c6b55661acc21272145c69505165c6ac27c239309b08d45a7584b925a117ac24c6810969611e1f883e706c961163638a8c8047008c00c80c2b07b08fcc1e5843ac6a4564baf414d8836516209cc42102720d941b48245029a5b5a09cc42101b6035411f82570726218409c5841a37e07b48a354ed899253b2c1fd69d260160f612182c2b077084441a58398d721cc2c1bc1c116a160d6b7f9484b0671c3c0a8432f8b020cbac18d831180e0c1c6005831861a0c0c60d582f8dc61c82c16c4c12a4160ae9d4849b27e61aec1b45829846a08bc58958278d621282c10cc57015a3a1a5d3cba7174a17247444ba78b9e17045d3566180a65982848d0912192040486e581d845e088c5ea5819846a506e1118b2ca65b4cb4a0d80ff0212423ac0bc49f00361a52b2cc6872cb148b635c9522865f0cbc91640e1802e00540705815847208bc6255811847208bc5f8580b8c96590422882110bc55976210965cb00f299c1808a64ad875b0c95940c78036031a6d5c6b70935239e27f8daa814f239c053549f839e0734a4f57e780d6011404357e1808a5ae2a19c83b065a50cabe9c22f18755f160a0813107255986210804d00a25982be0c22d14295efe25a868b0b055eee0568c06af5f14b48e457a1adee5e82b42d3412d0a1012bd0cd1b0606342a394c7290ac65b8abcfc2390446321abc1d59b19ad5dc6acd8c9caebf1944a3757278be60472b7ecc81060231fab7bc30d060e341ab2bc01d2cad5bd65ba959b17455bae00f801502ad5b5631c8169040d5a363f397a0ad0f151c306857b2ee123f6af688fd200d592e1f38390ac5721ac803562188265202ab2d38503b50e661cc9454aaaf401ca40d34b2ba14ffe9a58848a7df1ad4347c68f0e55027616e809d26a54a667128221198946ae0c1827107593efea5b953b03f10b7616e83d5013a606263cd17b21b1314e20995968fab18a49ff43718c5207fa16ec2dd06e211d620f96f4884f5f9c34a42ef8d7a1fc204ec2dd10760dc432784510bc625b40f182ef013a108c09e961507a64d0404b808f073f01040ed409d85ba114432785e305de05dcb75883b06e203243ea94552c5625b43388f97073e0274212842724a211d4295cd411a6a0ed46a74475a026056c3f99279104a207c63c81cb25324a9486c91ab0d921a6c29580f700ba00bc7df97ae884f0dc43ea94551af221e46a7409d83c64d04202948101390bbe16e845105f65bac41d83710c9e1f54a2a962b0bc65c2c0f1842718a60464089847508460bbc20281f927de0ac43f6836a88eb5b7c1eb980b2192468c0da8474929f09f443147d5929e1f52a40c393283302dc09d81f8884f1144b7582fb03350e7e1cf8426929f0b741b8841f2e520f441cccf97083e5ca4228864f0bc60e64b85896d0192078c41d8427080a027415681f905f64f1a1b8c371129d4cb6a0d909501fa433280bd01701fe041484847d58faa0b7280bd13901ee4372517ca2f045a2b521b8c37105ba111420e982908dd31e60e685e298a75e8cb7b4bbf808a020a577c023003e03823eac2ed0649109e08c82ba86e3609c78e82dd302a609c7cb80c9084e0f4c16e9815304e193c98e87d526f60dc24a7cd4f045a2fea213c4510c9e079441d896d263a178c04e8177084d1f566d2822d18210dc63ea8719082e0b7478e80c912da253c06587352c960c8c5778c53184a3114b32887904fa404c93c925106e2218a577c22d015639345778df28fab3a5c1168c78884f109ca4042bb8faa0aea577c27d0866588216ec2dd1af5214e20886192aad0b7616e83b315de4fdc429946f1e3a5a341108431081a) (ReplayFast.packedGroup 6 0x34ecab690b506e64312753c4c130fa4b6491092d5038e21e401898892205122624484c130fa071c75392dd244a084401891e9231a0dbc1b9956d24b53a9e38b8ea689131c6438b90bf09123a9e43b88791a924f8c6a74489a1fe43ac2c38519007e1222750d27924e63a843b6853524e93a8693c92730f0649ba6d8c34d235d36be0d690b08c070a1c35686b320ea14d4c3b82c8845300fc12a41318b5a0b7435886ad0d661bf4412881d0da620840988d2d0452208440e88250dfa1acc35686b105ba16b46a388791a7a0ed4c3e92bf243a1c5c38c827884531bf44078d5f0dfa20546ac88210da6207441286fd0d661ab435882dd0b5a04c46a387f3045234b420688790c6e57744ea89c527b657446ab8d5530f6189c6ad859d046e17ec98e8b5084531bf460e41319a8e0ce434b88790262180c5db822898b727544e28f1484532d4469e832d06ca108c1148bf2976f0ee45a84603b0fa4afc90e87170e3200fc96b413186d2611c3438685026258bc0a096cf0c060dbc60e963927962062301c8790c062edc62d87190462302461e832d2d79316e6b4823118b52ede72c8ea1065a35a4b5e87191b5d180e43c8603102a39546b4871727c6394a301c6870c06190460e83931fb9180e34298808b5b1bec37e8d5d0b5a5cac40e88250d661bec35882dd308e35443018d75102a350c2f4962f17fa58e410b8c928c07170c2e38d790c0661fa5adc6232bd1180eb678d6e8bd30ee45ad45adae56208440e88250dfa1acc37d86ad0d620b74c3e85ad227a13042f48e8d2d9e459c301988310824cdc86f45e9b0fa11fcc428e848b5b208440e88250d5a1ac437e86b30df60b74c3e972b0fe639ec8708ea3255e560c4378ea91d4e3ab4a9085c5176e58bc62f842b255e21bc75686410aee185c2068369023e161c95d85ad0bd23a7a2d6c1dd0e3a13cc27f8db103e65af44668329118e22642d68382a27b208440e88250d6261e489e92afadd24b0a89ec81d104a1ab435986fb0d6261e42e190e12e560da44379887255e44f49fb954f2dd561e6b95881d104a1acc1b488210df61ac435690e130f20504c459887255e44f49fb8eb0b1174ac4260889f21c561e66b785d116b54386358972b22ce207441286b306d2052cb6786fd0df661e4957988b09824cdc87058798d625cac8b3881d104a1acc1b4814b2d9e208435686fd0df661e4c46988731156236c41988b976e08a462f588389824cdc871572b8df634dc37e86fb1aba620cb955889b0f20d2491288412441180e301913d255e3a1426086272e86438483a8528b10f209435686fd0d62210495684c121be01acaaf5883903a1ac441088250dfa1acc37d86ad05ba3544c4398891a860ed4c41887b30f635e2c44c6fb05ba3544410881d104a1bf435986ad0d6220544078d7d10de62241a49883a5624afc2609882b1131ac435686b3244a48fc2609203217d621e37d82dd1aa21ac440e85a30fe6621c1da83bb1a862d6c40a880f027e35d46be8bfd0c6e21bc13b934b2bb9621e37d82dd1aa21ac43568825103a44f495793f71acd5cae40e88250df61ac416e972b1aa235bc3f198871a860ed495793f789824fdac43c8150b8635d2c42c5cd27c63a5a9fbc821103a209437d82dd2586438443d9203101a4f8c9fb58839082438c90e834d00d6557c8da587db0f24abab95c81d104a1bec35882dd2e5635bac3cd2b110824ab289ed2bb255e12e426084ff256a438483a913cae571f8c6a88d6708fe4abc2e183b51aea20546a156eb9d7e11fc76355838b8221b4753554f901a3ada753cead101a3a9a85fd0c1108242faa90c80f1cb5180e30185f50b394d9e6e0871d1d614d861178be4a5ff5ca4239841d06410ab630282aca1f317ec3314d778aae154474f4d699ad24bea6b8d6eb2abd347ec29922e979f2f1c5e785cd176d2d56b948c1c91a7189c2ce478f801e4bac1a492b68d07560c4aa40938b0e024a29dd65f09090b7635886ad0df61acc37e86830d0a209440e86d310421b943c793e30dca2084369881d104a1a1434186fd0d661bec35686b10f1e2d546b182dd0a76173c2c285cd16a243e4b8d453b88aa34e438c82dd1a3e1074b95861105fe0c5c97f80a3017a35c431385a30b3a047c2fd86030af25d0c2a4853b0b8e50e229dcbf91a4210640f988d311461e4c39a873b0a7635da97fd6310c56189c6b8c22f17ed347e6868d110b8e189cabf8d1296ab1b9441086d3103a209434286830dfa1acc37d86ad0d621e3c6ae8b551af112269b0848896ab17342e38d6f30f235d23c7c78f16aa347c6ae8d6f1af2174c2e38b5b1aea4bc48b58d6b97fa08646494d1f9a3e1c5c22a8d391ac721dc04e4d39a5f64afc91f92d9069200fc9e488e904224f148fc8d2f83660f0268fcb551aaa35946b085d30b8e2d4c6b192f122d62fd410c8c8a96ab2d543f18d1f1ad634ba68fcd390e2e347c6ad88771ad3161c96c4d1f88fe620c2e685c31af620346b94b5596aa347c69ccd5d0b9a35e268fc71725f64b5443b847f1ab52d566aa85cd1ac91e3e5aa987b2a4261f43c78d2f1ace35843f18d390e32343c20e956f1b66347c2228d690ece21ac39d92fe9a734bec43585c31ad220346b1478fb0fa524c2a4987b13360bfc30d8d39088a142cafb880d08de1cd4203841d1ae235bc6988bf71a22))) (q (ReplayFast.packedGroup 6 0x1b4c380800d104a207441085630da61c0482b825d25221f0410886750a8a47bcb529261077a461c02d8917059e4cc2272c1310942127c31386d30e020034412881d10424e3c3d5905725d61ccc108867502565a94c30918d001d0b7609884a1093e189c3698701001a207441090ff1e2219d410890c7216e06cc031837305ba4e3c631879f0e6643f409586cd21820d241de94092a610b764108131093e436416e85152a865f6a16ec82121b204c4369870105ba15143ce90a101ea43c216ed0d90f82521c29b909901ce4282133ca6d14de0ed4535425d867209843c7400d90422094815800d205209743e690e284bb003441088250da6097489f80fb01f24adc9c7927884bb2084412800d28a6041495b412b856a0d02006c82510420b74871800d020649e2006c821104a4ac440e92c305ba438c9d6893f116200cc133800d23c606c402d807c801b208441285ad256e207416e90e304ce04c436987f302b6084437f896f24a60034960854501de45fa006c05d256e4ac496193ad127626a49cc936f126a25e401986a7255e40a481387350d9a146490e823f04ba0ce43f2867b0f8e1f2c34a800d236a0d84027835f06aa5a2412f83f32d7d00360de89b9025204ac2ef8613001a18c42a884e512be16c212ed2b7255e4ac4bd8825d2f66013c15b913f0a4a168c95f84fb0ede3ac22d6c1310da61edc5254519a2ba09ac149944285bb099c410881d104a4abc95892c302621b4c16e92790a32456c95b45198a3215562d492028a33146432c85d48a331a9c4b1936d090253ec27c84fb007e4afc89f89df24390b76410882505ba4adc28c8101227d1466410882505ba4adc133881d2562010428c92bf2586277c90e803f29f624fc450893512f21b4c2aa92530b5a4b049138063240616f487045ad8f2e136454b455592de478c32c81ad01251466410882505ba4adc133881d25864ac435392af0f0e13e42408939127626444d485190e3e19ec3f283390aaa5ec490e45559042207441292af2562099c8ae851985260a6ca93921c85bb099c412881d10424b0c95886a702621b4c27087010f521e7495f92c105ba41d489f42dd89fe00e44c9892884cf209441092b102621b4c25b84c10972438c95b853722fe443c93c907501ce44fa098c519091204c42d682dd0d621ab435986fd104a207436988210422480c1338815101a5bbc2aa84b9001e00fc301876d2d4a47bc97581b323191db685f884123da0dcc92f46038262208441286ad0d620b742d685190dfa084413384892406205440686d32dde155425c881d256a210495b45558c061db42aa837325521e0c9584555a17e4b342aa854b1a82542c69f476da4b61e0c92a4603a3d21e0c8f24519891216b416e86b10d5a1bf441286d30c06146495682112406479c40a880d2dde238c85f4519826212e430184890b5a0b7435686fd104a1b4c1089203102a2034b7790bf04ce4acc92e837323d5099e133848905ba1bec28c460384ce122409882dd0d621ab437d882125b212e49748519864a180c19342678d621ab43598825103a2084133891911ca14643b692bf247e4b6475492fa8edb14643698489104a1bf435686b105ba16b490188152dde203410890bf1a5e0b742d684891042207441286fd0d661ab40988267123223949018815101a42fc28c86d32dde084425c8d6921621de43b692b30a6a4ae23b6c373240e3aa493245198da61224410881d104a1a5c37e86b30d5a1ac416e85ad0262099c48c88e524062054b77880d042214643c191028a3314643b692248a3312e428c476da5624b7494383490536093a133c489026216b416e86b10d5a1acc37e8697104a207436988210422480c40a880d2dde1db425c8267135a22843b8476d84221e1485f876d1a5f4ab48f388e386e649623c2d2b125ba48948f48ead24b51db63c1876d0f0a49ec29a928084cf1b4c2449203102a5bbc40686fd042204c42d682dd0d5a1acc34b8825103a208425c826711c61dc66b48d2f0a3242fc3b687851d420dcc86245198a32003c90c85350ee2490228cc03f0a320944129829b226a41d43c74d2f826212e4369848924062054b7786fd042216b435886ad0d661a5c412881d104242c4697923f1a720c3c28c4d2f84221de469790750a6a454c94f923a9ad343846b491e123ea3aa48e750e1a3fa478c75491d09ad31e148704267826212e4369848924062054b77880d0dfa08442d682dd0d5a209440e882112f235a413391038eda1e1475090bf218a0dcc870c84123b543169268535248d42fe69d88731a89099e369848924062054b7786fd042216b416e86ad0d66209440e882104ce49448ef8ea124324a94756c1b306e60d241de426784221dc4756826723f614d48f74eada4c214d493542678422018c13383732d4a14d496042679a760c241334d6992f204c425c86d30912480c40a96ef0dfa08442d686b10d5a1acc34b8825103a20848588ead257e48fc6b4926925f647e41a487e50cf2499a858cea124224a748ec924b007e06cc7e14ead89121bf410885ad0d5a1acc412881d0ef234bc83a85350a6e454c073918a9a5f003c95992e523d60d2422c8d2e9d5300fc9e44489826216b416e86b10d5a1acc37e8697104a207441084889d4f5144129448989123a9c86f90fb10d621e46a9880f0422) (q (ReplayFast.packedGroup 6 0x2544c2898326da24e479682b50f7e2a0c44a87c90fbe414c69b8259287500167549047009640bc34e8917107e20ec36d80050ed21e043b38ffd056a0ba47968fdf132624e2002c04b047e20f441f86db0d2a09647549047135640bc34e89170cde26149b689391e5a0ad47fe80050d923f7c33880f11eb10016828902f26da411c34e84770bee18142ce94fb0b0e00142408d310e265f528f5c9852a2d26ae7549047205e20fc41e823f0d7a53f434a8f810d860aba025d02f1d52411c34e9027122e08fc0258f2d23ce412c27f893926da26144d590510d7a2d1c6878fdf0e323caa4d5c7db1355479e41f98388097012c12f86bd13be412c81389aba0a240bc2fb86050b3a161c6b0871d1a2119e634e935f13564db433c948ea3cb4da449c51e3820240028edc2b52316096c99580c4a3a320fcbf451cf907e1ae415b8730a37b04047fc51b5a0de277c79d518b856a52e28c3c5871aad24e601c8938a30b0b4c28f517f89f213ec8bdcf8713be3c5a8b3c6bd29fa0d6cb9a87f0977f07245df515d950655dc6b75103a976440a89fcd570fc634b21acc04506b2073cbd18154a27b245c37451358bfe0fdc28f510f930a0252881cd5310da353a87ec3a92845438e7f087f307ee0ff480e83a906ea350a36ec83f10760ba436e50e19e06238c77850c7809e4fd2862c3ef07ee11aa85fcf8729fa41ba858d0432a3e4212814c1c31289409e30485f70a46277c290500f8a4e4ea2756c37308ae34ea48bc4b71d5a5f9c48b4fc385a234924a6cea91299149e30485f7200604ac2934ead89963aa475690330bfe08fc2fb883f0c12100c35f943b20c22d1c7f084b729ca4ea43ff900f1f86417a807c33929fa0d6c7c1901d037a25127e1c3390c0a1f6c2dc8359203a01ec4a2471f8e061dac38f49179d5a3aa425b8eff1dee1ffca7289170d361fbc78549179d523bfc4dc8ead1dee1e3c36d8f070d7e12dc36183411d523bfc20083ef201e03447e182c7131e245cb274fc38f1e1b6c78393a909e20d0414986bf1d523bfc20083ef201e03441638f03122e554278ecf071dda10041fb82f51d423bc2756c4bf1d5212dc26097e71dfd3aa611f86b3127d3a861688d189ad34034337953d130934e63b58535201134be0199446968f20fc41e9850952f20fcbb9872b057e13c476d80392071292e41f95050cde1da45258a9727d2413c0af906a952f20fc802815f1ff9292e3c5877520110bbe261883f0c12100c2ff85f7047e0bbc7f6943b0d721af47f28feb0f0226d6a5693ac85df130c34e8033107a1b1cb3782af130a3dc49b68359136a53ec2c282ef1fd526e62628efa936b1a74261952483531b2402e8ff900661a744d4900d0dde1a744c2898b26da538ca92935f0f9616147bb81a1009e0d640aa811303523e624d4c69d107a0d6c35e87f10b0a121c4c9d3572a2d264629b80ed1eb5253635f9001129a3cc4a43895f820e411a4a6c0f9200124fe41f883d29ad24ee02582b52909238e3d888e2925320fc30484030bfe17dca1d903e91ef3f94009805d099625321d0c78f0d7e20fc30484030bfe17dc11f943b0db60e8483e876b00250e863c786db11ee41ac7f4869900ba132c1d048f78d7e11f43b587751252412ca94948711ee3cd4a71802d099651ea49cc4ff285124d629b8f5a92533f7c7ed900f1fc9246602e83a091c720fc471479b8db61e3c3cd4917907e1da43b58f0311c70adcbb9489f8a6a3c1a3e5c4c329e91f1e34c966c8f3f12fc262902e8f3b58d478e479b8a6a40ba3c7c83f107a08fc35f86948d431a842c384f90901022e41f883d047e022c34a86c30db64ef49f4903a8f0b41ac4d7903681171ae435e808b0d923f947f587811369022e045936b20dd1e0e80f84dd20350b3e03082cf07f51de635d98728ee3222c1e897a68edb107c0fc46138b0e1a9c3f2435586aa0452301c6d10f361c022eac359296d0fee36483fa8b5b107418e84708a3f178c60e451988a25d32272c6430886178a19bc4e7276d095601d86a904a90b76bcf935285a7019c02193dc84bb0c4c1df405f896e1a0c410800d04ba0b4c0288047103a2094029804d02621b4c25b8701066e4e3c3d482c502621b4c380879d0f52208400682dd104a084429b805f03ae0bdc5a38b49060645ea19bc2dd06d212dc10881d716961e3c26390ff0692430216ec1c7037e42b2169c25d096e0034412881d10420b4c16e8043008a480c3418815096e08441b483370972139491243378f1e5a9469442d3896e1a0c12e82d3008204c436984b70e021edc3d48045058a00ac00d833689cb168c96e91bd069211b62c58d30866f04c436987010f3a1edc3d4800d104a20744109203042214dc40382f70a5a1a54046833703420fcc1f5846d2f424a9492892191f86477a169c1310da612dc380879d0f6e1ea43b4882105a5097609886d3096e1c04410889f04ba0b743d481310da612dc3808821113e097416e879d0f6e1da4169c05f0a6e1394341805909824b6496d925b250e1c0c16944e58982461202fc1310da61c043ce87b70ed2208487d90d921fa084429b8703216e428402f82d30d06431a169c2d30d9a09acab8947e85bb0b7487584b921e10b7626384c12599097625b8131093e2084006889f05ba131c0e384e504ba145428f97db252109762728131093e) (ReplayFast.packedGroup 6 0x245c0028549204e096435e803900221b140d48917000a0c5430285f70b3a13e434c80450ede152481383fd131e4db4aa889bd12220a4c79d8f8d04b6462c1ac8dfd01890c5625586a084bf4db40d440398ede1cd438785490bee18147fc87bf201a13e401c425980220114002876f0e6a1c3c2a49027122e20fc41e823f0d2a097c12c82b51ff21efc27c84a71d3d0966022825f05261a64002891704b23ca427e80952e5e1c7a12cc04504be0a4c3628699000a245c27c871f131e06a64c2940a80230114002876f0e061c3c48b90330d4613e400890010352097c4e3829323ca3cc20d4c6bd20be001481984f90ede1cd43878549204e17dc302859d0b0e3ac43dd85871112024e32c8eae802340cc39a80050a92409c2fb860505fe1efc00886bd20be00e62ce85871d61004648b80050a92409c74f82ff0e6a0fdc11f8b472b7a3f849a782d11c050016002809300223aa418a40118352024c7549033000a00e448b80111356417c81985f7107618142ce85871aae210483287b908d235bc44887170ad63582008c0330d463aa448b901d04b23f8402e947b002222ac82f936d0d7a53f449c81e1138e445a12ccea9203a245c11f8f13168e0b9c35e8f5b20be016400841a99d52024c00289912001024e0d480930f3640ea049c1a9000a024c025889e812700cc0d480050072245c41d8259135614d483c83970ed21df43c0907f201211a444881c30ca2024a1cbc3971fd21b245464397aada0e5cc22907c8bab01741fd42598352001401c8699122e20fc41e85f70c0a08fc12c853520421c4c34a86bd0b3a245c81081c7006608fc41e883f0d321c4c34a86bd20f2024c3288587107617543b4877d20fe0bbc36487191fd2224468883171e251c4e37186df1fd2246483e45d5922e20fc41e823f0baa1af4a7e86951f161b0c7de45d5936a41e212cc1a9000a00e448b883f107a08fc12c86c30d2a1af408180331a7235a212cc0390d32245c12c936d130a1bb43c08d3884b3040c41f883d047e402436d93ad0d2a1af480641a9800a00e434c89170ed61b1412c804b035217547fc8ef11fea00cc3c286ed26da262ca718a8d122251ec389900c8bab001412c81a900961b1401c876b0baa1e149b6890900721a6448b823f13261bb44c1898b12f2538c4d4903d0d7a2d1c49495291fb526a634c89171272245c019903909e2071c488947b0f9601643898f3b12763d92389c23f0d7a53f43894993a032408c48894fd1ef1242600280390ed61b1402585d50f0a1c0c48b86990fb618142fb859d26da210485887b9150e45723c2c6c50ed61a6448b948e8bab00e434c8917291e3bdc01c86990e1e245c2fb860526da24e476d82b5138e1af478585870b3a1204bc4871d1e221ee46e041a980961b1401c876b0e061a6448b8909130a260c9b68979132a06a44d589930f0a3bdc785893926be3b6c2ea8ee293275524789478593564db401c8699122e1e148b48fdb1fd624e49af8f1f1ee2175615a85d48f0b00e44d5891713521e1411e8992935720f48b349a98a6e3d924c9d36d0d8a1dac38187db1326208c42090b093271f6c34c86e513261f24a978a870f7220ba4c9c5371ecd06a648b8ef104d206a47eb490980721a6489e44aba6da443a12cc0050096001417f86c500721dac34c891708020fdc2558ef70dda260c4bc890904b23f6a484c2d113a512ae48b89af1306265400286c500721dac38184ab0e82238e16682d11e263bb2255c917000a00e43b589af01da260c4ca86c50e0612aa3c2c5371e991c4e5a38f7089570bfc20083f70e8214dc9c982d11e263d3201ccea90072416c4ef88e31e62400407c831580963bfa01cc5350072238c81b906b0d8a012c7818033206e245c177906f29fa0abc7c342efa9f64d5ca0642e98dc6147489a404b89ae5f9a01cc315009600e480282ef26ae12aa01cc03920d6277c9168f3901f23c1a01cc9170d8a1ddc4d7898526da12ac174803300723c0c83a8f3485d312ac48b82e904be1af4a7d906e85d3011417444ab922e584c8f3802b20910c5648b840107ee08fc81b903b1ff21ae45a38fdb05ea0b4442d8d1d00ba135c77b404b922e08fc02582ef0f0a1ae45a3808a85df1a7448b94eb2011012e7548917107e182420185ff0bee08fc4c2936d009640144ef86b91e462d1ca1d80391fae40e427891d10f5a20bc4d488368097260c4bc823f009641ac35c8b471fd2282c29b8f62809726149b6869d122e1b143bb804b1aba135c17486b923a22a5c278803328510ba67818911151a42fa025c7770d8a20fc2008609107a100c1f785ff0bee08fc02586df28761c8c35e82c720de41d45468f0280971ddc4c38909130625e4149840107ee20ec13482f500963fb400982d10f5a349c18a886f210d09a620083f704b34e4c789404b88020fbc1fb82f500961eb41638fe520ea0b444e98f0280973aa448b883b00963fc44278d5f09ae20dc1778eec809720ec16889d31a4e347442784d71e21001648b883f0802182441e84030bfe0fdc2fb883b047e409c8178ea9208e012c002904b0d721cac8e78723168e50ec7fe86c30db63f7c17a9053209e0b444d78d271a3a260c25589791a421fe41344005809640bc75490470d3a11dc48b883f0c12100c2ff85f7047e1c3c4d59051000a413c381876b0d8a)))) (q (q (ReplayFast.packedGroup 6 0x3a4a7e8f81037e1b94002878f0d861ffc19c86bf0682245c41d8735012a3ff45258989278a4e641e085df08aa1164328905711221fbc4b8870a812b00e40418093203603a4a7e8f81037e00143ff8339122e04ac8018f2d209602544c288bf03da04a2074c083007200143c786c3122e41449b58039010600143c787ff0672414434d8985134e1f943e486df20a5024e01c8083000a1ffc3c786bf068217dc302835b218e41442d08f810e16162c2938ffd1d52411c36d904f0eee25c41e981b9178d020e00287ff01061afc02997208107001404186bf218e17dc30285a100a64efa041c0050106022e02986bf277d020e00284cf000a1ffc1f783fd06ce05143c786bf0682245c2008fa301a20b1c0468ea9011603a49ea800506823e8c20083ef0d7e0344163808d05fe245cc1b80830f7200143c786d906823e8c20083ef0d7e034416382ff122e43840498f0681d30fbc1fe8367028a0234045901f27aa20e436c87b92042024e3b58d5c81170fbc1fe8367028a4074c1b8efe81073c4487088411e1500f633288908073022c0498549000a00e40418005007a3c0c4ef90031db604047784093800a1e3c35f883f0c12100c2ff83f70bee0ff411f809301d23bcc5a3943b0db63bb41d48f0d06ea3c72074c083012700f400286bf107e182420185ff0bee08fc8018f03203e3aa45a3943b20b60e8447b40398a4e00e43854083807a041c07d900513be3c8a01ec549000a1e3c35f823f0e1e00f40418ea901163bfc3bf8ef108020fdc5a386db1dda1efc78382f51f85022e00284d32fcd020e75480050a92149c38587ff0d7e20fc30484030bfe17dc11f808a807b1c3c2a480050f1e1ffc35f883f0c12100c2ff85f7047e00f4041900f0a4e1bdc385808b807250ec9ea40838a9200143c78ea90db61efa01ec005007a25342a480050ffe0ce43c785270e1600e4041876f01161b6c008408b8da21b4c36b907d204240a47f44083800a1524293870b007200f435f823f1d5220fc30484030bfe17dc5a3943b21c6418201ec77f007a245c6ae403d800a129c3c74039800a1afc02985f70c0a3cda008c77f0ede4172002c0050a92020c7898077062a3aa40088005012600e40088005122e1dfc01e80050022041c7fc408380723aa40088005122e020c049877f0d32022c7fc8fdb059e01747aa86770a8a40ea045c0050072245c0088ea90106024c3bf8d2f26da2614795808b1fad024e08390008107020c7548011000a152481380ef01f63d6c49d8f30810700e400880050a92409c48b883f10761dfc34c80831fb63cac2ea8983059a25e412c84fd1e52271c49d86810d7a3d5481e916920761d9c3d188412085020e48b8011007200143bf803da95a34ba01cc011000a15248138259007240dc27d8f35020e401449d80ef1ebd00e612c8ea9002200142a49027122e20f411f89df0d72473c8e891e70e462d1c36d803909f63cc479c8f231e3e1a747a74039847e1ae45a380050a92409c8e78ea90022245c81983591ff23f6c02e885a80233aa40028549204e004401c803d1e063bdc4ef91d1072e3b6c3b486c5090500f60028549204e0fbc2fb823f008a01ac0498359072e03a479a80831ebe00f407a9004807b024c1ac839701d23cd4236823f107a20fc83586db0d2a1af4837869d00d601140028549204e245c4b9918b056a3f9412d80c5007a0ce409e867922fd11b602280050a92409c2fb878b23b64012074c09306b20e5c83580050a8a03a47af4397800a1524813883f107a08fc4ef86b923a21a543b486c30db6120c79c4359907e20f411f903720761ae412fc6db0d29024e0028549204e024c81b89df239e46f479440938d8a00143ba89170d3a1ba44c2936d137a244404991b529fa45ea049c9170d8a00143ba869d0dd226149b689bd00d601142a49027047e53ec000809313be1ae48e78b471e46195c78f409387de17dc79a808301e63d7a01cc011000a1524813905b13be473c8f18f30802300142a49027107e20f42fb8605047e004401c825f2066417427c86db0d2a1af482f859d0b0e15242ff85f70cca024a12fc25f207608fc41e883f0db61a5435e903d000a1dfc34c806b122e17dc302859d072e3f6c36486e913124e641ac90192a1a3e745df901907de0ff47be9763069611b21acc005122e0d647be86590b1606e42ef4397800a19f43388ff901ea3d5218ac97305cf0b9cc2b425f800a13e412cc0050a92409c2ff85f70cca19646b241a984be1a8201ec23f107a20fc36d86950d7a00142a490270d9200f41d9948b1acd00f611f883d107e1b6c34a86bd000a245c01e9479282d00f648b803d28f2245c24085850b0e3e341ac8992807300142a49027122e3bdc27c84e31aa90046002891700223bfc77b86c500723bc40d48edb04be26f20d4c0050e6a1524813893b30ad00e600280111dee13e43b787350e1e152481382ff0f7e359a008c0050ede1cd43878549204e245c11f8045002200e417f87bf035213e46b341a985fe1a64035876f0e6a10041f783f70bee06a404182f91eaa3c4c1678fda8107025ca318083005204bc98041a985fe1c3c20083ef058e3ca427e829d1b7500e600886c5000a1dbc3818549204e245c12c86bd007206a404a8983132a0c547aa893b01fe3ca218ac741059a0b647898fda8353) (q (ReplayFast.packedGroup 6 0x41743bd851d05961cc427882791052417c2ce858711160c3473a42cb86ba17dc30286b50595147641f85f70c0a1cb4bc0964920be161c75142ef907e17dc302879926aa5e04165d649230e417a042c1a905fe00e4002883f0212003c817803f010a413c362877705961e7c3b784f10e621ad4177905085970014007902f007e0a4c49288e5130a1e7c4d74085a05e0014007883f0f32021477d84c305960a4c397978109e241449f0936d130a5184242c82320a50b2e2618799000a003c01f883f04f2249427888eb0e564e9c35a93ad20a1021616583f7090a02142a2964485970014200860907de17dc291889a810b01ac20085ff07ee1814242808505e6255446582ca810b01041fe8605012e527c04244bb80924c42242c83f10761b6c3b341a986ba06a4819879f000a3eec81b829b08020bfc1f782c31a1906a62fb86090a420bfc1ae8039000a121435186130d821b3c3c387810352003c3c2803f2ca506a63c38005097614740d48fcc8f0f001420082ff07de0b0c41f883d1f8a411c14d84f90f0e36ec54c825f0f7d1b3e2fb86090a42001420082ff07de0b0c41f883d0d861a543678fc5208e0a6c27c8a988d9f0904364879f1fbe13e456f4613905200e228ec7810d4600fc14d91f6890b412c82d84bb1052416c002883f107a1b0483784850d861b2434a82411fc912160028fc9007e0bba1aec82d00710a7614e8f1a85d72554165cb8f0b7d08a63e486a90c2626b437d88a11c721c6411442138d762d1a01cc485210e17fc1fb83fd0c0a0b2c82180391f5e16fc2d789551fe20ec41bf8e57097e130483292031e2100e61659043042600e426081ef1e2100e62429087059600e483286d5107e20f41758a730d290bae82185f70c0a1abc842859d230d00e60028fd320861aac01f8213107a1b1c25f82ef055e50348428f91130a0d7408981cb26da246c01c80490b0a5b3447342cb890a147437186d520ca1b3c03a82eb090a147437186d50d9e3fc44c982cb1e210bae10984cb1e22011c17546cfa10e41947f88faf0b5e0dfc5c28945105d14762429087000a3f4c2ff86050d9e419434f88312cde260c4bc851d1f5e16fca7489551fe1147624286cf1062084c1658f11132614747f84993800a3f4c84390650d3e59bc018898b29c601749da42cb8596084a418c485210e1b3c83286c7042617fc30284cb098a3c4482b806b0a6a137429b84b520fe41dc7b585bf0f8e2e3c4c18ff112f20b64030826a8d9f1214109883f107a17fc30286b128ae1a54c0b84b500364f8c2df84a114e617dc415930d039627a42e98a7e890b084c1d98485001a4192242c2111f5e084c2428f1111963fc436480630d9e131425f9057208614d426e853720fe41dc7b587030ed60b64ab946cf842244d2242c21304223ebc0d880051fa600c4265805b00fa538c4c5869f2a2e38547f84213800a3f4c81582131e221b3c832869f090a08447d784cb00b60bc43418ff0890b121436790871062419481580051fa6084c7888ff12a52263c47884c311ca410ca078945a41a3e42242c4852ad91b3e36788330d5e24fc367908704263c4481581c7090a00147e982411fe20dd44a28ac1068e13047c8920d20851b3e81580051fa620fc41e83ef07fa1b4c098881d00be1a54842836506922ac2242c993090a25541fb83fd0d9e084441b4993890a09045a3902b000a3f4c1098f1100621abc358908520864f2447593a7275912161fb83fd075208441d34213890a3fc481585ff07ee0ff44c9806500ce3dac7d783a7042654524c9d02b000a3f4c1f785f707fa48bc4c98086890b40ac0028fd307de17dc1fe9795090a264e79f80431f220d8c100834703da2fb24c8c06727b9263e1fb83fd0fe643f2473d04320ee00147e984010c120fbc2fb8f3f059214a414f88e692e7045c99d897187ce4c02244c6d309121c024a6c72f0d6e148a499cba7126524e600c94d292673a2c74885c5175124a61898794923317dc2ff8668922f10640f94909861610ecad0489f887e227a1e1c3c3279d23de31990069187110c2d648bf863a569a455c86d2801227e1e192e68fcb0f3cb1747bb887651d23cdc6ff0f851e3e20f94da8f171c6ca6c4785800a003c14d8ffc8e8310043a0477d8792150a3b8c71d25d11dbe34e803f25791d569ff96188e830014161471f883e11aa37bc4450ded1c4e2ad8d768def2204af846ed88a20bea36fc44902fe4b9a368c7ef2b811a867ae809c8cf3230c3aa46779056168a338c4512c71195eae88717139623e428245d5865a112c7fb4597881a571a2c8c413267a4f6a293c4432c05137e3d280c88957112cb7c44a78c461584a08448781ca03ac84b4481a13e03dc884446d8a7219aa22cc44329fd0f061e7814c8743190c1cbc6250ccd0d6e2f8930086b31b143e34315883a4e82167c63f0c19096e20d877084b3187cae18f1482570104b3c41298d5200fc753861282031a7c37640f5882e1c64308884881d3167cadd85a0812b137c35889328127145435a849b0b2e16443d687070cbe15ca041c7052f961caa01cc03f090d001611f80050d7e1ffc3c783390072020c049901b012a1614371883f0c12100c2ff85f71fbe50f4a1d8efb2052414a04ac083007202547549046812b020c01c80050f1e025436d904e812b00e404180932036) (ReplayFast.packedGroup 6 0x147e285ff07ee45b47c1811301ee3cc40248029012e3d5a015c02b011900f633e82e6805700e4000802b208e00147e2901d07de17fc1fb85f707fa00f40e483631f064c0433283470cb230d40f682111e624184bca8fe107520dd470b403d807200040159047000a3f1480e860907de17dc1fe803d0f5e1e8c82d98572d72010c023804106c63e0c98090330a423cc41a381ed09f230ba01ec3f70bfe147c01c80010056411c0028fc5203a0fbc2fb83fd006e40cc33281d50cb248341b2905f0692156472040378972411a015c00507de0ff43dc853500d6417401b802b2e2e0d8a01bc06b000a3f1480e83472abe3e0a015c3ef0bee20ec302956b03923e0c980802b2066167c2c48e39186238ec10a873b19824df46eb402b9f0600147e2840107de011c26e851d20b6145c79882c903da0a7c6014001806e00041ae803900163bfc29b8535007a11a43dc81ef090a00aa01ec00106ba00dc0058eff0a6e3d6c83a900101ce3cc2015c40107ee3c02005c0eb1269001e79890bb20b5000600381030016001c01b8039010a14d4002882910461b7401e90750202000479e8fed03c23f3a000c53502021b7417f840107ee0bd400286c70dd6261400088e500563ec2080c7770f0241ac25f84dd20750006363840105fe0fbc00282c100d61b7429a8985130623944bc8a0b29d2057c14e810102da53dca108f390002489a0b6c23d000a3f2c7e682d10e061f24547952e82bf001426e815f253e14dc7a4415f897e3ca2080c0051f4a3f240e694f72df63cd201ec6dd05fe10041fb82f51dda3c347838f0b047a1b243bb88e30f921bac5348d25130a54bc3d687031e0500aea7b8f1e8017001c01b82ff04d1001e01b8039000e002c7eb8823080217fc1fb860512aa16fc9c983950235002e080823b007a20ec364800b1de220a4411900d20221f242658a751abe1bbc4c289832a5e25e429a89d30e7a4022005c101010a1b2425f8ff900d614d402384dd201240143e3898511ca094479185172df6073c28e4007807200dc080803d08d21ee44148823050a1b2404284cb000e02340d081cd039e0c9419382cd0526002c47888f511ca0db4a1080010056000c01d96b91f1e3db47a1820506fe05b2005c26b00c6018429b8f44800f1b2401c87b9107e3c2c78687c9097e3bdc29a8f07000e23944c287c71e061adc0af40078d9208ec1ff8ee300a240d478182510ed61c0c3e38edb130a260c28b952f12f22bcc003800b124a566c1354285807200dc41180850bfe181425f84cb05d63f6c8b08eec8203021400284bf09963eec8b08ee8810b17fc1fb85371ead00de01c8613006e00f641486dc806f00dc01c82e906f2184c08083fb00ba0ecc002803d2a2e26144c1898b11ca25e4a7189d30866208c7e78ed70062094c492807d06565fec48981b1070500f630982e906f200dc1fd91eb050a021430982e9006e0fec364823d11ca00f4a97428586f229d2042c379020220ec3fb8d5e807b00e404282e906ba00f41bc8613006e0fec41d8d5f0d920014377898312f2274c39e8285209e3f2c76a803104a6249407786f087f704147ef4101806e184c1bc803906ba0214174803d000a04047e58fe90d3e01741364101806e184c1bc8039000a1d0402e83fb0202208c7e7474185d23f7c082803687f71b14002805d2a6225e44c19461020220a47e641018d3e09b201bc7410c260de401c835d010a0ba401e80051de23bec7768f071dd21dd434f83fb1dbe001477486c9020226144728037012e260c4bc8efb0bfe17dc4118f0d29d23b944148f0b0cca0ffc32c8ee315ca12ea01bc0051dd220fc30485f71db600dc12889251e060a4c3d7894d0e591d061bc874087f70b6403083fa8e8317fc1fb81ef0a3d184e1ae8379208e17fc2fb866513390de61ae8379208e12e4263903322c23bfa1bcc039010a184c23485ff07ee1b3c3cf8741008e0de42f182dc8e8317fc2fb8664807b00f48008ffd098a00f47fe9001000a3ed434f8fd70d921cd441488230dde40348088985130623944bc83ff29d23ddc7cc82d3130625e44c288e5200200147da869f1fae3b4c778803113a603bc492825304fa1bc620b951a807b17fc2fb883b08d21e8c01e46dd800a1a7c34d8fcc8d9f132c4dc42e9810a0d7401c86cf05d21e8c36e42e9a0023ff426282e88d9f0d7404282e90d9e0b9e1738f128d9f4004309c4c51ff90786a7b86c92ca102160f0806b010a53c40f0451d8bee181437844858bfe181446585bf12a90b2e2628fde83c302141ae80390596078424284c9800a3ba414d8f02890b0bfc01c835d010a0b2c0f0810705df1e1482541e1859600140f08109001e412c77d869f00621e0449288e5130a1bac3638484853b0014177829d1f910bbe14d82991e690b2e17f81a9107e20f435b90bb0e5a1cc43cc982f03c20b2c77d80f91e590b2e17f840107ee0bd416580051dda3ec47f494ed1e3d0b2e00282cb05de3ba407c8f1a85df0a640838eda8597343468384c905a23c1a0f0c2cb208d06a6002840107de0b0485d8740810b0d740429047206606a40f082cb820e3bfa0f0c40105fe0fbc00282c105263f14355803f284223ac9d382cb039e3e0c25c81e08597010499b41a986ba0214819904709720d740429033000a3f1482381a9007220fc2fb860505de))) (q (ReplayFast.packedGroup 6 0x14742b08f80801340fc2d782210011031e0028fb10d923edc41d81291f260b4c7b781bf055e3eec023851d10363f3c1ba80c711ea2624a9880611e9215147e587c71f9242ec26e8f1b01fe003a063d3c5018e0efa094c6c9000a0dcc03193791f7648347b78999103616bc7e740b1800e000400286dd01623edc7d886c90252057c1698f9306e6018c400937905e225e47dd84c51306003c375853509ba3f2c3b58fc8825300147db8fb102523e4c0d983732a1d02c60008007016204a6372983a818f115425388908163000400383f70bfe147c03585ff07ee02542a485350bc612fc0588fd9204240647cd87830d92018c3e38985130623944bc825104d63c9416682d929123d42058c5ff07ee178c1fe83a704761b7400283ef06ca02c47f58fe91f2a3f6c1a481c50d8a13747f2876b0f8e1c0c70c8abb198e260c4c4889502d2088c9cc87dd0bb102c62ff83f70bc600141fe83ef06ca1b240588fa91f4e3e741a481c509ba3e943b587c7198e262411088bc81631b240d9837324ce23d44bc93c513060ef40b6834909ba41e43e3906e812b01aca78879e810b13140f7400b898a412a003c001007217fc3028007010a209c410800b02be0b4c0f0400b8002001c06380390f6a02144138821016200141fe83ef06ca17dc30281290d62011c25085a105a6002c0f88047012a001420083ef07ee514cb5c82c91e3107c62ff83f70bc617dc41d86651122023497881aa801717fc1fb85f7104e181435880470942168416985e3239a0ff400283ef06ca20fc00581f10cca4c0c0d5d81d1a6904a61fe80070072031c3da80851042000441380b1000a0fbc1b285f70c0a167469883fd07ee0ea400283ef06ca04a42c390231fd6596c840412987fa0fdc1d490191fb6596c81f40b1800a0ff41f78365080218242ff83f70bee181436b97952dde3ee438082c907561ac4169859d0a52057c9cb8101206e3cd4058858720dd02c66c68c31016238ba080c1011f12362a080c71d0e3238ca042c0070072031c3da8001000a0fbc2fb83fd0c0a02147798ee90912209c78683651e160d2407b86d71f721c0478186b10b3a3bdc2c3822881ef3c3477983f707fa03dc7764085800e031c01c80010f6a209c0428549098e00141fe83ef06ca18242fb86052786318c2ce85211aba44fc6aa871720dd02163da80050202003c04284c127863eea080c7b5278618143da88270bee167400283fd07de0d9424485ff07ee04a4080903d210213047ab81ab131e3faa080c03107ee0ff41a493c9227e34c447593a7038e4eb42e18b4b207e34cc46296672ada3f6a063c007018e04020f7d01b069241420b6d019069240f2080c03900020404413800508020fbc2fb860502da1ac4356859d058607bc806825d1de23fe42c384c11c5507be30285f70b3a00140f7812904d23f347dd84c1227d04a630285f70b3a408c094913e84d309a414d9037305a41ba134cd0d1a120d24260903c83df00147798ee90992447c785416d90420404002840107de0fdc1fe8603127e0904346977d07521c043d3888b058605b4c038a6e82db099c7fa4129a03213047794101800a0fbc1fe8100818f001c0008039000a0fbc1fe80c70203209c1b240c780720004003826900ce209c2fb8605018e1ac402384a127ba1682063c3f707de11ac410883d104e07bc002883f080218242fb883b025222443d387b30df61bd4161852102da0b4c34a81012602009406341298c0a17dc2ce829d02520b9c14c845720450b9e22b901885330fdc1f7846b0b0e2adc14c4129800a3ed480690111ff21f24094429d87ee0fbc2358d2a853317dc2ff8665000a10041f783f70a6e14d449f82f90d5a0a1616197a084d300e42ff8605104207820f7c82702be010c410899103dd09760028ff51f6a0d2480641ef8c0a17fc0f0c5bf2405057e002815f1f6e3f341a58f6e82db2a4449f415fa8820d241a68f788203001414e8fb51e460a7c80240378dae5bba015c3771fd9002e3d3872c800f000401c800b005600147e2901d0bfe0fdc00380371a5a0d1c8c28f82806f001c015800507de17fc1fb83fd230a0d8a003c02b000a3f1480e900107de0fdc1fe8101000e0d241a3905f1f060b4c9068fa1206600dc2358fe1074e3ab2080c06b000a407480083ef07ee0ff41b2836300860b4c90680891f4240cc98280371fc25c4c7564007800e40cc01b8101103640cc2fb860520be16742c38d3082033f8480e83f707fa418407bc3a92cb500de1348036800f40040028fc50352342414d8299000d00ae77f900112be3bfc1fb83fd005609a408083a880573bfc80e956d02023f8483083751dfe400420083f704ca00ac3d0905d05ea3a82015c05d203a516c47a93c504ca438c0e3825c801700147e28001203a00e441f8401107a0fdc41d83fd00563bfc018800b1fc2017407b810120c20ea41ba945b14da351447888e52792417c0af86950db6417426390470f72438c39d8fe31a31057e0028fc500621a5c35d86b5284240cc82d84bd0e32411c3dc8d4282033f840028fc5006240741088fa1035e0dcc40d918d20bd03de000802b00163f8480e83f707fa263c83082111f420e9c97b400b8bfe0fdc07b851f1dfe002c263904681ef090477f807304222d1c07b84c1020103de80e80f7020340cc35d883481ef) (q (ReplayFast.packedGroup 6 0x45ac73285c11cd50a762c0818b0b7d0a662728129268d035e14380b301ae585a142c96d0a720322136c3d303a909ae3208887088a0e42134c22119a221bc5638239045a39b4623825f1b363ffc05b80b3003e05f212fd59b0ac2398212ec47f0a010946323839a849f190c4c093110bc508a69be8de68427159433541f18c4a57d20f7c75f0eb1078643588791aa506ce6a8886f1af906a61bb8373249d05b68ee837523a501fe040807f0051057e34e805d2a321f2a094c0970975046e98783e703fd03de43d88771aa1031e1a0922d0a490256407902c81271c1412f40858f9e4f7c3f840638ac21c3201ec3fd07de00141b187f08073191c793402b808e01ac26984b5287a002e303849e80134ca45d082271895001e023849c800300244aa80010c0a55b4b238c1c8003002400380010016132c25f80631ded002e01c8001000e002426284cb00561f6c00283fd07de0d9412086e5168e255435b809300160254367803d05de003c7fe904f010a06a43c088351b2220543ab811a812b14d40318f06801741ac29a800a812709045a386b70996024c0318f0281271b14265809300561f6c00283fd07de0d9434d876b0e06018c3678ee90a6e0d2476f87c7130a260c472899504a2093ca3f8edb05263bc428b87b90201024e03180c68057132c015806392aa55b404681870a7500ae1208f0b097e084c77b4009800e000401c80050802100c1f783fd001200ac3678095018e018c2658ee91e1612fc77b86bb241a024c06883631dc63c0c76d82c9068e0a7c68440c789963bca04ac4cb1dd9018e00283fd07de1f6c1b283f709963ba41a480f704220e9c77283731a5100ae00386e50002001400483ef0bee20ec1fe860514e229d46af802b00c60d9436e88351a5a1fcc0af825d0826025489f87df0fc616740d48d0d02520d240638ee91f6218dc31981c72a2e4e6c2eb4129800a3edc779829b020e407c80d85151349031e0028349067e3b447748fb10d920174a8b885b04da261442884372a5e27741408926812b1b7400290231e163f347f580312a2e116ca3d40638056018c6a38001000e00241fe83f70072206c1d48d3d0fb620ec6af8605018e2edc1da81db1a5a04f45f9827713864c1c8188d59298e3072031c001218900ae031802b007222244458d5b1a8e18441188bf3012a34b409e823716a1018e01580070002002401c883b00c622440638d5b183a07145a8916b2e3604fca1c40c7800a3edc7798fd90d3e00c40e186c900ba5372031c039111a0bfc00080051076357c01c83ef07ee0ff46a3840d0862018c69683650fde1f6c40d8d570752185c69e88470b2e30744e18bb72c724c1c8188d5880c700ac0318095016308b45f940958056000453983ef0bfe0fdc2fb83fd012a34f41d38113183a3d5c0ff970b2829025619c80070dca0004004883b1abe10c4206802b023e0bfc19583b52b023bcc22f87db227e24ac41a813f118e1fcc5a881b11239018e00080090c3e185c5f98d57027e2d441dd81c31de500ae17f8001000a20ec6af803907de0fdc1fe83631a5a057c3ed881b075234f421b802b1aba018c4468d47076a165c990861f0c3634345f9967f1aa9018e000800907de17dc6ad81db26022d441158bf2805722244458d5b1a8e18441da85968013002401c802b0f72001c1f785ff0bee199404a913505a64c04a1c402b800200140038039001200ac03182d300ce0fdc1f7846b0ed2031c09480b108ae3ed47eb8f770d3e1b24b28940e825300141fe83ef06c60fdc69d8d2b0752206c0af40c787de17dc980800507fa00041b183f708d6001c01c883b018e354c6958bf102be104c30f87db108e22244e18d4f260e58d41159031169e58e46a640c786de0fbc2fb9301000a0ff41b183f708d602c41da8bed111208c429540b19fea131425f82e720e2406a031c3f707de11ac2ff83fd074e178c03180b11fea1314063901a816302c406382cb06e613147cf40c7800a10041f783f70f421eb417a828481633f5c1b98f9880c734ec1108c8480570fdc00083ef08d600242ff8d47230a00e41f785f726022fcc44482311ab500260038001007220ec05880c70d3e0024169881b00563fb47ec8f710d8e503c0df82af11ca45547ed898508aa011c28e86ef11221584165402b80120b4c06386c9005605b4023851d0d76507425081a100c6131480d87830a6a145c8108f2527561f1a031c5850d3e17fc1fb95171eae26249cc85df0cb214dc80d402b87fa0fdc00482d3000a0fbc1b1881b0752031c200802b00c604a4023851d283a06cc2628f8109ba14d428b8f871f160b2478b876b053e366a0d9c3f715821b8460e41298d9220f42fb86051efa167c25f937926b21fc472d86b50e2e3e1a031c37510363e3a015c6c90d3e503c0df8347055e23a447293c5130a0ef4a8b8375098a206c829903f09ba14d400987c720f900261fb80c70bfe00247ec8f95036600ac7b8920d02523f6a015d40f068e23a49e283bd103600aa004c0c700123e6c0318f7910364f64812416d9ef20abc80c40638bfe0fdc9068129203100262ff83f70012018c7b6920d1f3a04a625f851e80c7503c0df834711d24f141de881b06ea3eaa004c69f107606cc1b9806310024de417888f111ea1314472836d278a503c1df84551122206c0048047241a) (ReplayFast.packedGroup 6 0x21460f2932e90630edcbe4402b8c4200aa3fbc87111ed1fc60218942853b192414e47dd883a5e921e1c43f07851f3e310957e8bab0f1c2ea4255869a09523e3c63b30cd1eee1148c46812b21fc04a47b58d665eb23d9c0051f951ebe0028fb481eb21dc07a47a788664c921a1c40f06850a5614f8294867b105419e47a1ae165a3a1efc3df2ed11e7e18296b6871310cc1c4479b881e55d23ccd6572de509ce22382728f0f1914ad747859b5659823c1c423307d0a2ea9a828a8f0310646c0477b889a5cb23bbc4172a891dbe1e396d28ebf0f4cad14759848a5b5a3a0c87d1dc11cf6222888105f51bc62be859e8ddf0a1cb0546d1ad9e0d0436846eb98b2022236ec243048a20ec222840487f71a44346844528d9099e1fd82668db70cacc0d41f183e20082309c3f515ae156c22684510c251b5e51782392c65184e56d8aa515ae163631989088a571154119853b141a27b450086152b1a281a291c613140d147656b8aa50e762b6a25dd41108e714dcb1d43f587ea291c11c8a5a87eb088c1108ad486ff286c518873b14690a6e43f8ada84830f34b60421990da40c20d4c87f019211b44b641758c8258920b6c32b02e9009e0f28026805718f43314027907611449a0402185360f442398021005611044458a6514ce0c1454240218056110c21f829b07ce091411f83d106ca0d8c01083f5048205b440d8472804300840138195133604f410c8a1482db12ec0d4816d23a906a61bf81a9248512ee93b81a923b90a6e532802b088a2a24015844114ce0fd4015844314720a6c53543f5805610fc536429b8536077c209802b08520cac13e8927139e1474168c61110da616a14dc4bb0a461474308802b088210fc22284430852090411f8a3b148229845228a3f082e1f8c319886d065609f452983f505a2270c4558849149e1c3c295885713aa5fec7e8829b202514ae39a971c85a34c1c48f885720260b447f743f5947e298451d86910d1a1a1c396876714ba0fd439d871920cd148e0158441088a110c348868d0d0e222c42e872d097628ec52e8a61147e0c1429544bb844614721fac32b082e10a41fb83f504fa5fec3dd891f13aa270c81884bb0c0e2c0a28ec08914fd0bd62b6964c805700ac1ea82f5011229fc11a89e8805700ac1f7846a85eb00ac1f783d108d5086651c821914fd08ae117851c805700ac17a841f0836569c044822b14fd0bd6238802b8056299438c888b150908ae50a822b13d100ae0a89341083e006c01280bf05ea00aca12913080574d0420f801b004a02fc34886870e5a5964a128563047e446c9a0841f08361a34343801b004e1a4ca2f932d005614f489585230c4e055c3f89111226616341a68ab685eb05449a0841b083e022400d8025017e1a4434380fd02121b6c39696590ed213c42b1945f265a0bd43cb91470dae12dcb5c46d784824494364823f001e1a34343876f0056450217ac109048203f4892824305ea1b5c8a546db81e2042407e9149221214e412080fd224e090c17a91530daf0b44555822f14351a5e44795fc83e3090c122841d307a60cc202408983e20224a5989e90dae1a5c53c46d78ba229ca044c1f113d207c426486870d261a5c3f8801b004e0554367888d0d1a1a1c00d80210e02022441782110bad1b3e2b29492837306e40e181c5214d1a5e264867d8c7e558a309c21b14b9175e0dc81c3035a428a290c6910d0e090c11f979d0e560b221f0c9cb139e23fc453979907c2117a26ec3ef260113260f884dd111227943218521099115c6312986c89bb07c426e857110fe21a42eb89ef13ea281c50684090626129c29d959726fa1cec4f645d7846629ba2b8c1f113c914ee566823313f9137626e863f0a431894aae81e303e2006c01386932aaa19a40aa89490b064c041f7842527e2183226ec1f10993137426489f489bb08cc1138a20899308b44f043ab87561484523426795ae21ac56d41f194d607c450a84dd111a08b453741f183e21894af495b1111a22245378a850626099c1108a3884cf2a24537843114d6006c012958904ce16442648a7883e30094434866b0a76285431281f1151221bc4358a6f150a266c20f831d0ade59ca29dc86914d6137611684dd14de085451c972920da618c20e862314f22994aac8a768a571cec38c929a8a4b18fcaaa4521845a284228fc51d042a1c6451d451d8e32285a243ca5d042a28c2240c487090113761ea8a6e89934e24b1484a7018512f631095e889772a7ca008af0890b15c43cd440190fe1bb21fdc86f10f22c321dfc6210cc50eae110821514410e9e31f85650cc50e5632397e4870715ac3864379a20a6164844909d01f2441a1b6c0af015a30521aec2f92efa5a42060c01d002a0302178c6d127525b3a177c14530e50bae19683c506cd0b0e226898084a321fc40682510a6a19aa114c2291cda0b0c11c8e4e84d3193c228896d0726139c99d42298586393c11482331739097e226824e84530b0c727822904423342114c2e91ce20b0c727870d04520f9c226953704d2379a114c6250c86199c434870d158e5c2c7ff8d9b04be08a2174c6252bd10b9e180942e85870b9c161888d1cd90b0e161822319a10b9e1618cd1044656c473642c3958e0a641618e6c8533107c312953705324c02169c64d05974c3cb8590688587107c11a8b9d03fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11e42a982589343085c5248643132526761138a0e9333511428145b188f61fe42d84995932628a24afc6252991085ea598217094e257a4c7cad912e6288a4afc98f0aca61b4335860f0c4a266431d863912be26744ca8af4933b221c2528ad2932b106423b8b0f0aa626524ccc1df08ee11ec23c8899128e266410a8a330aa656fa4ccd493159d265605686569327188c9c549918e2e2bfa10bc2170aca077c23d847930da129c335860f0c4a28a4a59887f146628dc38b863b2c45263e2b288690cd5261630f861b145125ce38b8f1492bf288c4438a3684b31c5c12c494d8c4261b24a2c11f03a5250e20d944e927f0cb41e39763084e4b9a49ac2b101850046258862903c612942598001239213b42778010924b11e423d88929237332c1118e4c91ef01c49e848f598aa21ac62b48eb8c861b742f148e58a2a36aa1b8c64d09ce18ac1c9837107ee0fbc2f1876f26010dc60f189730c19053e014814f02aa02cc1b84861884a07fa404c28705f91ece1f893448f0f267c4d09307138a5d023c1d37d183906ce0f081b28da71b4c098915a84a70d34b6e82528023004447242d380220b4a094c011025101fe008807e8127004404941ef802207ba134c01104d1097e008825e849f004412742cb80220b2a14cc01105311dbe00893108ecf0044c37475b802224fa3a5c0110f051d06008886085170044145472d80225f12395c0112ac91c8e008969c8e430044b4346eb80225a32370c01128751b76008976e82fb00440be408f8022023a36bc01130011a56008971e84e70044139469380221d6a348c0112cf91a3600887868d0f0044a9a461380225b6229dc01122e514ae00886e08a470044bb545218022533a1c9c0110725147e00896908a3b00443a044c980221dba246c01120d1121e008872288c300443a54427802220221fdc0112c850fd6008938487570044390437f80224e1a14dc0111ffd09e600894ee848b004434a4029802200a211fc1f903f60f9c0f8c5f10bc502264159214804f162c01d848c804b2034b20402188764c5a008c01114de0084119808913d1004601080250042004451c821b133627a2010ca7f048a29fc11f8a7f00220084221841d03e211ac01385ff0bc608d411789e9142a072c993408981123164be04267a1320a7c87d40278bee17e49a040118022009c44580270022099c51c8223042a29fcac58a1484cf009c221864d0bc6099c1178235142a110c0f2841f30ca4d042fb9301039627a2133c027004a29fa121c32b10bd009e0138a7f047f08e4537422b8c4a51a43dc83a0804f576c008c011004e2b5c11c822d04662c2451886eb140d009e008822b1612009c0128486804f00441158b090dd6009a115c22f046a088c5188a0714ba45ac9788b030b822bf2013c523004b22342938088803710746d940118456009400886910d0e006c1168a15084a4c0c39582430146009c133823e804f224401383f4847f08b450a8869047e009c044938318b214ec38b852a803708ac434802500221a44343801b154a09e421293030e562b3412187170c36028cac68adb004e21fc1fa42798022006c552822b0dae129c510861f10d22b3438b80ad2b1a0a6a00dc011003600449be83f504cf4df411fc9e518b21322115c02500220bfc115823f0dae5f04510841907564df413c873504cd09e6064851d04cf565c9f18acc847f0044012822b0d221a1c0f1842526061cac11f809d04720274566871720ee184c9a0423f811231641d089e4845721dc133809d01121084013822b18b22792115c08908422d6c290402580220c9a00dd37d0755004634886870022119c20d841f083a1cb400d8025047e25b406485390112027443b855b04564ba211fc41d083e106c11f8089013a1a4434687670d0e1cb411592f9045e0dfa012d37d00371a1c3488011083a1cb400d8025083e02fc20d8467047e147ca129156847f21dc044809c8023109c19088f5047e0fec9a080010d221a3421386dd0ece1a1c1498a8914ce1cec008906b0e560af42af8f3901fe413a008c7b3096e1c5c13c8a772076157c82793c300210fee1fd81e51471109e1fd937d14710fee1fd822314fd0fee1fd823f11ea1a1c34883170e5a080c21393410d9e0002213c1e30a3e015a1fdc203047e23d4348868d0d0e1a4c21383fb019e088c23088eb110e3da436e48eb8d221a343b380cf042a23ac9a081e306fe3d82475c5f730da0002230c0cf0d261a1c34882030d1a109c79786dd26821d9c585873b1ec50fee1fd822315550fee1fd86910d1a221c3b382151436078c9a085ff0c1200042b2854687f711bc11188eb013908fe2328443047e0274122c223147108fe47a86930d0e1a44221868d0882109c22283fb08c211945448a39047e033c39d918e847f091411f808906c6085410d8a1b027a27b247ac86910d621dc04e88eb08de111454448eb87a20222121c243047e109416448e5ad1a2392473c6212b71239631493872619238e444955c86b70d6c2f147b58f6a549c359823f24061b5426c8701074a0a2a337c4b70cdd1236087848c918b011c03584d3010d22f62bd833691431c74bc6405f9066017c41c489b8ade52c244ac019002a066a42ec10f06ee06940b9485b823e07ca139c3c704e50bd631382f4890b2224242403d907a00f2293c41b0a4d) (ReplayFast.packedGroup 6 0x17be20f844305a516c620f8443059509664458526842f110c0f8932682e3149c1cc405f82e2017c53d417182e2080c12c8217097b170c60e4171897a1e940b882170c3a2ba4526850b08db11b49a344bd84b217bc25e81dd0c3218bc2e18637124a25740b88259042e2934272815b0b621714561958913f518be10b8203183a17bc30ec5c304b112f63d293e30bde096410b84bd0b862b8225ec5ef02e2096410b84bd03be187414c85c31499187612c82170b86289a25ec62f0bde18dc3d2861d02e211dc23c84bd133a251c28085030e1e1c7405193631466286420e831d015216b2317c7a50c1e56622f7c7a502e2096402f8897145a18bc2f7861512a117be02f81710532295c0ef936301461e9430e847708f611e42f788f90a0625469f18aec912f225c12c86190f4a187402f93e3130a2bb244bc05f0832096430c87a50c3a05c431d8a570a4e4f8c55c8aed015a0494aa989b48f4b22340b8461d82e2223430e417184b2017c0b882171592170c569461d8a9219aa25ec47b08f218dc44c42598c3a05c412c8add097a2b4230ec67d04b22c04ace8a2b110e142c32081dd00be2bdc30e94931336152433387a50c462bfc575899d0c72295429c93468c3b017c10b898e84b318740b8889715a2288c0b88259149218fc0ef805f02e22b4c31b9555295e22242a48ad9133a1584567425982e24e0c557864307421c3443488890a922b644a889f703fa58a412c83e72942025c56785e316fe023a4a8c70d0a920e84434864300be05c45698831157e11242f1898112be2a5438c89451331225e44695b10c3a19f4515462f80be18dc31d8a2d0532295a30ec05f0c3a225c31786372ac62bda44bc9a10c3a26f4a4983d50cfa295421e888d112e21ac4a8489783ba11ec23c861f1126225c4ea89cd2f5621524d0c61d0c86017c44694932ac641b42a48af70c4618dc4d08aea937b187402f82170cfa263e4e98ae28c3b07ac0ee805f02e211ec23c8ad115a618dc2538acf0c3a225c4e68215149218840b8906d10d222244c749b588ee11e4056861d0a05268630e8984933b11dc23d84790c3627ba4ccc4a7159d096638b8259128a288c9c48a94930b11dc23d847903ba02b44cc49518ad22bfa45ccaeb25e227fa02fc63d00be1894333888d1171251623b84790c36570ca0048b98c7a017c31286650ad205c445c821b1492129c567863d00be1894333886915b205c49be8aa70c4a186c4da959b128a101c54a8aaf2a6e4c04b8480b3026a0fec34a48b9894e05c4567863d00be1894333886913ee316455788b915b2186c4a2c413136922e631295b680bf129c0b8821708ee11e44c2899d00be288c5648acf044e08542a680ad13ee292428181812c7258ec4a38951089a032c48188b911ae2a9c4a295db15b12516185974702160f6c03c894503e5017e4ce84a7042e017c11382152bb226844de49a793ea29424d0c86b1342269c4fad16b13fd017e4ce84a7130a085c23b8479144e28a42a695d914661c5c28088f9139621ac4da884308261f6c50e888d07a2017a4cec17113ea1cf451b899d042a45ac53149f594462b74113821513ee19c452449ef8e2e556a4cec99d146d26f61138215141245ac52f438392da1514c054171abb60e0c0b882330442279a1c1c171070626f411989fe937b05c403189bc93db139c31181e50c7e486c06f90150ec661549f185b513d321a44f2c0010c1905c64f2838302e208b42538a2915ea21fc1d048e788a214aa0b8c8e706262794116887308624df4321931d0706129c5628aa914521cec3868c59156a10241da845f125611cc983817115d927961c184a704422942473c383094e2bca1c1c8e705d20e0caed89e893c3127c3e749d393a617442e58af693a7280c2e18a0491cf27941c189ed13a6239c52f821d1411274e4f689e50c420e0c4e9862113c258a49c480a308ee21bc4fa8a3d13de22824fac61b08ee11ec23c81df0c7617bc47c850313df1524a0849ed93ca0e0c4f68b0f10de08b4519937d155a566c5509389046628224f6c64313ca15a4a57425f884a13a40599301016e097a4f4c22d146527964f289e9070613c44f685d10b8627bc5048b05045a58ecb1c8a3307ce1894b3580db053527be4f685c30ba222241d0866b045a278c2398a2c93db0e0c10b8ae71112085c1d0822d144d27964f289e98706576c57f49e593c20e0c1108625042e297c52685c31112557452b49e1844208b450949d3ab722c3a4dec233045a278a4dcc49d09360054c24499588ee11e44ca49af825e05f212cc47708f209624d0c47708f229345288a130a96096210bc565042d2656206861b0e2e21e44d7495f8c4a1094274812926010e0e206861b10f226d210bc9a1045a25344bf8383042e257c51b8995296628ca4cac9a110de18f42068995136b11dc23c85530e2e26beae195d0842f15c44bf89a1081a085c5098a37145a190c43789af13c6562450f8993296640c45149481146526be11989a0935b0c1ca174383842e187c30d861715d628ac1c18a548a13500438e89cb11f214224d5c7db10921c3cb4049a18aca2684a4989ab14461904335899310d2220c56789a715b126ae10b856529261c3452449a18aca524c4d049a9911e16b24d0c21714922b742b294b315b221ac3868a23134e268456749a788ee)) (q (ReplayFast.packedGroup 6 0x4f42284c87f26f5140e443937a8a0311044459376895b0c7444597d0891b103443c8309280501fe35d849a80bf01fc117805e88f7139ca02439583020e5223cc8690ea6027203fc07f00bf017c5404477888619244de8458880f060c11242fb83ea05244fe8071091909a62af969a80ff09a403f822314260bec51685c10b8e28ac513823914460f7622183d50ece14aa17dc07f0446284c134916b0472288a134c07f046a278a11bc4b3044b02d405c8028843f43948c080ed24f5027e0fe83e72c7101fe256807f013e087c11285cf0b922c0439e8af6844b283c501873d0b82281210fc09f043e283c4fb8a030b822814112880d0c8e21ec7cb84512c7e5c2c43e89f3141210ac4ca89ff26061a444f589f1061e0ed42c8421f8b9e27ba04fc65b013e107c9c184770cb2087c507873d110228141cc95850b8e30744f389f3033205a48f484cf23dd087e2e985c9043e08dc52b873d14c508de3178268813f0bec2e985c9046e087c5648ad3013e292217dc23913ed09a6574809f160d01fe11c861108f211ec32984ad07ba270c44c81df05f601fc31492f103fa263c5678a4907de2dfc13443dd85f6196c30883dd25e207f409f8407108e1f6cb568239159e2b4cabd85c715910f7617d823900fd0bee32c865b0ca6184423b847b08f213c44a285010e1e1c5c45c850907ba22644a38503014658a4b0a870b12a225644ae85c127b62ae454982fb084a5aba1eec5090ca6196c32c88b90c22140438b870f128a13c40ef899113a6269c0ef89910e16196c28e804d0166128c35883dd0f4a29521eec6110cb60f7442387db0b824f6c2f7813d117d274e54d8aa3147a17043388a9c93234e24978823915291426329865b0cb222e430885010e2e11dc23d84791322028c281894711f2226457d88470fb64dcc0ef8509134f2c0453185c127b62c1c4cc8abc8a1311dc8208959027a3dec2c5850892b314249ed89589323194c32d8659117218442808717128a58a4b0a895112ba17049ed8ab90ce228024aed62915362bfc18a895c9173184428087170e1e2514278847708f611e44e189cb113223e428180a32c5258544a8851d2082142423b90410c22256445c811f03f221f42128aa092b321f455d451dac521c2c28e495196022af44ac8aa28a3b58540ef861112a2147451e8a4312b31094af988b88a3b1704228963915722c1443e851d0fc61aec8414951ac522a6c52a84250592544c0fc82890276023a45fc3d306d122e623b847b0fc64f6c31ad43f0b1d17be55c8abb101a21f4417450990fa2bfa03fc50900fe19c42f786350e7a29222f7c6710c8e184423b847b08f21cf45688acf149218ac981915903be2a545578899101a105c3f189591386163c423811f10d2592c980407f8a122bd456e8b010c562dfc9b285cd264e02d4574812f00fe0f5464480288a13142437b8b070b822c02256c4ad12a217bc4d385c10b9221b431986110cb222e411c89d291734bc445c88bf132214024e9cad1159e4e244a28a94917f4bc445c8945111622fc54d49a78b9221b4319861113fe19644a2850113d61c5c5048239044627dc4ce89e68bdf25442e085c90472088c4e985ef1492269c97889e693a74d949148ad1027e27da2f7c9510b92171c2e0823913a6280c2f789f693a702d405c862b011e274c5718509264e0f54097807f03b1274e97881fd027e2b241f3970126fd2546436863313ea2bb44a882350472281456992f122b22bdc9ed8ab892a3184423b847b08f2270c4e4889912b6077c52b89d3017202d411a8239140a2b4c978915912a22bdc55c811f0fc6163a4e9d36513a527d632c886d0c66184423d8479128a2a742808717160a282c4fa89c2941721b432c8945153a1094308847708f2282c28180a310c207e43148af70b9e4f6c502813d1571282e308863310da19642808717160a251454e847b08f2251c4fac89903be295c4ce89d28a0311dc23d84790a0223e44e58afb1091269e52b85c114a9142656985c115a112b6256886d0c6618440f1847b08f2269c97881fd271258a4b5683e7080e0fbc05187db2c72211c4e1889903be181c28449a7895a27d42e689a722d6129411c8ac8940f025c0e996c9008200a24d3c5cd034221b4503813d065e4564b0a80a314160f3c0ea81db030a010401480b3044611dc4d38a3d0aa22282505c32f04462934b0a80a322b204f4308850907a602cc03f81da940f21b43198611094a11ec23c8ab3149a4f6c0ef95c89403088c52149f5895a25748b5822314a912b611a89f4813f19249c185790c52078c04f930d2602167c0fd87eb07ce0fbc24980850bc6026c1fd409f8c9215e409b814913fa027c256802893fb19242bc862903c60834987811b07f60fdc54549fb84fa00824a2c71d128927d64fa8649047227dc2d88a030b9a12944fd437181aa0dc24fac22313cd27be11b8ad093a708e456949bd8252178a4dad7090725268604f837e932b153c4ca499d91160c74a2a4999830204f4136498f84722b724c2c581031604d4918474d8e9a00e24aec23915a1142623b8479149228f4528887b0a1125460478216841704fc0fe8b7f04152496221852a841758a41f480b52d62023c01483e72d92082a44bc44d0a3e082a3d2c08f2a25089611289e68c5f193c2d8437f86fe1d0a30ec8910139) (q (ReplayFast.packedGroup 6 0x314509872f0a0628044d58a1a9403455c10a8a00947b4df451bca37094e1bba51dc0ab194128e619595e0946f1bbc17c95d905f21bbca498549129e28dc51c8a3f147621ac51e4a3f842a33f251ec4191476085465995d519d528ee10a8cfe947328dc02f84450c8256546d99563083a08546758cf3198655646504a37911a017c50cc3d525fd253e37782f91432253a513c0eb21a92866220805f111a57c45fc494f8dde129c4a74a118c462234836494f8dde017c17c894f142256746118c7718ca2f840678a2710d62862513c9ff1433576463a4a118c860a642218c2318ca22346d995632c3610746368c33142a303a4a7c50b2bee56546118c330826280c5f081df0872033cafb95951866142c39a8445012a36cc621841d0656253c6074a03a68e14e4a4942f985f23534110937d191d27c63128a31084a0a6c980801d135d196e095946285f30be4aed86ee85f31bbc17c865b13e208b463a8a03081a31dc611873b2b2e129c63249f18cb60be43778df11d263a54628873b10d61064acb84a71d01196e17c865b13e221e450849f18cb621a437782f918a20854335828519b5196e17c86ef0cb627c4508c22d18e927c643f840d2bd2188c116822118ca2f84af595968cb71bbc74982f918a2106443f95e90c463a04acb82150e6a032466d42f994320be45018e9310d63a5217cca190dde017c62c862513e2289c11084a7142251a42a4865b05f2382cacd8eb685f3152420689ab05f2159451b42f985f210346ff8eb90e761e1c3c84a37ab3602bc45095d7097e37ea32dcd831b8e372432d8db6944f129c51349f198b218945189303084a0a6c4309301003a028c5138221135e27c2513cdf11d26388c74a8e810e76314a50cc2e90ddf1bbc6b94a0d82860752377c223191e1bbc22a937d14191bbe50c8a370dde289a51bc23914311bbe9be86ee9467225c2fd812f2455286650c86ef9a9a28dc3778a27844233ea377ca371a9a017c51986ef045a31cc7048a2727123b040f8973d1c7a41647344a339c12027430e886908a208b46398a33144f3714acd8a26946f08e46a642f988620be24e9c7c913a528d62288a338a5628c621294188a870f542a14a199d22088c50c4a0d9a9a28346b94a2fa66a24f6a55893c945b21a439d802094574c0c75a86f71d9656ac04e8ec910d227fa513c5c91d692836506855f845e2fe2247c52b0abe123c04084e2941b088c5068a26945308949b24a27991e107c02f958f07aa5cdcb944a0d80be2834511ccb3260633ac37b8cff144256ac67e4a2190da154438b858c943f1fdc50ed34b27b522ce05985f302fa023c08e43c1862e0f02432c86511651f663ec88b294373adc38e8dc694334df466d45c98c9a2dfc315837122ca172408d493f88420794196817f089258f4b5f872d127d0ace1ea888125fd0aae15582b30809285e2f8966a942b1f8cbab4a13942602bc0568c0e942736dc0558c64941b110c506805e942332cc675959b1941283e2218a0d932214aa505c8691ac5282609e81d493571c5c38c8db6932304ec05b876c82472234ab7405f9322017c09189ab177a08b41108b2500c62cfa4d5c9ab04422cfa4d5c9ab10d221bc43c8bcd1eba2f2a4d5c40d045a2c9431289ab16d213a4212825f016602dc9808b7d049e0c1c2288bcd0c4a61b45d9854d2baa28224d5d59b13552826af38bca866b20f419a4a05862635d212fc62504bd280e43788791d99017e1198122806b017c01a48b380be22ca4f9c05f2a5d19fe02f867e913b017c44e47d980be1f624e9c05f2981048e5ab89d3024627ca1c6c441083a0a1c1c68542940333f44358cfe93fb3d4cae59394895b0c6c220888f050e12b42b487570f861bd4b3a44ad883a12b24cac7172e21048e11389912bb2048a470c6170fc65fda1a8c27d06060a9a091c99118ea2654434886b18ee048c632862313fa142c9a385392b69048e32097bd188627f42939555186631b420983b702460cac3f1835126a223824cac991132a194c4c8499598ea31944ca89fd84362f824cad347019627f463b899513ff1cec1ec49fda68e032c28588870e6a0f649bd8c2287b31c5c2a9830b28061e441ed83d926251dde181827d0eed27de3f487ed0d0d27ce4e9822718a1274e4f989d293eb105c99949f3ab3a26424f8ccff19fa33ac659886b0c365f324f7d4bf0afa14824e9c9d30436336a4e9d37d1322579c4e949eb884622fa4e9c991053237c4321862513a621a433349d385323a4c4e98da32b36018c74049d385321894212930310c24c0474080a3016602dc30d8717049e56342288e948ddf21a44378f5d1d950d0e4e29805285a17941a1435d86321bba17cc42d1c19036618c8287084a11340f287272cc65b9c23082f906ba036406989d32d5113ae28f84ea93cf13bcb9149e3903659024e9c5f70e9526f643d8e9293574df45be49a7860e34824cad37d184526466b9823516ad263eb86869092bb26ac4234959888a2204b0149518fc64e420b8c88102e12516a6f978a91d7113416185e302ee147a45fc6252a6e4c0402488b9889223ac04b898083e35c249959615027a17cc059808f03e20fc408e817c8f4b192c1c888050c251d4e1e996b48cb71cec2464653911a4f8a317c88920d917be22693808adf188c2b78fd48b9302d4047451d8dfe) (ReplayFast.packedGroup 6 0x17345b34ab5ab362ab2559c0d3046a29b4436959b1563088c5974aaf845e2caa556c22f162929b61118b4494c7566c5b745d3883229b22e7ca630ba6173c6fc4aab977211fc5e44aa181965d1254ac86b2aad1ae621286b88143517405041e783ce5ff2153c311054d27fe43589fe932b186c4ca49af827626ba547c87915412a2e5478a9494f354245454a49884a29e250fc1e32ffd0d7e1af8a1e94130f3c5044943887e250a45ec83d11791636438858c885f10bc5244a0b8ed2282a3a6c87d0e99256620d89589553019449b47a788a21e9a042c6bb01090f8620583e08e7f1b2c39f4aa7885a10c42178cb8954b21b47474aa390da3942550c71730092a7e4368df6898708e42614a9d978e2e4c82c87ba95370fec2f142e788160b9a261c4c32ebd1bb620b83052805130e11a84c3175a034c5b0886d2de9130e26186ec9533108c0a381f8952f1c5c6e74a95952a37d41888d7e952b0c2c1818da6952735fc0578dec93c74c3c1f989e302352a461d287ed04892a3e1898307061a361a546c545004a2242545d4950125130e252886930ba0044a35415f8986057a251c04709451b4e15d86d2951320fcbbd46b9acfe02f435c4a87845e2c5a1b5c6b506d52a162218a74950745d486780e3225d2a061a48db094ff15fc1c34a7b8e165a4a53cd471049529de02380430b3d168640d85a090b35354060885894eb19142f1818b07250b1ebda82c694e749ec26090cc94e34a2425f927a8faf10143eb82bb0b7d216642c819481c35cc40708e9c94df2044098870094db104c61b46898d021a22345c6850d161c02476c1e711d929aeaa382c494d321b464a4a6790da32e2532c86d16b9039e63c80e7214203e488540ed8a5e1832073cc7901da039c84c4a6396f617345bb4a618966522235cc2c1218e0b1c35c82c0832709c40c995688faf18143eb840493cf129400040a18052092c05042898512279a52fc86d1d0d29764368e2894b7132c25f90e494af21ec43688771d3529567258e4908fe391a529c421267129462f995d2949f1fb437d8838949b0604b1d872d04d91e1624d86bb0f09292e1898c92949310c42158cd2948f0c4c1838d248b1b156c2c64a458ab6154463444df8f72137a521d4e5058929060f3976c809f0b1c162804f28b928fe2129300947b0c949964a3b860e0c4c5c04a3784962182515c5f32479288e1b5881f06c5287e00293e4943710c421d985e940302cc5004a1394262e7c1da8b948dfb1ec42b946f98df21bf41224a1387720eec70d4a05800a0b22500c0b707f5278e2fa80a082f706140bd424b8166092a3eec06b2fb9147e73f93db1c3d0456324844d261e178c0c5851e81a7034c08a981c873315e43138f7e822b034c08a9818862b21b46704115822a150c069979e82f705ec014411581a60e6408a87dd062a275e328887728f90c5618a8235044626ae4368b448fbb034c1cc81152b56088c39e87d990da21dc682432f82f604bc0ea41158732034c11a8223022a0cbc5989303044608d459d86510e7a2d14510947d063a5642369d45d0809045606986d3046a088c08a801116791b4e1cc95ab25e21cf4111930301a61b4c6578cef19e232fc50f8ce88da70e64ad592f10e7a088c06986d319f233dc5108cb08da7034c08a439981a65d7c1118239084a07f408a8cd8865f28c41979615016605762598028822b17340ae40d383ca1924b1f86d3084a4c0c1cc844d050e4c3c2f180d307f602dcb8481f910c2013c2fb82c10592101418c954102290e663ec844322d61b4c11a89ab10d216b43ee8399136b21b443b8bd2935708d43ec89ab22d61cf45ae49ab846a1f644d586d28fbb1f7422c49ab88b226743ee916b260626ac5c58b9314422dc24d5c6490b6245ac4d58b7b0b9a12945bb49ab8c9216c48b5930313562eec5108bc6935719242d8916b0ca24f6c4e193070fee12945e7494f884a18a443082fb260105b61db816c831f2614b8486950726063c1fd945d13cd1f663ec984e8fbb26144da47d98da628c40be429d946258ec14e94c700e217cc014809710c105f6b1c83f12c76060406a817d135e31823e9d63907e20604b5886948da760448b59828890b007c00a815485f3007c25a424b816e00a2124c24904961f62153c0af0e360a9a048c7d32921017e2af82f905fe017c4cd82f905fe157c369894f111218fc2b48757090a024447b87c28abf017c17c87dd134e0be42af8d13062235d24d3c2ff2b51157e6b9855f00be1f744c88925134e33ec2a18e09019e28aa4d3c05f0fba264449282230a86288a3eecd7304721f74748822319b5253e17c8a051a991f769be86d28ddf1134143842514620d6c44b851f011e5c94987435b82ee04bc1ad46d385f2269c6a64613888617f644595f0870b0e144eb456b8fd6184c281c1ef13c50be602f86ef05f228dc281831b1335140e51e82f9146e253c37785030fba188c22084190c3e07ac02f949307aa266c44686670ad6586c2fd85fd0da61f6c4d580a31a3e076c08f81f311ae273c4258d130e3235d24d5c7db0832187c02f89ab1402167c294811f0e1e212c4e688a503e6085451d4a01892e166c4bb49abac5a14a498d920d008e076a369c83310721b4c24447dd85f228dc22086ef0036017a281ca3d05f228dc4a781eb0dde017c1ea888d0fba)))) (q (q (ReplayFast.packedGroup 6 0x386135888f0ad2038418d84ad09da1d5c06e851d0f850386135888f0ad2562c4ed84f3083a0c744d483f32966564c60e87c501c202342a6847f043d13ce2b489db018a0fe4a598c1d0a9a11fc4dc914088db562c2368ad92e66096456b446dae662652135c67d04d62f0402f8bbb08da18dc435959d1642085459d888d0a4e2e2c9ed89c3139a4c1c452962b10a62de4055956f16c911b61358bc30a16221cafb8b21042a11b459d426b8cfa017c44685e9178e18542bb826b17a618dc50182990a4e2ca45c985d303ba02b43f1812510a6233446888d71132256c4e7858f09e6212a501d59d27f909ae2f48bc7111a1114320826b2bee5ef44ac8b2927fa2e4c0a980ad268e13943f19559024a22545b69463083a446440f846e8bd3223402f8a030c6e2a7414c84430a4e186c38b886b0bd228ec54a841d2ade2c5cac2846f14262dc45b983b3024a578a54ec05f140618dc446959d0e2e21ac51d956f0aa62b544848a8f842a2c5a501c88d151e0a64293861b0e2e280c5e48b2b153a2e52501ca030a152a3e446805f2b3a265432097bd12b21c5c4ed861526f62aac5888b1716322a3c31c8439019e1f8cae697f69557185410a8b33153b02b43f197f7269a214a547cb1102d22c6a51dc72f018a0fe48ab4a1395c22dea4edcb3d042a2c8a4cacb2b042a2d124a7c0cf2c0d251e5b18b1f176255645c448e3a69658aa3c3c419082e2c522f4c41308322c622f3d03113b65b52264c62511c512368a694f92599025604a95db16b10b9eb829400812b2d4c5ac809509920b9c0d48bad17564df45ba8ac915c1100631b8a9485cf2d6404a84c905ce08b4594825f084a2e0451d88bf085a10045ce8bd3159212348188bcb129e063c54e448d881a277445385e908bd0b9e264937d03520b9c4a3843110e6154c1168b170c4a13a4212986d014622fc5bb840d0c362a3c3c386571386179c23f930710aa2dec4a78ada85cf13249be853f035210b44ca8ac905ce1cec2a9848c85cf06a417385530c4a13a4206861b151e61b405189cf0cae229c555845f2706284a4cac1a90c861124b1f89810bc6017c065895f05ce21cc39d863700420f6c54a494785ce097c5c144c995d22e8c4ca8b37175a526ca338625084a13a405b986d183a2b2430d871715c22dd42648ba5270651c45248b870a42104cbeb875513861cd4983904d0fe6004402f895500ea40c48cd8b96899313a405186250aa61c5c05981e308fe5b1c32b894708264c1c5c3904d09921d2c5cb87f90966017a4cac2e928cd1e1e20689952a9a574204acb59012a1e1c5e08bab045a2ca4558886915921144401880f08012ac6558937d17011e1e321878716c22b9c5648ace95cf2d841888ba30aa61c5c397896d08a22b9c9be8b7495cf2d84166959b064621a4bf6928a8f0f103443c831315d62d9438c822d164218945738bc308624df45bc873b0f0e61b43c88559175d2b9e5b28719062621e4573937d16f12b9e39782cd15cd2bae43c8aed15d62dbc570937d16bd2bae575937d16912bb63978aec95e321fc0644aeda6fa21e438b831315cf0c8c5734aeb90f2566a569c55315a50b9e1168b2a83330b9caf6409596b2526c04a8ba304422cea04ad4670c4a1cbc38b8ae916c22cdc1888aeb10d22b24aae809500be2e5c0cc816926f60c8c8ec4aeb862202bc2a9841728ce1894aeb88a130da54aa574c22116592b9e43f92a095cb1cec3aa42e79db20b9a571c88b11852a6e3248a9a95c3186c38b89ff01ca563256fd37d28dd2b7647b854695b72dcc3fc8b7c95b3223c46144ed8c7e15a43ab84ed0a8d2b5e5b78b95165655645e448fda73e2d321f5c3eb051a59ca3e2cdab27d61f122f0c0af0e36178447e4ad596225d545984ad3921217862f0958c95a34b1426090ec94d7475c2d792848a7f0c2c51d8b7487f302bc0568b148487104c121436b94d60fe41b5440190fe032420086250a7d2b3e9be96f4959b092c2744ac995922eb443c8bd2959321ac4378baa958f186c547453f8c9e114441d896d0a7e1e82562cc0b0e3231a249cc64f08a2544cb8596da84a71aa4129489f883656122eac86d18f9058e0b18161199512ae40785d509565a54b2043098612304a33cc87d0cf10f0e1fc83eb06cd0556476815480e7227c1e1893900e6525cbba4ac3883e61d2560c41f2bf52afe9be8c1a89871404261937d0b9d2af62de882e935708e45b0450189864df4baf8223046a140439e89aa8a03130c11182350a022d0c111823501a62cbc1888551015e105c45095d7097e129459c4501863608bc2808b108dd712c43754abb90f62eb255cc86d10f636a255bc71d19491cc60578c0489db1f0c3e084ed0df61cc255ac47f19790c5643d8314955f21b462b48ab8e2e2f922a7c9c51155130e261873d0a9e08d45a945cf844608d459d454f8a9e173a531c223046a2cc22a7caaf098608d42a78459136a032c55a80d314c52ad606989ff1563566c5b6454f846a29b44368633046a2abc0698ab10a9e1e2e328947c8a9f153c3c546ed8a9e1cec3764aaf955e173e2618ab5046a088c59886490b6212942e74ab5846a2a1a559c22f16312abe261888b01a62acc3248527046a2ad455794550b620bfc4368b6f172a28545e44aaf90da2aba55ac23509862acc32480d3156a16c4252959b16c6) (q (ReplayFast.packedGroup 6 0x4f40f183cf083610fc196878f0556533235dc223045e2f6228cd17d013224d21e3c03d14c50d1643d8a9e807b0d1401e8239078e1aec01e8239068a0f1c6e98a0f047200f41a283c70a321aee1178c168a3300f411c8345078e374c224c4430bfa1fa21e3c449078e08bc11b86bb127e096428c84432c3621a48b5805f079e307c6138c1918521c5c10c89d5138a50acb658924878f0f1c21181fd133237bc255c5c100bd1126224822f0955140e5298924895745ac02f91590dbe17046104449a2b20f1e1178c1a868b00f41e38345007a0f4422484c3046a08bc3d28b16889308d43688a86878f08d45b84345807a08e411a8b74825b1124818403d895604b401e8239068a1d043f7850304720f1a3a0c8690e821d7c1ea93748e8321a44618a5c868b12ac096803d04720d1451a87530a0710744409808868b1fdc01e8345045e30e21a2c4ab01a604b411c803d0fde140c02f863107aa1fdc20e84430c9a2494b85930f002e032c3a0855b12121cec422870f068a1d9c395827b2fc2010416448458b8208bc61847f7825a12ac11c803d01a6283c28147ef8956034c096803d047256ac281ce230ea64e242e08e20895704b401e82390a0621a42558a19078f19441e3475f9c4e21c471444ab8a0621a47ae85030ebe00f411784aa8ebf04b4309850310d200f411c8f5d14b9140e281812d047200f43af87ef05661d4a3f7c503025a00f411c86f71b12566c2e48e1e8a0704b4281803d0ebe1fa41178c0318721e1c61b47e987aa0c8431647c5815a02ac6c5475f825a140c22185fd007a08bc5f64503807a08e46c4830304fa140c4a08e1e8a0700f411c812d0b921d4a1e3ca0b1c4d04b6281803d047204b41e34753845e30b2096c17102591d061178c368cfb21b47224503807a08e409685030cfa0f1c368c64d083e24841b897448cfb08d45c58b9514422e4a316c4430e3d140e11c803d025a2b8c11c803d025a140c1e583c708861934987970b0bc6107c2a793c7112a066c3b683710045140e11c803d025a222cc3283c6895721b461c43c7846a2aca096c235170d00f61e3803d0a0604b21e3c03d025a1464096803d047219c41cf86d100be08bc3e2439f87a604f4b0a839f11cd0ac63f681ee825b00f44ac803d0c9e114441d81e528d625b4a89970b08465fbc06a84c30e4607e409684ab2e121d64b4282b112721d0451188291f2d04b63278799078e04b212bc7f91c9d04e649295df2d4d00f611c8753045e04e411b8bff046e110c8b583cf03ca194435d8257124a193400c81412d4e4c3cb5a87e90fde00f42c1862d0b65095e12c916b0886586c434893f0cfa27544e283cf124a0504b53825701761f6cabc870f28551b7e1e78443028a1fbc7c2931f2af6248cb8580868d7709642218321260908de1e7932b22b204f4b0a81f10be208dcba2413982722abc1e9915903e2297c55c863384fa0c0c9c882d18fb61aea09cc7bf18ae0f4c16880d318a217043268c4f0fde04e43af930e85a3184431983d3180e60c413e8787082e566c62a8c4d0ac61b7c61d8a4d18a240c44ea89c505a221243ed870f0ebe14ac0a096ff2f0a0da23afca4d18a20fc41f3875f0f8b170462746df88760cb4b1e86df1eea032c3f9826510aa4c5416d47bf87a604f4b0a87bf073e1d623dfc42307a607c4bc74753847208bc3a98235163a2eb43e287bf17551f16510878717464c0c5b047bf8ca21efc9c189328f7f130c1d289852c6e024e32480928ea7106c1e882351626153c3a987a588861c7c20d864d2e8a178cb8580d50e461db449d94cd2db51e1e38c858c8ea7110c4c7454f898611de315932708ee07fa17ac56309ce0c2417a953f11ee1efa224c54f13a90c263a784e7117a1a1c1d584952e8501be224832d078a01ba180c301061119f63fb87bb206231d2281c96d08a20f4c33e852b0e5a5a9c3a987e90a051c9611b930e8d7737f4bb087588cfb11443d287530282239a11bd4df03b5024e1c982372a7e1c94049412d901e04b22f4c48d0e6a529a11bc62b046e3baa131d1a9068e0d2c90882632539102e207843905290d3e19584332ff625ea14bc32b081e24b414b890d069d0a5e495892d123e271414b433f8826211219dc9c3120a247c32594a706561cd42468e4c854705e4be3429584fa1c64151833b052a102a151d605067e5ddc151411d87d204722e9d0df036a46ca2a5c54b14b62b422a5c4b9098a131c873451d80a2127a0cbc075032d0cce19981332b6513ce69a832b1a8113b61e6953888170c14b07425d8a9609720ccc40b033113964879786895b0f142364343881a0ed41a1984a886310c4498448d88965f8a236c32d2f250fe69be8d02825b112c9e792e72d2a219a070c54b025902565ac809501c24d1c446821f8a6e19aa070d5d9043e038459d82151641038610f93fd01c221ac446871715c228ecab78a8f15a9038610f80e10e7a26521a2c30b004109ae312961e843f1894b0f80e184d6223ca61826b01c22ef45dd94b30b862eba070c26b2b1611b40708ad90f0e0fe4062861b111e15a49be821f16f62c8c5b3843b03ba1c743bb830304fa4e444809511114a149c0f983451719087e56c84e5111e1154a598527128e054c2a6847f091a44548a0870b1b56127424d93eb001e452444a86bb228e455442083cb2569) (ReplayFast.packedGroup 6 0x22f4228856b08a2050c295400d80420a3411f802100be027c252800d0aae6052006c23f0042017c04f8649030253cc25984a52d8a58ec06a8537302a0fd40e981d50fa6011c1d997a1063e0034538428da2d6017a096c32b076a51ca039c13f0c5253142cf87eb2e310086039823f025a58a4bcb81fd07d25ac41f3813f25e20084326937d0a464c3c00b804d00821cac2d1882b0fce1fac414831f0d0e14dc3e1412d8b9201ce1178073025a08fc1ee828c825b08e46034073845e08fc32880730b8e0f74a1c407380e608e4626959b157d01ce1178073004208e4603812d051b171c604407380e6008432885c7287204b622182b080e700e4039840f045e08fc01082392e7a184417985c713aa60544e2856d12b901ce117828c804308fc328807300424bc43978891046204b422482391b4d1126397812d089215443b8444984723a12096c55b25d208e4096835b8e2e367a118c1fd07ce193410cc537261d04b62ad871925d10086117937d00e600846348c132b36309a010c21900e64df401e864d263a00840968a21180104b620785e1025a3062010c03d0c62302c60f8c3f06221cec13e823100422a846264219a6fa01cc60a8c6b2b3630a2039c5c9045e01cc3188219088619349be973d261e312460287bb1832032c180c3110ebd086603982190c9a4df498e8c19180a1e1c3dd4073845e01ca176c32108e101ce11f86270c9a4df401e807308860f54492970b002e125c0a1872b008258c497f97f110362fac5ff82ed17f901ce03982188267225c09981d48287050c24b85a285db1fe439d907b0f362fa2118c40905da08c4180425b88120bb211fc25b06b6172411f937d02e21184224959b04723682224c2391cfd0d6e9be825b0892096c1ad81d100bd0d6e11f846d26fa0d6c230803d2e7a123c6d08d97081a0c1c176448f8472566c73f4461847237ba1adcdc31d66566c703423f8b82017c12d81d1ac7606040be80190276281c11f4177a63a05fc1e684610be204ec0e881fa823b2dfc08e817709d6023a08ec44d112e178c097835b0bf60472236c5c904b5118698e817f14650f1650e903085e7315c8188c3a85675ccc15942ed876a10c212dc611045e096a158c6ff091d096e01c825b12da5a7c06582b118623034620840f070a0cac32c88812b4e032417f82ed0e6a3084486827d086631c443184df20a90ac612d867109550a3e9be82b284b72fdc12d973d17fe4df401e916b00be4f6c4e1930720622fba12dc25b00be12942e6981484b70864b9e825a851b08e4616425b84b640c44ea89c526fa4f6c01e4073a06227544e2823911a2301a01cc33900e600e43f7937d2ebd00e601c833911cd00e6158915906720a3401c96152f2e008c09e83d308da16a47a5428d85624564b0a813d08460f4c44f81db0082537c061828d03aa221c1d282f30562227c1e9813d03aa221cb0a91590046076ca6f932b0bea01cc328872f07a65404147876315220f12179d78f2ada0fc423082f2870b08bc11c8c4e8283050404081da856301cc19c88e72c69096e11c97d2843308bc11c8c5680e70ce444c87ef26fa01ca07ac385206101ce19c88990fde110420d82230ca21e949fc81e307a2256412d814d08de0ac4a3e82ff082e1c6407a89c313964c1c47f893100be08644998073065a206c40c975a926708d459a4931a7f24e0c26184b30411226619c88e7303a456409e876d2f2e0f3c44c81db0082248e2528086921b105ca4e48e7a6fa00f246bc5a91131234607a8c54918721f462e446185fa1e8c5278460913f04f421181e3065a111c13982ea91330f4c09e876d22b25e5c011846d033e2822290ca971b790f161e2813d08465e44b1783c307e20114a9185210d025bc4b7783270eae0bf21e2c13d08460cb41e29790910f58548ac80232f2e067a438ce8720623922425d1df0b5e4a9a3a5c87b154901ce196841b00e509a62738268841318ac104874a903300141b246ed90da2aea139d44904e514061868d1688eb1a1434088188733222c44f403980be00e41e3803d073211d411184f10a025d2c1e3803d01a62264461886d045e221a23ac22301a611d439e93610dda21c446146ed845e1bb223ac0d309e2140423a873d1095230e1178be69133034c27887530a0111d643483cf08ea1f62443d59b17ad1bb65eb8be70dda2f92425d59b194a288465345d590ee17521ccc223073121161d58eea873300e41e3803d0fde034c39e8399193e33c41178bdd0ea61e1c6774399a2b20e642528c1d045e17345ef47ef807a60623d2c235165d1d3613e8305127a03d2158c235168900e602f87ef05620f1c01e823900721d3411183148e9b1e94111874c8f4b08e41118cd68e9b034cbb84747812e00a201cc3a510fa20343a680390e8e2a4412286fb105d0ac601e87a510ee26f443483a53086130c1e98a5700720ac47a047a58f4a017a3fbd59b19491e9611c83c7007a088c3d247ef807a610a3f4c719082e2b923d2c0d3193a5d7cb1a91592f051d7e39d89fa878f00f41e3822319510f1e1e3803d04461d7c4ac8a670d764bc465887a501a6170465947a5a2b232bc2a8813d0eda028c9788cb1192e1d4c38e88a1196e1cbc2c48311064246a23afc223047232b23a9c41b07a604f42fe95070ed91d061f883cf08365e3a36fd32b0bee))) (q (ReplayFast.packedGroup 6 0x5fe2f48e4c813f18e4209809f0dee4c0c0bf8223801a3b0c7628a951d5d05fe00686f70872033c31c809d10d24f6c4e188d9260e081c2d7904d1af5027e00680cf013a21a42098e970c3a3a2c18593db13862364b6a8e4d26063a0c2a994030e6a027a0bec00d1a4503de006809d10d23b0c1808dbe81a74c0c253800d151633746f98da5007a3a5c067827d145900f6006809c804b00346bd40218e3a5a8c8bb400d847208bc0069829001a00849be9818804300840068235004a1b44a0d4025804a107c129805f3032110c2e082230886094c02f841f01ee17041698bbb2b3626745b34025846a034c36880d302fa017c01e84130886107c2e0802502fe088e1698b7a82ff05f402f86310886107c1698bbb152a2f1a012c02505a62f22069c2350f16523414793030b9e11b40128a6c80436134006c17f059600849be817f01ee003416595ab004203dc006838501a6155c2ad8a4518be31c449280bb08f5034e5f58223070a2fdc5fe80f7001a008430880d300be00f4318831508260ce422181e5083a1944236873b061658ac2c685c713aa276438789c51146211c3c987db0dca0f54ac7883517ea50e42738627091655ec46985292c120ab218ac02517fd088eb9e802181ee00342a180f7001a56ac111838517be03dc35d831517ba00945f3800d01a6017c6b5858d0b8e008218ac0f7001a00941118be7144256ac6b542cb862a05fc165817f044603dc00693032712034c02f83c70b8233a21e3c22301ee00349c48025070a33e46588a212b5633da1c2c0f7001a034c255417fb0220c5407b800d01a6111402f4133879a05fc5068132859703dc2a1800c84d319340f284b30c56139c4f38a4109621834112857f108905f68b583c680735b841f885db07a6202c40296bd05150096012838502fa08e4328879d0072034c02f8421059609a21c2c385004b00944734385804a05f411c822319750096012817d28d61544b348239045e05f4012986b183603dc0be802518aa1544006867100be11442958385189a02ec2474385804a05f407b85510ce2017c4b680cb07b21cd4b8a85c10b8e0e143b398148aa300940be963489870c341898ca4859707f4baf4025847205f407b82cb0c8e034c129800d0c565d7c228951312da5c2c012818b044a48a426185791341130e07b800d06724f3429c9412859705f402f864b0986114418a896d2e1603542a882cb06fe10942b580b906e115ae07b8235159e26aa2a8c17d00be130c18a8ba6898705f407b975f001a11169c482698b8209a218ac0f70a0e0032129c0f70986034c006417dabf208d40be8171088a60a20bec445291a05f42a8844504a65ccc07b93030b9e1e2c111830b1666104c18a95968aa34fe4222d5ad02f90ad622288812b4905f60be817101ee003454382b501ee00343088aad060a156c48683158e6a0bb64409600856b03dc0069733045e2ca2147c0f7001a088c5978b430e9a566c05193650b9d05f64409733088a05f420f82ec82fb03dc00693f881ef0a3c07b82b504460a3c0be88e70629153e44381d4851f153c33e8869051e088c29387d88a9f088c33e817d10d215ac2a880c90eca00f21a2d5ab0ea505f62b683450a9e295a04dc12f03ca193434a89af02fa026ca54454f868a15b42a782351369153e1a2856d10d20f542a7986504461f622a7c3450ada08bc2ea43458ada19f41a282350dd90d1633e856d04460c549be867d0ada088c18a854f068a141e283812f135e103c00e824a8a0f28c429583f1084a07e44599300881f193409d812f135e0e4c4f143458ada153c33e834515720c0c3438659047209f432a865d04460c5420784eb0656141c3a587e32722172430a4507841658a430a80a30e3a141a343c56d0cfa088cb9e83148cfb15b411a8a650a9e184c111856d14d1153e2b6822f0a9d19debdd8d9e8cb321ec551461594be21d443d8e868b9b614cb7d456d851e0ad407b428f8ada05c415a93fb0ada0ad4147456d856a15b437b89d68adb0ad43288a0b08910ad6b9982b486ab0c649a742b5aea65e7a130c42503c60ad4155826103f21a141aa456b90ee19f22a8c877198d153e4368bfe8a7f17c40ff4523996e2b1c65744eb943637dc2198e5089bf05ec159448f8b8e1704625847b189d11de38b83b52b8903d63fc80f488e321ac3f443098ac60c2212ec61504b911b64358ae088c31da429f444b8c2e578a224cd6b286908c6204823084134e0c10443c7883e153a155c00505550e8e20f847685e70f1c6ec425386721fba0bcc86b2ba900ee01d8252801b05e400692f10745003611182f3001a3232179c2f30b820f76252805e85e7003417943a3801a60721cac731187d0ccea9d916303b50bce2e68c1c85670f540ec42698446336211fc3b5190901ce09f857900e61d0a118c42b30d105e6006979e825705e4199409f8896203c1d14021983a1c3c134400d80424df4159800c80430034b348021001a114411f82310a921c4c04f813f12da58a429594df009a04ac33b81da8563098c9394231847e0034010937d15160c8c228864f013e04fc118896d2e1658a4295929101aa537c0a1c04d0b4620a4395409f847e0034010937d06460e5402f80c508a21944295809f0b8e6054040932c813f1144295896d0ae614e4b8a8766804308fc00681e50c9e) (q (ReplayFast.packedGroup 6 0x4f42d4854f004203dc10596150146456401c8221046900e600681a1123633747418433019e5b5446d88df1192271445b89071146042c01c8e968217282c18585530e2e574408585050f2a0f6c0af82da807321f401c40f78042060c20f86f72b0a5cf444580f704731b7c25640f7801a4bc46628e431c6e390430b846d08e203da0c1d73d001a0f34010820b084604f419682eb04721874b0a932b22fa17c42fa89f71dce07540ed85670306021a11cc423027a0f3419694cd03c650ccb0a91590a31082e00692988287566c2e48e3081ef60346c7409b801a5a0a010c02101ee0a644f886250c5e2a2c836886905d2026c12995890b92082c11c81fd027e58a41f394a12f2e025ca6f81430a5508e6703825b1bc5082e6fa820b2c4237b2105cddf206237da04dc0f70c4a00848368869053208e43178a8b06461f8c2c285710416000409d840f025e0e4c34a809b22f20724513425381ee1894010829905d208e412982950c5e2a2c38685490c4a41b4434862f2b1217242b882a7055a0b2c31b825b12123992165ceb32b36370a156d3670e321c5c6da429584a608e401080f705d2189414c95890ae241b4317886915164f6c82c89c30452170c98394e71cb9094e11c802101ee0ba420982530c4a41b4434862f053217242b88295054f07f409f962907ce5e5c917852b03b6013441485a2852b3a3c6d08e8d0bc239fa129c0f70c4a0084836886927b627244ad89c3260e185c3f185770b0a0ba414c95890b9215c4105811f0b1e170c52a90311cf9082e312870d260214dca504199a43e178c095c3e72cd503de00680f7025637cc1298de503323844437825b20620c344ea8d85138a4e249ed8e048333003407b812b1be6094cb3283392e9e104c01085071b0a0c342e48e010c361c74ae288690d4104ae00680f700424bc42218e050dee38441298de52be221a41e240f7801a0084095830701ee094c11c82a70332082c7628e6310de096a0ccc307085a0a5400684131cde3af47628dcd065604fc0cc42a78472094c07b812b00421f8c2e48307051e0a56437825b04c50a3e0068ebd2eae373207bc0f72cd20082131c00d1cbe566c6cc412b81ee00843099669220604aa129d73d004104ae00685071b4a566c09540f7801a008407b84550c3a003421685c92d3e544c4b6815b01960274183825310d24164118892b1206231c48e87f32c821cd4a53826307b23b0c9c48dca84c7003475793891b71088e30d847681ef0034209802103d6098c30e809d25e221a4b9e80f7051e18dc81889d5138a4f6c2e48222851f003404e88690a0e3734acd85c91d7903de0068e6f0f7603dc7314263801a172437b8e83007a21a4acd85071b49094e006809d10d2397cacd85071b3108e6283802082571724741407d896e01f2010c0212bce04aa117cce90b86338a0ccc27d0c361c7405793910eee54443ed89010bda13942d1412b845e08d2010c22f0042115419c8239027e0664174897d27122a9c12480a32dfa0c8c1298cb9196e325c12d871919560f3409581db0a461cbc020826307c1094e17482492712094c6828ca504b6566c668812b19dd094e17482492712104c129825b29ce27544ee88a7135a1e7c147812b1935094e25382528333003409f845508265a6465a8d01060e21e49c4962919460c8c051827d0e325de40cc834b1ee60a5211cc22f004208d4174824904723202124c87910de341211cc021045e08d41748aa7082608e44d68249094e0a3e129828f0fee33ba147d4e708da27543cf8c9e84a7329cacd8cf084934c0c64a8c8b0802324a11cc92b125a4c1c4e293db19f2539c67b4235801a3242095c13f12fa0f34095422f84420082070c1df08260cac1f296d480430384af3802081c30034010809f083e222cad486f72b0a0bfc0128c9102fa003406780e11a8105a60068d40825704ac20381d48243185c3f184f509ee18d447040e18872077c209816906561fe4b6a960711b6237c46e885f120e245416b8388813f00346a74021813e0084070959d1959038604f959d0c72008404f84131bea0ba46fb80d310d637b42a987172fae272c47c85711bd603845458d7f1526575c25f88a081c313a49c480a301c237ba010c09f2b3a008404f841319be0ba4670863701a62a5466b4021813e56740678639013e0ba41178a8b064608d4b1481211d36369c069872f00423a12090c4a7024108d654582351d36369c74680d304fa1f8c9c88e84846b2a2c19c84a702fe08d43f18e8e846b05fc74397571b5108be9c4822f1d1a15c42e18e7a845f4c0c9c48639067205fc0b2c1651d1d05fe236962b10d64d2c28f41658b8615c473e412186462a2c39796a322ee044638c835a813f003404e8869013e337465a8d0125e21bdc67a8d0301ef4f6c31b88e2813f027c0be40a58e32104c0528577054e5d641f1824902ca0484088409f801a077c04e8869019e10e404f92f11d2e187418593891b4a09f438c833f11b6241432596d502fd027e0068439019e18e40ef809d10d2104c04f822f0dee0f5407b93db1386236498396d5046a39bcb158e6c846b10fc3c782ff046903de00680f71d8908d6006843903be270c4e788d9260e240c103815b07be249c13e8dcb2c563732117c00d013a21a42098e970c3a3a2c5458da527b609f438c833f0675) (ReplayFast.packedGroup 6 0x8402f8a31084a0a240bd82a914564c0425980388203522450286d281db04c4411881f2fb20aac36040a5880a1f4441988352f625a82050c00d2d2d01a621281e3027604bc01c86090da500e609d812f014100860108039027a00fc220915926560f041e7876d0be21c940108039007e0f0446b403f80424df401f803907a6008444f813d0b52153a01fc0390042316437782dc80730084052961d014a129c05286252b7201a40768101297a040405282e900d2189401081a126fa5044acc854910d208846638cbf1992326426180af05ce00e4bb286570d5600fc97e4101814a1894adc80a509d2028c9c4802104be0ba40348221198e32fc1248cc10aa61034085865681db34ac034c0a50042587405286252b720294ad880a5094e03b40528625004201a4414810107d60c9c0b2813f03fa58a42d183e72f2e0134a4293c082cb0294034810102ce0ecc43480ed05d205940bb8237033905de05282e901da21a40b381650ae208c20b2c1771aa5040603483b3014a21a407682e90c4a008412f842527124c0408f81010ae2060c0b2819d885e08a41898591044233320b2c22104b6112c1898cf68203029431284252602047c9c4802104be01a41d9886901da0ba4080842f02ca112c1108cf882cb08a473383130b2101a6052886901da00842d4806902ca4df411181f10462102411b8229183a08842ac8c9b045e067466642378442130c12d423182d6270c98390311c8e170c7254223827e58a4bcb822283e30084052816526fa01a443482e902ee07c2111c97d03aa008c0cf41f19cfa3a3c74d8da91d0e1564209819d88fe02bc32b417f8c8623aa034c0a510d203b4174802104be0a6c9c4816502fe01a40328183085e05dc0ce873505ee0bfc12d8221047e1644666419d8c6e215c4ea89c527b606741108cf6833b1024189959704b634fa0c1c0a509d2028c9c4886901da0ba4080841302d6270c983903110e208a452a85530cad05fe052829b00ea07620bbc221192905ae28f93db2fae3a320b2c571014904069c4816481db0294ad880a510d20f340108571094e000408080ed027e4e240ce81da81db008405283cd0202129c31294110c7e15c42d480ed02d504064be95372efe04ec097810082d70294312802107d60f3422385a903c6008cbcb922f03b604ec0fa93f1066a567a076c63f088e18940f18425050e0a6c19a8405003e09c406e858301da1eca080c1010051059e9be8020823b10ac07b410187d25262052c00d1a6a0294010810108824bc437b95f110d2033600684131a8235b46bd87e30c2e082a052c02102021bdc0bb811d001a104c20f953310d21e3c18d82ff079211049788c911ada35e46bd8a7d0c72185c9ed8719087a270c4e5875511b24c1c47f87390e6e21543f987f523560a8c5148d65014a059c06687c6823b00343be8d1482030034010809f020221a4437822107f20034b08809c82030034080809f082600840b5817f023a0d74b3b8183199e328c1da830d0b2203dc2188cf50fb6340c09f85b90bf6230a0c1c221013d05fe0bf82212c224df40068ccf194633b41738d0282ff003420986ef0cf208846818ccf19da186c10593892ff105ae0068021059a18740bf811d2cee060c1108a591a02130c6678ca306560ed411887190b2203dc495892f068633d43ed87e10fbe231c4518281027e168ca62957b092a17ec2bd8ce50d2615649f6879112521fcc362891d070219fc0b588ae83074c0c0bfc02126fa00342099677044234046678ced0626088a080c00d004205dc9a940f78826117c2cb85e5052d00e6186871d015e0f84a0040218072567401c8c590042034c3128dd305d237744378221195256246e8903113aa27143178ddb158e17246ea40d38072567401c862518b200840c1863701a641b431789f10e1a21a454585490b9210ec08095a11b22566c71940d3830618dc01c862518b200840699303271203dc65d8cbf081a2a54adc8cc681ef18dc110817f03e1034e0c186370072316401080d310de129c07b40d398b252f431282371c3e226c0694237952a07c6adc8e26830700e4174862518b20084714818320da27c44348d932b36172471a418380720ba40108c5904423322085c571156903de1108cbf2b36326201cc00d004200e41799159265638042f8860f01ee32d498e823703e20e7c6f28df31b0a38443fc9665081a1c7431b886f27fe215207bc00d27063814995860f22b23804b0a80a3044237cc37b83451c22383c50587170aa608e46f2903113aa23244e285050b0e210a01cc00d004203dc01c92f10dee0f540859865046e184c4348e171c6e390c72085070c2e40c46c789d5082e1c64b55410b801a1bdc0f581a102864564b0a80a3068a042c0c1846d0e7633b44a78e5e8307003404e88691a021eec06785e682170034b9f8d031cde3b3c75e80cf2daa236c46f88c9138a22dc48388a30215050e0068d34807303dc01c814307a645640f8932b0c1e0e7c0c182d1081a0c1c147886f04c6082eb828846830700348ac8e830c6636920a1c00d0072008471281831c8621bc28381431b1d060e00684510b92141c7188d8f08f2566a01cc00d01ee00841058423027a00e430e930103fa58542f885f52546003448d8cdd1d323a2c06796070e6a3b9c2b384bc8073008407b820b07a6))))) (q (q (q (ReplayFast.packedGroup 6 0x62420f86d10c9a1e6410b81f8823305c402f80210886107c08c8895016e14fc2f1411980be00840b895032cae107c08c8113042e11ec29f4119853204643b6418982e2017c0108443083e22544909323142e178a0b8c4430f12017c0108189031a259c02f8021031206345148095053205c43b6824b29be0f2c56084770e5e06de2e981c1036e42aa0b8c443083e0f2c237888b083e04a424782990312063451480cb03c607fc2fb838d02e2124a247c48f0252063402f8021031228a404a84ab00f2070480b44ab8532017c0c4818d145204a4247872f08ee008425580ff0726010c84b44ab883e5c1c877448f883e123c56080df064261d2247c129031a0624221841f091e16b43dc87ad009d123e0c6975103c6107c09481ff0bee0e34065818914520a64249421788865d143b785e2823302f40598443016e2a6c02f8021264e085c2f886dd2e16066c08c899d091d124e01282a702fa27fc154448f850e00f444082a7004a05f423682a88233110c20f81e3091e5d142f181190ede10142fb9326891f110c20f85f10bfe23b4993447b88865c341254479a60605620b0c2db02c208d2218c4770e5e4a2a1a5c86900790a2604f8281845a059213ac6e304e906fe0df845e84ab162c12a93a3086109c642786cb04e21ff433d867327661cfa138c6cb136623044cb8989116a1cfa130c4bf26ba244212ec34b04ba331c1388c370532389c1308233172509c61308227172509861a5825d198e0a0461b8261045a389a130c27104c238e412e8cc708f2389c8b58e3f069619ac2e1828888f30d2c12e8cc7050208b461b4281853208fa130c25d198e0d2c130986284bb097414040a987e65edc054400d801a13ca04ac00d012911de0068eba88e70034b6f4471801a5952232c00d2e7d117e00693e6889f00345a04445801a2daa21ec00d1b0910ee0068cb4886300342ec442f801a1772216c00d15f110ae00685de881f00346f2440d801a385a205c00d1cb110260068eae880f003467a4401801a2f121fcc00d1d150fbe0068e0487d7003476243e5801a3a921f1c00d17c50f860068cec87bf003466743db801a33121ecc00d17510f1e0068e82878b003473c439f801a363a1c4c00d1c610e160068b908703003471b435d801a38921a5c00d1c810d160068b9a868700345e8433f801a2ed219dc00d19450c660068db8862b00346d24301801a372a175c00d1b7d0b6e0068b5885af003468a42d5801a3042169c00d18f50b460068c668597003461a42bb801a31ba155c00d1ad90aa60068d64854f00346bc42a3801a356a14ec00d0ab90a6e0068df2852f00346814295801a3732147c00d1d550a2e085930c85131594716425d801a390431282891c7e18f4333888d04b90a2610d802117250976713825d043a2e4a138c00d111a3902130c261198e09c471392f10503085461b427184c208846634261801a3904310946908e60034720805f004230dc116888d1c4d0976006823f1c81096e006825d0f76311412d8c3b111a18fc4a589c9292615242b285612aaa30f461f8c4108fe1c5c28288e1072a30ac4ac956f189211b460c425d801a096c61d95d91889096e0068c4504b6576c3dd425b801a27246228ac7094e30fa129c86f1d1909265f3822d19c1090604b97ce847f1894995808484734fcc02889fc846f257ca894231893a53e40239094845f20f441f8244845308a45f480af17e908a60559670844715944bf41fd889e200a054c3e7015107c60068df3045a30920cec00d1a06085463d418381e6041484d4177801a607a0b5c6252a39059e0068dc51b0a539c6e64165801a2fea09fc9c32e06306209dc86f18f904860ef840a810b01cc253813e80e7008402f813f0c7a1894a088121010a01ca090c0690042017c09d813f0c4a5044264812b0ae230746a4863d0c4a199c434854902ca36246d38da1082605ac38b847f1396195c47c80a304ba25f42f5811f024105962a48417015e228423f8e8d062212fcaeb413f8276027a095c02100be58ec09596388277008402f8069027618f431294110cce152443484a70ae207440398221183a31fc64580af114211fc646408580d2008402f81e32d5a07f4b1487d509260fbc9f880848277008402f81d105b9042e54486ea8203145ca7c40ed801a59ea04ed0c924de03ec894409981321f5a034c02100be00e4135800d007256ac04e802100be00e42a1824107aa0cbc4c8842503c621a4034846504c2040400080ed0216061403582b282175174369840505921f446318834820300841ee40698072008402f83d51322109438f83f300d203b619780d78966092a034cce705a900e6010805f0216003401c802100be01a4406861d06321b5c51880d701da208c41287bc81db008402f817b065e0764035802880d3008402f80391462035ca18815c8073141c010805f00722054406845302761b5c403881114624c0c21281fd03c60a2c0348aef05760404c0984a5093a03b2080caef280e0402034c02100be00e440a8a31051205ec03481d30966248a034c4b300d104ee010805f00722034052810b89660a6a052c00d0c3900e6518802100be10940f1829d00722bbc530807110c207e4a0385f71456061c0e5810b2c4e114c052410b8042017c14e803914c221845158537084a07e40e48a3c8073) (q (ReplayFast.packedGroup 6 0x139c31585630e52086443480930c1a063c2bf832b2d65024e180862b09ce04dc07f86490c0a20f49cb80b501720fec0f38092831f04dc3a787490ac60c0431584e70c920794520818f0c19086609b82690601063e2bf83ab048a0a3c0494137894a0c040278383014903fe0c08207026e129407f83e70602192410c804f041a063c490837084330f9cbfa804f07f624840c7c331012903fe25280ff03020c0402782fb067d03fe07f803d0602013c54694fe81ff06041968301009e063c0218051030208642a5820700920d9406f8471026e03fc25c8a73212a1eac18f96e321de025427f85d1081103fe0c7804900a2010c87280ff21250d967f983d708e61d8425c84c721b50866324821886c31bd437d822e86bf0a6c1fc83c7056e0c52198c2fb046617441fc42fb84660f120c7c181040e04dcbfa8a9a8293000441d818f078904de1808649029204dc1c9862905f6046a196c07b05b50cae25883aa86030cac0c08300865706040ac4317815a02bc5f44207862e1cf418b84510302192404f823302b2081c04a43178302026c180c20305c7067411382da8137060432481e502b2261404d81470d2a0e4c1fd930f09de278c1fb81f7275d026e0c081592a3a029431580950466026a16ad38302b10a3e24c8a5084c31624130421f9cfe02b462741d19ca2393c4ff8e48830358ec10f818103b2075406a84a50e5a036c1fa81d11ae1087e8b58181043e28ac25d81d10511087e411963b043e07448b58288831f21bc147409b894a0f141d2815926fa063c211809b130a0a6c18a82b7078e248404942b7815e1c74b5d8776856b1084162836b0581059e0b38c5b17d10a961f396ae852b4ab495984fb227509fe2fa86f284e7089c04a4055856e0152104cdab1485081eb85820883ff08b45f441b7acbe07620c9c61f2062082c4ea87db119e216c1b4418785760854203413384ba27d41c04005800a031e16d82270097086c0ce400582fa0c6c01e800511020092002c31705ae105c18d82a70e3200f4434804b000a04cc0a196cf055606dc30b80c7109205a44e193072062157c9be8235031a1d548ac87e52f261cd439787ed09620cc2099c31705ae105c18d82a70e3200f4434804b08820ce40c9813302d2003421b937d046a077c31d818d25e20aac470861713861d5446c9307123e1cd4826827b06ee081cab6933e82671c640c3855f0042059478a80ab031a273409988a510a60aaa0c9c31705ae0c6c1538719007a21a402581ff02d2061c2af802102ca3c540c689c9026609fc46a82ab06521e020c3c19309da061c0ea826d8086248a0ffc31b007a21a49be81ff05564bc40c641ffa6fa08d40ef832b086e0dbc18b82d7082e0c6c15387190096110447086172bc2112c4e1875502ca047c48f8735264e1db40ed827b0c5625120fcc33b042a0b520cec165009e08d2063c44108360cb4139836480970c6c025400586360014025c4690079001618d8317000a0a9c38c82d6800b0c6c01e8317000a119c4348fbf048e0bfc0b2937d08dd001618d831705fe4df400289c70d021af40c6803d10d2091c220804b06020cec10d8445027a12b48ac83c308ee60d4bcb83192a5a154c17e87350f22267c98396190eca0a52025c0a3270600f443484172eca012c8ac947d0e320a9447f89cb1092185c200821b080d012e20b847708120a9430b960c800b4df418d803d10d20d8418b844105fe001402581e32c2a1db49b2809506be086c13d833b12820f82025c03d10d2091c17f8449091e0b5438c976509020b4402580c6800b0c6c01e886908360c5c1a08005048e110417f80cb05c607fc1af840503f20d5c3368449091e0b541f18719082e5d9416885a50576185c42489c311b209b415a815b0f8e0672247c46f042a1c6419d447b87c20854168446f842a11bc19d4361862e106c1b089df03f24df491681db0cd911be05598231e29116630f820a87474c2478a41bb816605ec13641af89ce158431f8a790a8d069631195e48347068c8c991e1037642d20d1c1a52366068c86f41a5835e0694855438d86da02ac63542998a421c6438e8ebe84971c5c38c8c9e842f2adc67741ff83fe18042fc89f9042e11a43334217911a0c6c18b83ed2bfd07fe1f684411b6606de0f181e5031b08d410a81648233220401e404f82321cf414c804f004905c61858303060105b68d481b521a1013e08c8459009e0624542404f82e204648b583a3012a1924221970b08b258fc14c841f009e063410b846f10d207fc12584770e5e06dc06a872301be103c0b682f284970c6c0be421788d200f4af7817c83ff046432485b105324df41f7418da8aa21a4316811922d60e8c04a86490b6258fc14c83d1028605a40b682aa809f046422186490bc6062cb8583a30532107c50081f9031a5154996804f0f5a5e6a0c6c171023245ac1d180950c9216c4b1f8299062e0c7420783ef007a21a40b6818f05e505c6426811908b2032c1d18299059a05c40c6831d0925063622181190c92178c500845914ea062429b932c82e305c414c82d68313010c020876c82e305c4181827d02320e8c32485b105320aa41558951028505c608c83a308b2110c53a8a9929be149c0b883d10c5905c608c845901aa110c324970b0e4645ac1d1809508d206e208cc05f004205c4a8196570232) (ReplayFast.packedGroup 6 0x23e06a808e81af0bc41e982eb0012035c0c3879d05a20aec15b8120830f5ce423d8187007d035ec1582eb0602031406b800905a20aec2a6847f0e3a450437e914481af0bac06b8009000a096423d8187856e061a06bc0090602031439784770ae6035c8a442eb80120c040628be903f20c64175822d0a9a0c541e7841b2e725ca4c1591410f7215ca175c31908fe0baa131c263081d0b9e2da85bb070d0b7e86690cf0eea434a07cc1d90129027604e80f921210a8e17d8dbc84ef1f1416f424783c60794a3342379a962fc40928d2a8417076c0dc809483a7074c13b41a78416069c0de90b2841746440d890a883f7152c271800883e313f4b6141bb80d614b409b84b483530c4416b419392da544c91488950edd04a698785e30f4202fc09484dc817f595c44a80be820f29fc1d540f9820e03e489c417d868a0ed41c24177852a44dc27c913882434df40f840bb88fe002201fc005029a05da00dc8690766091c01f82350176006c16b806f01bf086c16d40bb846a106c10d818d05b6456409e806f05520d8c16b959b07e202ea01fc203033a02c4171806f05ae1054055803e8163080cb9e82e2807f080c0ce88690766091c0b4803f02860b8cb9c916b000a017c1668321110a064c012403f840606744348349076e0b6c440916b004a116402f401b828621a41d9823511160a9c188818d0242107c002945902f9002611b803f078a00240d48e7c801300fc11b83c50012188460e94690c5e39ec2b0803f016208dc7a38e7310d6037c1f24009846e00fc1e280b117e639d430c81bb19aa07ec73b84190012562400d82a3067e082a151c03f046e0f140dd8cd5001202c45f984191cea07ec73b86370fb61f8c70e83d305463674b53817f1bd60b9c7398a952bb639ea173c237007e129c1e242a3807e08dc1e282a3007e08dc1e281bb19aa0024ac4801b03f639dc173833f90d221ac33585691cf5002611b80b1001107ee11b803f0376335405881fa8547129c7394237854602c45f98237044e0cfa151c237111a0f0c058822717e508de15194930ad2307411b95a707aa2d5420e980e846f223415140b1878e00fc1e280b100c63072058c03f016208dc60e804f2bce39ea11bc03f046d02c601f80b1046f0f1c1e240b1816222340588869007e39cc01f83e3007e3074321846d2b3639f46ce82371fb9037e01f9586816300fc05880df07ce54dc05183c71ce639f4435871707cb2b4c1f1c7831bd5037e06f83c7809e307206fc0b1007e39cc73e8c1d1302032c06f89ff1bd502c6312803f2bee190477a866906fa08fc29c809512da086c66a409b864a097c193403f983a00fc0c08455001208cc04d80b1183900fe60e809b08aa00fc00482330163018c04a403f88aa017c01f80b087874f8c04a41a98352307204dc455183a08b41e18bf3004202141f2867101350f0e119833e878317cc87c42df862e30ba13bc5d7012900e662c80388037102c13b8e47183a284413b8e47081630740278c3d044e2e64221801b04ee391c2058c1d009e30f416f8e5b1ca61c5c2a980ad268e1cbc06291490a724df428591531bc21cec72e42df84ee391c2058c1d009e30f41138b990886223c56c856f2c36618c6ca8e531c26556472a427788aa08cc1168b99187a08fc20541bb84063072066c49f0ef2127205dc0050e3d01be1e18881037606349be83c3037606348b5805f004a110c0378869083a0b7c0b4800d017611ac1d996e4817706ec012806f0286059420882df078621a40c6916b00be05a481889d5138a110c18e89250c9a005c00a930f0196124c30f884904ee033405d84970e1e1f6c1fa85a485bf06ecb9e818c85a74df4179427b924a0632037c2d3078609ec8b5805f2e7200140378869063a0a9ca73802485a722041e1427b83760632037c1bb00de04e6221818c80df27544e289d9120e01bc98280050786222c15381bb12b20f3c434818d2e7609ec39d813905a509ee1e18959000a119417f888b05be09ec1e181bb078221a40b284931e2a1c3c281406f83760f04037818c837726440348021027a58540dd805e878756ac01e438da88600121c1d211108248521c0c233013d0dc60c0805e83ff07fc18a436b8542558447d42bb857608b41fc42d1878e08b416840ed81da027a180c31706020c62165c3db009e0b2a1b2c1590ce21e721afd1a70efe46a2198d4d1241d09761cf871904b90b3e31184e7059d0cb619687190e2e343a196cd670e3a345a195c08505110c0605780ab05a10bee149838c851f0a3c0de81a721190a3e88681b1211509a60c789e084331b34aa54201862e19dc0558c4c83f7060400441e7838643420c7c7cf00a261ca0a4c233044e23d209bc621239103fe312895f2ce5035e2a685591acd024e9be809281870ee41dd840c812706040498095094a03fc180804f0c92079406b80c30c0a0fdc3048149272e04dc145818e826f03fc1808649026e28040f3853a81af06040498095094a0c0402786290661030e07f830101ae08640fd809303ca192430684ef018601340c084a5060203fc04a804f0b3e0cc2061c0ff0602030c1fd820107d20f9c630853a843303fc51f830081af03fc18085810432109406b82008433060404980950602013c252857905f6063e119835e826f1094bf94093826e0c04027864903ca))) (q (ReplayFast.packedGroup 6 0x48542c393d700820b1415640cf808e06ea01bc259001e14d4909806b0f5e3ecc15484b50a6e16a4049915f0542483c3e6920b05560dec303834b054e486441392150b0e1a9c2168c8d10420474067921707d60fbc36587c90e6e0bdc44e803711821c22155c7af1f660a8490787cd2416096400782a90a5a01ac25a857327ae1ea4020804324220b1488d919709fe0c042c48a1f08110a8603582a0855301ac36a920f05430cdca78920a8377127c0038681037509663d78fb3027a0bec90587cd241d083e16884828407003c168829c83e7041400741df903a48540e7c587275a4d6c1a240f78e0a03da0cec5452425057629a9212824f0e0c90c40e186060cfc907817d2415031e09381fa809702fc34b804a817f038406380bf0826001418e82ff05ae09f40ae82032e7a06740b481dd01560daa0aec005063a0b5c13e80e1018e02fc209833905fe08d40ef84391116063420f92f12a660aac00687e3123e23ec48582a106a6028c055811f0eda0592070c15d018e038421f85fd03190386002831d017e057411a80cf0872077c16b827d08260ce4025831b05fe05a400680e110c6157c39a818d2ece4d920aec005063a0b5c13e80c7017e104c19c82ff040645acb9e819d00be05a400681dd0c3e02ac21995612ff60cf446689c3120a244c0f9811f069a616c43487a7004a1fe41a783d52f85050e10d8234827301ec16d40d38686086c14b40bf82720e640a180d3063a0c6c0ae804f0886614c1078093017d057606980df81be08d20a1c13901a6012c9b282590cd904e6069838504360b2a069c139000a034c02f804b16fe4d9405a944b025e057209cc1430272222cb0d404b863a012c06281cf062e576400282d705520cc438e87771202243c28282e322921eac19b914685c71ec43db8337229d0aa618e81cf0552576400282d704060bfcbab87db30e20b8a165c22705950aa602595d90319012e025958b0009012e0e7831d05fe562c025809525e200fc16b82ab142a050a025d58b03d6012a13cc22704362f7213bc21b07c1073eaec82a8824b2c9cada40f78db209e2065c3d501950336515955c819703dc0658237019a032c195894d042a0ecc2b2866b10d20f341e98276819b0db406580f7039e01ac043804700820ee40b380cd0546085405d83d3024a02b48894125824a08b465d43b981ee032c11b42a3842a0a8a0b3c22d02cd0ed68dc81ed22850eae0b3839584422f7214ccc4f04422f7a11bcbd504422fc2066c32b039e1884066859f0b4617ec4148666819b0cac310836d019603dc0e783b3008e0334074805f0bf6199c1e683d32bd2222414c8c87045a2f52074c62101d107860f082371a5634ec2258d4a86db129c19542c1844208545f842a3845a336214cc221042a30b461d8c5711ea1b6a13bc22d19b2332c51c8cba81ef08fc19540cb86560734321921f0bc60f9c065862513e2129cb3540cb839e0734195921f019603dc15141799aa20c2c68d40f7839a0cac32185e3089a0fcc1f38045008205e416097a101ed05e6192831f0ad25a8433540f787a601140e6832b0c86178c1f3804107e60b0425382772bb60742065c1cf039a0cacac486430bc6113421483f307ce544c1d995db064a032c1b6804500820b0425396f70e5e05e40e88299235248440f6834d17d20e5443780f686db0cac0e6921f039e0a8e1b696b8853308b418b8ac483a31cbc196913082f31cbc14c82a32261032e1b881cd2a26354c1959589039a190c2f1844d07e60f9c90f80cb2a260eacb5c97e10082129caed832505825e84209832505820ed468d81d10772367c6d3833102f10ee60ee879b1aa10ed66268c1b18aa23d42f08be887570cac0e681cf01020db632185e307e261b4b93869486570f4c1ea832a86cb12dc3744363896e10ba1a4c4b728510d1625b842a853b12dc14e4009899a002219fc4c100110cde25f80088663153400443218ab2002218cc4c700110c562e58008861f170c00443038996002217dc4c500110bae373800885470db415142d1937e0cc2070c43501c10b36b998118841353e410442bb88aa0212123c1a1048d0866030821881a70b3406942b79bd213aa048c5b701210ac6028849f0942164c19b800110d21d6c90684e7107e1664370882e84a30ce4158424b845e597210bc3bb077234a2103c8fd169d07fe312897d008625220bec6b10a3904f625c8008823b0944049873d06ca04f439e808528dd030e0618385088a10041a2830f0fc60472061c0c302f907e69818094827b094439e813d06ca5474315809f044208cc04a87bf046904f639e8251027a081ca37413d84a21cf409e836482db0cb40b641958ba200220c3cc55042a337a0b3ccd7042a31320a0c22d044222ac5ee41218226065440a949680f701ec00440d78ca6025206ac24b042d00fe01f9615027a547406a80d7079e04840a0871f000a0b34b5181670f461ee41724167807e035c1e78141071a1c7a0a0c03f0e82035a090c3cf08465ee206bc03f05ba0356010820700bd00fe01f81ff007e1e74090803f05a21c74b4580d706020c0c13e959b2eba21a41a587db07a65d2201fc0d7079e03540a0847b007e0c0c13e959b272221a43ed9749007905061e7844301ae050429540d5883607e48b597292e7221a400282cd1116256468b847702cd) (q (ReplayFast.packedGroup 6 0x34aa093c02f011904365258c8681ef040c0788109213900be02d80f7047e0284aed802e820f43d419b90ea820b14dcab6853505ed03de6d6805b820a016c03780f6820b269c02d40a5823a029207bc1a9054d0086010805e8067061c1108032810b021401fd159007d016e02d809e81eb0a8c14c40e18c7e270491a40a181c2576c05040e181c24df407140e798aa0c2c60d40e3948e05e2070cdad01434df407180e100de0282071c2ff2b524df423840a181420a9c185829a81c30a9c0b883110879009601283110626342a012c5011aa10036006802528e605a202dc049061a0c1c116845d08ae016c0b2823717d22fac3219589089a5b140ba8bef0bc6017c5ff815b01ea51cc096826506522fb41aa88510e4e1d44117405b804208fc02f84712d8a0b72024c05b0626012411f82a680b7016c11f809e80b705e49be802e80930c4c01bc22d17f900be160802f062600ce1168be4805f0b04643402d9a960c4c6b7400b8daa002c0169855005e42bc02f85af104a435a017c82d067e14d429993d1002a1b54c2a8825073600bc02f81390092212a017c5350a6e4054a138a6b00bd00b600585370066000c2968535005e0cfc016882d105600dc01e87cf202a063c9a1403792d60d8409c8a1f07aa0a22016c82d0a6a14dc2d4823b104a20ac08e8037202a4fac940927f250e4a149418703109e1a940164037806e04e4024c3d5220500de943945301cd00b636589d2801700cc01b86b10eb6012418c8eef005a20b4005805a805b012418c8eef006e1ac4019802c809300dc35880331ff60124016d3d1002a128424f8089105a00b41a587c10a820bd2044c82d27c501260198049105a016e01b802d00b600ac31e943727d5016e1a583790a8a1f02024cffb006e1ac43ad800b809a002c2504037806e0c6409e90ca806f433419f927a8067000c0b786d5104a20b4415802d00b6433486b90d5027a432c01990bb0f921aa4356875b0e1e054436a803700920d2c1bc87970a7a434c32286cb109e041c78287fb27d642944d88585069a26da02dc02d0d5a1d6c387815106320cfc947927b217600dc08e804906961e5c946884f0049012601583c10c7a0e1c6d5403791ee0de2019c5a90b5e6154857402fa1a220b441590d910824352016d0d906324a42001c02d239600bc904800306de0dccab691fe800700dc85c802f241201249078303005a472c02d81b1006601f445488ad12f24f149cc8801073a0ef41b191ff06723c4c90d80030aca058415d8280800700b48e58049241e00bc90488a912f220048ff803721720c0c789956d29c6262c3378003001e07ec3bf82d124221d7435b8426806700dc85c8049241e0c0c019920b099e07ca001c037217200bc9048049241e0c0c01691cb00b606c490b934906ee0d8c4b08969294622c40b9800300f901260179209006e42e401691cb00b606c4070921726920ddc044836309aa25840078979294654a442e817323fe465c08680fb01de01dc88d915f00921d1a070c02d2396022401b90b9036213440ef920a811300dc85c8319067e003c905945301c500be01b90b9005e0c0c90786d50632003c305882b105a049a017c02d239600dc85c81b1011200dc85c80e1232e00bc01691cb00b606c4907845f2416133c0078105269201f445694e32732262c1a2866f0b161dfc168921501ee4842082c037217203848cb802f005a472c02d81b106c625a4458807c81c300dc85c802d239606c4070920f06060414267920b00661a740af91ff00ee1b8c0ae934906c6258c9b6834909e23ccc04a415d81c2483c01b90b9005a472c0d88303020a133c90581cf103e4852070c03721721ebc7d9815d06320cfc070800f24161ac4028850d094214cca52415d806e42e401691cb03620226268920b039e0222016c03721720574905833f005a483c26a81f282bb00b4907803721721ac40ae8319001e0344071c5372236038c8af415d806e42e4016920f09b607ca016c15d033a07dc4c5802d038d07de0ae81f7006e42e4181819d09161b943d78fb32dda19bc34d8699242a484428a82e70a22146c00794a90a820b420fbc6c90d8e47fc4b79216805b00dc85c802d2236145c0f941c792ae538c0ae819d09e200dc85c83030dca071c03e805922be133c2a28202838f00dc0e190b882bb0674278803721720c0c905815d00661a74a0693570691067601b86e503ee482c0fd815d281a0abc4c5919729c600dc85c819d2412071c3e580590a6e457a0cec037033a42e20aec6e5006e07ec362815c83ef00dc85c8303099e04160078037020a42e20cec1cb022f070c04a4037822e0f7401b411784b20b8403281172412032c40b8259022e48240fb91cb171e47fc170820f0d9a0672107c25905c2003c01b920b0522446c26c8545041e483a148c1172412032c12c8aa905c107de01b84d9241e134c905811724124d2446591ff0d92096400782e10a8a0b440658065090624dc88d411784b20b84032800f006e1ebc7d984d909a61514907920b24260b4434e81bf0d8a120c1b291972236261c0218097117600a408b85b3053a07dc27897ce84b3135c01b41bb8c7a0a4201bc7af1f66096400780370ac215a4067920b066e483c36a870104b2003c2968fb3006e1ebc2b080cf24160cdc9079203026e15a435686af2422) (ReplayFast.packedGroup 6 0x294426809700420a02032c22702ca0e0405a821b044e05941c0804f007a024c02f834b07be019402785c5106232349c183da8127024c0a140b59586012eace804b007a0014153804f009201bc9818095110209dc23680d28133026405a802101af013c06f40b581ae02d404c84a50271035e08b80d7013203f4bcd40d78132036c06b805b00de12940b780490861036e07e80d7812a129403d40b5a6ca02d420f892100f2137a04cc0792ace056406b95b101b605ac23181cb00421894a0895b10cbe21a4ab3812f18b201a49b1841f03c6129cc369673000202620b5c15901ae01e40108625282256c443481e303b261b400093b082b3524c2b2807a81b700841e4953880534d94a258921016a044ca328029030a0082057c6b7094502ae35b85a680c705640318e7f10d602ba031c15907f202ac16180ab02b202445d2807b109a0c84188876905260fe419180630ac206bc86685cd1ea502ae0ac8091174a01ec19083110ed20a4c1fc89ed00c6158406d8323189e433405596fb225902be057871b15a64df46f74159991a086c1fc8ba5047e03d2048c3f9047e0244253821e81230fe4aed81811d120fe49be815901223a3c31b823f189e05ac6f7415982b20fe411f8c4f0142060474495891c96190c4c982130aca39fc4348f150832270c98390311d1e1144441852b1d1a02042a995d70cae1b9423e81fa82b30fe43218159132639fc38b95db1d1905660c0805f01223a3c31b83f926fa37bc11f8c4f02b205ae7468e8f07f2106454a84a71cfd0566aed83f88147028c0ac8e8c81472e941fc80a300c605aa051cba51cfe4df46f783f90e2e089c627862505d2218474780a310d62b4a0accba502b205ae1138c4e82b3579c1fc409187f225fc22883f90c8607944c095130a7214c41be88670122052a09dc13b18a9051e943833f21b104d618182fb219904ae8678319251104a605d811b82ce0eaa05cc4ed019612ccaaf8fc681670c0c19f92d2816302c482283031df102c618c82fb1df9026e05180ab26ca0592042c62530da021200ec01d010d021604686250c7e199c446823e80d33164034402380465cf4058815880db0a2401182dc80cf012c4c6406591020a5a024c04b0719008e01180848073109c1d8402380c6013c0118085007218940954023810a0124032802302d6051c4f584232a6e025402780b300ce046c3cc84c90e5e0cb40f340498046108ca9b816b026a013c0a389eb00da0124059831e80db013c04d4067af42521416140238166013c011937d2f41008e059808500ca189404a804f00da59ac03381f5004652cc193872f02d9008e011806d816602140328095009e528416188bf063e0f5c0b940238166021408d80650c4a0254027806d2cd6019c0fa98030172008c09483d72c7e05de18a805e8253436c0da91ac817302140328095076602e208dc6250c86066205cc085016605dc0b9402380ce0214059870d0046189432180b9044a143c45c8113031625c409440238166019c0118095010a1894321804f030e199c43485370022259a033c11b00cd061e0c380bb046635220c3c2331a9505e61d080848237021432186250a6e046a0bbc04f04560c9a0bac50d00a25294c134173838a05ca033c70d0109019603280670fe224dc4be40658c86487c2f1806507ce5c1a042c175016608cc027808505b505d6027809e816702cc981804f013e08cc2838094816713a405980b7084a1894980824f08a2013c01c9303012a097c1198d491a36354c23695e71aa105ce0e190c882e3089c1198c4c82df0c841988d6682d306b404a4163a55a0cfc86f4161a76261520aec3e72af9055619f909e829721a433089e4824f005425a4119905a07ea08ac11521d20cdc8794115867e0c0c967410d852a07c40bb41098222369c38c871d1acd03fe07f92cd063243aa07fc13d067e43c207ec04b2b5103de06b82da813b02ac04e40d9854e035c15380952936507c0318b2881870a1c22389bb02a9025e04b80c310fe0f0a061c0c3012e51bc2279733007a088444083d88187025c04a80c32cd2036401e888108f1038e2a282111db9030e07b80d9012a59a401e888107b21144327970b01c61a44315834b054e178c4b6811d1076123444a819b2cae1e84061876f0de2144c0c940f78a8a25b2071c1592cd2046206cc96d012a188cada853915e1025e04a8343012e2eb406c8b45045a018c59540d9812e08845d6409d84fa0c14517409781ae0d0a03ec45b00f9012606c8897022a1e62017c3472381009602d802529660122012c1270296038c04e802f07ae0574086812701c603dc012809500f60bfc07e810904664cb4113823121ca025c0af86250846532407f870d00be058c859415f989e02ec626415d805e2b7c238410d805e04340ae82d507ad0576071814b024e0272086c62101c60434a64805e821b00bc0128103862a0252071c02f004a025417f80e3021903b641c930d02fa1f3a071c569005e009417f847101da15cc3ab85ef28dd0096017802508f203b204ec10302124372012c5611136009407182870296049c17f809d0ef602f60179466813b1ae405e809c829700bc22b814b169d043601280e3050e1dec10d810c8297115c0ae8457005e04b41d981270372052c1138bf082bb06546a5412d840e085c1038d3b076e)))) (q (q (ReplayFast.packedGroup 6 0xed492b88ef06ea096a0fcd15508aa08b411b41f583f20cdc8dd81f5233d07e68e291a103eb0dd4642821517dd052e09981f90296466419b919c829707d40f6814a83f3448419b911c83eb480422f9204829707d40a5922283eb0cdc2c4923706ea31020a5c37517dd029e07e86d50a5a0194025860b0e0204c40a580b707da029c409832682cf0374097857900d629dc839401d82624dc200bc0170039057e43c886b1d0d046664182211a5502be2c5834d1c5d008e091812f004607d405781fb00d609b201bc0371aa102be05a80d7024602142528a24804707e405a812f02ce206c35a80230232032cb688123010a02bc0e281a102da035c1d2872f0b4e00cc09780f505260ce4252868d0642090400782b50b5609d412688e9278a07f40af80bb045a0e520fed2a9259649541ba83bc83f3059c35a80b50046046406581d52da23f1c09180850bf201141ab817b02da035c0da83a50e5e1a2412582bf2efe114a0b3c0230232032c0ea83690f6a16f441a40238232048c04280b501ae008c26c8a2482bf03d40af80bb02cd008e05a80d70232032c0ea8123010a04bc2de883500461a3a08cc123010a04bc08c84a51b5507de41680b48233076c08c80b483eb01449dc41318d5e04c441941f3a2ea0cdc8b841a5a59e04f49704005834a0012033c067000901a603480048297052c00241f1ab620012066c0cd0009049609280048113022400240cf819e0012074c0e9000903b60768004837706ec00240e181c200120f5c2130009079e135800483bf1b3c00241cf83fe00120e3d39d00090716a3b8004838709a40024137826e00120dbc2cf000906d64bf8004835f0efc00241ab95e200120d4c27f000906760d780048337088c0024199847200120cbc1fd000905fe0bf8004832708fc002418f872e00120c6c5090009062eada8004805700ac002418985de00120c3c2c3000906163e7800482e761cc002416da92600120b5d3e300090596c31800482b731640024159aaaa00120a7d5e900090536acc80048287266c002413992ea0012099c97d000904bea658004825b2c9c0024123a8220012090d4690009045ea57800481fb18f400240df8c7e001206ec6210009036e320800481af222400240d38c860012063c5650009030e2b08004817f21fc00240b7911a001205ac66b000902963338004813f1994002409d8cc6001204dc6610009026632f80048127189400240858c46001203bc303066e432a038c00509ce18fc31184950e410196253800480b73d4c0024029800a18142fb85ff08061824014404b8ad2001201fc005000221a448c40298cce61b40a540238d5a1ad441a401f800a007c31280290045007e00284250c4a4c040118077000a2b34011801f0b02044c371952d102a001431e85be8073012c04a4029b0da2552011c005084a18949808005007201a412f938d000a016c032803f0072008c034812d005101be66b871719bd01b6036970f216d01b60de81b1232901960028069004600e41eb405b800a01a40fc404f8ae2001201fc085000900f69d889a28073001421286252602001401e80052b620014034803f28ca222401c804f27860014413811300d2097c3e78196809f00142238069050e097c31281e3009e0ea441a83fd0b361654063865f12be183429782fc809f01d4090403f800a00e40349303012a00fc025c1c5005100fe0028069084a01acb834039800a111c0348425050e078c01f803911da012c41680c7029e01c429a838a809700140f18069084a00e429280c28073001401f844700d2189430285ff007216744149554807320fc1fe848528ca00e41d886811046205425a83a7000900fe002844700d2109431281e3007e030ca3283fd0bfe0ec44118666807f00143ff9303088e0a1c01f85ff0096208caaa404b800a078c2128335107e012c2ff859312a618944178869111200043838491059209142578a4880971be40be403f800a4c0c0f18287088e109419a803f0096121c35b85a72fbe0af4274404b800a0a1c21281e3071e164c3ff89530c4a0b24524804b2822001421282870c4a078c32f80dd0c1a14bc1c5404b800a20bca29866a809361b4002403f800a1894340986d093d00f605b84e88053070c6d740238246001200dd3d1002a4d0a002c06d000a02fc00d8165044e56a416d401b800a01b405f95a901ae01b2006c017002a01041bf4005807e019407b800d03d6001401f83d5036e09ec01f400d800a00fc1ea806f00b605940258021016a0cbc00684b31451003601f81650e3e1104027834b0e5e11dc11a91d924e6098c102837306ee45dc9258f090025001601f83d500de016c002800d0e5e11dc00d81650096026486881890392094200dc03f00de11dc397805b03d60c0406280492261003601f800506720b340118029007a056c01f83d500de016c0028339069601241998003031a006c006828c8053107c9788028804700fc05a8023031900fe049809e800b024c04f806501ee026c037803f02ca0854002834b054e027419d80492e7100161e780052e72053421d409b812601941a582a706ba0e14037839f013605940d5809d05a5026e049835d00ca0e14037825d073e0d2c02592f10266272c47f809b05e611041ea871e813701bc1cf84172b360d4404d83888127019401e84551122) (q (ReplayFast.packedGroup 6 0x40c1d786c312aa538402f80730342013c0e6810900c207cc03583370069018693e929522ea4a5c924927125260dd411e806105b209bc47888f3132e041a084c0890d11041e351870313e61fd43a24035a4fa4914940928504320dd44bc803513064a1c1ac803924fd040e2aa800900bd024604880f480eb49ec944926f037e4692039c1c9009d01ae936927108be468a034c0750112067c090817f025a52541c982e4809f01ac0348051009e010a035c06b019655aa022c051011201140ad8072810f0144021406980ca459406985e307ce021c04980692cd5021e069900b00a2022419280cb03aa459412085e30e5a021c545822903a10146028816c81f3021404f4051818e040c02880f92405040e02880f9019653840fc4051828603e4010810300ca041c02480c703d617dc2fc80dd03f611a425481db03b2044c028892502ae067c53d8942820f040c1ea81f904220762081c10309aa05b2081c6d501f2615415940f9811203e40ef80b707aa007207cc00907aa07642de81f881e30374024806505e103ae02580b481c3021405240d99d8e21e474740d582be359a044c04b011101e603c89b88173076c0238976812f019406084b527a21a04b8c81fb04820104070408981ae02d2038c2571d35001e0328079000d016e04b887301b1016610d822727fa1c5c5ee4057864e202419240358ee609c2009c0c30129003e0ba817c800b0014007847d0229003e36a800508fa015c0098035001e016c781816100b242d441681d902d1016e02c8005001e1b5401a847d0026015c434882d0002058c0b081c101f101660a6800f806a14dc002815501d600d404d90fb0a6e00140aa80930daa012c23e801301e2120486880c1018a4f4415c811d001e5134ac2870114de04c451583d510b1003e06e8093029202540c0800e806b001401a813d21dd00d619f80048027021406195e4800b015c00980b900b200d404280df0186139c02d8005009a05ac43481030d621b54c1386750562472445e88f715ba615402f808900e21cd418481ef0346075c41080d901ee025c1d684610f1a0adc31b89d110ad00d6009803500b3416c81b86b10eb500d605c801300ae03542968109007601642588137006a4fac0578161013620ba02cc05700764ea429b853512aa26e400d80b3020d00d602b803b275214dc296813702024fcc9f5914f238648cc8c492ef23e2043c0de823b00b20d3401a410981aa14dc08480b8819b0764412882d01990426075918281ab035405c8319258d035605c801300ae0354084813727d6040a06ac0b900260354084c01b0205041e919918925da498c97791c304324c641ff40d58bea02e4009805701aa040e18c92e081ab4fac0be828a8173004c02b90e921e63c0c35880b90936127c06e801527a24724296812281731ac4781805701be030c273805b009a12840dd816b0c062b72009c057060643a478182fb21de004c87b80c3007701fc06f852d27bd004e17d90ef1e06015c01d80130a66084485a80c3275242f429680af1372529402f90ab062a009a057c0c30a5a084409b93f303a500ee17d90ef0f92030c17d90ef1e06015c9d490bd015e161401d90ab0167037c29694a4815f4ea485e93f32156162c01d40a980b606dc02684a10d0a1a0417c8582814f037404294f8813302cc083403981ae00e203bc07724fa0cfc867403d80ea14dc01e403980721a241d7805580120232011c0390d120ebc011808c8073015410589a5007228940fd40398136015405b8869000200e404c872f014e01a402140a78d1202ba04cc0550d12026c01c8869000207940b0403983b200e202ac82d014e026434480a90a6e21a400080b701361cbc02a80b9041a035402f80430042040a021c237045a010a06ac52d0136026441483b3016e02fc4348001096629040c28a3728ce00cc1e983cd046e08b40f040b9839602be0b082470129015638781d330aa05840f281e903c60544a33817b1fce0152054c82d014e20a434488e5134a1adc0e1985503a5029e0fd80791b55021e1f380a880f30374091406f81aa087408440678466086c0374045846e0504021c215190d00be06f8158802f0924110821518ad003e09480f4801300bc00484a5066d0026252802f0dca01ac02181a9118a008c0e380b5038a059c0658079034202e400b80872abe0604ab697cf008a05b406b80f502de46dc954800f0012206c2c592c8805f01ac02181a9118a008c0e380b5005e019c96284a501ae05ba033c06b008606a44628023038e02d40e2816709b2557c0c0816d104e035c0b791b72592162c07a402f894a01ac02181a9118a008c0e381c502ce032c00b80872abe0604be78045005e0694053816f09f2019c08d40a7a37e61040ff402f838a06a401181c7002e5f3c0c080b502ce032c0b6882701ae0da40b7800f005e46bc95a810d015d00be007836902322a040174043918a059c06581a112460204020804500865b440ea814b026646b40538337236104ce09985a903ea1b942de8261226e07b40fc823683eb16f40fa80a7255507d60fa80a78b6a029a0fac13303f9052e065892300860754b6880410266020405c80450a9223140b38079034216d4ab685bd014e052c0fa81fd001107fe2c48bf683fb162407a81f9816e20da004c13303ea07e409992d10012) (ReplayFast.packedGroup 6 0x79442681810092017c00082eb0c6e20d4432889308ea15d42d082b10b39000e0448d6726fa37b439d80310326313430f8419002a27544e288470fb6212408889d91146028428f842107a65a9c00187930eb20d9c19280730e5a060a001c0a101120c9400140138062064c626861f083200544ea89c5108e1f6c0448d67109204440508165016a147c2a483d300265a9c39d817f1bd90056b9e884d10e20dc2009c0310112359c4ea89d9138a228c423851f0f261f6c1e99824801f0144044937b06462a2c0f880c5000e423c79080db1076031c0098303225644bc007803b27d605cc00d4013818a2a2c1918007067e423a008c00127d601fc41c400b91ea21e409d40018032004406583cd00420144000804b0016030c00980c1096a1a0406880148027000400880cb07a60f3401080510096002c0098015802a0174192401580a2009403b401381861ffc29a80510a6e012c4aa8013020a0c9c02b82a5206a1a24093401380a20c94012804715050006008800b00c207ec0588019011201441e680df004e00ac04284e70002004c2a28015004627bc192802500a500ae005801100c201e40fd400181be02140b584e70e663f040c588690026067400087210045009e01080968047005430295cb015100660328022802b006400a84972f7d008e008801f82ee0252009c9e90139004602a8013002201940c08039008a0012008c0130022015404d88690002035c05b80fd00ca12cc2968537007202545208005048e4ec48b29467146e01ba008c0fd01f2004c05b8011038a0604021401180aa004c06b8023000a002c0fd8869104602dc008832d025e1e12008c00b07ae004419383250322007ca334011800a07ec9d480b1065a0b1410480a7009a0044bd494b50515004e009816d002614dca26805102d6025402581e707960f4402a800b004e2af42da94d5271a03a49f780590009009e0b5801303ce0f440288055029a03740a981d2802700ac02a80fd001605ac04a8013004e07ec04e81af00624eec053807f27e6001455e81a709fa0a3a009c00b009605ac02a811d00da01d40008013157a020c01d4075823a012c0d9406d83660262016c0d910d6094a015c16b001603f4015802d02b201fa016c089023a2af40d98012805706040f88055023a00cc04c400b80560224416816b144a0144016882507a6032c0d980df0d160e441cd819707ce0fcc0f78325058e1accbd0800a80d302240d9403380a20224019886b002d00b601580cb011220b4009802702d6289400286d50a6e6154b1d8044805707dc015808d105a05ac04a8a2500f60014034800100263c3c0ca831500be01b49f586d50a6e0584049802d289a0162016c08d005a051c9d2818728cd01b606e93b080d32094416802b00d205ac04a80df014a024ca3380df014a024c7cb814880d320b4015816b144a023400280df03ee063c0348537289901a602c8094805720b407540138026013c04640138026009e07f802700564b8c18c90f480570c0c17d90f0804f006c07e802b013a02149f5401b82d6006a009c06d00d2004c03a808301320004061807d00764ea405980870606430487f80272159021e9799239004e471a041cf0f0606418a03ec0c3015e26e203ac06d00d20264009807d0b5e017c07e94f301162394080800500ea030c03f407580fa16bc04c819900e901f6880830325e901d603a830321fe4304856826704a901d6979923922a2471c14f825480db01a404c8001002601b490683150362017c78780af105d01ae02880f680d3004c0d6806b002a030c03493d280d7004c03e81ad00ea0cfc035804b0026017c2d78489220101f6061934280eb012c009807500be16bc24492de80eb004c87581b100d7030c034c0cd0129004e03491ef018601a48f780c7002647cc03491ef1f5a3ebc19b830323d2033c85b401380d247bc03584e101be040c009406b80d247bc06390b71f5a3ebc19f91e927d6006c06e97ae80d3152405a4013811a3eb47d790b7067e0c0c8f491f3001e01b40094041803201040e740618196023202ed37d0085014e09a812a806300d4434804b001200c406a8285023500c60188051012a00240258d67044e21ac635403180a20254004827905da14e4a26400990d207c2001c6e50342001c032804700c201740e281fb00ea014c001869f0062002403540538ffe014c1a086bf0e160f4ca418421025a04940a281891efe15f4ae7806903ad01d602e81c500a255b4b9e804280d7491c07780fb22de196c8914061808e001c372808900ca018403580c703f501ae37284cf219a0b7c3bf80ab21a101860288089032600da02ec0c7008f019400386e5026a14d418190d3008e1dcc3b590d900724342023c0510326001c77780771de200ec044853721364ea4023803901ca00cc847896502ba0312023c535000e434c29b909b011220e441783cd0d06041486182d91a4900d643480b480131b2402e807d2dd9001e0038549038a040c0398051011200240698121022e013c0d4808502de0204047937d12da151c4628083006e0d7c2a980f31ac216248b84009800e15240e28086800f01cc0048103000e032c06380748013134c003c0090186032c0818073000e01d2004c0cb020601cc004803500ea011c24f8681075d00d601a8073017100d629a85370012))) (q (ReplayFast.packedGroup 5 0x44348009106e04c400d803b004e01a2004c009003100ae0018869005607c4434802d004e00640cd800100a1006600a82110002006c00c9466805b00cc00d94668057000c026800a802b031c01a400b803621a40bc822d0015003600a871d00190096189830d007d008e044802c803b02240b7400b8112002a00bc0890e5d004e0448e8c801b02246d3400781120c8a002c71b06b5000e00d8003000a022404980368007001406e80930006001c116801317fd001e001800501ba183c0498085000e0034009c04d036a047407a80c700a50036006855318ae608474780170e2e106432b80a107464c2c23e80bb0dca1cd406381fb02720204047804e801b0254a338227009a315a003c093010a05c40098094800700140498003045a00740028085000608cc04a822d01264df40c0973d00be2fd41168ac708da04fa001c005010a00349be800700060252003c093010a05c41138006800700349be8005010a000c0c0973d00be00f4003c093000d00360028093010a03740068bdb01260b02006c11b0aa603d4056841912e6195c4e688a50b120112002c00d0036010c04480250046053c00d800d26fa001462a8c57000f11b460d400581be02249be802b004a008c0328049014a00e4000814f003602b4113809503025cf402f82b7000a3a6c038863710aa27544678045023e001c10540058e2e001c002403d88da25ccb828dde8057022401280650036003405e937d014209cc073402580ca08b4011814f001a0094015937d003900ae0448221045a00ac5ec846d17c900ae0448233012a08b40c0973d00be00ac6138c192e0a2b1a015c22d08da00aa012c22d17fd008e032800d003605c404a8013045a2fd2003c025000d003606f8021013e008c00687dc8047037c044804900ca029401c8021012a001400d80010372019c06f809f0092008c01081e30a6e00f41064055832a0252029c30f00bd014641b8131007501364b681ab0a7206d2025c0dd01d9010606e810a801b003402040478112016a022c61f122d00fe0448d1680770224380402b81122ff2014c0510025009e05f880a804b02241924023805200fa010c051032500761108bd48037006c0ef80008037037c05b815903be02dc00d80890039006e028806b0036023405b801103f614dca2681950436323200dc0df016e038200cc04f03b100560448d668027000c7438193017e046c06497eb0169000e0c9811b0062064c626861f08325cf47248437002a27544e288470fb602246b388490e221c544ec88a30142034c0ee8acb00264df46f6873b0006045c07885491c3e1e4c3ef824305061b9406e973d01a6) (q (ReplayFast.packedGroup 3 0x4001886902d600240108005003a003418b800700160084019400782d60084062801b031a003c012800722590036434816b006100260048005008e006c011801503290026002804710d207ac08e8176800b21a40f5801b000a017c0048021061e0242004c86902d6007c002c86903d6006c08e800902d6015400d811d10d207ac0b58011000900266d08e8f00c6004a002c021040203140148017004602ec8a2800500190006001886902d6006c015800903ca00640138181000201540514001800205ac020804a804f21a401788690036017c013830f0045009e0d580e31f2d006600a80028013000c43481eb0006) (ReplayFast.packedGroup 0 0x310d200bc001886903d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39802 : (runProg 6 (evenMask 217) (s39802,get4 s39802 0) p39802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h99 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s39802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3023 u60 60),Z6472,(R u1 Z3 1)⟩,⟨Z722,Z4094,Z7491,Z722⟩,⟨(R u93 Z1497 93),Z5088,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z5554,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z182,(R u124 Z3297 124),Z6704,Z182⟩,⟨(R u29 Z1051 29),(R (R Z4295 u20 20) u84 84),Z7648,(R u29 Z1051 29)⟩,⟨Z1733,(R (R Z5194 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u113 Z2506 113),Z5719,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3533,Z6883,(R u8 Z369 8)⟩,⟨Z1203,Z4671,Z1203,Z1203⟩,⟨Z1945,Z5303,Z1945,Z1945⟩,⟨(R Z2677 u84 84),Z6010,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z545,Z3774,Z7129,Z545⟩,⟨Z1382,Z4975,Z1382,Z1382⟩,⟨(R u109 Z2122 109),Z5421,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2853,Z6204,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 Z3083 124),Z6520,(R u65 Z26 65)⟩,⟨(R u16 (R u8 Z785 8) 16),Z4146,Z7526,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1531 93),Z5108,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z5601,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z244,Z3328,Z6747,Z244⟩,⟨Z1116,Z4355,Z7681,Z1116⟩,⟨(R Z1762 u97 97),Z5216,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2527 49),Z5769,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z469,Z3591,Z6953,Z469⟩,⟨(R (R Z1250 u72 72) u84 84),Z4912,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1971,(R (R Z5334 u20 20) u84 84),Z1971,Z1971⟩,⟨Z2763,Z6054,Z2763,Z2763⟩⟩,⟨⟨Z565,Z3827,Z7221,Z565⟩,⟨Z1403,Z5002,Z1403,Z1403⟩,⟨(R Z2185 u108 108),Z5457,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2874,Z6272,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 Z3169 62),Z6565,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4202,Z7563,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5131,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2411 109),Z5643,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3417,Z6805,(R Z295 u72 72)⟩,⟨Z1142,Z4474,Z7729,Z1142⟩,⟨(R u44 Z1833 44),Z5240,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2574,Z5838,Z2574,Z2574⟩⟩,⟨⟨Z499,Z3654,Z6993,Z499⟩,⟨Z1315,Z4932,Z1315,Z1315⟩,⟨(R u103 (R u99 Z2020 99) 103),(R (R Z5358 u20 20) u84 84),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R Z2810 u39 39),Z6102,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z582 16),Z3868,Z7269,(R u16 Z582 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5025,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2243 44),Z5490,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2890,Z6372,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3259,Z6668,(R u1 Z100 1)⟩,⟨(R Z933 u84 84),Z4250,Z7611,(R Z933 u84 84)⟩,⟨Z1637,Z5156,Z1637,Z1637⟩,⟨Z2475,Z5676,Z2475,Z2475⟩⟩,⟨⟨(R Z347 u72 72),Z3465,Z6836,(R Z347 u72 72)⟩,⟨Z1175,Z4555,Z7803,Z1175⟩,⟨Z1863,Z5267,Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z5962,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z519,Z3725,Z7084,Z519⟩,⟨Z1353,Z4955,Z1353,Z1353⟩,⟨(R u103 Z2058 103),(R (R Z5383 u20 20) u84 84),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2831,Z6154,Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4050,Z7348,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1474 29),Z5067,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z5522,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u62 Z2964 62),Z6428,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3029 124),Z6480,(R u1 Z9 1)⟩,⟨Z767,Z4107,Z7501,Z767⟩,⟨(R u29 Z1501 29),Z5092,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z5572,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z191 u84 84),(R u124 Z3307 124),Z6713,(R Z191 u84 84)⟩,⟨(R u93 Z1076 93),(R (R Z4310 u20 20) u84 84),Z7661,(R u93 Z1076 93)⟩,⟨Z1737,(R (R Z5198 u20 20) u84 84),Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z5732,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3547,Z6896,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1210,Z4694,Z1210,Z1210⟩,⟨Z1949,(R (R Z5314 u20 20) u84 84),Z1949,Z1949⟩,⟨(R u113 Z2714 113),Z6018,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z550,Z3797,Z7158,Z550⟩,⟨Z1386,Z4981,Z1386,Z1386⟩,⟨(R u44 Z2151 44),Z5432,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2857,Z6218,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u124 Z3091 124),Z6530,(R (R u65 Z34 65) u97 97)⟩,⟨(R u16 Z789 16),Z4155,Z7541,(R u16 Z789 16)⟩,⟨Z1553,Z5114,Z1553,Z1553⟩,⟨(R u109 Z2362 109),Z5607,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z257,Z3351,Z6756,Z257⟩,⟨Z1121,Z4387,Z7689,Z1121⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5222,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2531 49),Z5779,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z482,Z3613,Z6971,Z482⟩,⟨Z1254,Z4917,Z1254,Z1254⟩,⟨Z1975,(R (R Z5340 u20 20) u84 84),Z1975,Z1975⟩,⟨Z2776,Z6064,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z570 16),Z3847,Z7233,(R u16 Z570 16)⟩,⟨Z1408,Z5007,Z1408,Z1408⟩,⟨Z2189,Z5463,Z2189,Z2189⟩,⟨Z2878,Z6284,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u62 (R Z3182 u61 61) 62),Z6610,(R u65 Z66 65)⟩,⟨Z900,Z4211,Z7572,Z900⟩,⟨(R u93 Z1591 93),Z5137,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z5654,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3427,Z6818,(R Z299 u72 72)⟩,⟨Z1146,Z4515,Z7745,Z1146⟩,⟨Z1837,Z5246,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z5853,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z503,Z3672,Z7011,Z503⟩,⟨Z1322,(R (R Z4938 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2030,(R (R Z5364 u20 20) u84 84),Z2030,Z2030⟩,⟨(R u103 Z2816 103),Z6116,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z593,Z3876,Z7285,Z593⟩,⟨Z1445,Z5041,Z1445,Z1445⟩,⟨(R u44 Z2249 44),Z5498,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u49 Z2895 49),Z6384,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3264,Z6674,(R u65 Z117 65)⟩,⟨(R Z958 u20 20),(R (R Z4259 u20 20) u84 84),Z7626,(R Z958 u20 20)⟩,⟨Z1650,Z5161,Z1650,Z1650⟩,⟨(R Z2485 u80 80),Z5693,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u8 Z357 8),Z3493,Z6843,(R u8 Z357 8)⟩,⟨Z1181,Z4587,Z7811,Z1181⟩,⟨(R u109 Z1905 109),Z5278,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2649 u60 60),Z5976,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z531,Z3732,Z7090,Z531⟩,⟨Z1357,Z4960,Z1357,Z1357⟩,⟨(R u103 Z2064 103),(R (R Z5389 u20 20) u84 84),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2840,Z6166,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4058 u20 20) u84 84),Z7361,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5073 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),Z5531,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z2976 124),Z6436,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3033 124),Z6488,(R u1 Z16 1)⟩,⟨(R Z774 u80 80),Z4122,Z7507,(R Z774 u80 80)⟩,⟨(R u29 Z1506 29),Z5097,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5580,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3314 u126 126),Z6720,(R u1 Z195 1)⟩,⟨Z1091,Z4318,Z7666,Z1091⟩,⟨Z1752,(R (R Z5203 u20 20) u84 84),Z1752,Z1752⟩,⟨(R u113 Z2517 113),Z5738,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z429,Z3572,Z6905,Z429⟩,⟨(R u8 Z1217 8),Z4904,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1956,(R (R Z5320 u20 20) u84 84),Z1956,Z1956⟩,⟨(R u62 Z2736 62),Z6028,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z557,Z3813,Z7180,Z557⟩,⟨Z1392,Z4986,Z1392,Z1392⟩,⟨Z2170,Z5439,Z2170,Z2170⟩,⟨Z2864,Z6232,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3100 124),Z6546,(R u1 Z38 1)⟩,⟨(R u16 Z793 16),Z4174,Z7545,(R u16 Z793 16)⟩,⟨(R u29 Z1557 29),Z5120,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2383 45),Z5620,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z267,Z3359,Z6768,Z267⟩,⟨Z1127,Z4430,Z7696,Z1127⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5228,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2551 113),Z5798,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z488,Z3619,Z6977,Z488⟩,⟨(R u93 Z1287 93),Z4923,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2007 103),(R (R Z5345 u20 20) u84 84),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2785 u126 126),Z6080,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u44 Z574 44),Z3852,Z7242,(R u44 Z574 44)⟩,⟨Z1412,Z5014,Z1412,Z1412⟩,⟨(R Z2215 u35 35),Z5469,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2882,Z6352,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3232 u61 61),Z6620,(R u65 Z70 65)⟩,⟨(R Z906 u20 20),Z4219,Z7577,(R Z906 u20 20)⟩,⟨(R u93 Z1595 93),Z5142,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,Z5662,Z2435,Z2435⟩⟩,⟨⟨(R Z326 u39 39),Z3454,Z6824,(R Z326 u39 39)⟩,⟨Z1155,Z4527,Z7757,Z1155⟩,⟨(R u99 Z1847 99),Z5254,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2602 113),Z5898,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z507,Z3679,Z7026,Z507⟩,⟨Z1330,(R (R Z4942 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u8 Z2045 8),(R (R Z5369 u20 20) u84 84),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2820,Z6128,Z2820,Z2820⟩⟩,⟨⟨(R Z612 u80 80),Z3880,Z7319,(R Z612 u80 80)⟩,⟨(R u124 Z1452 124),Z5050,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2257 44),Z5509,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u113 Z2928 113),Z6397,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3272,Z6681,(R u99 (R u65 Z127 65) 99)⟩,⟨Z979,(R (R Z4273 u20 20) u84 84),Z7637,Z979⟩,⟨(R Z1656 u80 80),Z5174,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2491 49),Z5704,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3500,Z6862,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1193,Z4606,Z7835,Z1193⟩,⟨Z1924,Z5284,Z1924,Z1924⟩,⟨(R (R Z2653 u20 20) u60 60),Z5984,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z535,Z3738,Z7108,Z535⟩,⟨Z1362,Z4966,Z1362,Z1362⟩,⟨Z2073,(R (R Z5402 u20 20) u84 84),Z2073,Z2073⟩,⟨Z2844,Z6184,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z684 16),Z4071,Z7383,(R u16 Z684 16)⟩,⟨(R u93 Z1489 93),(R (R Z5077 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z5536,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2997 u126 126),Z6448,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3051,Z6496,(R u65 Z21 65)⟩,⟨(R u16 Z781 16),Z4131,Z7511,(R u16 Z781 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5103,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2336 45),Z5594,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3323,Z6730,(R u65 Z226 65)⟩,⟨Z1107,Z4334,Z7677,Z1107⟩,⟨Z1757,Z5209,Z1757,Z1757⟩,⟨(R u49 Z2523 49),Z5746,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3582,Z6914,(R u65 Z446 65)⟩,⟨Z1231,Z4908,Z1231,Z1231⟩,⟨Z1966,(R (R Z5328 u20 20) u84 84),Z1966,Z1966⟩,⟨(R u62 Z2749 62),Z6046,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z561,Z3822,Z7205,Z561⟩,⟨Z1396,Z4992,Z1396,Z1396⟩,⟨Z2180,Z5449,Z2180,Z2180⟩,⟨Z2868,Z6248,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 (R Z3104 u108 108) 124),Z6554,(R u1 Z42 1)⟩,⟨(R u16 (R u8 Z797 8) 16),(R (R Z4190 u20 20) u84 84),Z7556,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1567 29),Z5126,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z5634,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z291,Z3399,Z6794,Z291⟩,⟨Z1135,Z4447,Z7723,Z1135⟩,⟨(R u44 Z1829 44),Z5234,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2555 113),Z5806,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z495,Z3635,Z6984,Z495⟩,⟨Z1307,Z4927,Z1307,Z1307⟩,⟨(R u103 Z2013 103),(R (R Z5351 u20 20) u84 84),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2792,Z6088,Z2792,Z2792⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z3856,Z7251,(R u44 (R u16 Z578 16) 44)⟩,⟨Z1419,Z5020,Z1419,Z1419⟩,⟨(R u99 Z2232 99),Z5476,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2886,Z6362,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3237 u61 61),Z6654,(R u1 Z89 1)⟩,⟨Z927,Z4233,Z7592,Z927⟩,⟨Z1624,Z5148,Z1624,Z1624⟩,⟨(R u44 (R u16 Z2453 16) 44),Z5667,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z343,Z3460,Z6828,Z343⟩,⟨Z1167,Z4539,Z7762,Z1167⟩,⟨(R u99 Z1854 99),Z5261,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2612 113),Z5954,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z511,Z3707,Z7039,Z511⟩,⟨Z1347,(R (R Z4947 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u8 Z2049 8),(R (R Z5376 u20 20) u84 84),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2827 103),Z6140,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3884,Z7338,(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z5059,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u44 Z2265 44) u60 60),Z5516,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z2942,Z6408,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z141,(R u62 Z3279 62),Z6692,Z141⟩,⟨Z988,(R (R Z4286 u20 20) u84 84),Z7642,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5183,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),Z5712,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3506,Z6876,(R u8 Z365 8)⟩,⟨Z1198,Z4653,Z7845,Z1198⟩,⟨Z1936,Z5297,Z1936,Z1936⟩,⟨(R u124 Z2662 124),Z5998,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z541,Z3765,Z7115,Z541⟩,⟨Z1374,Z4970,Z1374,Z1374⟩,⟨(R u109 Z2110 109),(R (R Z5408 u20 20) u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2849,Z6192,Z2849,Z2849⟩⟩,⟨⟨(R Z718 u80 80),Z4082,Z7391,(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5082 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z5544,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,Z6456,Z3018,Z3018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3024 u60 60),Z6474,(R u1 Z5 1)⟩,⟨Z724,Z4095,Z7493,Z724⟩,⟨(R u93 Z1498 93),Z5089,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z5555,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3298,Z6705,(R (R Z188 u72 72) u84 84)⟩,⟨(R u29 Z1056 29),(R (R Z4297 u20 20) u84 84),Z7649,(R u29 Z1056 29)⟩,⟨Z1734,(R (R Z5195 u20 20) u84 84),Z1734,Z1734⟩,⟨(R u113 Z2507 113),Z5720,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3536,Z6887,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u8 Z1204 8),Z4678,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1946,Z5306,Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z6012,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z546,Z3793,Z7132,Z546⟩,⟨Z1383,Z4978,Z1383,Z1383⟩,⟨(R Z2133 u97 97),Z5425,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2854,Z6212,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3085 124),Z6524,(R u65 Z28 65)⟩,⟨(R u16 (R u8 Z786 8) 16),Z4147,Z7529,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1532 93),Z5109,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),Z5602,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z247,Z3335,Z6748,Z247⟩,⟨Z1117,Z4367,Z7684,Z1117⟩,⟨(R Z1763 u97 97),Z5217,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2528 49),Z5770,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z475,Z3594,Z6959,Z475⟩,⟨(R Z1251 u72 72),Z4914,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1972,(R (R Z5335 u20 20) u84 84),Z1972,Z1972⟩,⟨Z2764,Z6056,Z2764,Z2764⟩⟩,⟨⟨Z567,Z3829,Z7227,Z567⟩,⟨Z1404,Z5003,Z1404,Z1404⟩,⟨(R Z2186 u108 108),Z5458,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2875,Z6274,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u62 (R Z3179 u61 61) 62),Z6568,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4203,Z7567,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),Z5132,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),Z5646,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3418,Z6806,(R Z296 u72 72)⟩,⟨Z1143,Z4475,Z7731,Z1143⟩,⟨Z1834,Z5241,Z1834,Z1834⟩,⟨Z2575,Z5843,Z2575,Z2575⟩⟩,⟨⟨Z500,Z3661,Z6995,Z500⟩,⟨Z1316,Z4933,Z1316,Z1316⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R Z5359 u20 20) u84 84),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R Z2812 u39 39),Z6104,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z3873,Z7278,(R u44 (R u16 Z583 16) 44)⟩,⟨Z1440,Z5028,Z1440,Z1440⟩,⟨(R u44 Z2244 44),Z5493,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2891,Z6378,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3260,Z6670,(R u1 Z102 1)⟩,⟨Z934,Z4251,Z7618,Z934⟩,⟨Z1639,Z5158,Z1639,Z1639⟩,⟨(R Z2482 u108 108),Z5688,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u8 Z354 8),Z3488,Z6838,(R u8 Z354 8)⟩,⟨Z1177,Z4563,Z7807,Z1177⟩,⟨(R Z1870 u108 108),Z5268,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z5964,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z522,Z3726,Z7085,Z522⟩,⟨Z1354,Z4956,Z1354,Z1354⟩,⟨(R u103 Z2059 103),(R (R Z5384 u20 20) u84 84),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2832 103),Z6156,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4051,Z7352,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),Z5068,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z5525,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 Z2965 62),Z6430,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3030 124),Z6482,(R u1 Z11 1)⟩,⟨(R Z771 u80 80),Z4117,Z7502,(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),Z5093,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),Z5573,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R u124 Z3308 124),Z6714,(R (R Z192 u72 72) u84 84)⟩,⟨(R u93 Z1077 93),(R (R Z4311 u20 20) u84 84),Z7662,(R u93 Z1077 93)⟩,⟨Z1749,(R (R Z5199 u20 20) u84 84),Z1749,Z1749⟩,⟨(R u113 Z2512 113),Z5733,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z376 8),Z3563,Z6900,(R u8 Z376 8)⟩,⟨(R u8 Z1211 8),Z4706,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1950,(R (R Z5316 u20 20) u84 84),Z1950,Z1950⟩,⟨(R u113 Z2720 113),Z6020,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z551,Z3799,Z7163,Z551⟩,⟨Z1388,Z4982,Z1388,Z1388⟩,⟨(R u44 Z2152 44),Z5434,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2859,Z6220,Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3093 124),Z6532,Z35⟩,⟨(R u16 Z790 16),Z4163,Z7542,(R u16 Z790 16)⟩,⟨(R u29 Z1554 29),Z5115,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),Z5610,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3352,Z6759,(R u8 Z261 8)⟩,⟨Z1122,Z4402,Z7691,Z1122⟩,⟨(R u99 Z1799 99),Z5223,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2532 49),Z5782,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z483,Z3614,Z6972,Z483⟩,⟨(R u29 Z1255 29),Z4920,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,(R (R Z5341 u20 20) u84 84),Z1976,Z1976⟩,⟨(R Z2781 u126 126),Z6070,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 Z571 16),Z3848,Z7237,(R u16 Z571 16)⟩,⟨Z1409,Z5008,Z1409,Z1409⟩,⟨(R u44 Z2193 44),Z5464,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2879,Z6288,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u62 (R Z3183 u61 61) 62),Z6612,(R u65 Z67 65)⟩,⟨Z901,Z4214,Z7573,Z901⟩,⟨(R u93 Z1592 93),Z5138,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5656,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z300,Z3430,Z6819,Z300⟩,⟨Z1147,Z4517,Z7746,Z1147⟩,⟨(R u44 Z1838 44),Z5247,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2586 49),Z5856,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z504,Z3674,Z7012,Z504⟩,⟨Z1323,(R (R Z4939 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2042,(R (R Z5366 u20 20) u84 84),Z2042,Z2042⟩,⟨Z2817,Z6118,Z2817,Z2817⟩⟩,⟨⟨Z594,Z3877,Z7308,Z594⟩,⟨(R u124 Z1446 124),Z5043,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2251 44),Z5499,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u49 Z2901 49),Z6388,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R u62 Z3266 62),Z6676,(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z959 u20 20),(R (R Z4262 u20 20) u84 84),Z7629,(R Z959 u20 20)⟩,⟨(R Z1653 u80 80),Z5164,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),Z5694,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3495,Z6847,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1182,Z4595,Z7816,Z1182⟩,⟨(R u109 Z1906 109),Z5279,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2650 u20 20) u60 60),Z5978,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z532,Z3733,Z7091,Z532⟩,⟨Z1358,Z4961,Z1358,Z1358⟩,⟨Z2067,(R (R Z5397 u20 20) u84 84),Z2067,Z2067⟩,⟨Z2841,Z6168,Z2841,Z2841⟩⟩,⟨⟨Z671,Z4063,Z7372,Z671⟩,⟨(R u93 Z1486 93),(R (R Z5074 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z5532,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z2986 124),Z6440,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3034 124),Z6489,(R u1 Z18 1)⟩,⟨Z776,Z4123,Z7508,Z776⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5098,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2333 45),Z5588,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3317,Z6721,(R u1 Z206 1)⟩,⟨Z1095,Z4319,Z7673,Z1095⟩,⟨Z1753,(R (R Z5204 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u113 Z2519 113),Z5739,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3574,Z6907,(R u65 Z434 65)⟩,⟨(R u8 Z1221 8),(R (R Z4905 u20 20) u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1957,(R (R Z5321 u20 20) u84 84),Z1957,Z1957⟩,⟨(R u62 Z2742 62),Z6030,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z558,Z3816,Z7183,Z558⟩,⟨Z1393,Z4987,Z1393,Z1393⟩,⟨Z2171,Z5442,Z2171,Z2171⟩,⟨Z2865,Z6240,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 (R Z3101 u108 108) 124),Z6548,(R u1 Z39 1)⟩,⟨(R u16 (R u8 Z794 8) 16),Z4175,Z7552,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1564 29),Z5121,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),Z5621,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z281,Z3382,Z6771,Z281⟩,⟨Z1132,Z4431,Z7707,Z1132⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5229,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2552 113),Z5801,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z489,Z3620,Z6979,Z489⟩,⟨(R u93 Z1292 93),Z4924,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 (R u99 Z2008 99) 103),(R (R Z5346 u20 20) u84 84),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R Z2786 u126 126),Z6082,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u44 Z575 44),Z3853,Z7243,(R u44 Z575 44)⟩,⟨Z1413,Z5015,Z1413,Z1413⟩,⟨(R u99 Z2229 99),Z5472,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2883,Z6354,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3233 u61 61),Z6624,(R u65 Z71 65)⟩,⟨(R Z907 u20 20),Z4226,Z7587,(R Z907 u20 20)⟩,⟨Z1604,Z5143,Z1604,Z1604⟩,⟨(R u44 (R u16 Z2442 16) 44),Z5663,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨Z340,Z3455,Z6825,Z340⟩,⟨Z1158,Z4531,Z7758,Z1158⟩,⟨(R u99 Z1848 99),Z5257,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2603 113),Z5906,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z508,Z3689,Z7027,Z508⟩,⟨Z1332,(R (R Z4943 u20 20) u84 84),Z1332,Z1332⟩,⟨(R u8 Z2046 8),(R (R Z5372 u20 20) u84 84),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u103 Z2821 103),Z6130,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3881,Z7320,(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1455 124),Z5053,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2260 44),Z5510,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u113 Z2933 113),Z6400,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3273,Z6682,(R u65 Z128 65)⟩,⟨Z980,(R (R Z4274 u20 20) u84 84),Z7638,Z980⟩,⟨(R Z1657 u80 80),Z5178,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2492 49),Z5708,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3501,Z6869,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1195,Z4607,Z7841,Z1195⟩,⟨Z1930,Z5292,Z1930,Z1930⟩,⟨(R (R Z2654 u20 20) u60 60),Z5988,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z536,Z3739,Z7110,Z536⟩,⟨Z1368,Z4967,Z1368,Z1368⟩,⟨(R Z2082 u72 72),(R (R Z5403 u20 20) u84 84),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2845,Z6185,Z2845,Z2845⟩⟩,⟨⟨Z696,Z4075,Z7387,Z696⟩,⟨(R u93 Z1490 93),(R (R Z5078 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z5537,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z6450,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3079 124),Z6504,(R u65 Z22 65)⟩,⟨(R u16 (R u8 Z782 8) 16),Z4134,Z7514,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1527 93),Z5104,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5597,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z3324,Z6736,(R u65 Z227 65)⟩,⟨Z1108,Z4343,Z7678,Z1108⟩,⟨(R Z1759 u97 97),Z5210,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2524 49),Z5749,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3585,Z6947,(R u65 Z447 65)⟩,⟨Z1236,Z4909,Z1236,Z1236⟩,⟨Z1967,(R (R Z5329 u20 20) u84 84),Z1967,Z1967⟩,⟨Z2750,Z6048,Z2750,Z2750⟩⟩,⟨⟨Z562,Z3823,Z7207,Z562⟩,⟨Z1400,Z4997,Z1400,Z1400⟩,⟨Z2182,Z5450,Z2182,Z2182⟩,⟨Z2871,Z6252,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 (R u93 Z3147 93) 109),Z6556,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4194,Z7557,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5127,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),Z5637,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z292,Z3401,Z6798,Z292⟩,⟨Z1136,Z4455,Z7724,Z1136⟩,⟨Z1830,Z5236,Z1830,Z1830⟩,⟨(R u113 Z2556 113),Z5807,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z496,Z3637,Z6987,Z496⟩,⟨Z1309,Z4928,Z1309,Z1309⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R Z5352 u20 20) u84 84),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2796,Z6092,Z2796,Z2796⟩⟩,⟨⟨Z579,Z3857,Z7255,Z579⟩,⟨Z1425,Z5022,Z1425,Z1425⟩,⟨(R u99 Z2233 99),Z5477,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2887,Z6364,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3242,Z6656,(R u1 Z90 1)⟩,⟨(R Z930 u84 84),Z4234,Z7596,(R Z930 u84 84)⟩,⟨(R u16 Z1625 16),Z5150,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z5668,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨(R u103 Z344 103),Z3462,Z6829,(R u103 Z344 103)⟩,⟨Z1169,Z4550,Z7765,Z1169⟩,⟨Z1856,Z5262,Z1856,Z1856⟩,⟨(R u113 (R u99 Z2613 99) 113),Z5956,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z512,Z3710,Z7054,Z512⟩,⟨Z1348,(R (R Z4948 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u8 Z2050 8),(R (R Z5377 u20 20) u84 84),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2828,Z6148,Z2828,Z2828⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3885,Z7340,(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z5062,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u44 Z2266 44) u60 60),Z5517,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z2946,Z6412,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u62 Z3280 62),Z6693,(R u8 Z159 8)⟩,⟨Z1042,(R (R Z4291 u20 20) u84 84),Z7644,Z1042⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5186,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2499 49),Z5713,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3527,Z6877,(R u8 Z366 8)⟩,⟨Z1199,Z4654,Z7847,Z1199⟩,⟨Z1937,Z5298,Z1937,Z1937⟩,⟨(R u124 Z2665 124),Z6000,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z542,Z3767,Z7117,Z542⟩,⟨Z1375,Z4972,Z1375,Z1375⟩,⟨(R u109 Z2115 109),(R (R Z5411 u20 20) u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2850,Z6193,Z2850,Z2850⟩⟩,⟨⟨(R Z719 u80 80),Z4083,Z7394,(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5083 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z5545,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3020 u60 60),Z6462,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3026 124),Z6476,(R u1 Z6 1)⟩,⟨(R u16 Z729 16),Z4099,Z7495,(R u16 Z729 16)⟩,⟨(R u93 Z1499 93),Z5090,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z5567,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3299,Z6708,(R Z189 u72 72)⟩,⟨(R u29 Z1057 29),(R (R Z4298 u20 20) u84 84),Z7650,(R u29 Z1057 29)⟩,⟨Z1735,(R (R Z5196 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z5721,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3538,Z6889,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1205,Z4679,Z1205,Z1205⟩,⟨Z1947,Z5309,Z1947,Z1947⟩,⟨(R u113 Z2708 113),Z6014,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z547,Z3794,Z7136,Z547⟩,⟨Z1384,Z4979,Z1384,Z1384⟩,⟨Z2136,Z5426,Z2136,Z2136⟩,⟨Z2855,Z6214,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3087 124),Z6528,(R u65 Z29 65)⟩,⟨(R u16 Z787 16),Z4150,Z7530,(R u16 Z787 16)⟩,⟨(R u93 Z1534 93),Z5110,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),Z5603,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z250 8),Z3337,Z6752,(R u8 Z250 8)⟩,⟨Z1118,Z4378,Z7686,Z1118⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5218,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2529 49),Z5774,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z478,Z3595,Z6963,Z478⟩,⟨(R (R Z1252 u72 72) u84 84),Z4915,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1973,(R (R Z5336 u20 20) u84 84),Z1973,Z1973⟩,⟨Z2772,Z6060,Z2772,Z2772⟩⟩,⟨⟨Z568,Z3830,Z7230,Z568⟩,⟨Z1406,Z5005,Z1406,Z1406⟩,⟨Z2187,Z5459,Z2187,Z2187⟩,⟨Z2876,Z6276,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u62 (R Z3180 u61 61) 62),Z6606,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4206,Z7568,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z5133,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5649,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3420,Z6813,(R Z297 u72 72)⟩,⟨Z1144,Z4479,Z7742,Z1144⟩,⟨(R u44 Z1835 44),Z5242,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2576 49),Z5846,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z501,Z3668,Z6996,Z501⟩,⟨Z1317,Z4936,Z1317,Z1317⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z5362 u20 20) u84 84),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R Z2813 u39 39),Z6108,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z3874,Z7281,(R u44 (R u16 Z584 16) 44)⟩,⟨Z1442,Z5037,Z1442,Z1442⟩,⟨(R u44 Z2246 44),Z5494,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2892,Z6380,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3261,Z6672,(R u65 Z115 65)⟩,⟨Z936,(R (R Z4254 u20 20) u84 84),Z7624,Z936⟩,⟨Z1641,Z5159,Z1641,Z1641⟩,⟨(R (R Z2483 u80 80) u108 108),Z5689,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3489,Z6840,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1179,Z4570,Z7809,Z1179⟩,⟨(R Z1894 u39 39),Z5272,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2628,Z5968,Z2628,Z2628⟩⟩,⟨⟨Z525,Z3729,Z7087,Z525⟩,⟨Z1355,Z4957,Z1355,Z1355⟩,⟨(R u103 Z2061 103),(R (R Z5385 u20 20) u84 84),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2833 103),Z6160,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4054,Z7354,(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5069,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2301 45),Z5527,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2970 u60 60),Z6432,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3031 124),Z6484,(R u1 Z12 1)⟩,⟨(R Z772 u80 80),Z4118,Z7504,(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5095,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2328 109),Z5576,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R u124 Z3309 124),Z6715,(R (R Z193 u72 72) u84 84)⟩,⟨(R u93 Z1082 93),Z4314,Z7663,(R u93 Z1082 93)⟩,⟨Z1750,(R (R Z5201 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u113 Z2514 113),Z5734,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z406,Z3564,Z6901,Z406⟩,⟨(R u8 Z1215 8),Z4718,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1951,(R (R Z5317 u20 20) u84 84),Z1951,Z1951⟩,⟨Z2731,Z6024,Z2731,Z2731⟩⟩,⟨⟨Z555,Z3800,Z7165,Z555⟩,⟨Z1389,Z4984,Z1389,Z1389⟩,⟨Z2156,Z5436,Z2156,Z2156⟩,⟨Z2862,Z6224,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3096 124),Z6538,(R u1 Z36 1)⟩,⟨(R u16 (R u8 Z791 8) 16),Z4167,Z7543,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1555 29),Z5116,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2381 u126 126),Z5613,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u8 Z262 8),Z3355,Z6763,(R u8 Z262 8)⟩,⟨Z1124,Z4407,Z7692,Z1124⟩,⟨(R u99 Z1800 99),Z5224,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2549 113),Z5785,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z485,Z3615,Z6974,Z485⟩,⟨(R u93 Z1281 93),(R (R Z4921 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 (R u99 Z2004 99) 103),(R (R Z5342 u20 20) u84 84),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R Z2782 u126 126),Z6072,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z3849,Z7238,(R u44 (R u16 Z572 16) 44)⟩,⟨Z1410,Z5011,Z1410,Z1410⟩,⟨(R u44 Z2196 44),Z5467,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2880,Z6290,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3211,Z6614,(R u65 Z68 65)⟩,⟨(R Z904 u20 20),Z4215,Z7574,(R Z904 u20 20)⟩,⟨(R u93 Z1593 93),Z5139,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5658,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u8 Z305 8),Z3451,Z6821,(R u8 Z305 8)⟩,⟨Z1148,Z4518,Z7747,Z1148⟩,⟨(R Z1841 u35 35),Z5251,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R u49 Z2588 49),Z5859,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z505,Z3675,Z7015,Z505⟩,⟨Z1327,(R (R Z4940 u20 20) u84 84),Z1327,Z1327⟩,⟨(R u8 Z2043 8),(R (R Z5367 u20 20) u84 84),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2818,Z6120,Z2818,Z2818⟩⟩,⟨⟨Z599,Z3878,Z7312,Z599⟩,⟨(R u124 Z1449 124),Z5046,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 Z2253 44),Z5502,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u113 Z2921 113),Z6392,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u62 Z3267 62),Z6678,(R u65 Z125 65)⟩,⟨(R Z960 u20 20),(R (R Z4266 u20 20) u84 84),Z7633,(R Z960 u20 20)⟩,⟨Z1654,Z5172,Z1654,Z1654⟩,⟨(R (R Z2487 u80 80) u108 108),Z5698,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z359 8),Z3496,Z6857,(R u8 Z359 8)⟩,⟨Z1184,Z4599,Z7833,Z1184⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5280,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2651 u20 20),Z5980,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z533,Z3735,Z7093,Z533⟩,⟨Z1359,Z4962,Z1359,Z1359⟩,⟨Z2068,(R (R Z5398 u20 20) u84 84),Z2068,Z2068⟩,⟨Z2842,Z6172,Z2842,Z2842⟩⟩,⟨⟨(R u16 Z682 16),Z4066,Z7374,(R u16 Z682 16)⟩,⟨(R u93 Z1487 93),(R (R Z5075 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2310 45),Z5533,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z2987 124),Z6444,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3035 124),Z6490,(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z779 8) 16),(R (R Z4126 u20 20) u84 84),Z7509,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1508 29),Z5101,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),Z5591,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3318,Z6723,(R u1 Z207 1)⟩,⟨Z1101,Z4327,Z7674,Z1101⟩,⟨Z1755,(R (R Z5207 u20 20) u84 84),Z1755,Z1755⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5742,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3575,Z6909,(R u65 Z440 65)⟩,⟨(R Z1223 u20 20),Z4906,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1962,(R (R Z5322 u20 20) u84 84),Z1962,Z1962⟩,⟨(R u62 Z2745 62),Z6034,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z559,Z3818,Z7187,Z559⟩,⟨Z1394,Z4990,Z1394,Z1394⟩,⟨Z2172,Z5444,Z2172,Z2172⟩,⟨Z2866,Z6244,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 (R Z3102 u108 108) 124),Z6550,(R u1 Z40 1)⟩,⟨(R u16 (R u8 Z795 8) 16),Z4186,Z7553,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1565 29),Z5122,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),Z5624,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z282,Z3386,Z6774,Z282⟩,⟨Z1133,Z4435,Z7709,Z1133⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5230,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2553 113),Z5802,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z491,Z3632,Z6981,Z491⟩,⟨(R u93 Z1293 93),Z4925,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R u99 Z2009 99) 103),(R (R Z5347 u20 20) u84 84),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2787,Z6084,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z576 16),Z3854,Z7247,(R u16 Z576 16)⟩,⟨Z1414,Z5016,Z1414,Z1414⟩,⟨(R u99 Z2230 99),Z5474,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2884,Z6356,Z2884,Z2884⟩⟩⟩,⟨⟨⟨Z87,(R Z3234 u61 61),Z6625,Z87⟩,⟨Z908,Z4227,Z7589,Z908⟩,⟨Z1606,Z5144,Z1606,Z1606⟩,⟨(R u16 Z2451 16),Z5665,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u103 Z341 103),Z3456,Z6826,(R u103 Z341 103)⟩,⟨Z1160,Z4534,Z7760,Z1160⟩,⟨(R u99 Z1850 99),Z5258,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z5938,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z509,Z3691,Z7029,Z509⟩,⟨Z1341,(R (R Z4945 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2047,(R (R Z5373 u20 20) u84 84),Z2047,Z2047⟩,⟨Z2822,Z6132,Z2822,Z2822⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3882,Z7332,(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1458 124),(R (R Z5057 u20 20) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u44 Z2263 44) u60 60),Z5512,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u113 Z2934 113),Z6402,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3274,Z6684,(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z985 u84 84),(R (R Z4275 u20 20) u84 84),Z7639,(R Z985 u84 84)⟩,⟨(R Z1658 u80 80),Z5179,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2493 49),Z5710,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3503,Z6873,(R u8 Z363 8)⟩,⟨Z1196,Z4619,Z7842,Z1196⟩,⟨Z1931,Z5293,Z1931,Z1931⟩,⟨(R u124 Z2659 124),Z5990,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z537,Z3756,Z7112,Z537⟩,⟨Z1369,Z4968,Z1369,Z1369⟩,⟨Z2083,(R (R Z5404 u20 20) u84 84),Z2083,Z2083⟩,⟨Z2846,Z6186,Z2846,Z2846⟩⟩,⟨⟨Z714,Z4078,Z7389,Z714⟩,⟨(R u93 Z1491 93),(R (R Z5079 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z5538,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3011,Z6452,Z3011,Z3011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3080 124),Z6512,(R u65 Z24 65)⟩,⟨(R u16 Z783 16),Z4139,Z7521,(R u16 Z783 16)⟩,⟨(R u93 Z1528 93),Z5105,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),Z5598,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3325,Z6740,(R u65 Z232 65)⟩,⟨Z1111,Z4347,Z7679,Z1111⟩,⟨(R Z1760 u97 97),Z5211,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2525 49),Z5756,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,Z3586,Z6949,Z455⟩,⟨Z1242,Z4910,Z1242,Z1242⟩,⟨Z1968,(R (R Z5330 u20 20) u84 84),Z1968,Z1968⟩,⟨(R u62 Z2754 62),Z6050,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z563,Z3825,Z7209,Z563⟩,⟨Z1401,Z4998,Z1401,Z1401⟩,⟨(R Z2183 u108 108),Z5454,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2872,Z6256,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 (R u93 Z3150 93) 109),Z6560,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4195,Z7559,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),Z5128,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2409 109),Z5638,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z293,Z3412,Z6801,Z293⟩,⟨Z1137,Z4467,Z7725,Z1137⟩,⟨Z1831,Z5237,Z1831,Z1831⟩,⟨(R u113 Z2557 113),Z5810,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z497,Z3639,Z6989,Z497⟩,⟨Z1310,Z4930,Z1310,Z1310⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z5353 u20 20) u84 84),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2802,Z6096,Z2802,Z2802⟩⟩,⟨⟨(R u44 Z580 44),Z3861,Z7256,(R u44 Z580 44)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5023,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u99 Z2235 99),Z5480,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2888,Z6369,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3246,Z6660,(R u1 Z91 1)⟩,⟨(R Z931 u84 84),Z4238,Z7607,(R Z931 u84 84)⟩,⟨(R u16 Z1626 16),Z5152,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u16 Z2455 16),Z5671,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u103 Z345 103),Z3463,Z6831,(R u103 Z345 103)⟩,⟨Z1170,Z4551,Z7767,Z1170⟩,⟨Z1857,Z5263,Z1857,Z1857⟩,⟨(R u113 Z2614 113),Z5958,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z513,Z3718,Z7082,Z513⟩,⟨Z1349,(R (R Z4951 u20 20) u84 84),Z1349,Z1349⟩,⟨(R Z2051 u39 39),(R (R Z5378 u20 20) u84 84),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2829 103),Z6150,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3886,Z7341,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1471 29),Z5064,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u44 Z2267 44) u60 60),Z5520,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u62 Z2952 62),Z6418,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u124 Z3295 124),Z6696,(R Z165 u20 20)⟩,⟨(R u29 Z1044 29),(R (R Z4293 u20 20) u84 84),Z7646,(R u29 Z1044 29)⟩,⟨Z1712,Z5189,Z1712,Z1712⟩,⟨(R u49 Z2503 49),Z5716,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3528,Z6880,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1200,Z4658,Z7848,Z1200⟩,⟨Z1940,Z5299,Z1940,Z1940⟩,⟨(R u124 Z2668 124),Z6006,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z543,Z3771,Z7120,Z543⟩,⟨Z1377,Z4973,Z1377,Z1377⟩,⟨(R u109 Z2116 109),(R (R Z5414 u20 20) u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2851,Z6196,Z2851,Z2851⟩⟩,⟨⟨(R Z720 u80 80),Z4086,Z7396,(R Z720 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5084 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z5546,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3021 u60 60),Z6464,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3028 124),Z6478,(R u1 Z7 1)⟩,⟨Z750,Z4106,Z7496,Z750⟩,⟨Z1500,Z5091,Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z5571,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3300,Z6712,(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1070 93),(R (R Z4299 u20 20) u84 84),Z7651,(R u93 Z1070 93)⟩,⟨Z1736,(R (R Z5197 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z5724,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3540,Z6893,(R u8 Z372 8)⟩,⟨(R u8 Z1209 8),Z4691,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1948,(R (R Z5313 u20 20) u84 84),Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z6016,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z548,Z3795,Z7151,Z548⟩,⟨Z1385,Z4980,Z1385,Z1385⟩,⟨(R u44 Z2150 44),Z5427,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2856,Z6216,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3089 124),Z6529,(R u65 Z31 65)⟩,⟨(R u16 (R u8 Z788 8) 16),Z4151,Z7540,(R u16 (R u8 Z788 8) 16)⟩,⟨(R Z1552 u126 126),Z5111,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2360 109),Z5604,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z255,Z3339,Z6753,Z255⟩,⟨Z1119,Z4379,Z7687,Z1119⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5221,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2530 49),Z5775,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z481,Z3596,Z6966,Z481⟩,⟨(R (R Z1253 u72 72) u84 84),Z4916,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1974,(R (R Z5339 u20 20) u84 84),Z1974,Z1974⟩,⟨Z2773,Z6062,Z2773,Z2773⟩⟩,⟨⟨(R u44 Z569 44),Z3843,Z7232,(R u44 Z569 44)⟩,⟨Z1407,Z5006,Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z5460,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2877,Z6280,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u62 (R Z3181 u61 61) 62),Z6608,(R u65 Z65 65)⟩,⟨Z883,Z4210,Z7570,Z883⟩,⟨(R u93 Z1590 93),Z5134,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z5653,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z298,Z3422,Z6817,Z298⟩,⟨Z1145,Z4498,Z7743,Z1145⟩,⟨(R u44 Z1836 44),Z5243,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2577 49),Z5849,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z502,Z3671,Z7010,Z502⟩,⟨Z1321,(R (R Z4937 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u103 Z2027 103),(R (R Z5363 u20 20) u84 84),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2815,Z6114,Z2815,Z2815⟩⟩,⟨⟨(R u44 Z585 44),Z3875,Z7282,(R u44 Z585 44)⟩,⟨(R u124 Z1443 124),Z5038,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2247 44),Z5495,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2893,Z6382,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3263,Z6673,(R u65 Z116 65)⟩,⟨(R Z957 u20 20),(R (R Z4258 u20 20) u84 84),Z7625,(R Z957 u20 20)⟩,⟨Z1647,Z5160,Z1647,Z1647⟩,⟨(R (R Z2484 u80 80) u108 108),Z5692,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z356 8),Z3491,Z6842,(R u8 Z356 8)⟩,⟨Z1180,Z4575,Z7810,Z1180⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5276,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2634,Z5974,Z2634,Z2634⟩⟩,⟨⟨Z530,Z3730,Z7089,Z530⟩,⟨Z1356,Z4959,Z1356,Z1356⟩,⟨(R u103 Z2062 103),(R (R Z5386 u20 20) u84 84),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2835,Z6164,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4055,Z7357,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),Z5072,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z5528,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2975 124),Z6434,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3032 124),Z6486,(R u1 Z15 1)⟩,⟨(R Z773 u80 80),Z4119,Z7506,(R Z773 u80 80)⟩,⟨(R u29 Z1505 29),Z5096,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z5577,Z2329,Z2329⟩⟩,⟨⟨Z194,Z3310,Z6719,Z194⟩,⟨(R u93 Z1083 93),Z4315,Z7665,(R u93 Z1083 93)⟩,⟨Z1751,(R (R Z5202 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u113 Z2515 113),Z5737,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3566,Z6903,(R u1 Z408 1)⟩,⟨Z1216,Z4719,Z1216,Z1216⟩,⟨Z1954,(R (R Z5318 u20 20) u84 84),Z1954,Z1954⟩,⟨Z2734,Z6026,Z2734,Z2734⟩⟩,⟨⟨Z556,Z3811,Z7169,Z556⟩,⟨Z1390,Z4985,Z1390,Z1390⟩,⟨Z2161,Z5438,Z2161,Z2161⟩,⟨Z2863,Z6228,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 (R Z3099 u108 108) 124),Z6540,(R u1 Z37 1)⟩,⟨(R u16 (R u8 Z792 8) 16),Z4170,Z7544,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1556 29),Z5118,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z5618,Z2382,Z2382⟩⟩,⟨⟨(R u8 Z263 8),Z3357,Z6767,(R u8 Z263 8)⟩,⟨Z1125,Z4427,Z7694,Z1125⟩,⟨(R u99 Z1801 99),Z5226,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u113 Z2550 113),Z5797,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z486,Z3617,Z6976,Z486⟩,⟨(R u93 Z1286 93),Z4922,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2006 103),(R (R Z5343 u20 20) u84 84),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2784 u126 126),Z6078,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z573,Z3850,Z7240,Z573⟩,⟨Z1411,Z5012,Z1411,Z1411⟩,⟨(R u44 Z2199 44),Z5468,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2881,Z6292,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3216,Z6616,(R u65 Z69 65)⟩,⟨(R Z905 u20 20),Z4218,Z7576,(R Z905 u20 20)⟩,⟨(R u93 Z1594 93),Z5141,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2424 109),Z5659,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3452,Z6823,(R u8 Z308 8)⟩,⟨Z1154,Z4519,Z7754,Z1154⟩,⟨(R u99 Z1845 99),Z5253,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u49 Z2590 49),Z5865,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z506,Z3677,Z7022,Z506⟩,⟨Z1329,(R (R Z4941 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2044,(R (R Z5368 u20 20) u84 84),Z2044,Z2044⟩,⟨(R u103 Z2819 103),Z6122,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z605,Z3879,Z7315,Z605⟩,⟨Z1451,Z5047,Z1451,Z1451⟩,⟨(R u44 Z2255 44),Z5505,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u113 Z2927 113),Z6396,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u62 Z3268 62),Z6680,(R u65 Z126 65)⟩,⟨Z962,(R (R Z4270 u20 20) u84 84),Z7635,Z962⟩,⟨(R Z1655 u80 80),Z5173,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z5701,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3498,Z6858,(R u8 Z360 8)⟩,⟨Z1190,Z4602,Z7834,Z1190⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5281,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z5982,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z534,Z3737,Z7095,Z534⟩,⟨Z1360,Z4965,Z1360,Z1360⟩,⟨Z2070,(R (R Z5399 u20 20) u84 84),Z2070,Z2070⟩,⟨Z2843,Z6180,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z683 16),Z4070,Z7376,(R u16 Z683 16)⟩,⟨(R u93 Z1488 93),(R (R Z5076 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5535,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 Z2988 124),Z6445,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3038,Z6492,(R u65 Z20 65)⟩,⟨(R u16 Z780 16),Z4130,Z7510,(R u16 Z780 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5102,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5593,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3319,Z6726,(R u65 Z221 65)⟩,⟨Z1102,Z4330,Z7676,Z1102⟩,⟨Z1756,Z5208,Z1756,Z1756⟩,⟨Z2522,Z5743,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z441 65),Z3581,Z6911,(R u65 Z441 65)⟩,⟨Z1229,Z4907,Z1229,Z1229⟩,⟨Z1963,(R (R Z5323 u20 20) u84 84),Z1963,Z1963⟩,⟨(R u62 Z2748 62),Z6036,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z560,Z3821,Z7203,Z560⟩,⟨Z1395,Z4991,Z1395,Z1395⟩,⟨Z2179,Z5447,Z2179,Z2179⟩,⟨Z2867,Z6246,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 (R Z3103 u108 108) 124),Z6552,(R u1 Z41 1)⟩,⟨(R u16 Z796 16),Z4187,Z7555,(R u16 Z796 16)⟩,⟨(R u29 Z1566 29),Z5123,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z5633,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z290,Z3395,Z6778,Z290⟩,⟨Z1134,Z4442,Z7711,Z1134⟩,⟨Z1818,Z5231,Z1818,Z1818⟩,⟨(R u113 Z2554 113),Z5803,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z492,Z3633,Z6982,Z492⟩,⟨Z1304,Z4926,Z1304,Z1304⟩,⟨(R u103 (R u99 Z2010 99) 103),(R (R Z5348 u20 20) u84 84),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2789,Z6086,Z2789,Z2789⟩⟩,⟨⟨(R u16 Z577 16),Z3855,Z7249,(R u16 Z577 16)⟩,⟨Z1416,Z5017,Z1416,Z1416⟩,⟨Z2231,Z5475,Z2231,Z2231⟩,⟨Z2885,Z6360,Z2885,Z2885⟩⟩⟩,⟨⟨⟨Z88,(R Z3235 u61 61),Z6628,Z88⟩,⟨Z926,Z4231,Z7591,Z926⟩,⟨(R u16 Z1623 16),Z5147,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u44 Z2452 44),Z5666,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R u103 Z342 103),Z3458,Z6827,(R u103 Z342 103)⟩,⟨Z1161,Z4538,Z7761,Z1161⟩,⟨(R u99 Z1851 99),Z5259,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2605 113),Z5946,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z510,Z3694,Z7030,Z510⟩,⟨Z1342,(R (R Z4946 u20 20) u84 84),Z1342,Z1342⟩,⟨(R u8 Z2048 8),(R (R Z5375 u20 20) u84 84),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u103 Z2823 103),Z6138,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z615 u108 108),Z3883,Z7333,(R Z615 u108 108)⟩,⟨(R Z1460 u84 84),Z5058,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u44 Z2264 44),Z5514,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u113 Z2939 113),Z6404,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R u62 Z3278 62),Z6688,(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z986 u84 84),(R (R Z4278 u20 20) u84 84),Z7641,(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5182,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),Z5711,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3505,Z6875,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1197,Z4651,Z7844,Z1197⟩,⟨Z1934,Z5294,Z1934,Z1934⟩,⟨Z2660,Z5992,Z2660,Z2660⟩⟩,⟨⟨Z539,Z3763,Z7113,Z539⟩,⟨Z1370,Z4969,Z1370,Z1370⟩,⟨(R u45 Z2084 45),(R (R Z5407 u20 20) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2847,Z6188,Z2847,Z2847⟩⟩,⟨⟨Z715,Z4079,Z7390,Z715⟩,⟨(R u93 Z1492 93),(R (R Z5081 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z5541,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3012,Z6454,Z3012,Z3012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3082 124),Z6516,(R u65 Z25 65)⟩,⟨(R u16 Z784 16),Z4143,Z7523,(R u16 Z784 16)⟩,⟨(R u93 Z1529 93),Z5106,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5599,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3326,Z6743,(R u65 Z233 65)⟩,⟨Z1114,Z4354,Z7680,Z1114⟩,⟨(R Z1761 u97 97),Z5213,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2526 49),Z5757,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,Z3589,Z6951,Z459⟩,⟨(R (R Z1248 u72 72) u84 84),Z4911,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1969,(R (R Z5331 u20 20) u84 84),Z1969,Z1969⟩,⟨Z2757,Z6052,Z2757,Z2757⟩⟩,⟨⟨Z564,Z3826,Z7217,Z564⟩,⟨Z1402,Z5001,Z1402,Z1402⟩,⟨(R Z2184 u108 108),Z5455,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2873,Z6264,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 (R u93 Z3151 93) 109),Z6564,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4198,Z7560,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5129,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5639,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3413,Z6803,(R Z294 u72 72)⟩,⟨Z1140,Z4471,Z7726,Z1140⟩,⟨(R u44 Z1832 44),Z5238,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2558 113),Z5813,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z498,Z3641,Z6991,Z498⟩,⟨Z1311,Z4931,Z1311,Z1311⟩,⟨(R u103 Z2019 103),(R (R Z5354 u20 20) u84 84),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2808 u39 39),Z6100,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u44 Z581 44),Z3866,Z7266,(R u44 Z581 44)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5024,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2238 u108 108),Z5489,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2889,Z6370,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3258,Z6664,(R u1 Z99 1)⟩,⟨(R Z932 u84 84),Z4239,Z7609,(R Z932 u84 84)⟩,⟨Z1628,Z5153,Z1628,Z1628⟩,⟨Z2469,Z5675,Z2469,Z2469⟩⟩,⟨⟨(R u103 Z346 103),Z3464,Z6834,(R u103 Z346 103)⟩,⟨Z1172,Z4554,Z7768,Z1172⟩,⟨Z1860,Z5264,Z1860,Z1860⟩,⟨(R u113 (R u99 Z2615 99) 113),Z5960,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z518,Z3719,Z7083,Z518⟩,⟨Z1350,Z4952,Z1350,Z1350⟩,⟨(R u103 Z2057 103),(R (R Z5381 u20 20) u84 84),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2830 103),Z6152,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3935,Z7342,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),Z5066,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u44 Z2268 44) u60 60),Z5521,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u62 Z2953 62),Z6420,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨Z176,(R u124 Z3296 124),Z6700,Z176⟩,⟨(R u29 Z1050 29),(R (R Z4294 u20 20) u84 84),Z7647,(R u29 Z1050 29)⟩,⟨Z1723,(R (R Z5193 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z5718,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3531,Z6882,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1201,Z4659,Z7850,Z1201⟩,⟨Z1943,Z5302,Z1943,Z1943⟩,⟨(R u124 Z2671 124),Z6008,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z544,Z3773,Z7127,Z544⟩,⟨Z1380,Z4974,Z1380,Z1380⟩,⟨(R u109 Z2121 109),Z5420,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,Z6202,Z2852,Z2852⟩⟩,⟨⟨(R Z721 u80 80),Z4087,Z7489,(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5087 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z5553,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3022 u60 60),Z6470,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39802 ok39802)
