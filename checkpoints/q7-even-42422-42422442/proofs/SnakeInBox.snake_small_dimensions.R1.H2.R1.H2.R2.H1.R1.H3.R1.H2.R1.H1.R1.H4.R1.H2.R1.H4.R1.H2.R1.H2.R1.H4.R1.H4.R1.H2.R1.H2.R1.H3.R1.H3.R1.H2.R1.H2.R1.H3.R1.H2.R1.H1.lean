import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s19386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963870381587218472) (lf 57349) (lf 57349)) (node (lf 134702591025301) (lf 7969669057857863204878) (lf 134702591025301) (lf 134702591025301)) (lf 6241820749) (lf 3326247)) (node (node (lf 112711552835723) (lf 9150503890549486485550) (lf 112711552835723) (lf 112711552835723)) (node (lf 680003) (lf 7969741119849947774998) (lf 680003) (lf 680003)) (lf 7986798663) (lf 3375457)) (node (node (lf 1810573) (lf 112156629123148) (lf 1810573) (lf 1810573)) (node (lf 59928551661581) (lf 8560172056890246201400) (lf 59928551661581) (lf 59928551661581)) (lf 15906709681) (lf 95663954616366)) (node (node (lf 90671650296583557193433100) (lf 828752500516913188) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 103367511432038939215151174) (lf 66528440295513) (lf 810742494416699422))) (node (node (node (lf 1409392645) (lf 117654187327528) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730988573316399126) (lf 7674593210272011567118) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1827031) (lf 3359031)) (node (node (lf 3288457229) (lf 7527091336166825705524) (lf 3288457229) (lf 3288457229)) (node (lf 8412670172895966150788) (lf 8560036937906308562980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282128667113555558440) (lf 3244399)) (node (node (lf 29140078370853) (lf 1135024762163740750) (lf 29140078370853) (lf 29140078370853)) (lf 44535523106831) (lf 68727329415221) (lf 109957605818435)) (node (node (lf 1433647) (lf 1098975075229401136) (lf 1433647) (lf 1433647)) (lf 53332287348821) (lf 136904835801273) (lf 819754091852234782))) (node (node (node (lf 2617368583) (lf 9297978762848117375020) (lf 2617368583) (lf 2617368583)) (node (lf 3825655849) (lf 7969885230639977381902) (lf 3825655849) (lf 3825655849)) (lf 1876163) (lf 3227975)) (node (node (lf 3556941843) (lf 1135006070466150452) (lf 3556941843) (lf 3556941843)) (node (lf 48933703852103) (lf 8707691955289546227748) (lf 48933703852103) (lf 48933703852103)) (lf 1941613) (lf 3244417)) (node (node (lf 100617059360903) (lf 792710509358350348) (lf 100617059360903) (lf 100617059360903)) (lf 14027423944) (lf 136905641205941) (lf 138546787237955)) (node (node (lf 792729753094504590) (lf 1071975467697684568) (lf 792729753094504590) (lf 792729753094504590)) (lf 6510288969) (lf 2015470) (lf 1135017065582231582))) (node (node (node (lf 9195012228) (lf 1135001672419639340) (lf 9195012228) (lf 9195012228)) (node (lf 1007679) (lf 8707601874500905631764) (lf 1007679) (lf 1007679)) (lf 15906709733) (lf 3391829)) (node (node (lf 117657878806662) (lf 963870382258569270) (lf 117657878806662) (lf 117657878806662)) (node (lf 128107668906121) (lf 6789194543922755797030) (lf 128107668906121) (lf 128107668906121)) (lf 1957999) (lf 109964249595944)) (node (node (lf 57728186064937) (lf 828743704423890964) (lf 57728186064937) (lf 57728186064937)) (lf 134704738771141) (lf 16712130803) (lf 136347495694403)) (node (node (lf 12148170899) (lf 8707601870102859120652) (lf 12148170899) (lf 12148170899)) (lf 778323) (lf 3457297) (lf 1135024762163740702)))) (node (node (node (node (lf 1138821) (lf 109957605818408) (lf 1138821) (lf 1138821)) (node (lf 1098979476296319124) (lf 6789140487533087719438) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16980353237) (lf 3391789)) (node (node (lf 918828891447050372) (lf 95663954706478) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1728707) (lf 8560117995003019984918) (lf 1728707) (lf 1728707)) (lf 16577798375) (lf 3490145)) (node (node (lf 10551960982613777399830) (lf 954875277631717452) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912724082885) (lf 9003056044246666379320) (lf 114912724082885) (lf 114912724082885)) (lf 130857723297968) (lf 1135014320159031342)) (node (node (lf 90673421238059478307602444) (lf 792724803009511462) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 103367511432038939215052822) (lf 66528306077785) (lf 94564442800158))) (node (node (node (lf 4630814725) (lf 138546787385384) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669479) (lf 7674638246268285353998) (lf 135802102669479) (lf 135802102669479)) (lf 6510288977) (lf 3359035)) (node (node (lf 149536802717708) (lf 900818887963639860) (lf 149536802717708) (lf 149536802717708)) (node (lf 98531217785703672605851654) (lf 7305703376888051138596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712016103) (lf 3277175)) (node (node (lf 125906229502117) (lf 9150548947436481200212) (lf 125906229502117) (lf 125906229502117)) (lf 100948774286038799349235726) (lf 68727329300533) (lf 112163272900684)) (node (node (lf 26941189316623) (lf 1062950676256882744) (lf 26941189316623) (lf 26941189316623)) (lf 53332287348809) (lf 1121531562716496056) (lf 98962489376798))) (node (node (node (lf 4765048839) (lf 9298077842039919706156) (lf 4765048839) (lf 4765048839)) (node (lf 66524279119913) (lf 9002947934765865107470) (lf 66524279119913) (lf 66524279119913)) (lf 1925315) (lf 3375437)) (node (node (lf 14295408787) (lf 7896125297933001785398) (lf 14295408787) (lf 14295408787)) (node (lf 57729796874309) (lf 8560172045895129923620) (lf 57729796874309) (lf 57729796874309)) (lf 15906726093) (lf 107214061027358)) (node (node (lf 1035923583015338118) (lf 1062926487001071628) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16309199059) (lf 139104664330421) (lf 116554675683395)) (node (node (lf 1450033) (lf 6051171644292049518604) (lf 1450033) (lf 1450033)) (lf 119311441764553) (lf 8389599329) (lf 1135019264605519902))) (node (node (node (lf 13422895236) (lf 810743596881182766) (lf 13422895236) (lf 13422895236)) (node (lf 1458346) (lf 6125057705276382412822) (lf 1458346) (lf 1458346)) (lf 16443613413) (lf 3359063)) (node (node (lf 963870385950048390) (lf 1135007169977778230) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8560262138234951729288) (lf 8560081975002093977638) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943791) (lf 13087014952)) (node (node (lf 3154485291) (lf 738672811387944982) (lf 3154485291) (lf 3154485291)) (lf 9003002018649834406084) (lf 16712130775) (lf 1135043453861691459)) (node (node (lf 8929043885775664726162) (lf 6494001588452941152268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 104576584825608356753915930) (lf 3424537) (lf 963864884028997672)))) (node (node (node (node (lf 1204359) (lf 112156629106728) (lf 1204359) (lf 1204359)) (node (lf 31339772796967) (lf 7969732108252646506510) (lf 31339772796967) (lf 31339772796967)) (lf 2072797) (lf 3457327)) (node (node (lf 5301854223) (lf 9150539919346505515054) (lf 5301854223) (lf 5301854223)) (node (lf 97926681079912863791333380) (lf 8560262110191096102934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911047) (lf 3178857)) (node (node (lf 319523) (lf 9150548943038434689100) (lf 319523) (lf 319523)) (node (lf 130305886822541) (lf 9002983994349209714758) (lf 130305886822541) (lf 130305886822541)) (lf 1990771) (lf 100060793167926)) (node (node (lf 130303739125901) (lf 936839991085629478) (lf 130303739125901) (lf 130303739125901)) (lf 122609976533143) (lf 66527500640313) (lf 819750793317302302))) (node (node (node (lf 13221568645) (lf 9150368781461153497132) (lf 13221568645) (lf 13221568645)) (node (lf 828762948696850582) (lf 9002803819577788989454) (lf 828762948696850582) (lf 828762948696850582)) (lf 942181) (lf 3350935)) (node (node (lf 149538950479884) (lf 98962489589812) (lf 149538950479884) (lf 149538950479884)) (node (lf 1035945575462789314) (lf 8781442902787499622436) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16712016073) (lf 3187075)) (node (node (lf 1026919682161262724) (lf 1135024762163822678) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 53331750412365) (lf 136905641320629) (lf 112163273048140)) (node (node (lf 91276186993368266130636814) (lf 1044942874817134660) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 5973401673) (lf 8389566573) (lf 100060793061406))) (node (node (node (lf 13355786375) (lf 1135001672419491884) (lf 13355786375) (lf 13355786375)) (node (lf 136901614297269) (lf 6125057704176870785044) (lf 136901614297269) (lf 136901614297269)) (lf 1876069) (lf 3359055)) (node (node (lf 14295670933) (lf 954863182198456374) (lf 14295670933) (lf 14295670933)) (node (lf 114912455614601) (lf 7969930278730879074340) (lf 114912455614601) (lf 114912455614601)) (lf 15906676941) (lf 5235040286)) (node (node (lf 31338833174565) (lf 747675612596191246) (lf 31338833174565) (lf 31338833174565)) (lf 46734814781461) (lf 9298276040563618382004) (lf 1135023662652096579)) (node (node (lf 3288703017) (lf 6125057699778824273932) (lf 3288703017) (lf 3288703017)) (lf 1117012018962530504) (lf 3326211) (lf 136347495546910))) (node (node (node (lf 11476787339) (lf 819750794927980590) (lf 11476787339) (lf 11476787339)) (node (lf 4228309039) (lf 7305649325995941199894) (lf 4228309039) (lf 4228309039)) (lf 16443547813) (lf 3211609)) (node (node (lf 5973155861) (lf 1117002666804363336) (lf 5973155861) (lf 5973155861)) (node (lf 5302231115) (lf 7305793449980110340134) (lf 5302231115) (lf 5302231115)) (lf 16040911023) (lf 107213927219244)) (node (node (lf 11611234443) (lf 891795198718820374) (lf 11611234443) (lf 11611234443)) (lf 9003002017000365523092) (lf 16577880247) (lf 100059182333982)) (node (node (lf 93089501971846011145191444) (lf 8707908114877520871436) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1827027) (lf 3440927) (lf 95663954444328)))) (node (node (node (node (lf 1597579) (lf 138546787237928) (lf 1597579) (lf 1597579)) (node (lf 93694038668630720082395158) (lf 9002749776382260445198) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510338079) (lf 3391797)) (node (node (lf 9597698182) (lf 9298122879135705120814) (lf 9597698182) (lf 9597698182)) (node (lf 125908377215173) (lf 7231871364596804927524) (lf 125908377215173) (lf 125908377215173)) (lf 15503777959) (lf 3342697)) (node (node (lf 1368227) (lf 963886874261880910) (lf 1368227) (lf 1368227)) (lf 8707854109071898132620) (lf 16577880243) (lf 1116999922186387510)) (node (node (lf 792728653582860428) (lf 936845488643768368) (lf 792728653582860428) (lf 792728653582860428)) (lf 9076798002144061571222) (lf 136905775325369) (lf 963865983540641822))) (node (node (node (lf 11074183301) (lf 9150395803058917769260) (lf 11074183301) (lf 11074183301)) (node (lf 1515577) (lf 8560117990604973473806) (lf 1515577) (lf 1515577)) (lf 106994141370981130044981282) (lf 3260741)) (node (node (lf 12013723795) (lf 963869282746941492) (lf 12013723795) (lf 12013723795)) (node (lf 1646665) (lf 7305739405685070168100) (lf 1646665) (lf 1646665)) (lf 15906726059) (lf 3416479)) (node (node (lf 30239321546759) (lf 936838887815544859) (lf 30239321546759) (lf 30239321546759)) (lf 6510223437) (lf 139104933028069) (lf 6443089987)) (node (node (lf 91277957943850287122137102) (lf 972891877848842320) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6510288981) (lf 16980541660) (lf 1116992771199516702))) (node (node (node (lf 11208417415) (lf 963864884700430380) (lf 11208417415) (lf 11208417415)) (node (lf 499763) (lf 7305649324896429572116) (lf 499763) (lf 499763)) (lf 7047258149) (lf 3178833)) (node (node (lf 5838725143) (lf 1135007169977630774) (lf 5838725143) (lf 5838725143)) (node (lf 119310502109321) (lf 9076734923155465437220) (lf 119310502109321) (lf 119310502109321)) (lf 15906480301) (lf 13087014942)) (node (node (lf 57728185999399) (lf 972855593965125646) (lf 57728185999399) (lf 57728185999399)) (lf 64327135043605) (lf 2023543) (lf 1117010363385823299)) (node (node (lf 1450157) (lf 7305649320498383061004) (lf 1450157) (lf 1450157)) (lf 136354006204616) (lf 3547567) (lf 1117009263874179102))) (node (node (node (lf 5167489035) (lf 9297978763947629002798) (lf 5167489035) (lf 5167489035)) (node (lf 1507504) (lf 8707601875600417259542) (lf 1507504) (lf 1507504)) (lf 7047274567) (lf 3440987)) (node (node (lf 153937533927444) (lf 963880277863219272) (lf 153937533927444) (lf 153937533927444)) (node (lf 1679437) (lf 7969885249331675054128) (lf 1679437) (lf 1679437)) (lf 16040927441) (lf 95662746656814)) (node (node (lf 8633859947400709554314) (lf 1062931984559210518) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 65426915254343) (lf 135805189939383) (lf 117653515862046)) (node (node (lf 134702591025331) (lf 6124994650483552600078) (lf 134702591025331) (lf 134702591025331)) (lf 1810525) (lf 3227941) (lf 1116991671687872552))))) (node (node (node (node (node (lf 548871) (lf 100062001020968) (lf 548871) (lf 548871)) (node (lf 134702322458773) (lf 8559964868217642598414) (lf 134702322458773) (lf 134702322458773)) (lf 8389369941) (lf 3424553)) (node (node (lf 11610988677) (lf 9298077843139431333934) (lf 11610988677) (lf 11610988677)) (node (lf 1614019) (lf 7969786155846221561878) (lf 1614019) (lf 1614019)) (lf 7986798631) (lf 3408225)) (node (node (lf 14765162636) (lf 1117004865827618892) (lf 14765162636) (lf 14765162636)) (node (lf 100344827939109294114947140) (lf 8560181064089500958776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906513073) (lf 107214061436974)) (node (node (lf 90673421238059478307651620) (lf 936838891574001700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 103366625961301253300994070) (lf 66528440295481) (lf 819749693805658142))) (node (node (node (lf 2483134469) (lf 1117010363385823272) (lf 2483134469) (lf 2483134469)) (node (lf 101717107957927) (lf 6789194530728616263694) (lf 101717107957927) (lf 101717107957927)) (lf 6510338137) (lf 3408183)) (node (node (lf 5435940877) (lf 7896026217641687826484) (lf 5435940877) (lf 5435940877)) (node (lf 1630279) (lf 8707610890496253411364) (lf 1630279) (lf 1630279)) (lf 108807751456828358694338600) (lf 3285391)) (node (node (lf 88255274378863047984037892) (lf 136347495694414) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 61028331806735) (lf 68727597867093) (lf 109964249792584)) (node (node (lf 26941189349415) (lf 936849886690279480) (lf 26941189349415) (lf 26941189349415)) (lf 48934106603593) (lf 1121531563521933528) (lf 918833285130780702))) (node (node (node (lf 4764852231) (lf 900814489917128748) (lf 4764852231) (lf 4764852231)) (node (lf 66524279136297) (lf 8560181040999756775438) (lf 66524279136297) (lf 66524279136297)) (lf 1925351) (lf 3260743)) (node (node (lf 5704425491) (lf 900819987475267638) (lf 5704425491) (lf 5704425491)) (node (lf 57729796874311) (lf 7305793448880598712356) (lf 57729796874311) (lf 57729796874311)) (lf 68726792233005) (lf 3277185)) (node (node (lf 127005875364007) (lf 828739306377379852) (lf 127005875364007) (lf 127005875364007)) (lf 1728595) (lf 136905641074869) (lf 138551552344142)) (node (node (lf 1071953480082866342) (lf 1098997065461956696) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 8120967257) (lf 2015454) (lf 112155421147166))) (node (node (node (lf 109960357789828) (lf 7527082325669036064814) (lf 109960357789828) (lf 109960357789828)) (node (lf 417835) (lf 9002749779680795328532) (lf 417835) (lf 417835)) (lf 16443580645) (lf 3424597)) (node (node (lf 117659959222418) (lf 9150548930943806783542) (lf 117659959222418) (lf 117659959222418)) (node (lf 8560262142083443769540) (lf 7231916401692590342182) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1648378493627318318) (lf 13086867496)) (node (node (lf 10920940896786848227366) (lf 936830095480979476) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 119311307415701) (lf 136905775538391) (lf 136352529055840)) (node (node (lf 16308936883) (lf 8781388846397831544844) (lf 16308936883) (lf 16308936883)) (lf 1007711) (lf 3490065) (lf 136347495694366)))) (node (node (node (node (lf 1204357) (lf 112155421147176) (lf 1204357) (lf 1204357)) (node (lf 1098977826827436180) (lf 7231862345302922264590) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1810645) (lf 3457325)) (node (node (lf 1171471) (lf 1116988373153202222) (lf 1171471) (lf 1171471)) (node (lf 1613893) (lf 7969876227838769135638) (lf 1613893) (lf 1613893)) (lf 15638257863) (lf 3514795)) (node (node (lf 10551960982613777399822) (lf 9150539935839179931724) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130306155323589) (lf 7969885260326791331908) (lf 130306155323589) (lf 130306155323589)) (lf 130857723101360) (lf 98962489499700)) (node (node (lf 97318390292645) (lf 828753600028540966) (lf 97318390292645) (lf 97318390292645)) (lf 135804250415315) (lf 8121032793) (lf 1116987273641295902))) (node (node (node (lf 9463472261) (lf 783720898397323308) (lf 9463472261) (lf 9463472261)) (node (lf 135802102669463) (lf 7969786151448175050766) (lf 135802102669463) (lf 135802102669463)) (lf 12986944728738600517712) (lf 3391803)) (node (node (lf 149538950201356) (lf 918833285265195060) (lf 149538950201356) (lf 149538950201356)) (node (lf 98531217821732469624815622) (lf 7674638258362913259556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638257865) (lf 3309943)) (node (node (lf 810742502000967812) (lf 1117009263874277460) (lf 810742502000967812) (lf 810742502000967812)) (lf 100949364644900102929465358) (lf 68727329169461) (lf 954875276826345539)) (node (node (lf 61026184060967) (lf 891820487486259268) (lf 61026184060967) (lf 61026184060967)) (lf 66526963769431) (lf 1121530463204868280) (lf 1116991671687872542))) (node (node (node (lf 9597689991) (lf 963864884029276204) (lf 9597689991) (lf 9597689991)) (node (lf 8120639541) (lf 8560262105793049591822) (lf 8120639541) (lf 8120639541)) (lf 1990851) (lf 3391821)) (node (node (lf 117110136283283) (lf 918834385984782390) (lf 117110136283283) (lf 117110136283283)) (node (lf 57730333745221) (lf 7674737337554715590692) (lf 57730333745221) (lf 57730333745221)) (lf 15906726061) (lf 107214597963806)) (node (node (lf 1035927981061849222) (lf 1098955284020101132) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14295916691) (lf 134705544077493) (lf 116561319559252)) (node (node (lf 26941189365801) (lf 6789041407241773760524) (lf 26941189365801) (lf 26941189365801)) (lf 136903762043093) (lf 25770786912) (lf 116553870327838))) (node (node (node (lf 9597722763) (lf 9150395804158429397038) (lf 9597722763) (lf 9597722763)) (node (lf 4094074925) (lf 6493992586751244533782) (lf 4094074925) (lf 4094074925)) (lf 15906676933) (lf 3408215)) (node (node (lf 3825393685) (lf 918844280381472840) (lf 3825393685) (lf 3825393685)) (node (lf 8560262142083443769480) (lf 9002803832771928522790) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1958119) (lf 136352529055784)) (node (node (lf 3020251147) (lf 792716006916489238) (lf 3020251147) (lf 3020251147)) (lf 8117540287063797563540) (lf 16712130743) (lf 94560953106462)) (node (node (lf 1482805) (lf 8707610877302113878028) (lf 1482805) (lf 1482805)) (lf 1827037) (lf 3522841) (lf 94564442800168)))) (node (node (node (node (lf 1335431) (lf 116553870327848) (lf 1335431) (lf 1335431)) (node (lf 31339772698647) (lf 8560027918612425900046) (lf 31339772698647) (lf 31339772698647)) (lf 1826911) (lf 3506479)) (node (node (lf 5301985295) (lf 9298113871936450363438) (lf 5301985295) (lf 5301985295)) (node (lf 97926681115941660810297348) (lf 8781623039076013375510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911015) (lf 3211625)) (node (node (lf 352291) (lf 1117004865827766348) (lf 352291) (lf 352291)) (node (lf 8707854109071898132676) (lf 9002983999846767853648) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986913395) (lf 100062001127478)) (node (node (lf 130304007577765) (lf 972868788104658982) (lf 130304007577765) (lf 130304007577765)) (lf 135804116066455) (lf 136905775554793) (lf 918829986595848222))) (node (node (node (lf 10000375941) (lf 9297942734051098345516) (lf 10000375941) (lf 10000375941)) (node (lf 1107986675685277862) (lf 7305739393590442262542) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 843843) (lf 3547567)) (node (node (lf 1543675923) (lf 1116991671688085556) (lf 1543675923) (lf 1543675923)) (node (lf 1035937878814244998) (lf 9002803831672416895012) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1117020816129425608) (lf 3219847)) (node (node (lf 8412526040113556504708) (lf 1135043453861691488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5436465229) (lf 139104664576213) (lf 1135019269370642508)) (node (node (lf 91277957943850287122169894) (lf 936857583271673926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8120901719) (lf 114852565098911132447113276) (lf 954863182198259742))) (node (node (node (lf 10134610055) (lf 7896161321232462676012) (lf 10134610055) (lf 10134610055)) (node (lf 16711622839) (lf 6493992585651732906004) (lf 16711622839) (lf 16711622839)) (lf 7315726437) (lf 3408207)) (node (node (lf 954862087049461892) (lf 963870381587415094) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 119310502125705) (lf 8560226089090658467876) (lf 119310502125705) (lf 119310502125705)) (lf 15906676909) (lf 13086867486)) (node (node (lf 57727112241189) (lf 792711608869978126) (lf 57727112241189) (lf 57727112241189)) (lf 64327403610181) (lf 9150688575524852891828) (lf 1135023667417153620)) (node (node (lf 11879702701) (lf 6493992581253686394892) (lf 11879702701) (lf 11879702701)) (lf 119311374647496) (lf 3449251) (lf 138546787237918))) (node (node (node (lf 13624500363) (lf 7896026214343152943150) (lf 13624500363) (lf 13624500363)) (node (lf 4228309023) (lf 7674584207470803320854) (lf 4228309023) (lf 4228309023)) (lf 15369543845) (lf 3277145)) (node (node (lf 153935386165268) (lf 1135017065582280776) (lf 153935386165268) (lf 153935386165268)) (node (lf 15772262603) (lf 8560226090190170095654) (lf 15772262603) (lf 15772262603)) (lf 16040960233) (lf 1135014320024813612)) (node (node (lf 15772000427) (lf 936831194992607254) (lf 15772000427) (lf 15772000427)) (lf 9003002018649834291348) (lf 16577781975) (lf 112155286634526)) (node (node (lf 93091568025198314593337380) (lf 6051198666989325418510) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1827019) (lf 3473695) (lf 1135002771930857512)))) (node (node (node (node (lf 1597587) (lf 963886874261880872) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407855638) (lf 9076536752677232869390) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6376054863) (lf 3424565)) (node (node (lf 95667109314694) (lf 1116988373153349678) (lf 95667109314694) (lf 95667109314694)) (node (lf 125908377247941) (lf 7305658340891777351716) (lf 125908377247941) (lf 125908377247941)) (lf 1908841) (lf 3178861)) (node (node (lf 1400995) (lf 1117009263874179150) (lf 1400995) (lf 1400995)) (lf 8707854107422429315212) (lf 16309182643) (lf 1135014320695902262)) (node (node (lf 1062946280693907620) (lf 972874285662797872) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 9076770979996205891734) (lf 136905641238745) (lf 95663954444318))) (node (node (node (lf 13221666949) (lf 9297969755648862617644) (lf 13221666949) (lf 13221666949)) (node (lf 31339772813353) (lf 8707691943194918322190) (lf 31339772813353) (lf 31339772813353)) (lf 1892581) (lf 3293509)) (node (node (lf 14161207443) (lf 9150548929844295155764) (lf 14161207443) (lf 14161207443)) (node (lf 44535120453701) (lf 7674674287159932289060) (lf 44535120453701) (lf 44535120453701)) (lf 16040943819) (lf 3441021)) (node (node (lf 88859811084653856798556166) (lf 936838890701586468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6510223433) (lf 139104933028053) (lf 13087014990)) (node (node (lf 131403519221927) (lf 1044949471886901328) (lf 131403519221927) (lf 131403519221927)) (lf 5973385289) (lf 16980476124) (lf 1135007169977434142))) (node (node (node (lf 13355901063) (lf 9150548925446248644652) (lf 13355901063) (lf 13355901063)) (node (lf 499755) (lf 7674584206371291693076) (lf 499755) (lf 499755)) (lf 7315693637) (lf 3211601)) (node (node (lf 5838921751) (lf 7896161326730020814902) (lf 5838921751) (lf 5838921751)) (node (lf 128106595131529) (lf 8560262117887677497380) (lf 128106595131529) (lf 128106595131529)) (lf 139104127590573) (lf 136347495456798)) (node (node (lf 31339370061861) (lf 1044913188003184654) (lf 31339370061861) (lf 31339370061861)) (lf 102762974726248130400632900) (lf 66528440148023) (lf 1117010368419266646)) (node (node (lf 1466419) (lf 7674584201973245181964) (lf 1466419) (lf 1466419)) (lf 778333) (lf 3375377) (lf 1135023662652096542))) (node (node (node (lf 5167751181) (lf 900815589428756526) (lf 5167751181) (lf 5167751181)) (node (lf 565315) (lf 6494001593950499291158) (lf 565315) (lf 565315)) (lf 7047274535) (lf 3473755)) (node (node (lf 253979) (lf 1117002666804510792) (lf 253979) (lf 253979)) (node (lf 59928820162629) (lf 8560262124484747264048) (lf 59928820162629) (lf 59928820162629)) (lf 16040927409) (lf 107214061289518)) (node (node (lf 1417261) (lf 1098960781578240022) (lf 1417261) (lf 1417261)) (lf 48934106488855) (lf 9150697582724241866934) (lf 6442778654)) (node (node (lf 134702322573461) (lf 6493929531958414721038) (lf 134702322573461) (lf 134702322573461)) (lf 6510321749) (lf 3309861) (lf 1135006070465789992))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135007169977434152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828761849185206420) (lf 6125057700878335901710) (lf 828761849185206420) (lf 828761849185206420)) (lf 8389369933) (lf 3457321)) (node (node (lf 13758472325) (lf 954858784151945262) (lf 13758472325) (lf 13758472325)) (node (lf 1630403) (lf 8560081966206000955414) (lf 1630403) (lf 1630403)) (lf 6912794663) (lf 3440993)) (node (node (lf 10551816850382935736334) (lf 1135019264605536332) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 100344827939109294114947084) (lf 8560226100085774745656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15638077617) (lf 1116999921649516590)) (node (node (lf 90673421184014633310388236) (lf 972867688593031204) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 103367511432038939215151126) (lf 8121131113) (lf 94563234840606))) (node (node (node (lf 4630618117) (lf 1135024762163740712) (lf 4630618117) (lf 4630618117)) (node (lf 135802102669491) (lf 7231916388498450808846) (lf 135802102669491) (lf 135802102669491)) (lf 6510321753) (lf 3424567)) (node (node (lf 5436219407) (lf 819754094670823476) (lf 5436219407) (lf 5436219407)) (node (lf 47834058006599) (lf 6789194542823244169252) (lf 47834058006599) (lf 47834058006599)) (lf 13282196222757367775272) (lf 3482023)) (node (node (lf 88255274414894044026257412) (lf 138546787385422) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 61028197523471) (lf 68727597867061) (lf 1117002671837872200)) (node (node (lf 26941189349391) (lf 972878683709308984) (lf 26941189349391) (lf 26941189349391)) (lf 66526426882133) (lf 1121531563521933496) (lf 98961281417246))) (node (node (node (lf 2617434119) (lf 918828888426643500) (lf 2617434119) (lf 2617434119)) (node (lf 8120639543) (lf 7969930266636251168782) (lf 8120639543) (lf 8120639543)) (lf 1892547) (lf 3293511)) (node (node (lf 3556941829) (lf 918834384776822838) (lf 3556941829) (lf 3556941829)) (node (lf 57730333745223) (lf 7674728330355460833316) (lf 57730333745223) (lf 57730333745223)) (lf 13429720636300764741676) (lf 13086556190)) (node (node (lf 819750800901554310) (lf 936825697434468364) (lf 819750800901554310) (lf 819750800901554310)) (lf 5839167571) (lf 139104664461525) (lf 963886874261880899)) (node (node (lf 1071953480082866318) (lf 1108004264716714072) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 8120901705) (lf 1949918) (lf 112156629106718))) (node (node (node (lf 109960357789828) (lf 810743595673223214) (lf 109960357789828) (lf 109960357789828)) (node (lf 94905178124558540946620442) (lf 6494001592850987663380) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15638241477) (lf 3473749)) (node (node (lf 963870385950048390) (lf 9298122883533751631926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7969930299079227113608) (lf 7674638259462424887334) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13503516619794991923246) (lf 10939531304)) (node (node (lf 10920940896786848227364) (lf 972858892500008980) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 134704738771093) (lf 136905775538359) (lf 138546787385411)) (node (node (lf 12282388627) (lf 9002749775282748817420) (lf 12282388627) (lf 12282388627)) (lf 778267) (lf 3522833) (lf 138546787385374)))) (node (node (node (node (lf 1597573) (lf 954875276826345512) (lf 1597573) (lf 1597573)) (node (lf 1098979476296204436) (lf 7305649321597894688782) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16980353229) (lf 3506477)) (node (node (lf 3154239499) (lf 1135002771931119662) (lf 3154239499) (lf 3154239499)) (node (lf 46734412161093) (lf 7969885235038023893014) (lf 46734412161093) (lf 46734412161093)) (lf 15638257831) (lf 3539297)) (node (node (lf 86441664369572064459407374) (lf 9298113888429124780108) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 114912724033677) (lf 8560181070686570725444) (lf 114912724033677) (lf 114912724033677)) (lf 130857454665904) (lf 107214464090164)) (node (node (lf 95119232770189) (lf 882796795557085222) (lf 95119232770189) (lf 95119232770189)) (lf 135804250415303) (lf 8121032761) (lf 1135001672419213342))) (node (node (node (lf 10000343173) (lf 7895990184446622285868) (lf 10000343173) (lf 10000343173)) (node (lf 100617327796375) (lf 8560081961807954444302) (lf 100617327796375) (lf 100617327796375)) (lf 843877) (lf 3440955)) (node (node (lf 1225023082331226124) (lf 918833286473154612) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 127008023060679) (lf 7969786163542802956324) (lf 127008023060679) (lf 127008023060679)) (lf 16712016101) (lf 3342711)) (node (node (lf 1026919682631049378) (lf 1135023662652194900) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 100949364644899552838074382) (lf 139104933028083) (lf 963882476215304259)) (node (node (lf 61027123601455) (lf 936856483760046148) (lf 61027123601455) (lf 61027123601455)) (lf 6510288983) (lf 1024123) (lf 1135006070465789982))) (node (node (node (lf 10134560903) (lf 94564443078700) (lf 10134560903) (lf 10134560903)) (node (lf 8120639529) (lf 9002983963562884136974) (lf 8120639529) (lf 8120639529)) (lf 1597603) (lf 3457357)) (node (node (lf 12147925125) (lf 9150503894947532996662) (lf 12147925125) (lf 12147925125)) (node (lf 57730333810761) (lf 7969885242734605287460) (lf 57730333810761) (lf 57730333810761)) (lf 139104127639757) (lf 109964249595934)) (node (node (lf 8486322024707295297670) (lf 675618018558132238) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14430134419) (lf 9298276040563618513108) (lf 1117009263874179139)) (node (node (lf 3288719405) (lf 6051198665889813790732) (lf 3288719405) (lf 3288719405)) (lf 136903762043081) (lf 3195139) (lf 117653516173342))) (node (node (node (lf 11476770955) (lf 9297969756748374245422) (lf 11476770955) (lf 11476770955)) (node (lf 8389107765) (lf 6789140491931134230550) (lf 8389107765) (lf 8389107765)) (lf 15906676901) (lf 3424599)) (node (node (lf 5972877333) (lf 918844281589432392) (lf 5972877333) (lf 5972877333)) (node (lf 8560262142083443753096) (lf 7674674288259443916838) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040911023) (lf 138551552344104)) (node (node (lf 7181017131) (lf 828744803935518742) (lf 7181017131) (lf 7181017131)) (lf 9003002018649834406036) (lf 136905775440087) (lf 95660598951966)) (node (node (lf 31339638579237) (lf 8707691942095406694412) (lf 31339638579237) (lf 31339638579237)) (lf 1810643) (lf 3359007) (lf 95662746484776)))) (node (node (node (node (lf 1597575) (lf 6443089960) (lf 1597575) (lf 1597575)) (node (lf 65424767508519) (lf 8707601871202370748430) (lf 65424767508519) (lf 65424767508519)) (lf 6510338135) (lf 3522863)) (node (node (lf 43433863667727) (lf 963865984212058158) (lf 43433863667727) (lf 43433863667727)) (node (lf 117111747322053) (lf 6494001601647080685604) (lf 117111747322053) (lf 117111747322053)) (lf 16577781959) (lf 3260777)) (node (node (lf 417827) (lf 1135019264605683788) (lf 417827) (lf 417827)) (lf 8117504253868195217548) (lf 16577896691) (lf 107214598307894)) (node (node (lf 130304007577741) (lf 1044926382142717990) (lf 130304007577741) (lf 130304007577741)) (lf 9076798002144061571270) (lf 136905775554745) (lf 95662746484766))) (node (node (node (lf 11074117765) (lf 810742496161595436) (lf 11074117765) (lf 11074117765)) (node (lf 1107986675685277846) (lf 7674674275065304383502) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 942147) (lf 3178821)) (node (node (lf 10134659219) (lf 1135006070466002996) (lf 10134659219) (lf 10134659219)) (node (lf 8486466154191170060422) (lf 9076590807967389319204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449976939) (lf 3375485)) (node (node (lf 1368103) (lf 675618011243266062) (lf 1368103) (lf 1368103)) (lf 5436465225) (lf 139104664576181) (lf 116553870327875)) (node (node (lf 91277957880799342247591950) (lf 972886380290703430) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 53332287332425) (lf 139104597410012) (lf 963870381587218462))) (node (node (node (lf 11208351879) (lf 954857685445673004) (lf 11208351879) (lf 11208351879)) (node (lf 16711622837) (lf 6789140490831622602772) (lf 16711622837) (lf 16711622837)) (lf 7852597349) (lf 3457359)) (node (node (lf 1237015) (lf 100062001217590) (lf 1237015) (lf 1237015)) (node (lf 128106595147913) (lf 8707800041680603316260) (lf 128106595147913) (lf 128106595147913)) (lf 16980484301) (lf 117653516083230)) (node (node (lf 31339370061863) (lf 828740405889007630) (lf 31339370061863) (lf 31339370061863)) (lf 48933972254741) (lf 9298262528114529304756) (lf 117654187327555)) (node (node (lf 11879702701) (lf 6789140486433576091660) (lf 11879702701) (lf 11879702701)) (lf 136354006221012) (lf 3482023) (lf 963886874261880862))) (node (node (node (lf 909820592747806859) (lf 819750796135940142) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4228243487) (lf 7969732112650693017622) (lf 4228243487) (lf 4228243487)) (lf 9003074085041038983332) (lf 3359067)) (node (node (lf 1261056277933637652) (lf 954873078608461896) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 13758980235) (lf 8560262118987189125158) (lf 13758980235) (lf 13758980235)) (lf 16040960209) (lf 878301994572759086)) (node (node (lf 11745452171) (lf 972859992011636758) (lf 11745452171) (lf 11745452171)) (lf 1761367) (lf 16577781943) (lf 5234819102)) (node (node (lf 93091568025198314593337364) (lf 6789068429939049660430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1728715) (lf 3490079) (lf 963869282075574312)))) (node (node (node (node (lf 7158066364012550996100) (lf 116554675683368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93696104703966975552176150) (lf 6494001589552452780046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6376054815) (lf 3473717)) (node (node (lf 11678113930) (lf 1135002771931267118) (lf 11678113930) (lf 11678113930)) (node (lf 8412634141899923931268) (lf 7674593222366639472676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66527500509225) (lf 3244397)) (node (node (lf 1466531) (lf 117654187327566) (lf 1466531) (lf 1466531)) (lf 8707854109071898083468) (lf 1108019665060905138) (lf 918844288233209928)) (node (node (lf 1062946280693907596) (lf 1044931879700856880) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 9076798002144061472918) (lf 136905641238713) (lf 1116988373152940062))) (node (node (node (lf 13221798021) (lf 7896026213243641315372) (lf 13221798021) (lf 13221798021)) (node (lf 3825655861) (lf 7674728318260832927758) (lf 3825655861) (lf 3825655861)) (lf 1925349) (lf 3162439)) (node (node (lf 945853788350218387) (lf 9298122882434240004148) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 48933166964805) (lf 7969822192339821985828) (lf 48933166964805) (lf 48933166964805)) (lf 16040943787) (lf 3473789)) (node (node (lf 88859811120682653817520134) (lf 891820486613844036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12396644407632502292552) (lf 139104933028021) (lf 136347495546947)) (node (node (lf 96218744414351) (lf 1044953869933412440) (lf 96218744414351) (lf 96218744414351)) (lf 8120901717) (lf 139104597410012) (lf 963880277192015902))) (node (node (node (lf 13356032135) (lf 9298122878036193493036) (lf 13356032135) (lf 13356032135)) (node (lf 516147) (lf 7969732111551181389844) (lf 516147) (lf 516147)) (lf 7852564549) (lf 3244369)) (node (node (lf 47832447049751) (lf 954863183003811894) (lf 47832447049751) (lf 47832447049751)) (node (lf 119311039013001) (lf 8707836070477622345764) (lf 119311039013001) (lf 119311039013001)) (lf 139104127393965) (lf 138546787147806)) (node (node (lf 57727649128485) (lf 1062927586512699406) (lf 57727649128485) (lf 57727649128485)) (lf 102762974726248130400632852) (lf 13798705064518622167126) (lf 1135024762163740739)) (node (node (lf 3691421747) (lf 7969732107153134878732) (lf 3691421747) (lf 3691421747)) (lf 761939) (lf 3408145) (lf 117654187327518))) (node (node (node (lf 11610988683) (lf 9150485876150976970798) (lf 11610988683) (lf 11610988683)) (node (lf 581699) (lf 6789149499130388987926) (lf 581699) (lf 581699)) (lf 7449927751) (lf 3539291)) (node (node (lf 1220749) (lf 1135017065582428232) (lf 1220749) (lf 1220749)) (node (lf 44535388872717) (lf 9002983982254581809200) (lf 44535388872717) (lf 44535388872717)) (lf 16040730801) (lf 963877534318641198)) (node (node (lf 59926403964941) (lf 747687707224096804) (lf 59926403964941) (lf 59926403964941)) (lf 65426915254295) (lf 2039929) (lf 136347495235614)) (node (node (lf 101716973625493) (lf 6789077437138304417806) (lf 101716973625493) (lf 101716973625493)) (lf 6510321741) (lf 3162407) (lf 918834384642424872))))) (node (node (node (node (node (lf 1106053) (lf 109956397858856) (lf 1106053) (lf 1106053)) (node (lf 1098979476296319140) (lf 6493992582353198022670) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14832804045) (lf 3375405)) (node (node (lf 13758734477) (lf 963865983540903982) (lf 13758734477) (lf 13758734477)) (node (lf 1663171) (lf 9002803823975835500566) (lf 1663171) (lf 1663171)) (lf 16040927463) (lf 3473761)) (node (node (lf 10551960965571011592206) (lf 7896161338824648720460) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100344827939107644646129676) (lf 8560262128882793775160) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 130857723298000) (lf 1135002771931029550)) (node (node (lf 90673421238059478307651596) (lf 1044925282631090212) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 103367511405016791359471638) (lf 8121131097) (lf 963864884028997662))) (node (node (node (lf 4630683653) (lf 136347495694376) (lf 4630683653) (lf 4630683653)) (node (lf 101717107859607) (lf 7305703364793423233038) (lf 101717107859607) (lf 101717107859607)) (lf 6510321745) (lf 3473719)) (node (node (lf 5436219405) (lf 900818886755680308) (lf 5436219405) (lf 5436219405)) (node (lf 98531217821735768226848834) (lf 7231916400593078714404) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 13282196222757233557544) (lf 3252619)) (node (node (lf 99517413499013) (lf 963886874932985940) (lf 99517413499013) (lf 99517413499013)) (lf 100949364644900102929465414) (lf 66528305913909) (lf 112155421147203)) (node (node (lf 61026184060971) (lf 1044936277747367992) (lf 61026184060971) (lf 61026184060971)) (lf 5973401685) (lf 1121531563521802424) (lf 963869282075574302))) (node (node (node (lf 4764917767) (lf 9150503889449974857772) (lf 4764917767) (lf 4764917767)) (node (lf 3825639465) (lf 8560226076996030562318) (lf 3825639465) (lf 3825639465)) (lf 1990891) (lf 3342663)) (node (node (lf 5704687637) (lf 7822338321638029361206) (lf 5704687637) (lf 5704687637)) (node (lf 48933703852101) (lf 7969876235535350530084) (lf 48933703852101) (lf 48933703852101)) (lf 16980484331) (lf 95662008287262)) (node (node (lf 1035927981531652258) (lf 972854494453497868) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14430150867) (lf 139104664461493) (lf 963886881576763476)) (node (node (lf 1071953480082833550) (lf 1062977064535949416) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 103972048137830297584173128) (lf 16510730462) (lf 1117004865827602462))) (node (node (node (lf 13422895238) (lf 7896017207143898185774) (lf 13422895238) (lf 13422895238)) (node (lf 1466539) (lf 8560117993903508357140) (lf 1466539) (lf 1466539)) (lf 15638241445) (lf 3490133)) (node (node (lf 117659959222406) (lf 1116992771199860790) (lf 117659959222406) (lf 117659959222406)) (node (lf 8560226109437932765320) (lf 7969786164642314584102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1958123) (lf 6442999848)) (node (node (lf 1400875) (lf 1098959682066612244) (lf 1400875) (lf 1400875)) (lf 134704470204565) (lf 16712130791) (lf 138551552344160)) (node (node (lf 16308953267) (lf 9076536751577721241612) (lf 16308953267) (lf 16308953267)) (lf 679963) (lf 3375385) (lf 1135043453861691422)))) (node (node (node (node (lf 1138823) (lf 963882476215304232) (lf 1138823) (lf 1138823)) (node (lf 1499191) (lf 7674584203072756809742) (lf 1499191) (lf 1499191)) (lf 1810637) (lf 3359023)) (node (node (lf 3154370575) (lf 954858784957300782) (lf 3154370575) (lf 3154370575)) (node (lf 97926090784102505085681668) (lf 7969930271034297679894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577847527) (lf 3342691)) (node (node (lf 303139) (lf 963882476886474828) (lf 303139) (lf 303139)) (node (lf 130306155323533) (lf 9076689904751377694788) (lf 130306155323533) (lf 130306155323533)) (lf 129757943038128) (lf 1135014320561684532)) (node (node (lf 130303739125925) (lf 891803994811842598) (lf 130303739125925) (lf 130303739125925)) (lf 135804250415255) (lf 8120901689) (lf 810743593928343582))) (node (node (node (lf 11074084997) (lf 783720899605282860) (lf 11074084997) (lf 11074084997)) (node (lf 135801968320663) (lf 8707655914397899292686) (lf 135801968320663) (lf 135801968320663)) (lf 876645) (lf 3506491)) (node (node (lf 149538950479886) (lf 9298077846437966217268) (lf 149538950479886) (lf 149538950479886)) (node (lf 118210990497927) (lf 8560081973902582349860) (lf 118210990497927) (lf 118210990497927)) (lf 15638241481) (lf 3449251)) (node (node (lf 1026915284114751620) (lf 1117010363385905238) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1712209) (lf 136905641320661) (lf 112156629106755)) (node (node (lf 61026049777679) (lf 972885280779075652) (lf 61026049777679) (lf 61026049777679)) (lf 66526426882121) (lf 2072701) (lf 918834384642424862))) (node (node (node (lf 11208302727) (lf 1116987273641574444) (lf 11208302727) (lf 11208302727)) (node (lf 12416639157) (lf 6051207677487115059220) (lf 12416639157) (lf 12416639157)) (lf 8929278100447367282850) (lf 3490125)) (node (node (lf 14295408773) (lf 9298077847537477845046) (lf 14295408773) (lf 14295408773)) (node (lf 110514274869385) (lf 8560181053094384680996) (lf 110514274869385) (lf 110514274869385)) (lf 16980484325) (lf 112155286855710)) (node (node (lf 26940786663461) (lf 738668413341433870) (lf 26940786663461) (lf 26940786663461)) (lf 1744981) (lf 9298276040563618513076) (lf 1117009268907638868)) (node (node (lf 3288719401) (lf 6051207673089068548108) (lf 3288719401) (lf 3288719401)) (lf 136903762026697) (lf 3219847) (lf 6443089950))) (node (node (node (lf 13624254603) (lf 7527091332868290822190) (lf 13624254603) (lf 13624254603)) (node (lf 8389107757) (lf 7231862349700968775702) (lf 8389107757) (lf 8389107757)) (lf 16443547845) (lf 3539287)) (node (node (lf 5973155863) (lf 109957605867592) (lf 5973155863) (lf 5973155863)) (node (lf 1663051) (lf 8560118003799113007142) (lf 1663051) (lf 1663051)) (lf 1958063) (lf 900827139401121836)) (node (node (lf 11745468587) (lf 882787999464062998) (lf 11745468587) (lf 11745468587)) (lf 9002984002601856041108) (lf 16577880279) (lf 98959536488478)) (node (node (lf 29140480991253) (lf 9002983962463372509196) (lf 29140480991253) (lf 29140480991253)) (lf 1810635) (lf 3408159) (lf 963865983540641832)))) (node (node (node (node (lf 1204363) (lf 136347495546920) (lf 1204363) (lf 1204363)) (node (lf 65424633159703) (lf 8781388847497343172622) (lf 65424633159703) (lf 65424633159703)) (lf 6510338127) (lf 3375413)) (node (node (lf 95667109314694) (lf 9150548926545760272430) (lf 95667109314694) (lf 95667109314694)) (node (lf 125907840344261) (lf 6789149506826970382372) (lf 125907840344261) (lf 125907840344261)) (lf 16577781927) (lf 3309929)) (node (node (lf 1351843) (lf 9298276018015710412876) (lf 1351843) (lf 1351843)) (lf 8707800064226900869260) (lf 16443662515) (lf 1116992771199623222)) (node (node (lf 130303739076749) (lf 1062940780652232742) (lf 130303739076749) (lf 130303739076749)) (lf 8191327264458147414166) (lf 136905775456441) (lf 954858784151683102))) (node (node (node (lf 13221601413) (lf 810742497369554988) (lf 13221601413) (lf 13221601413)) (node (lf 1107986675685179542) (lf 7969822180245194080270) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 942115) (lf 3195205)) (node (node (lf 12013707411) (lf 954862083492184116) (lf 12013707411) (lf 12013707411)) (node (lf 1035945575395639430) (lf 7231952429390097743908) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040960235) (lf 3391869)) (node (node (lf 30239724216359) (lf 792711602964226062) (lf 30239724216359) (lf 30239724216359)) (lf 6510223439) (lf 134706483601589) (lf 117653516173379)) (node (node (lf 91277957943850287122169870) (lf 1044943974328762438) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 66526963769429) (lf 16980541676) (lf 100062001020958))) (node (node (node (lf 13355835527) (lf 9150539918246993887276) (lf 13355835527) (lf 13355835527)) (node (lf 136351858475188) (lf 7231862348601457147924) (lf 136351858475188) (lf 136351858475188)) (lf 7047258181) (lf 3539279)) (node (node (lf 3691241495) (lf 1116992771199713334) (lf 3691241495) (lf 3691241495)) (node (lf 114912455598217) (lf 9002947946860493013028) (lf 114912455598217) (lf 114912455598217)) (lf 16980484269) (lf 6442999838)) (node (node (lf 57727649128487) (lf 936826796946096142) (lf 57727649128487) (lf 57727649128487)) (lf 51132995510293) (lf 9298276040562678857908) (lf 117660831187030)) (node (node (lf 1450159) (lf 7231862344203410636812) (lf 1450159) (lf 1450159)) (lf 136354006221000) (lf 3514795) (lf 116554675683358))) (node (node (node (lf 1155085) (lf 9150404811357684154414) (lf 1155085) (lf 1155085)) (node (lf 1515697) (lf 8560027923010472411158) (lf 1515697) (lf 1515697)) (lf 7449944167) (lf 3391835)) (node (node (lf 153937533927446) (lf 9150539933640156676168) (lf 153937533927446) (lf 153937533927446)) (node (lf 1053954476615417994) (lf 8560118009296671146032) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040960177) (lf 900827139535339566)) (node (node (lf 15772016811) (lf 1044917586049695766) (lf 15772016811) (lf 15772016811)) (lf 48934106587207) (lf 16577650871) (lf 116553870016542)) (node (node (lf 101716973740197) (lf 6051207674188580175886) (lf 101716973740197) (lf 101716973740197)) (lf 122060556353738) (lf 3522847) (lf 98962489376808)))) (node (node (node (node (lf 1089541) (lf 1117009263874179112) (lf 1089541) (lf 1089541)) (node (lf 93696104730989123407757334) (lf 6789149494732342476814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6375989279) (lf 3506485)) (node (node (lf 11678113926) (lf 9298276001523035996206) (lf 11678113926) (lf 11678113926)) (node (lf 8412670170696942895236) (lf 7969741127546529169444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282196222757368004680) (lf 3162479)) (node (node (lf 1351717) (lf 1117010363385823310) (lf 1351717) (lf 1351717)) (lf 61028331806791) (lf 2007157) (lf 109964249645128)) (node (node (lf 1062946280693858444) (lf 1062946278210371632) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1777753) (lf 136905641107641) (lf 1135002771930857502))) (node (node (node (lf 1105927) (lf 819749696624312364) (lf 1105927) (lf 1105927)) (node (lf 66524279136309) (lf 7674737325460087685134) (lf 66524279136309) (lf 66524279136309)) (lf 1990885) (lf 3211591)) (node (node (lf 1220629) (lf 1116991671688233012) (lf 1220629) (lf 1220629)) (node (lf 57729259987013) (lf 8560118002699601379364) (lf 57729259987013) (lf 57729259987013)) (lf 1071986469458493610) (lf 3383707)) (node (node (lf 88859811120685952352403462) (lf 639588122027474956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14027432137) (lf 136905641205973) (lf 136352529055822)) (node (node (lf 131403384938639) (lf 1062968268442927192) (lf 131403384938639) (lf 131403384938639)) (lf 66526963769417) (lf 16510730462) (lf 109957605818398))) (node (node (node (lf 7305658333200028598407) (lf 1116987273641721900) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516139) (lf 8560027921910960783380) (lf 516139) (lf 516139)) (lf 6778560549) (lf 3375445)) (node (node (lf 100065692762246) (lf 9298113876334496874550) (lf 100065692762246) (lf 100065692762246)) (node (lf 128107132035209) (lf 8707908128071660404772) (lf 128107132035209) (lf 128107132035209)) (lf 9298226494919463764140) (lf 107214061027368)) (node (node (lf 57728185999397) (lf 1098956383531728910) (lf 57728185999397) (lf 57728185999397)) (lf 102762974726246480931749908) (lf 113038991888536552793096246) (lf 1135024766928781398)) (node (node (lf 12282405043) (lf 8560027917512914272268) (lf 12282405043) (lf 12282405043)) (lf 761931) (lf 3440913) (lf 1117010363385823262))) (node (node (node (lf 13758472331) (lf 918829987938271278) (lf 13758472331) (lf 13758472331)) (node (lf 614467) (lf 7674593214670058078230) (lf 614467) (lf 614467)) (lf 7449927719) (lf 3318163)) (node (node (lf 1810581) (lf 963882476215320652) (lf 1810581) (lf 1810581)) (node (lf 59928820162573) (lf 7305793459875714990136) (lf 59928820162573) (lf 59928820162573)) (lf 15906709713) (lf 95668451147822)) (node (node (lf 59926403915789) (lf 792723703497883684) (lf 59926403915789) (lf 59926403915789)) (lf 65426780905495) (lf 8121147497) (lf 138546786926622)) (node (node (lf 134702591025317) (lf 7674521152677973508110) (lf 134702591025317) (lf 134702591025317)) (lf 8389402717) (lf 3309863) (lf 100060793061416))))))
set_option maxRecDepth 524288 in
private def p19386 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114422b8b9697db0d845f64c1d80960184004809a8d33019c23c869909412e6e08881ab17352f2e15586450cfe1a5c2504b9180620b645c84357809a0d5a5d2cbcb093d19b64c1835781ca002c0304351891e12dc22742a9804e09f434986910d661ac431b863d05220a4c15582a906ae0d4420d82f107d219b41c24b9982b2160c5d28b4b9732128a117c119045e2d2a60dc983009a018400580e096bf01345af4b25964a018260cc58d176d305e08c8229092e051a0a5c1190295198635c866097df16545f74bd384f6115c5e94bf984fa2fe2609c49704522f0a603c27b0525300e088813c9803044423d8c02829b016408c822f02992ffe2c584a497f7162c0334669823219a25fcc37b055519b633686af0cf119a6113866897e716340334bef8a2a11bc5fc414b892e052a5f1c19104d10ace142898300a20aca033c98300ce2f5e15c806895ab01a44c146a18d4e1a82569c049180118a6562803100c517fe35f862904c9019e03385ff00a2260a2ffc067007e2b4c5658ad5130601340278a73153a2f5c13b85fe97af12142be85a10b2e16745688ad915ae0dec5f78513042e2fea2ffc04f153a012c5078aab035200fc0268a73090a044413e8bc115a20dec155863f0c8a1acc33f86370bfe04fc107821704ae2b642448465158a03b452d820115ae0e7401280fd13b52e5e5ff8b9715892b564c18abb009a29cc5e08c16860311f41928b9e812f084c5fa406795a6260c60c898315a62b2c13e8c131782019c0308ad105b6002c00f802d00562b1452d89db06aa2f8c5f98bd7153a0124242809705562aac31f86b30c6e0a3c180850115a92f8e4c18ad300c200b452d8bc115a203b45394097890a01240888009001600ac4ed80a1141e025c06f8c070342083c5f1864498330a1424582d505650dce1b283d886df0dbc1f68372982f03bc5684c1581da303a5ebc37506f22f5c072429f85060a7a609cabb00d20b84608cad101e2303a600cbf5174a083c6008ad897c72f8c09f4c0f94b630360168060981700ac030446585b61192601c21302792fee3228bfb0abd2ffe1b1836517fe2b121c7c38f1805302610083650aa52e960888ba4898b12d42624c0784fa0aac1ba8b5e980b2f8c3224c038456038a600c38f01c92ffe22e8ad697fb15842274bfb8cfe1aaa232c46509652fe61b382010aa52e962418ba4829708a40a54bf782ee09a25fac111090a04f25f9c48d16c52fc608c814a97df09f4240837905552f9e5f38bed8b0a2b5a5f5c0db05552fa6599863e97cf001c008836517cb08040694be38cfe17fa5f0cbdd0c890c4e1f9831297bf15fc56c4bdd8cfe1a5c24f4bdb832a0c440444bd997261a425ebc22b15b10e7613d845d06a60a4a1cdc39b07e20e725eac51508de113a5e9c35505250d862378361172d1856141861497a312041bf82aa979f125402882b4979b118c2ce84b2978b04445e24bcb886215725e4c00b000e037a5e3c00701c12f1623d804502792f0e28a85950af50ac614282b097830b84034466980ba19a25dfc3eb0b85039e0158061001e0222071c0e70022038a5dec56b0b812eee08b80350255155e04880930ed915462ab843f0aa12ee635e860b8d4a182a5dbc47909452ed60b481b6976714542a74225844a09a25d8c0b501c12ebe05a80d2975b01ac04b4bab80d602220a6c49702991896357862486930d2428e4ba980d602625d3c11b02e200725d2c21502792e8e009844e974312145cfc27d05512e7608c8493089d2e6e250813b1733027c348465997261962331c6af0cc52e5e14182d900620a7a5cac27b05210a9e13e82a697271ac431e4123821e048a5c8c04d00c52e3e13d845705920a425c6c3bd10392e2e22b82cb09452e260b78071012d15262a485b8970f0ce40564b85880e0a5418a4b83884215dc2e14b818b8208a40e34b7f81f609cc06b810896fb03ec13a809502152dee258833f0a1d2de62a28533089d2dde0b781d303892dd620e80fb01b2041c5b9c3850ba617c25b8c40d0b752dbe2dc85bb0a2a11a42274b6d83ae14225b5c117005e11c40ff813080d301a4003806696d3005c00880988b9f00142e785cc897712ec17b4b678ac2170c1f8851c96cb1a142f4c6af0bd12d8e08c822702952d861b283d496bf038400b809896bb079c1344b5b83be08ca5acc03b01a51a7e358869e96af19fc31d46738d4619ca5aac28505652d1e20c841f109917b65a385ec96a70ca45a8c5d50be52d3e04c801701bd2d3621085c49697125c0a540b98172037a5a4c0b501bd19463288b478d7e1a025a2c0cf019200725a1c16f03892d06203836a967f125415bc285056d2cf61428499056d2cee08c849902992ce61a38370966f1afc328469d8d4e1a7259ac5150a991b0635386c096671acc31b46698932052a32ac6bf0cd117562ea86548c131ae430445d38ba619b2598c63b0cfe17ea338c6370d6619c2597c6370d661a4a596c16f03852cae08d811d04d12ca60b7819c964f13742de4b25801202622f1c5d50bc202b22ebc5d70bc5186635c861896470a1c14483f696430d141c24b1f83ee2c6a58ec1df163705bc134461588de0a7a04fc6b10bf9027604e800f013d17662ec86148c231a94308460f8d7e183a58cc0b500391ade35c86b6962f012c04c4b158d7e17b22fac68b0be9) (ReplayFast.packedGroup 6 0xae403386291426282c23d845718162724569c4e50d152b4624882b695971a4c599868b18162722314c06900a20b4c0338629158b302c49cc0a313b918a603482b900ce18a449c4abb81da2732314c051181a01446058a7508f6115c0518629139924e603482cf1272019a555cc0b14e92a760ca8ac094eb028c4ef493980a2302c49c4a7381de29da52dc58f1549283e15c82d914ea164421649838082260a4edc2f905f602240ca8adc9307300c04f8691085924ee4ec89d113ae18ec22b8b930d22306209ec4570b2204f249cc0a313ad1ace3598a5501da2af2361ca5701da2b1a24dcabf13aa126c55b40cb819602f2345c0250d15117622e8c068d7f036c155467d94e20c8433e46b9955a03b4529437d955a0df455a46b381d603bc52e46b1835e1e52357c47b090a2b3a355c0ef159917f601885fc8cfb29a40208a7114ee29ac0ab867c8cf719ec55f8a9702ae2a92253c02508f21a2c5f482aa8937009434584790935129602781ba885b129c21684a48d53273c1bd89dc8c2b0d9c30a407585ea01d2353c2fd17291a9605280a313a51a8e597868e8d3311e45cf468f88ae128225dc451180a12ea345c2fd171d0086010835505fa0a3a33ec485035219f42284689845e286a33fc321063e285a33ec647183e04ea33dc161155e0554550416182b2058454a41bb8376122e2498148856b122c15a438d88f60e3233cc053169d19de02580608c670a0c5ea45b38b3e302204bc049012d041607d8104821703ec08541258b5a16ca087c10f02490a3e13d828e821b03ec086410981f60422083c0fb020d04fe088813e855709f4155413b822204ea2e6c2cb0b9917de31985f68bd718cc2f545e58c661792333c68b0d11193e34586668c631a2c32740058c620012322c67f0c891936352864c8c0b1a9430245e18d4a178230dc6af0c35180e35786028c5b1ae431645d18d721742325c6b90c9518be35f862e8c431afc31046758d461b0a336c6a30d511976353865c88731a3c21c43e98cfa0fa2334c67907d118f633d83e88c5f19d41f4462d8cee0fa2132c62f04c918ae31682648ba318ac13240058ba2001231dc48500920c845cf430180860c0231bc04d181512ee0248bf488a301245d04287850e12ea206c41f16f90bde02c8b6282f3046c0bc4149823205220a3c119028d04ce14382f6822f045c0994131822e04c2096c117025904be08b812e828b04640a242a185060a8215ac285056907a608e81e88257045c095429d85060a72117c059045d0ace02e8b3a85271034593407980860124502406780ce2b2c03c898308a20134021863a80cf260c03382931306114402686370cd22aec15982d3182118ee5928a0e8c6f114454e898315aa0b3c56282d315a20ae40268c0f00ce115c23d86298b9a13965ee863a852718a4568829317bd10be21784e48c53114403385910b02162455d8ad915ae0e4c24a822b178518061a78be4827b11ec0888b4b027911464c18451009e180456886370c5201e231bc9830c022b44228804f14e6011c565862989320b4c5aa4601930611440278c1514e511465398a9d08a22b440768a5b008a01e44c1802d00a20182228c983008a11422fec05100c50ace24c82b28b9b009c5e9445180f20b4c034438d82ae2e6a1b0c49116a90a4e1698285071a2f3a03cc07900ce308c1498abb00ce01e41b0838f17bd0d8603c80671596260c53985cd14b603b45688bed14e6173452d80eb15760d84228449b97d22e7a1b0ca730b9a296c0768ad106c203ac55d807900ce260c24d8a9d18422f7a2e6c07917f62b4403c8bf313062aec016806717ce018224dcacb00ce055c23c827d0d3218c43008bf501b62f2a149cbf300f3260c033849b00f20a4c539804d00d210de030803105c50a4e0338acb00f22b44162847904fa260c24d837b01da03bc1558a5b15761914016867f00d2018434b82e30022127c22a8ad706ce2f9203cc98317ae0a4c2288983086e29cc1b080790222019c565847904fa055c5db86910d6217f431e813b055606a41ba8b5f141d10de149836100f2019c565843702ae114613b8aaa886f044423c827d176e1a4435885fd0c7a2fac09e42a9809a0182149c29305722b52149c06700f22aec0ac8361073e2b2c23c8983127624e42288b99176e296c34880eb0d6229cc15485fd009a2b4c562800b05b2018a03cc0671596260c54e804f00f20ae415f862880f32a7403c898314b60a4601680c3809e018203cc983153a019c565847900f2308456c80c30c8a19fc34b86ab05222b441bc8ba48523019c1b0849e8187260c6108ad9009e019c565847904fa0aac5e8837514e6089c33640799306013c55d80eb14e608bc55d80f115a20d840758a731306013c0338acb08f209f456c8c251722302c0308ac513b6007c60d83750556309c31f864504821acc33f86370b9a1aac14982910abe030c21b807900090d864c1806708aa115c56b83611589309e0338acb08f209f44c18bb70d261a4435986b10c6e18f4155837507aa0f5c1a782d9158a009c1494c25957603c456880eb14e6260c03483cd1835308e2c58ad097db0afc5f68ac49843013c0a54c1f8c621802600c15918012e5e17a83188447088c134445188a2260c033847902b2128c34886b10bfa3004539804d016a2b4a228c98300ce)) (q (ReplayFast.packedGroup 6 0x12f4020c06d02f1008603482b900ce00840208a05140e06545068079090a029c4e4863713ee025c50882e105b2284c50581570d1e1a4404f8b930d7e2f1204bc0410042281c03380a7139218dc4fb8a0500d20654506848500f20ae41bd82ab0c82191c3608c1f05f6284c04b8a0908a2073c09f820f042e286c2448bc3085228642c385ca88a3300c06b8778812f055404b42fb80d20ae40208a0500ce00840ca8a0d090a01e450380a7139218dc4fb837b05562e4c348815717fd065650382b905aa01441678a13141611ec0ab8acb0d1d01060108067032a019c052806900820b84033802105f62ab453584510d49114e07e8a528083019c052806905720104033863b17261a4431f8b33090a0a8c0108aaf05f619f43528451155a0b645538457153615f407e8a53004e1abc6034451873e0e7607e86b885f718dc3524195814a2a52020c067004201040528aa88083014460586a4804301a40108041140a0654506807905f628441708a130b1a24ea17dc069032a283424282b900ce163c50482fb05b6282c22889f706f60aac31f8b3301da27cc01680fd00c22724008839c85f7162c509419585a60b540288a111426160459f8a1a808301a4033819505c21aac034819505b60b5417080210572019c0208acd158e18ec31f80a313ba00ac605800f13b60bec07e8a5c85f72ccc354404180d20b6c15c806708a60c8431d86410cba028c25d80410a020f0c19e82fb01fa2782020c4850c76191c60f80a30082190432e83210a0210a419e82fb14c203b453c40418082013431b82a900160394107813f035e1b0a25dc9d70c6e29bc07e80ed14ad114e03482d500ce028c4ec863701fa29c40768a58832b008422981951542163413b8a96832b019c2be8069057218ec31f8b330c0212ec56d82d91592028c4ef8a7315be065407382f901fa297c01386af051d12ee033827709751abe1a783d489770ae425d863b0c8e307c31f8b3300860c843578c01157a0b6424d8ab70d662e3c01380fd14a91ace17c82fb153a039a357c58d14d912ee0218321009a18dc154800b0062039410784bb02b2126c11580a30afe279a300c06900ce0a8c1cf82e300620aa42c58ac088a7019c034802108a6180456782d315b5180630082d30b1a283a046c08d027d180656680511589114e033858b159e0144555402180d20ae4033845305c20b5416d8021140a28445068a0b00f2121422889f706f60aac31f8b3301da27cc0168061002203bc504839d01fa27221cec02505fa0e7414786011431114631b82a91392007c01682fd13e60d5414786351726114427d867e804301a422982e100ce0084355ca9f0d5629a405189d101da03f452846ab8c6e2b52010c06908a60b8415c80670d5618ec31f8b330d5e008405189dd0056302c00789db01fa2974354c0270a022e5422d8adc8043019c03482b905c21abc31d86430ce6121449c80a3004200b4030801101fa273c35480ef13aa10a41e3834f06a6034c10089e48043019c03482b90c7618fc59986430ce61abc1708321090a24e4051802113060dec07686b308520f1c1a98a630b3a247a4c1ca4f004e0d5414782f905f6039c0ca8a7880432aec01049398c8e307c020804d0c6e0aa400580e5041e04fc0d780a30d8713ec4f14021939e008452746af80d2019c16d82e10146275c31b8a6f01fa1b0a355c06908a60b5417086af0c6e29c43558a0e8d5f01a422982d500ce18a605189d888a701a415c80670c52114c49c8a051426284450686af05b201e4505845709ca1a2c4e48637093e27dc348809f180224ee13b8a089273114c31480690572019c49c893b04fa0c840218a9902221abc31d863f0c8e028c60f89831592277c31b8a7701fa297c01380b30b9e023409f821304ee2afa539c2fb08b62e540138a7293070c840218a990c762e4c3488647183e1abc55c8637130609dc5514ab98642010c54c863b17261a4405186af1536275a54ccaa1153211e422b8be1173d2a8e55b8a9b88ae127a49dc2b9159e2a6c561847b1276283e13b8ab892730ae401882d9153e2b6c56686af0c762e4c0308691001e283c56e8bdb1271260e020893b180229ba49dc45702b2128c349869116662b5c345804d181624ea229c62900d20ae4033839f05c600c42298a05142628343578079055227dc1bd82ab0c8e2e4c60f86911802283c5048a1500c200444c184f70cfd260e506837b0556190c339806701da27cc48f8429078e0d3c5ac82510f9a035c469445380d218a41cf82e30572019c2298aa115360c840218479173e2e4c3488a0f1546028c4e881950622039a229c0690c520e7c171803100ce1abc4c1845300c20134560ca770146277c0768a7381fa297a229c03100d201840078011009a0ae403380a315b2114c0768a730c760dec3218b930ce61a441e3834f141e2b045ac80fd0402279422a849e94e7276407e8a5888a729c4539863b08a62f8256cc42900cd2b065308bdb139929ce4e78bdb14f1260e3148069073e0b8c0188983157e01840268a72930701a4314839f05c600c4030804d001e1abc15c806713062ae431d8b930d22028c4ea8bdb1582283e229849e93071abc15c815915ae1a44507821313052b5e020809f1726300431d8a708c53019c0288629140a302c56ac0a313a118a603482cf00a2) (ReplayFast.packedGroup 6 0x1eda5c8c207041200e40974b6783c614c45b34b8f8a8216925c5cb1b1656078c2274b87826e28724f1c40d04ea278a5bec40f02052b76277850c85d715d456e42b7964e001c01882b705d501560e1805503892dce17982f502f105de595817704d12d8e46a80910f6d2d66422884d15b220ba5aac05705d1015602a8bf0963f12c428649cd813a05bc58f89cd175111d606e810485330a642a5847496a3226c04787e2969f10fc21d857a96971fc440a840d0ef52cfe491833312252cf659e888901221e6a59dc89b1676248a59ec08f01261f3a2abc55710292cee20687e2966300c41544b2f806e0a82593c2ed05c6014415b4b21809e051258fc16f163e066258ec091083e042a117c22f03352c66068810295bf103c043810303fa067a56ec571089d2b660498333015d2b5e03d830586660c120c3c4c3030d2b5620e810a959f021c0ce4acd811e035c0824acb81ba10740844ac981a2021c0814ac5879e03445624ac7852e11d2562c29506dd061e03d81868c6318c43064ac383aa04a40b7819a816301ec0584abb89d213b42274399881e0e62350c2750d412a862058aba894f0b0c253413d859604f252fc54314bd295e20a8aa08cff107452b458d82b219fa1f7c04707dd014e02980e08047008c2c64437804e10da0b0c15f02c104ee024813a825b11c4096445d804e1172143c491050d276e13789da9583119c098419788da065a54bc1fb152d085e237821685c300f41704abd882216e21a8c5c506a2170a55dc49908da04c455cc0cf0205297e0ef80d114bd0a7e207829e956f2dcc0844aab82161a4c0574aa3883a03640844aa187422c8254ec53d0b6d1b0e0e181c500d61b0a54dc4ef0b8109762b38bfc842308440d84197806a065c08b421f88d2297210ec21f04ba087254cc41f16a6041a54bc0b70a2d085e01d8216827b056409e495192a2254c0ab895a94f325440a7894e94ef036406d87b894eb0f141e183b311f1279e59989e694e3117c0148a7094e700545d14a71972a2cc409149e788ae2e5224cc0350931064e01c8192893311b40cb812e8327064c4f3405d80ba1262537c59f0b7129b62ff868094d31a042154a638ad20e52530c79901261f3252fc2510411080e01c8202871b01241c64a5d896e2e7252cc283050a0ba204bc2c9012d211e2e4884694af0364083454988121522096c1ff0259295626484d1089d2946235846906d1293e20885b90b7614b43464a1b868e0f241b5420384062842346c4cf098e113a29ac5350a8e113a058c1d1016117962f2868c8733040c30a81ba853f11bc30a829f04b70214081418987ea0fcc1cc41858312096c0c24a19881614ec2dc4a17868a0e9c1ae406f80de0fda357c4050d5e276a509c4110b7528462388116941f15a4506c4210b85282e27785c4940b15642e149f78c9a17ca4f9c1dd0219051e24b81468c37186c0f949e788da04ba2ecc1b70bb20caa4f2c5ff0c0e060a4f1c9dd036d2786236812c93bf15ac2e146238ba2188c10c49dd8bea184a327c1370361187e096847108da16f21f3c1f50c2e187c2ff864f07ce0d724edc4c3080a04924ecc4ef17790c1617883048997134c265844e93af0fcc18c410d84e6107406e855b021a086c4e8c6250be1273e2498146939b13bc0e180550389260e0cc893b88da04c249cc2f106551b0e02a801c8d832d4419546bf892a0ac235cc20b04ce066a2ecc5d90cad1ace238812c826704cc1fb46af8d7a193418246ab807204aa354c5d506511a9e233812c8d4704b4095843b000e0522350c07b011e07340858b870d2717842f9468f88ce126a344c053163104ee242813a897b12f4134436180ae0d8222ec35908b9039602a80e48cff11ec2c88b8a8cfb00d409746018072180228bc51703d10e460a48b1d17e10a1e1c882b680df01bc143465d82f209a225ec4bd02f119060ef82688c7707fc098462980d6015404c461580761852300c4670b1f07f4098458d88be1a9a25fc2f3097d160e0ef82348977014c5d444998932052224dc02f025d122e2388130886f0d54603442f805619da1f7c37b05820aaa1b3cbd905550c765f8814902622c74097431788e604c2180c2dd00d10b86239812e845f07dc13441bf805e04aa0ddc31707de0c72072c1bf0915025e351868a80430084027809701ca2cf450640e5812e008402780690572019c030800b003e00c4015802d141627244f982fd014e281c0dd8a170cfe11f40728a1305c228441aa828f0c6a2e4c153819506f21a244fb40e588fa115c345863516662e4c3498b9f093e011c4fb822f01ca286c1138583141106560238bf8812f008402780690572019c04b82e105aa123416d81490342302c05186a5181a01844ec89d713ba06544e6801f064211f418083550c7e190459986a1085e301a04bc021009e019c6058a75086e00840278c0b1842025c0218067064201a415c8479173e2e4c34880a300c2279c01889d708ae0d9a228c4b9008110de04b804300ce0c84010804f00d20ae421b82d91816126c05189d713be11e45cf8b930d22115c2c6849e886f008404b82a300d20b8c01880c286cf15fc24f409780d2025c169802100ce013c605862885f7079c1a4417782ee113a04bc021009e01a404b8436842f0d9c1504195809e06ec60589e2812f00840278b3c80f3))) (q (q (ReplayFast.packedGroup 6 0x1532574cb3d00261e244268b470fd609d420685f30be22aac2f086110c4a0cbc5ac8243081e20fc18c81df156f2dcc134417f945e05fc50345319022090c465439997aa0e62121c0d7026e09045f94133886e09e40e48531013a2cf455b87e30ef6093405489551396176c31b802b01862c5409982430f6d2ade21b801304f2072459e89cd02d22ba24e6c789109a2b0c20645318a6209e40e48013086e283c5958b3d156e05a457486d90ef613a42738bbd180a038c3db813713992ba62bf85db01512ade3c48ac317a11bfe25885068d771f945f68b4317f510de28f8013113a20bc1378ab709821bfc03b807b0fe22c6443f888f081e100c0818125017e1aec2f48663142e2254507889b049a10da37fc89d156e11a43cd87030dfe09e40e484f715d213242e08ae505d609cc43a445188a209a2574c013105e227428f887f1316097c5724ab7802620bc55b807700f62c6443f840f020607ec4478403105e01ec43f807704de1e6c28f8889013a2cf420f8ae902fe049435a8b1516fe19fc43a8b8311292ba62078103040609a45b9831b0632253c16b829e956f2adc3cd8b3d15ca02a413985db10ea2c545c1867f11292b963cd8889167a2c74561c69301512ade009845e94cb05a40c04a1b848203ca506c56b046927a613885fe9377093407b498b84de276c5dc81868aff09d458a860f021606dc209857e842317bc2f985d10c2208424afc15f15d1252e4ee81b08dcb11a423185068bf7262c4be815f1329090e5a58b3b026e090c50f44e98a82113c12e84db89d6170225fc4e7097d117e22f81cd039e1faa22fc7f103a220ba21bc88f11360ef407c43ed866602b604980ac8727107455b435186a226721c7c2731555004e604801308222af4509820103f22f8c081435192fe054c4c442318482303a0fec54709b616da0c6c0230be1043e1a28ab68027004c0c6810f03fa125c24985c083fb093c0e9816f17e2015400a8b8a831b004c0e9816f165a070456184ed09d20634539809900322e2a0fbc9bb135a078e15f89b2831b112c5c5413383be08c2087c01303a609e2009cc090026093c60b89cf0b81008e2f480f6802730240ec8255049e008c0878013026621d43db81cf011e09d404e88d504d2254c20f816700a22aac4f1831f144d04ce0b9800f04720634086879b01ae09cc59e81050be217a407b80f3077a0ecc05f888f112a2df42058347084204ca086c1cf026e30440258b3d1439004e12a824f021e076c13381e303f207dc0cd819900ee004c43a87b7039e023c13a8bc50151004e0098015047206340c7879b09a62cf41a8810d084222520c7c1cf026e304457585850b0e2ba45e08ae6831b226c5a881cf026e30440258a1c821f004c11c87f1104e200c2ab877b04e2035c56685f10bd2189408781db02e604720b1c0bf01a22e3407a411d81e603dc05f839f077a0ecc1e2881d1042202420583470842286c1b685c30ae618ca087c10d0436208405ec5591419008e0b181d91812043c127802304aa02f408e82691712049c59e8a78824f2cf44a9411d981a302c105819f02062c6423483eb0a9a14542e1410f84aa093c01180bd04721ba437287f1104e200c2ab877b04e2035c56685f10bd209a45c4810f129a05cc1278b4901c6082c5be84210b860e3c2b983930a2a18cc227846308d2143c1748340821f302c07b8b19171902f609381ff00c202f40c781cf113609a45c4818d1632223c291895f0142252a05ec1fd03fe049c37488270aae09a45c4818d174e040c58c83ed07d6207405e85c30a460ef41c78a4c804705ec0f5811d04ce07840fb819900fa020c00e87030e2a1ba400fc1cf026e304454a8c0d00d2302c0308a65057227a400f803115c6117c08785fb16ae10dc0118ae705ba2b92608c1cf026e26220c7c269031e267e4d085b1133d25064a9894101462662607c24d11cd2b262058ac892b7253c4aa815f12b527363ee824101b629f24aecbc9055118164af85b112b915fe27085c482c7058c4e68c0882c730241278255126620a44748239113a2d0c0e782710fca2fb406b85f30be2181431281630afe0872604c1d904f1301e04e8a1e980b273c0a385c0980307140e08493009e2fc25c5cac309d213b45c544a38572128a5ffc1db017e082a5fec6210bcd2b0e2698ac297f717cc047861103612fe606b821a97eb0f141dd892a9633102c58c4bf38362098c10c4bed913a1f9456688e896872d0c4744beb8aee171a54ec4d7153912fe26484be89e313c42e34be98a7a2af25f3c4d9033d2f96210857a978b2f142ed4be189ae284a5efcb2316dd2f7658a8b1c96e313545b84b43905204dc44e49cd83aa13bc4e68b4297b70fb41fa831a97af07540b784ef1536015424b8b2c93af0fac4eb4bd5865e02ba0b9c17304d12df60438b7c8c1b04dc50f45e38bc617ca2ebc5d70c192f4e03b8b7c97a32b54206891c82cb12740b24bcf84ea042a110c1b104c608825e5c3b3068a2dd2066c0cd04b52b56047827515a92f1658a8b9e975b2eb4080c007175501be080808700dd2ede02c8148974b0e9c4954ba38806285a5d0c1df09622d9c5de856b171e2e0c27384eb046608d45398b9d003603825cfc7b711aa107c3db8b6302152e6e20f8b7e97330a540dd4ad7880a130c56b417784ce05da5cac8e101b2) (ReplayFast.packedGroup 6 0x26261d9894b81b2064c551461b84e6186c58e494988222f7a291c2730c35146e291851b1181148e2928522897b005c0f284bc9247102c1b5490980962c92274c00909d123d60048007013107a60988011087e07a246eca1f1412054c51c48b796d207a242acaad0b162aba223c273088d1f5e20483688693035c1a440f381e60c3c0824731805a0aa61548a6a8d77083c09f46938816020c55c467d811e2aaa2bcc5790735148e29188b68c571acc4f085b68adb3034016801101a507ee0fd8108805f2eec095802f1285158e2b1856d0995068e0d182188c53031c50b461b8be218942c3460d82d209ac2e845f589b22b3a2c3c1dd047a2fe2092c26d0249026e00b80110135086e11e821a8a37149c49644dd8a360d340f4429389ba0474149457b83ce08ca0f9c1dd03e5155e12b82788a9b094c13c453f85e20ccc19540f581b203d229ec61b0c5514c629c85b489d3001c04d41ef83de060226fc4e1098214221a4c2730c422c5410c8105026a022c0e04263812219fa0f6c26303da060212fc16f1652066c01a8ac08373079c2978348836b06e412f81b48927119c0cf445f80ee0cfc14a84c10375114619f8b9887eb063c1fa8b84862f09cc565403d807a0c5a223c0dd083a086c4e881088733075c13c41f980160044030417d8a7e113a08ec19d033600d4245410181fa05f200fc00f000e0222009c01f023a004c0eb8b7104f213bc54d85c508222af4210820103f2304c0818269038e05d40808098853f2fd447a83bd11f5047608e81d7003d0996048838e823b09e4127827904aa047400f839900262a6c27785c507d61084132829e862b070c0e38175162d0a7e071801f053e01dc58c83d5062a10f65ca843781b6035c3ee4315950e161c541429f81c60a7c3db8b6311c202a4349867e853f0a7c3ee80db076625ac5438a830b0a2f04542429f84e6035c4b5829f18420c521ccc8e70fc6209c491827301ae2e6c20f80910be20a7c1c785e900ee2cfc50d840f017e040a18ac08b038d0a7e054818d8d26041208ec2550472007c0098a9b09de1714595841308420a7c08e8447088615ea08ec18d03a2200c3bd80d716fe0474187c5e90be106363c4883f10b2035c5bf83b303190a7e42f81d1104d099610081f91786040c5fb843b09122db4286830f09bd07161e48347031f0a545a0411b823604640e14163963203440be4133838a18a40e14127840a04cc097410d838a07042498bf080e70ef4493401f803e01cc009841114262af410081f908a2040a066c40f019901b66068c0b0205007e0398013049e09dc22f8c05024e007c0b4806d0fca09d435d406d82d2004c039845f049e095411c826f00da1edc473808f0afe176c2f386070152061c03b88cb1632103c46e8103077a0822036c26f0b5a05a4039824f180a004c22f8255047209c4132810d0aae1dec2bf80fb159a035c2f386070bde17cc0b181870ba2184440881db036e103c13484e1020601b40bc85c50b82111c2218be4821b05a413b8137021a2624606818f1816018428f81031792262c2078a7b01ae1f12132c27116a21f8c4138acd026e252a00fc277049e09540f5885f107e1fac086801e824f117c43a879b01ae027459e812712ba27ea00fc18f03fe007a104c0bf01f1064e2f885e901e905f6099867d040904ce1028471041101ce13c81c900e62cac55e853d142611a42a48b71098e13dc04e8b3d0b8a170421083d502661f5c3f1877b077a093451b41338ab214f4009813317a209d42f985f10bc218443128b5902fa1cc4175853082fb01ec0544133911e226c5e58894821f10741d3810e80e7004c099809d167a01cc3f28193053e05f20c9c77b0f36077c60287b7026e09046034073967a027413c81c9032604cc00980fb00e613dc14f85c503b6077c21080e304ca05a413a86bb062a2f42132c7f110ea035c12089fc848717d41324073967a09e40e481930266004c039816904ea090c35d892503be107c4f18aab040e2e44270832f08ce141a121c27502d203ec59e809d002616b4137817d03b6077c13285f5159a2e7a0bec209172209a421e8179001e3034302407381f62cf404e81c9002622743f888890b5a09bc20f807303b6077c43a827316fe090457285ef147605f42e840738fe2081c1048b9104d200e417080fd01fe10f42338179048601cc18d887e862b17bc2d6826f0ba10a7e103846d1721090e03d84c313e227b44a48159018627aa118c07b098606120fdc5f10bd203ca0c9c133002620bc3c4808f04f2072442689cd081a01dc2f985f115d2184431282750fd6090c41f81df040e08240c982788267147c21b813308d209e459581c909ee140c04e8b3d0b8a17041f583f30826108428a829f02d207ec3f286d90ef6262c3e284c914aa13a41758497046218343db41fb82d2145459584690982147c2bf85db0d6a02a403b807b163215340fd8567099218cc18a429f802621843c489cd10b209d408580770bde2c64081866110aa02fc5d141fb92122454201826f024904ce0098437026601dc58c827903922ba403d83990f8a103c08181fb04d22dcc18c831b067e0a7a1ccc133086e004c03b827903922ba403d8169167a2c642bf85db15d6103c1cc8103067e07ec55b831895d709d4480841f13c62aac270832f0b82141c37285150b26)) (q (ReplayFast.packedGroup 6 0xe3c55585db04ea2c5437a8b830cfe1bf21cdc2770a0a17ea1c8c0290df5006e1b28019002a02640a5801b0df61b8c1b9c1cf0051006e2228015003202640a5814906ca1104006809100c2006c13c837312a20e44384895312ae29e427f863b0c090e460e7895286e71134224844108961b7c376840d07fe2c54340842b073e0f041e186e10b1e29620a5c4ef1536071c0a5827886cb105c20c86d2850b024c29f4283818e2b3a091c5ed0855046608c8123065e11342248445050a0054006844b066e0cec38f84b100c20a5a091cb710246172419b873e83c3095413c411986720cdc3944117849e09e2044c40d05e2025419886c0805309d433e401b88220a1400a800d05062dc45098abd09ae0224081802903ae140c280806105ce006a014c063022e09e200dc1e10826018c00d800d023200a41b2837317d2034a08cc6ef0e3a1b3435086f6822f2af450984d7082202240818203088a110400d8015001a112c2d982010052034c50c8061022e1c943708bcd078626f208bc28505060b9427f8a5880c704640f580630882003450984d7022d0dfe26b85b686e305a41b5c09513c5018e220800d023207ac03181178de2045c00a800d0dd20184090824703a22604144c27712fd018e08c81eb0882003409881d903d61b640318015001a1ba4030824706fe102c14480fd033205bc5c48703039e0d66047895285130a0c144837106d625842cf835886ff07ac3b380630882006c006844b0e961554069852b12cd0d66220844b0a9e154c17bc4090597135c2dd406380c6102c1ac4063817e0a241418119018e1d2c1b882f700260b2c22082850036005422586d900c60dfc2a783cf07961c8c3ab80e101b225c415f896e86ff02fc1bf4063817e040c1448283018e1d2c1b882f708820054006844b00c60f3c044854e859702fc08c80c70e96102c1bf800d002a0b2c03180bf0882112c141828905ee102c1e783710026153a165c0bf05960bdc1ac42cb86b20e4405f828505060a2420583cf07960dc439187570b360b2c4db4391817e110422582830512046400980c70e96102c1b8854f06ff040c044c00d00322dc45f0808886b31d2c063811885ef0a0c1448922858f077c50642bd83ba08fc2ad84468527023c4ad41e188222c8a0aac4b10a1d048e19b8742822b074c59440e982ba053c57a402980520ae408a402982aa00a4074812303c213fc1e28763076a1d3c20485ba851b10841fb412381d20ae4222844109660bda074c02902aa03a417b84ff142503a601480e9050a0554144829303c213fc0918593072a0fac2dd41e1850a0a0c0f082bd058a26c2091c02902aa13fc2db40e98a760b1a014c155050a00a4146876302461d5c07482cb136903a63ab8285050603a427c873b054a0782074c757050a006c00a8283177a1b6438a80e901ba25c415e896e851b00a4142873b051a1d5c1d7898e851b055421085c509f20f1417b4029850a0a0c15c84450882005401484b305ee0ea41df875b0dd62e0c2108bf10e3217144c684ef026e1c12014c0290782055417b84ff09f22b342c985c080531bb40aa82b908921114220844b07820bdc27f8505137e266c146802903a21bca146c2f7050626bc144828d06b216741b7c40b06d10d664d28241048e1c6c52f870e83570fac2e2415582aa06aa17bc285050628da165c2a50e750b1e14182890fad0a363a9828d0e650a4e3a3875707461d2a091c421024507864d582cb136d06ae1428283135e26d415d89b882ab0a14141815513560b044d64155858e0af44d94115802a00340314113822604542e84123850a0a24531411980261c32014c4b3050a00341418a7309b205ec17c89af136a266c22d8029130a04645608993153a048c4d281550dc20aec4dc84f9138212d426281ab0d35048e14189af03fe18044e1836f12ca2b341ac875280530a144da828309b205ec17c811f0052056c0f089a502920e445f8822905ee2f3414989c512ea0e6c566837f0ebd00a64d78029023e116c50d8123057617e44dc869d09f213144e0447d8d160b24272445988b212820d5c69f08fa06ac27141198232113c539800d063926f64de898502ba266a58bc33712052b4e23c845715a52bae02183210d31163e25884ab0dd6113a01cc0390b1d014e5b4805295d309541cc455f86f212042af4ae58b262eca567c0d716fe08f40c9498f854a26d24c6c98f057a2632566c9bf0b62270a149c16f03aa0a4a562c0950d811b0e1288ba088eb150c562428784e611d202dc05b050d046e08d86c28e8f0ea41da8746959711bc15049ed80b22ec24a2c08f179d02864a080a1014a25124acc0a7127d251e4cd894712b10c4618889ec95730ff41fd880c946f26bc51b89bc928f02844a3452f80f614ba538c017001602224c8c14f132128ee20885bc852f0b9c1418297089d032e1a580ca946f0afc4da4a1b935e29c44c241e19326053c4c240cb83c2032a24dc46d093527c6170837093db11ac597457b8ae215ea4d3c5ed021117ee4d389ed1302054c2fd49ed934e05642fd49a7930e269c0a885fa93d7099c10548f787860ee41e088f692530ffc1fe87c88fb30f0c1dc87d8921b0ffc1fe83fb12191abe1d683c3077224a21c0c415070114be261826f0d5d05f6297817c93a30b844f08bbb037527362048b790b71) (ReplayFast.packedGroup 6 0x5610a803b00060a84210835b0ea20fec2e284e10e82105c00a435b842a0ca6208853a864f284c55e84c7089613ac2c7430387920db210ac03b00060a843ae803b0daa1cdc07d83370c7a0ff410a42a185421d642e4875485430a8418184190b5a0ffc07d86a10bde17245c18b7f0e2d0c0e15085c90db50a8621085ad141617145c187390e021384389827101260a8436b841f07d10a8613e827f07b60cb432b85f716fe1b5a001c03b0006087c1508a0f0ea90a862d683ff141e0a0413f8737082e0cdc21586810c5e03ec36a421f941e1d7204ac0fb084209f413f8a0b08821ce438084e1083e025435086530659000e1508003042b2dc4396400394322af4509841100062dc401b40038a5a11a42be843504f6000c219827d0ad21104248821f09e62c3c5858af1161a157453786ad15fe307c10a815918050a8617c827b050209fc5098a19157a12d426081090a3e0c9c1ad86650c9a0c0c15082610ea90c9e130874485430cc439b826189d6110200ac3370029042e1ff84050e5d0426084874908021cba084c3fb07fa1caa00ac27d04fe0054193410784ea024c19b810a807700ec08380d90211041e01d8381020e042608486dd07fe0ca2084cb7106520ff4367410784fa0a0420a83830cde17dc07d8109062e098433583f907fa0ffc08382a101221cd2150c10904ea041c0488741157a16ec2a285330e221c9c37c84c5099a16f201dc6d7083a171c33785f70cfe024439c4037882200dc2fc803b042e0a842358a3a870316cc33486dd08060ca636b8415050209f43688337065210ac3638681153619542ac8380865309f413f8337012610ac32883288dbf004c385421d826e0872334c6d707f6105413d8281157a147c1ad86610d0610ac368833116e21b3a2d9c28104fe03ec20e80d90b8e16cc33785d30bee0424130866907f610043b28b710e5d1aa613a86a88c7b0a0413e827f0da6024420f82610c7919ae140827d0cd51b66048833302151b4e048810a8d9b024c2ec46a9812a042a1f4c0d707d119ae350866b0705042e13e827f083e2d4c08545b3883a03ec140827f074e16cc35446cb80a2302a1f4c0fb050209fc1f485f702111b261a5807f010a014400e46a98cd6171a31ec6a90c79171e140827d01b20e0a0f2c24701f103a607485c6806b05bc0f2819b022a00d400e46c5839e2b62360c271026e073c0d846a184fe0a04316469f89620cfc17642b580ae0ad234ec51b117e24ac2958932830f07340b48ad70c62061a34dc013115114ee595853a8b372cac2cd400d965600322decb2b0b7912465958490852f2cac14b4535965614d234ccb2b129105f6595817c89cb2cac27242eb96560baa265cb2b0995131659584c4896b2cac25a44b3965612ca250cb2b094111f6595847c88b72cac22d4633965618ca225cb2b089511265958448888b2cac222401d96560072346c1dd0ba11a2628684b70a1d08b6116826883ff07fc0cb45658aca079c11a467d807a06ea0f1c2c903c50b1e12882c68cf70b0c575425988c62b92108c27104210886138822083db09640f6418784de061a2c3c2730b0d166e210859b0b8510962128b710bc514ee210853a8cc7079c28e44258bc60ff455c8b2b07ba0fe42128abd142614cc259853b09d6108440585c1101e024432cc55916e914ee29d85c48c7705bc2fa45e387fe0f741ed83df084e10943bf8819012218ec3f9840d0be6175419584e10b8a178c2e0463b94162a6c2f1c4210ab22dd44124521839a1482056c337015914a620c86a08a43164c04785e2887314a429084388bf710645bf4065866e01922fcc411020517960ab89868b8f2a7c0ab8ada8437077410d45bf898e018a2dec2eb0b81163e2b9858e8b6f13bc2e340a1928202844ac895681d725cc4b180eb134516ce2d684030c5916762f280ae8a7714ec2e1459b8ae615bc2224593883225122a7ca170a9e2a8a2c7c4210b7d064e0c981088ac72b14206410f81b2043a2a7c6630be10976595825c80d711e422b82bf093d00ce161833d0cb21a62006c06b0066003224dc2e1093606ea29dc48f0b7612dc2244491896e124422243118832269c2154037806e0c44150846f0b79003600686888a6b00344e6417d801a05f2272c00d0ac505de006817685d70034175411b801a046a12ec00d04b9138e0068a5c843f003410f44cb801a132a262c00d157512d60068a4e8967003434644a1801a295223ec00d0a69116e0068b44889f00345d3444d801a2e72225c00d16f111260068b6e888b0034227401d801a0072220c4210ad216fa0c2c12103090f2e1e5881d075a206a1e5c3b9074e2082005c00b178d0efe22b847c876b15241ea43af849e2d6a1d4c1d316590e6e2f2842a8447093c2c1415b83a22aaa0a4c67b0292056c0ae814f15dd05260a4815112bd06ae25885a880c706ac2dd400d801a018a0dec1bd04450e4616189aa86cb019c4c889988297053c0ae899482932b840a98af68233074409089d280cb105c215401b812214fa00cc5e3021500562ea86870855003608c84450882005400680190132006c36986c506ca052c0a486c9039e024c5148a1d026e1b2c08b8131140e254c0a9806505be28b21b2c6c5088a110400a800d03b2075c09781490d92024c030839b12ad006e1b2801b03ae07241c88091015e)))) (q (q (q (ReplayFast.packedGroup 6 0x133c13b85030a0213dc0428b71042e17042de835b013a09740a380e3146a27fc5108a3d148e2d841098045027a2912204c593011e2b0a200c3b910a502de1768778802f005c05b865c83cb2d940f240738d5e01cc49743f7898a142a1f4c4e106e10f1627785bf14160fac54d85670ac20f1425985308797105c17886cc878b09742e043b787f60ff448341ef83de18321a5c0830039063e1a5818e875f091c07b43ab923a0ccc48743a78826282a110c419082e1f320dac137036a088427083a18ab217021adc35b14c1062e0c582688707225c42d87df0a522442001c0030871001600180048703000c2e7436d93ee2b5a193c1d9064d0d7e201852b02490d6e0478091110d0cb61718307892a2c9a181c295079e1a7a150c1d50c7509f60438be684f70cdc19c88fe842307640f040f3867210aa042c08501e60842132c41f123903ce00988b90fba13bc0eb839914162a6c2098559043623845c08225104205bc0ba80f310b1084604287dd112a023c00988b9013a2474206841f0be6178410881c904ee0764410885906e6091c362812101520cbc4aa890f141201dc24d4211810a1f7448e840d0be6178413a808f1262004c45c827904fa24bc2928821039e1b144a980a91462243c034807716d615442288a0709b2048442c4085810a084413d81d704f20a845eb8303060e172420c88e310b6247c0e8833704c90c1e2e4882286072f5c50583eb07e22a6c277841907fe075c57485990ace15842cb805502ee14342848167065e134452882ed060609cc06b8b7f062217bc1dc864b120e214c56b8918860720f445188c911b60744295898a85db20041e5827301ae0c42150ca9b03ae09e4277854d022e2e04112816f02ea0264003804b02561724411885b11760a060e8827f824225fa13dc1d704f209fc5eb827b05422f5c3c3877914160fac1f88a9b09de075c57485670ac216642cb87a700aa05dc284812113c2294455683b90fa909fe2a682a084231f8420c8921066e0244412821111ca2f5c139815b10b908464128a9b09de075c13c8117170208a411288bd075205d442e80f3813204840e88007009604ac4bf408584fe0a0418182770b920c0c0e4841907fe021444b8887066e0244057838f0bc221cc3438bbd0ad610ac27d80f2810b0c0c0ec81c90832084404283068423038c047859301f616b404e82ed180a035c4fc89fd026e1fa41378210810b07641ff8593162a1a042f9861104ea023c0e48419177a15ac27084fb036e16a40b4839f010a212a193c4d916f50c0e2e484190606225c2a6809d110e1fbc0718873180a0cdc048827301ae27e4555894d13fe055c03482df14050c0e2e4841906060c1e48f833706e6208a181c54d01c6153413a808f0b2603ec2d6809d05da035c4fd81cf04f2078411c87f504da07740d142ed88322004469833706e50a061ff87990f9a027420b833701260a040e4827703b21de43c38169015e176c2f0860f0d0e1b0421587b50b920e7c1e087df0f7a15ac0d5428185020a862e487de85031e643e680930a9a30143bc87b5039e2e1a13fc7e111321064490833706e6209213ec5f10c4a1534470843d047a077410c8137104108460b4821084f71e1c0e8877884c3098441681d10fdd09860e681cf0fd1087e11189ed075d00d62658034834717bc2f885d10c4a068a10dc52316fd08560b784ef03aa2a6c59681330a32125c2658114831f03240c741b983b215320c4c4e70b35042e257850e8213102422585b481e70e7c2d440b98b4a12b43318444812b05f42d284ad03721112042c337085500ee27385be802b15dc2db40038006021400a876100760ef43a4403b810a000c00a876100760ecc3aa403b9706021436b80fb002a1d8400183c50e421084205834707ee0e7c389827301ae091429d87650b5a00ec05f80d10e160774292826d03ea185c31085ff0436059c2ac826903120e5415780b880770214205853b0eca1b5c00a876100060f143908085068e000c1cf818f00761ce200ac085000600543a48095074e1d5204ac08501e61d9436b80150e92100c2d6809481e72dc404286d701f600543a4827b050209f413f872f021200dc0858755083a2af450980f30a5a14e458a862f127a12445de83170e25042e13084b481e7284c2608abd0a3e09ec140827f0c92197c183835f00ee02fc2fc4015810a1b5c0428739010a28643b2803b010a0054205810b01e6040a085c6d30d52085438040f3802a0214001839f065e0cd439084b1052a063c17686c905c5005607e8014807703ec397810b066618f200ac0850dae005405f87390122087c380821503ae00ec2a6871301ae03ca10fc091083e09f413f840d0d5217cc19783350baa1c841968b8509c20fcc2e240158e5e087c38082750029087e3978015042b09cc4ec8712810b000c1508327043e0ca4181821480ff01fc042801c843f1d441db83a1043e1da2193c2a100060c9c50c83ad043d0c9e00182a107860eb43b483270eb10c0e1dc83ad141e1d12150c00305420f0c1d686db141e1b52150c3ff0b9210a407d863d0e7a0eb45078736842b08543ac83b70e8908561d583a10e99041e2058347060500ee37382470dbd005636c8738800700ec00182a1002a1d941948754802b085401d80030542005421083270dba282c3a081070e0d) (ReplayFast.packedGroup 6 0x25405c805d094a11341e9846f05cd12e606c83ad082a0f9e1fe833901560f2c2158687025a1784362413d81b603641f340798b7a13ac25e853509662d7403c813d02f109460be8250876b2fa41da44b581b612ae09b8a80895321e42e48876893723642e488d689331f7c2e487e084a30f3c2d1423383be15ac5de86c304a22a6c27384eb012a0f4c119449383962992248ca0b07d60512246cb8104f111f645985c9116911b6295862882a7054c1ca446b8bd20e520a2c03b028a133c2dd446789de2ef45eb417382e60baa058c82b01621fb2231c3950f41110656a84338866098c44644398eda0e543c844358eea0e543d842f595aa098c17a4215842a2c6a219cad50cfe02442e4888a88532af42a38a130c82045c25c84f70b790fe650984110b7211a40a384b4816f09c405b43e589de09e411285c087b729440bb41ed83da183205bc241016d0e5606d83aa846b075c1ca40f5875a03d2119c5a9046a08cc2548bb68527105c14943ab848203da1cac50b16da12c41a0418583a2061200dc2ed00350db627683aa85071064141408983ba0f944f4401b8112283c21085c30b8a15cc00d88810b92220c273869880370ca421085c509c22e0c507808900de0f2c19c83fd00360f0c1ca889f11160db441843cb8f3e17243ce436b80f6074405885d70309022604483df07f20f6c1fe83ff084e10842e2853b09c21f242b18904811301bc50784210b8a13840448329079607340b4840106d6108e3e485c90f8d100648285c912050f2e423884881130ca421085c509c2283c0378089039a14a40b48339084217142708b83141e0f9c13883cb01571f4c2e487d0811302ac42780890f1502ae19c85c90786214420b80aa85330ce420b829887db1e342e4878a87cf1ee42e487ba8113106404443b99072172441d428387720a0a10ec24104390f061e183b910ad0ede1dc83c311210e5620c83c3080105360a68394875712ac28641478886051a1c5c5af01090c8e037804483670b0c56941b183660c8c0d8435988fa16e2055c42b0d022cdc04980aa858f21e4163886c853310ac34385e100f607341f641e98b5a14ac11e81dd018e0f9a01ac16f006904360f4810c845f0d64146406f85da01ba0fec337067623cc2e488f080df283c03781d909b209e456f8b8304ad01be0378b4c82a717a4342842a82530f041e1887c8157105c49c406f970601bc27981d9141e02aa074c22f04f102ae13c84e70b360eac233846304ae03f435c406f9706283c0ec89cf09c2108413c85c309d6139c2cd82570ade132c0fe81290a1e067c197834100ee0a64486806f071602ac074801b025b1dfc2e4877c81570edc21187d9025a054c04880ab0bb62c5459b8b9b0a7e21ba00dc41908560d6c3408b15166e2dfc214801b10e110a620c859316fe21ba200cb7f10ed00d60a0826903ce050c01a43b787860ee440f43ab88c2124a189c3eb06250e5e1fe84250ee50e0e2108bea82a7073c204414d829a0e5a074c0e9155a2b9c0a98afa82bf00c4565415180ce0e0c0af815115e50e0e582815315d90da60e9816f130604521b2c3eb07e60c6a1adc4190246164a0a5c351029617944be409b813613a4069419d833a11b40cc435989ba09a21a5c3ff07fa220a17acb7f10e1079606383b903ca10aa176c42114150b2e2a084ad0b550a6609484af053100562108014852710643e1427f911a02443cf427b80d2017a130c2a10139084e17a845a807b00f4245836883ff0cec19b833911d504f600480d30bf101f603e834a825b0f0c1dc891a81d705bc0ea8198816f04dc10c4045810a10445b882cb008a02dc13d813c816f07fc0228085082216ec26384cf157a0b2c5b882610426039c0a2813d04c20e6409681c9098e2dc412b854908fa0f541db80eb016e13fc24683648427021420882cb008a2af4130839903fe16ec26384cf0bf2080417641ff810a2dc40ff827b075507fe04284b5095201140e4854d17d2286420885bb05962dc410985f9032e098407381fe8427021425a84a9008a07242a68be914322af420882cb16e2080c0088261181a07fe1cc8a6f01d703ac09ec82103a22162075c1c9076e02dc0e884011379011604284110b762af41658b71008a084c0eb839901d607fc073813d04fd084e0228085082216ec1658b7101d62eb424c80e7042604f43ee83591129084e13b8501027a20843ee8293112904f65b8827a81d701140428abd08220b2c5b885f9040604f4075827b042504f61018b7104ee03ac13d88b9104221644878247024201ec4ea40eb84f6004a022c08508220b2c5b8804501d6039c1e2813c84ff004c45c882104fe216209ec5bb0732075c26384cf028a095c2a483d500e6266a075c08516e21044165804514e2007c07080fd0b762eb407380eb06b6254a075c2770a0603aa022c085082216ec26384cf157a17e40228399040204f4176c14504ad084e45c882110b2243c090807b13a505161758a9a827b02141e28045810a17e455e84110b760b2c022814516c2021426384cf027a0d6c04e85bd09ea28a20a2c045010a2af420882cb040628645f484b50a9a15b42548011028a0d444108779084a0bb2008c011000e034a0a3c25d09b504f6071808516e20d6c04e89fb145628a421e84ff0706162c5164045810a2af420885bb098e)) (q (ReplayFast.packedGroup 6 0xacc2e487d106d707340b8434b8f0a1dac192c1cf02e10a6e203854b0536034459c42b38fa60c943dd414d8566053219dc1690396193a119c33b06b504a61ff83fb0fb50266094878f046621ac04c886d07fe283c4338865058f0eb41a5409996e204a404c8862846704a42e4886d038b2dc401141298252071411983ff141e056c1c583ad01b20b1c438834b86fe098a163c5fb0be22c542f4868100ca0eac3f641c5825208cc5f48255141e056c44c888d013a038c06c81c5012227f2119cbe90f3e0ffc507815b0f321e543c8876d075a08d20e2c2c704821fca0adcb83046504a60118b71079610640ad889f11160ffc19b809106d62c54340842b02520edc1a580d103890dae0118b710bf619fc43b8b830109056e20c802316e217241e1888d066e0dac2158b7106b2223458c8ac91066056c139887903be093c080415b81220cdc20c815b0bc50dae1e1802316e21a043428b150bd217ec1b5887886ff17b4032436b9706021406c826313761fb21acc3ff07f6224a1a5c3c3075a225a11ac23500c90ce619d8337114d0cc640c85c9102d0cae19b809306550c9613882fa82170cfc085430f909e172442842fb839a05a420b8093066e2ed42ec861307be199c0324171866e024c2ce806480eb05c403a41a5958e0f4a0d1c0fb01ae068c08281a9034a188a0bec56b177a169427384eb02f90bd60bb81c284b309645d984690a110ba64f086a70a110afe4d489c702b2265a104c2090f110ade15b8aca85331e2410487a884a3094453a892e8527123c222407380e60ecc5d241c7953613bc0918497038d0a3637285bc81d309a407480d2821300ec09e8108850b0d1c1464265911204dc40a425187620ecc47d420982421dea0a9c9dd1769051620e8264824700ec54d8a0b07d6112208ec1211005042601d81090896133c25982eb05f501562778a9b0ace0152074c00902f103861998a2880bb2ddc099805c812b05bc0ec84d706fe03a408e405d91ea0da201bc26d0d19008e04c801b008a0eb402e803b0822284c1fc807901c605140118549076a0d6401b84eb151617045498497092a12245408a8d15220afc22b838d150609dc0eb8503013a2a3c2138094804705141d6829300460f741fd80e10f8e1ebc2ad8245070a19bc2f580f681c300ec091827301c20e4c485855909b614d2091c03b118a231c048853516ea13ac1d04023828a0eb414981230f861f1c3d78337048a008a091c3ad024609cc1888b17057a0cdc4554123875a23141318337024501e6214807880bb0264149801b008a01740a9820915d2095404e80951252109c1cb83730695025604c81450036038c12880950f861dcc3c98241012627f204ac25101320eb418b80950be217a419b83951015094604c87af05d22312104c145075a08220a9c145075a08240a983ff12520e5c467831703ff0c3c1ca4153828a0eb40a987a3114222ac13983370621054e0a283ad05260a140ff87c30ee60cdc0a941ff875a09cc18b821b05060c442f885590bd2170427584e703fe12c412883af10190a160a287af118a1ff41d7830f04c5082617a8299084609cc18883dd07fe0a1202ec01b008a0eb404c829300ba045c12781df046607640b182f5121a10ac3408b1504120c942e487c880bb006c02283ad01320a4c02e82f50846036419285f1162a17a4340842b07fe0e5c1d788ae864b098c20042f5866e1002174c33701290a6646785c911990a160708916846b11ac342414581b603643d7413d887604f203cc411028a01e202ec25307320172104c7c704c6240a09ec4eb0b7903ce0eb84ef09190386139855b072503565fe83aa8163195452b4099803602c45f0803b08222af41fc80d509de2a6c0eb84490912125424b850d0386071c1a0817511ea2eac04c85f90096085c5b082e881ab104401d8be1003601141d6809d01aa03cc1da842906b2038c07084eb01b617045498a01092a125c5468a81064a1ac2079c0d517c2006c02283ad082a0ff403c80e1067210ac34285e9072a0eb41fe8415067210ac34285e90eda10d414c876a81c30ff43c8878305321ec206ac01b008a0ff406a842901c103561fe80e100f3284c267803b17c201e2058c01b008a0eb420a820901622ba409e82f481630eb420a83fd013a035405883e70466038c07983ad082a1a043438685166e17842f48435050a10e2058c0d5075a10541fe833908560c4404a86810d0e09d408b8b150bc2076413180b08413006c02283ad082a082411a82f5873208e41fe8339004710ac0118684846b082400d8045075a10541fe823507ce017407180f3013a0eb420a86810d0e1a1459b85e10bd210d4142878f075e1db2142c3fd050a0a6404986c509c228043b585c10b32302211bc1dd016d08d600d804507fa08d402e80e1867202561d6841508561a0458a82f480bb15ac5de8253037201745df84e709d612f404a800b01c2034c00f8102846b0eb420a83fd067210ac3408b150881082600d804501b6036406a84ef042a04f411a8bbd09821ec43d087710f060cc41b5413d873208e450583eb042a075c27783ad082a0ff419c813d08562e0434288f5175617a4104810281ab036406d80d5075a10541fe84b900ba1ec43c8877106620e6c362405d8ad62ef44ef82530a9a139c27584fb09fa0fc411b85650b52) (ReplayFast.packedGroup 6 0x4b2037c1eb00dd02ae08782c680df095c1cc401b80b601bc00d8b83010a02c405580b7075a036409383af0bce2c5421940b781722512055c3ed0156008c1d683cb066e04b40e8826b03d6024c0b880af07fe04a42ee85df0fce182430180d102361f0200dc0b70842170c2ac801b081e2d34270806f00b607ac12b8c0504f2072427e84fb13a2035420c80db043612a206dc419128a09d404785f30c2206dc5da8167061e08bc19b82ef03150356055812d066e054205bc06f00b6038c04280b701720c5c2c984a8817317c42f483ad01b20ebc19885e3058d02de05b80da80df027402d8c0900730764037832300460eb40438b7d04fa00e408583d700d2251a02dc13700b6102c07a80b9153613bc50581d7073215842cb8b6d07e201542cc83da8173283c02d80f501c602c404280b901aa036c093810110f2056c4384127884a0b1c3f640db8eda1e7c3ca8791075a0ffc11a40d5813a02dc4a2808f0be217a41d680d9075e280421283cf058e08cc40340b7813a0eb405b87b10f761e0c1ff836a816f0eb40ee827101b602dc3bf87750bc61dac2d6826d012601940b4893514d902de06a80b681eb2ef4129854d09f605f205cc09d00b6283c09b81b901c63014011807580ea0c9c5be845b056209ea02dc13700b602b654d84ef073215842cb8b6d0942008a02dca0f010a02b41d68359141e0214011805b017201943ca88710506221205cc3590d021a0c3428b150cc217a405c8317058e03641d787fe81731e7c0b18796815b07a450780b1010a008c207805b075a02b42138337017209d409380c701e9049e409810111a102e63e987b10f961e141388169025d016e09b8a0f177a277c129856b0a9a139c27e84f709f60fc405c85a9034a275c1e9805b176e18dc2bd8296815b02b41ad83fb07fe178c08088de815b04a421586830d0e1a1433085e10bd207fc1028345041607340568077020602fc1ae852b024e1dfa105c1270ed508163d983950eed07fe3e581270ee907a604e8a0f010a008c0f2c1d9064e021c1d6806907a6251a087c3ad021d072e28584610a19060e13681cb024205a42d6827103ba08ec4f285b10a79046e0b4812d0236072c249845f030507863fc85c90ff506c63d685c90f5506be01d85c5051a16f41f584cf0b6906962c185650aaa1284237831281a30484068419383ae0f920c5c41f0ac50596138833a8217134408540738d5e01ca0b1c40308d9051e47b829e828b10640a2413d888604f209bc43b028d020604c886880eb020403a410d84ce0432097c26d03d1049e1fd81e4819b09ac09080cc82371eb4090877e81a307441248164819b08ec0f940cb8bf203340e3400b819607ac00582a10045032e0658022819b23d45d540cb83d6002c06583ad16e20bb404240cb83d6002c57481eb001603340658b1901a2075c1cc811705da13bc5058a9b02660fc45a78267025e04dc10540cb819a032c20c8b7103d6002c0eb8399022e08e41768a9b008a0f540718559169e03645418b35025e046c24d812702b70ffc163412790820744402411b81b209cc2238bff0325032e5b881eb001613bc50582ed1536075c1cc811707e2038c5a780cd025e049c58c80d10196046c4f581378a6e2f0c02f848907ae2db4286830b1681049e071849907aa049c2e4878b0efa29dc0e88a82824f038c3c6877f0f76074406d82b2821f0f745ba4101875a07fc2fd40b1882a088202fc33f06da128408583f68017002c0ad800b01320a6c1ba802304aa0eb4108840f0162156402f827501b20e4c1a183dd06220cbc080854301a227c410641018162008c20781e10392049c03b840880bf02c460281e1013a07241ba80e317d20eb40c5827101b6017a058c1e116ce09542e084e709d613ec5c7844480bf008c1ba80b101962c6423a807f00d21afc02f40b196ce2fa40118567094215640f0840f0422072412a83ad06ea04a4102834b02d209bc087812700ee03f40808267097e097425685410a0e0834270811f05f606043e580b10c0d049e5b385670942078412a89d703760c642e282e105e613ec12e8633034a0b2a087c33f09fa0f4c5008a81035e2a4a005c29b0132043c13a81370046093c0ef80d9075a0dd400585590aea15c41c983dd06220cbc2508c09156e103c08083188017045c12781df0446087c0058126826f0a6c04c810f026e09d455185f10bd203641d68b1900ee058c11c80f682c709e40e48408826f0dd407180d9075a0f5404e808f1401043e1d68023021e093c08b81c916e230240b18129040a17240b887d0821f008c1ba80e3038a301410e83d507ae2b2419f810f0b9229dc3dc877d0f16090409b81cb14fa09dc53d410f8f761f4c087877f0f1a09c406d8627026e05a40e58611036229fa10ec3ad043a17243dd84b50efd087653b87b909561df2102c7d3064a1dfa0c5c7bb07fe05c43d84127840a062c0934163849e077c0b1410f8f761f9c3bf80db0ab6087207acaa30be217a42f78661021e15641ba80f5142e08e428f85a50b4e12c41e942b38d5e0f54541429b808a0acc04c801b065610842e2829b03110cae00d8b7100de283c21085c509c209d420c8945011e17cc58a86110baa1a041bf830f07820cac1ef806486ff07345da42b3941e0264037801b16e22e0c5a684e103120a6c09487d90696))) (q (q (ReplayFast.packedGroup 6 0x15fc30341058442023c171827501be043c08c8243020a03645c18230820b04142f885e91706002c1d7819882330b8c06b82bd020a08c42f884210c4a0c4a06fc08f05c609d42a6824301ae04142f88625046e066200fc2e303d605ec0cc861f03a204841248119154a007c605828881a30adc59340bb85e2062a02cc143044e03442108059029a02ec06f40d1844e050c02c842101a22fc20a1c22701c5032e0ac816105c22b8a05ec57d03d608fc065825d02820a640ba841f13e6086c05e8142847f2e0c0a181410532098c06c83b30be217a44dd81d284770ea40e941f5815602440e3c15b025a04840f441c380ae2b420dac05d04a905d61328299012604ba065c25d026608fc0404041819604a40098be10081048e0e781d48083032c0f6821d0196084c5b8804101ab01ec10f404181962dc45098abd098e03545388517012a010413440d5957a147c50984c104d608f40ee85f9017e07d430e860b030a06da065c23b036a025650984cf157a0e640eb809516e20f1417684ef1536071c09180cb0a2a304c2448bef16c208040e1850d0aa605d41a080d508b506d60da829f0afa2dc418e8245013a004c132825713fa0ca407141b5836a035c1638a0f048106d65b88265036a0c76127825d0362058c1998311883e0dca132c08f012205020dac273002604142f985f10c2217543128265010207540e781b484cb09cc5b881dd047a161c10c855904ca17042e1841f09c213ac1f5853f0b7616e4140852d09650a7e19482c6847708ec13980d7002607fc0ee823d02e2107c5cd821b0be215643128a9b053e086217ac27301f617fc0b383488497131417a4205840a091c125818e840b08140ea424d8426091c0db422f970608ba102c24d04090406080810f0a4a049a15fc1cd062107de20985c483c70afc0fb81e307210afe0fb89b1057626da0f0c347069a034a0a9c1e10242081202dc1d703b20a6c13b81d30026020414c8141013a0484048805b02a6285427b85030a022d34010895a82a71a8c4f086a7037e0afa02dc05b052e076414c81410122027400984c102a606fc359860482a7076414d81c903a60a640a0809100260204090809d02a5016e0ec829b03a6004c040812102822dc4315805b02a20ccc0334153848e0c62074c275011e054c56a4017882216ec26385b916e2005c2fc8a71008209a418e82530a2d005e20885bb098e16e400b831d04a6286454b80e8863b01e412b4319941209dc5034313940a161a188c1cf03890c3e0b1823d02590c2e06c81b685f72c5420681e884a30d9c22c400b80160942132c00b04c90826005820885e7002c34e42e380161a6a019c00b00650b2e0058436858f002c21e42b38016146a14fc00b16850a6e005882e8533002c3cd429780162272146c00b12650a1e00589148507002c48042818016244a13fc00b0b9509ee00583c684cf002c493425d801621d212ac00b1149093e00588ca8487002c46142418016239a11dc00b11d108d6005888e8467002c4964231801623e2117c00b0fb9088e00589308443002c3df421f80161f1210ec00b0f6d084e00587a88423002c3f1420d801620da105c00b1159081600588be83ff002c46041fd801620fa0f7c00b10c107b6005878883d3002c42641e5801621120f0c00b10bd075600587f683a7002c3f841c580161faa0dbc00b0ef506c600588028357002c41441a5801620720cec00b102106660058808831f002c413417d80160cf20b8c00b1249058e00588d482b7002c40a4151801621fa0a1c00b1129050600588888267002c44d412f80161f3a096c00b116104a600587e4824f002c47e411d801623ba08dc00b11d9043e00588fa8203002c45440eb801621ea06dc00b108503560258b5481a315cc27840ad813a254a055c00b053101f6227807d0331026656b8631046101d620285ef0be61adc2ea812509be14fa009c00b0025019607d826d0b5a0774121828680bb002c02e406382d209b42d6860903dd017608e883e807318240f6403582422602004c3a9006a04cc0a08143001203ac0ce831c806b075401a83a8804705bc0e9805c803709fc049808f0fa5002e00581c50036018c01c8a0f010a01d43c0802308ce019203ac039141e0214031801b00ea02ac23380988157006c0318039141e021403a81a100ca008a03ac83b02b620d2032c09d026e283c0dc81e501c6301403a403980c603440118c0904c200e2031c01b00c61eb40d887a507fe283c042876f075a074403281710d0a02642f489d908c5018e00d80ab026e018c056809880c702ac011817b039a018c27085c507d602c42e08561034202740478137141e006c25080d50a420cbc37f833881ab12841f983eb00ee05fc08180d513ae0c6c13b85050c2a16ac1b183d28157006c06d80910202026454d82ed0ab202ac042410181b60cdc00d841906e6078206dc01b08f90356250833f0631034600d83b881730744090828880df0cfc03740b789620cfc1818295079e063c171805100fe2e1410983f481632eec355810280df12c41e78295065a06aa031c593011e09d40a9405f951209dc542405b8a0613f4031401b838a07ac02d801b153613bc17683a703ae08541cc8559010a01bc5c0857105d2022c47a86770162008c1d68b750cfe017c1ee8b1503fa29a2058c3ed0502) (ReplayFast.packedGroup 6 0xb60348001155a0b7c557808d154a03c4529802d05a22aa423c8691172605ec02180938cee281a046c06905a22aa416f80010126215403482d11552026c529802d01862a5402482df155e11e40bd86430ce60b5c5538001011a2ab204dc06905be2abc1688aa905ae2a9c0008aad06aa173431c867310aa024c0be408d82fa0d3c1a9808c812f0e2c020409380022ab41ba837b0126013e0008aad06f20dec0278ab481270d5c535408d956608042b6407f80020ecc556407b86a2063a031c37b16be29aa02dcbd902f5013e1158a6a8003016c00082dd12fd009e558831f0065000602d800115520b4c4bf400180c62a9c033804f054600fc013802100f6000421789d28003013c55782fd00fe0394558831f000101fe0278aaf0d1618d404f8479152a052402481b30afa307400981a10d76095a03dc06700c62a9c0278aaf08f201ec04b89d280f7009c031804f054600fc030c42f0041009e02d83cd07920dd4031804f054600fc5578479154e019c03d8a07008619ec253863f0c8e274c60f802b01862a54088806103f2004c02680d3040a29ac5298aa5004e02cc12b8381041e023203dc05b06ea013c5578479085e274c34584a70c6a01245c98a9502c2039418f8ab080c7016c16c897e80b725fc0278aaf0602019c0a9813b154e17f4554404f978225fa01ccab101ca2a52017c2590b8100464848c00800f01ec02d801103b207242078007020601dc0278209011e00bc09080a905f6176a017c05b03b201ec0278209011e09d407d81c9005e00442078007020601dc13b85ad03ae071404e815b081a17bc01c806313e9013e0e481d900b601ec017826d0022103c003810300ee09dc0f580b103ae013c0e281b702d2023c08c404f848e260460e80b8800f02fc0ec807b03d6004420780b1005e016c0eb80070ada09dc0498205048e09340d28275080614ac2a780e6800f02fc0ec807b03d6004420780b100b6075c064809b067e02dc1028277000e033c13a8981009e01144c48050809f0a541e482e5013a0abc03f804e819f02ac4c04007813609dc03d81eb002202dc10281d9081e02c40eb8c1d000e02ac05cc1751411001e606809b04ee01ec0f58011016e081419f805b011e001c28080fd08a1026e03481d900f607ac008840f0162016c0eb809b04ee024c123823d01ea06c204dc06903b201ec0f58011081e02c402d81d7040a09dc049c9810412023c05c407b8026016c00881d9039207541068213011e05a403d812d0afe051420683710bb600a42f984e101520cbc30880770d82068c12a407b969a0fa4096402f83b200445b881d703de06ac02d81c9081e04a40478013016207fc123812104d600bc03b810304ee0c6404d80cf0cee2602017c0a90bae124a008c01103b2075c0e4805b002609dc049802f0156023c06a8205025617cc2f0815b048e02a403d820c825709d455180e7941e011206ac01303b200bc05581c903ae004402d82770126035404e808f1396039c4aa40d583b201ec0f4402f8392075c0ec801100b609dc04981e900b607640098277005e023c00881d700f603545dd812b037e13a449f40d5802201ec02d81d9002609dc017808f03ae035404e89c881ab2eb4073894e805f07b406a824d005e275407389808127004c049809d035207b412680ab030e282431581288353024c1998275083e00641b9816580f60712008c1d903ca087c0e4805b05060674049841f081a0dc41b985f30be2138418f86110ba605941278b83177a170402282810ab203641d98010833316ac2d481990a19068e09e85c50b82275c2b884a0833314541494195891e18ca0c2c2b9093d060615c828e82fb0ae413d417b85720aaa0b0c2b9054d056615c842c803f0cd400f41538592007a0a6c3b1003d050e1d1801e827f0b1400f413b8586007a093c2c1003d047615d801e82370b3400f410f893a007a000c2c3000103a60e680e880cb09cc032410584e2068a080c3bb003d03ae052894c81bf00fc1b0850c809f268c027895481b70a9400f400182fa00cc32d800113cd02b61cf83b3010a0ab42bc40a38a4a149c0d582f7034901460a9818e809f028c4a1403f85ce078c00f401187120f841c3400780220144026804f009600fc0038a35143e28cc4fe847b0586076409588dd14120c2c128401180a2012c0038b0314720044009805b03b2023c09580ab157d00460258a3915ee004c00880a5160900460258a39009e2bbc57b81a9090a0134544803f000e01a415c82dd05ae2c1c58081950c7e191c5998c1f027604fc0a482cb09162c2422e8a67002207841b74035881e2844101825a803f007c00982e3081e066401a81d70542036c058812103a201a44bf4035806a066407581cf0442023c0348277015900d6034822101d6023c1718035021e066412480b9813a255201ac01f081e08841718013033201a412380b901d6037c0ec827701b602c401a40b9803e0664034801305c6103c1cc82a101b602c405c401f820a03ac02d82210236007c080821501b50406171826d0b5a004c03d84c3020215341cc8243033208e40ee818505ea181a080c4c300f610142d7810113b61af432683050239007e082805b0236049c1fc841117c2043c06d807b003d0416110811b05c6023c08281c903b2066406d812100f609ac0b481198302)) (q (ReplayFast.packedGroup 6 0xcfc003802d065e05d404e800d1446095c00c8039042208bc1d9895305ba28aa01cc00d0072056c1b98b83028900e6006841f06e606740ea818f01761494270802f146100660b88129062206aa00bc0130046081419f8007005a0cbc01c8175013a288c12b8017001a00640b8812903520a1a00cc04f04ea2e0c0a28373003205940ce4039867e00b40098023040a001c2ab8399007216bc027805905da13bc54d813d01e602140298259045215c412580d9062a12bc02f8a870b0a01ea02cc4ef05d1013e0f6821f025e02ac04c40398026025427781ab03de07fc17481210001008e0098007005a0cbc2be84b10a9a010401c8023009200040fa80ab036a02bc13980d7031901264f086b3037e267a01cc175013a28b44a982d705ba0b444ae8b21144a28ac51389fb143a01ac1bd84790092016a011c02309ea00e2019c15904fe19d434a402d8066007401681c904f20184027811705d20cfc1c184910b8203cc0c9813d037a02142b8808b062a05dc33f84af0bde052c3258047838a06740ad8ad7035500ce016804f067e07241978033022e06e45f0800d00c6012c0ba81cf035a03ec0fb8945034e063c0ce815b03aa06ac2f780a300ea16b413685d1095e076c0b985c080670724004c16f001100b60098041009e0cfc1978059005a058c12782f100660974011852f03f900ce01681cf036100b60098041009e0cfc016812d0416084c5cd85ef0c962b5c106802302460202016c33f009e010402c8033047a077413680130b5a018c06b8b9b04e604142f785f10c32192c31281f3005a086409a814f04760712019c33f047a0774020826d00b2004c2d681c9050604bc0238141080a0bd430b86b503e604944ed811f098207a4019819e80b3004c020804f00ce016409780470282056c01181d103d1019e02781b1039e074412e802303f9016602c8013067e082c0208213083e2dfc2f785f10bd203ec17884050b5a18b419780d701222a642d7804f00ce2d34042406780260ddc1d581d480b301042d7804f00b2021420d801300c60e8410d40638086008c0304059847a0104292851f0b5e013c0e4805909620f3428485a30ab2139430d8061836e07440f640598a3e004c10882f3083e035c1398107017e07ea027c33f065e138427a84f909de284c00e8c090096004c12b89cf141e021404e817500860b1c07181450cfe280c4fc85f302ae17540ce853f02b5012e00e81c9022e06e400681cf0086067405d815a808f16b40b1812d061e0774136810480870a640e781b680730454019c16f01062c6c0cd8131021a10fc45b403183aa0744106402d83a2056c56b819c805725b42d08974804f038c4ba402581d625ca010c021004a291c0938a42804b046c09f8a3e80432914520813b1495007615f81d303a20a6a006c133017a0202000c97f00022ab4034800d00420b6c1678aaf155211e400e8027041e0094015802d14d601641158a95156a01240bd86430ce619b40be855f069e144c0af8ab2805b00ac012806900420b3c55482db155e11e4016806700022ab41f780ed0c8a294c34b8217156611540c24025804a01a401082f9059e2aa416d8aaf006200b40338a6b008e00cc1908092804f00840188001155a009c52980ed055100ae034802100020b6c42a4027803a01a401082db155e000455680270b1216045598bef1569009e013804d1691009e013806900420b3c55482db155e11e4006802d00ce00045568a6b07de190c339817d069e15b2013c01d00d200841678aa905b62abc23c802d00ce00045568201156611540128a6b07de191434b8184804b2cc4010401d80022ab455280ef01e229ac529804d16922a940128001155a03c452980ef14d602d4010806905b62abc2c8800d059e2aa423c80390c8619cc0be834f01fe0134018807d175e03f432286970cda0074145802d00ce083c0ef820708de085c17c8b97004e12dc0ca8ab50abe10c428884a309c6032a012c001155a03c452980ef14d602d40108069059e2aa4018804d003a01240218a95140e01c41168b48804301a40008021004a0b5442a402580422aa40128001155a12042428ab5152a308452d4025955200ac553802d00ce274c17e8025004201a40008aad007218fc59983bd030100e6006802d00ce01a40b0817b06420c7c0248039140d00ae01582a900020e72010caa7001a01a40008aad0042274c3658aa90096013c321867302fa0d54229404f801a00b4033806900022ab41f7816114d60c8425d8a06809700844e986cb155200ac24280c315290086553800d005a019c0348001155a009417e804f140e012c0108355181a294a010c02102f9013e016806700ee1a92010c671030100360278001005a0034552808d14d6016454a83750042018c0308aa908fe070c558404f811a29ac034800d154a0dd41678aa9009e038a030c07f005a019c0348aa700c2274c0318aa905aa0efc5574061805a0dd4030408d80d20004556837b15520b54167837d005a0dd4183400d805a0dd4010806700d20004556806315520b5416781c3155e2a9c558859101e211dc1df8a5313a60034535832d06f9018e0168375004200040318aac805b01a40008aad05a22aa40468aa501e2294c016837b0e6100b60008aad00d20b7c557808d154a0b5c553802d0b1a2a54078829114a5) (q (ReplayFast.packedGroup 6 0x1410780410012004c13980d7083e024458e81fb0bde17cc05f864b0bc22b5c001803104162f4c054400384e62c742f88625041e0104002826f0b5a03ec2f781130c96186420f8007000209e411c80d703f60fe400480130072077410d80c7006e08640b3816d02d604d424180110382000c33c8047034a25cc181801e800b083c02085ad00020024009800703da08340f480fb04e62c742f7803702ce0152000c0050032005c14c800d001207b404e8175025e061c10f8211000e006400982130a4a28c400480350156000200cc0210251005e0028299000e1534002800903da005c0098005042601040068007013a05d449b8183036d005e002821c801b002400e4005801200740068041013a09940028013000e28a400b801904ba050401d80811736007c2f78b7b0d6e130405b835f0469006600380051452283c04b801901d2138458f806912a50066507801b001207a4199801f03ca009c0374017801a001c007c0130aad00360048013001a01dc5dd8016801b001c002800d0a1e002404e80a10d1e142c24382650a9a005c00e846502fe28a451781bb05fe0792006c021013a099400280090026001c00c80a10a9a00744f0800d040a28a418c8275038e014458e81a90bde17c432585e9001e079402381210045003e034840f099201b4081800f009a02fc0bc80f916ba02b425040198026065c03b8017813a09940048013000e15340068205003a09d418c80a9038e2f742ed40098026001c00b81b90036085413c8b83081604f40068239008a00240a2827501b207ec00c80bf0996040c0c88b5c803300240038013002e006c34981b9005e009400c8b83008a0854006850b033e138403b8033039e012c0ce833302b500260038013002e06e40178019042a05d4004812f043e010c070402592762b04287401989b209f4043867c8013005c009800704c2027447a802d001205bc1b484ed16ba19dc5d484cb098a015c12f819b08e600fa00bc013002e095c6044017941e01040038045058e038c00c801700d205344bc89750b6225ec2cf8278802f005c0aa4019858e038c0128017000e12c4269801b079e009c00c402589b2134c0228013000e01a40a6897507a61a4c550829d12d225bc0158005004a037c4b982b5023a25c2015c00712d6004c0db824d02ba00ac4bb403d83a206c2019c08f15862b52017c02f000a06da017c007004200f40198005002e0844109812900d2043c292899d134213e40174033839e00cc006403d804200e60028129005302ac030800a804b00944b540218b5e01e402040198d12066200ac1e903a2056a005c04900010016002800b008216bc00b81d705da09e416380850472013c2f38b1504c60c5c0b1400b800a005c0108109002a02144ec84ef07ae0e642e0822b00d2002c06c8974800b0cbc0168b71000a006414b4005805a001426c8029039209e45be827d0c02142427080bf0bea059c11c8b7104ca004c00b8021065e014c00680390079014e205827500a60bbc1428085029a252a01ec081001a09745078065010900a600b8021081600a40038265005a02745128b71061a0c24081828506c602140a68a2a805300141978be10052010414b8b83044610741b981aa8053001400b802108161a4c145832f0052072401684d91592021c13e8bdb06ca0c6c60485c505de170c2708053001a166401e4053839e062c0ad4029800a2f84145801700420994016809d09b22b240438365000e30240cf8a2f0b8616c4518859508e22eca002c32f04ca014c00e8059002600140068141083e0e3c003854d04b900161378169065e00a40578013083e05142ed812d170600140b1405985362d1c0144053802e0084197804102122e0c0f78297028a0734014403b82820ccc0a84033854200b200dc0070026008400b801b0b5e014c13c802700e60bcc2a883d516262bf405380a513de270c2178a4c804f001c00b857d09622c7c1298add139e0b1c071809d02ea27e44fd8a0302ae00ca010c01300a6006c2d78021004e0f44179855100d2270a013c02100a600ec1e981c90a9a01a416380268077014c1e980210076276404e8175000e28aa01dc021003616bc0298085000e04dc1588af901b604bc0b180dd01c62a0a010c05302020534133401b80362f84020801b00a604a41198171000e045c0dc809105e615441ea828d077a085404e8a4c8037010401c801b0082014c0108129046602140f78171051a0d14003811701220e9415985510076196454d403b825205c40488297013a07345184021827a014c01d81af09de02740ba80590042284c26a84cf09660bac0f385c307e214741ea80d080430ac41e8802080b313cc509401b808204f40298017056200b400d8b7100a60f44020813d056208cc0428171051a050c003811701b60acc2a88b108037005c02083f913b22ef404281ef02e20a5c00d809d09fa073406d8a2680a7014c5c1804080a7004c2d78421141e0bcc2a880070b8a282c5c1800d0312170c2ac805900a6027401684af02ea28c4524850f039a008c26981ed03fa2d1c10d4059800e1544179810b00a702740a383d902ea2932027c14d01ed00161f18088800708f40ee8121019a04e40f88003018a03040024039800e1532016c0170681008e09683330415005e00b8215002e2f840098023040a) (ReplayFast.packedGroup 2 0x2800109de17042b8813d0006004c0038279044a00bc0e58176800b001c00780038006002400380050a9a00f40fe40058006002400980070a9a010412a805d0015000e10780410012004c00380050006071c00a800a800b002400980070051000e00382790472))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19386 : (runProg 6 (evenMask 217) (s19386,get4 s19386 0) p19386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  intro h4 h8 h12 h64 h72 h76 h79 h80 h84 h103 h112 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R (R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80) u112 112)
  have u96 := (R (R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80) u112 112)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u96 (R u93 (R u78 Z1529 78) 93) 96)
  have u95 := (R u127 (R u96 (R u93 Z1583 93) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s19386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5357 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1349,Z7061,Z1349,Z1349⟩,(R u45 Z2334 45),Z3506⟩,⟨⟨Z283,Z5556,Z283,Z283⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7325,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2589 49),Z3758⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z5791 u103 103) u112 112),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1943,Z7691,Z1943,Z1943⟩,(R u120 Z2879 120),(R Z4403 u112 112)⟩,⟨⟨Z1116,(R Z6795 u4 4),Z1116,Z1116⟩,Z2210,Z3060,(R Z5209 u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5403 u84 84) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1386,Z7099,Z1386,Z1386⟩,(R u127 (R u109 Z2420 109) 127),Z3572⟩,⟨⟨(R u8 Z356 8),Z5589,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1763,Z7495,Z1763,Z1763⟩,(R Z2651 u56 56),Z3821⟩,⟨⟨Z894,(R Z5826 u103 103),Z894,Z894⟩,Z1984,Z2953,(R Z4571 u112 112)⟩,⟨⟨Z1148,(R Z6826 u4 4),Z1148,Z1148⟩,Z2243,Z3098,(R Z5235 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5452,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u12 Z1421 12),Z7138,(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u113 Z2509 113),Z3645⟩,⟨⟨(R u12 Z462 12),(R Z5645 u112 112),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1823,Z7517,Z1823,Z1823⟩,Z2734,Z3889⟩,⟨⟨Z979,(R Z6719 u4 4),Z979,Z979⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),Z2987,(R Z4643 u103 103)⟩,⟨⟨(R Z1195 u95 95),(R Z6865 u4 4),(R Z1195 u95 95),(R Z1195 u95 95)⟩,(R u12 Z2260 12),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R Z5275 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5501 u112 112),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1476 29),Z7210,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2549 113),Z3708⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z5693 u112 112),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1864,Z7567,Z1864,Z1864⟩,Z2787,(R Z4276 u84 84)⟩,⟨⟨Z1007,(R Z6753 u4 4),Z1007,Z1007⟩,Z2176,(R u127 Z3026 127),(R Z4699 u112 112)⟩,⟨⟨(R u93 Z1286 93),Z6954,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2302 45),Z3395,(R Z5301 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5377 u84 84) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1356 u94 94),Z7084,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u109 Z2361 109),Z3528⟩,⟨⟨(R Z296 u72 72),(R (R Z5561 u103 103) u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7347,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2603 113),Z3762⟩,⟨⟨(R Z747 u16 16),(R Z5797 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1951,Z7720,Z1951,Z1951⟩,(R (R u120 Z2888 120) u128 128),Z4416⟩,⟨⟨Z1121,(R Z6806 u4 4),Z1121,Z1121⟩,Z2214,Z3066,(R (R Z5217 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5410 u84 84) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1395,Z7110,Z1395,Z1395⟩,(R u64 Z2452 64),Z3589⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),(R Z5612 u112 112),(R (R u8 (R Z374 u4 4) 8) u16 16),(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨Z1788,Z7503,Z1788,Z1788⟩,(R u120 Z2659 120),Z3855⟩,⟨⟨Z927,Z5840,Z927,Z927⟩,Z1999,Z2964,(R Z4592 u103 103)⟩,⟨⟨Z1154,(R Z6834 u4 4),Z1154,Z1154⟩,Z2247,(R Z3103 u128 128),(R (R Z5242 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5479,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1428,Z7149,Z1428,Z1428⟩,(R u113 Z2516 113),Z3671⟩,⟨⟨(R u78 Z492 78),Z5674,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1830,Z7525,Z1830,Z1830⟩,(R u120 Z2763 120),(R Z4200 u79 79)⟩,⟨⟨(R Z985 u84 84),(R Z6726 u4 4),(R Z985 u84 84),(R Z985 u84 84)⟩,(R u109 Z2115 109),Z2991,(R Z4655 u112 112)⟩,⟨⟨Z1201,Z6887,Z1201,Z1201⟩,Z2270,(R u64 Z3276 64),(R Z5283 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5516 u112 112),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),Z7307,(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125)⟩,(R u113 Z2553 113),Z3716⟩,⟨⟨(R Z564 u79 79),(R Z5700 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1868,Z7572,Z1868,Z1868⟩,(R u120 Z2817 120),(R (R Z4296 u84 84) u112 112)⟩,⟨⟨(R u29 Z1044 29),(R Z6765 u4 4),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2183,(R u127 Z3031 127),Z4723⟩,⟨⟨Z1304,Z6959,Z1304,Z1304⟩,(R u45 Z2312 45),Z3434,(R Z5321 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5385 u84 84) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1362,Z7088,Z1362,Z1362⟩,(R u109 (R u78 Z2365 78) 109),Z3540⟩,⟨⟨(R u8 Z309 8),Z5569,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1735,Z7377,Z1735,Z1735⟩,(R u113 Z2613 113),Z3793⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5804,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1969,Z7779,Z1969,Z1969⟩,Z2893,(R Z4483 u103 103)⟩,⟨⟨Z1131,(R Z6810 u4 4),Z1131,Z1131⟩,Z2233,Z3072,(R Z5223 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5428,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1407 u95 95),Z7115,(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u49 Z2492 49),Z3613⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u16 16),(R (R Z5627 u103 103) u112 112),(R (R u8 (R Z379 u4 4) 8) u16 16),(R (R u8 (R Z379 u4 4) 8) u16 16)⟩,⟨(R Z1812 u103 103),Z7508,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2671 120),Z3866⟩,⟨⟨(R Z933 u84 84),(R Z5855 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,Z2032,Z2976,(R Z4604 u112 112)⟩,⟨⟨Z1169,(R Z6842 u4 4),Z1169,Z1169⟩,(R u12 Z2251 12),(R u64 Z3169 64),(R (R Z5250 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5486 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1443,Z7202,Z1443,Z1443⟩,Z2522,Z3680⟩,⟨⟨(R u78 Z504 78),(R Z5680 u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1851,Z7539,Z1851,Z1851⟩,(R u120 Z2772 120),(R (R Z4223 u79 79) u103 103)⟩,⟨⟨Z991,(R Z6735 u4 4),Z991,Z991⟩,Z2145,Z2995,Z4667⟩,⟨⟨(R u8 Z1213 8),Z6946,(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R Z2289 u112 112),Z3327,(R (R Z5289 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5524 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1564 29),Z7311,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2557 113),Z3726⟩,⟨⟨(R u12 Z581 12),(R Z5765 u103 103),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u45 Z1873 45),Z7588,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u127 Z2831 127),(R Z4352 u112 112)⟩,⟨⟨(R u93 Z1076 93),(R Z6770 u4 4),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2187,(R u127 Z3038 127),(R (R Z5196 u79 79) u84 84)⟩,⟨⟨Z1328,Z7022,Z1328,Z1328⟩,(R u109 Z2318 109),Z3463,(R (R Z5335 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5395 u84 84) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1381,Z7092,Z1381,Z1381⟩,(R u45 Z2386 45),Z3564⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z5575,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1752,Z7491,Z1752,Z1752⟩,(R u113 Z2617 113),Z3800⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5817 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1974,(R u113 Z2934 113),Z4504⟩,⟨⟨(R Z1142 u94 94),(R Z6821 u4 4),(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z2238,Z3088,(R Z5229 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5440,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1413,Z7122,Z1413,Z1413⟩,(R u49 Z2505 49),Z3637⟩,⟨⟨(R u65 Z446 65),(R Z5638 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1818,Z7513,Z1818,Z1818⟩,(R u113 Z2714 113),Z3875⟩,⟨⟨Z944,Z6369,Z944,Z944⟩,(R u8 Z2045 8),Z2983,(R (R Z4631 u103 103) u112 112)⟩,⟨⟨Z1173,(R Z6856 u4 4),Z1173,Z1173⟩,(R u12 Z2255 12),(R (R (R Z3207 u94 94) u125 125) u128 128),(R Z5255 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5494 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1469 29),Z7206,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2526 49),Z3689⟩,⟨⟨(R u12 Z519 12),(R Z5685 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1859,Z7544,Z1859,Z1859⟩,(R u120 Z2776 120),(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z998,(R Z6741 u4 4),Z998,Z998⟩,Z2156,Z2999,Z4683⟩,⟨⟨(R u120 (R u96 Z1242 96) 120),Z6950,(R u120 (R u96 Z1242 96) 120),(R u120 (R u96 Z1242 96) 120)⟩,(R (R Z2294 u76 76) u112 112),Z3339,(R Z5295 u79 79)⟩⟩,⟨⟨⟨(R u8 Z251 8),Z5530,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z7315,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128)⟩,(R u49 Z2578 49),Z3737⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R Z5774 u112 112),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨Z1924,Z7653,Z1924,Z1924⟩,(R u120 Z2872 120),(R Z4391 u103 103)⟩,⟨⟨Z1091,(R Z6774 u4 4),Z1091,Z1091⟩,Z2197,Z3045,(R (R Z5202 u79 79) u84 84)⟩,⟨⟨Z1337,Z7055,Z1337,Z1337⟩,Z2329,Z3491,(R Z5349 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5358 u84 84) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1353,Z7062,Z1353,Z1353⟩,(R u45 Z2335 45),Z3510⟩,⟨⟨(R u78 Z290 78),Z5557,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7336,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2590 49),Z3759⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R Z5793 u103 103),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨Z1945,Z7699,Z1945,Z1945⟩,(R u120 Z2882 120),(R Z4404 u112 112)⟩,⟨⟨Z1117,(R Z6798 u4 4),Z1117,Z1117⟩,Z2211,Z3061,(R Z5210 u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5405 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1388,Z7107,Z1388,Z1388⟩,(R u64 Z2441 64),Z3574⟩,⟨⟨(R u8 Z357 8),Z5592,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1765,Z7496,Z1765,Z1765⟩,Z2652,Z3823⟩,⟨⟨Z906,(R (R Z5829 u103 103) u112 112),Z906,Z906⟩,Z1987,Z2958,(R Z4572 u112 112)⟩,⟨⟨Z1149,(R Z6831 u4 4),Z1149,Z1149⟩,Z2244,(R Z3099 u128 128),(R Z5238 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5468 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1422,Z7139,Z1422,Z1422⟩,(R u113 Z2511 113),Z3647⟩,⟨⟨(R u12 Z463 12),(R Z5667 u112 112),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1824,Z7522,Z1824,Z1824⟩,Z2754,Z3890⟩,⟨⟨Z980,(R Z6720 u4 4),Z980,Z980⟩,Z2083,Z2988,(R Z4644 u103 103)⟩,⟨⟨(R Z1196 u95 95),(R Z6866 u4 4),(R Z1196 u95 95),(R Z1196 u95 95)⟩,(R u12 Z2261 12),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R Z5277 u79 79) u103 103)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5512,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1477 29),Z7212,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2550 113),Z3710⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z5695,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1865,Z7568,Z1865,Z1865⟩,(R (R Z2809 u56 56) u63 63),(R (R Z4284 u84 84) u103 103)⟩,⟨⟨(R Z1014 u4 4),(R Z6756 u4 4),(R Z1014 u4 4),(R Z1014 u4 4)⟩,Z2177,Z3028,(R Z4700 u112 112)⟩,⟨⟨(R u93 Z1287 93),Z6955,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2304 45),Z3397,(R (R Z5304 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5382 u84 84) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1358 u94 94),Z7085,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u109 (R u78 Z2362 78) 109),Z3531⟩,⟨⟨Z300,(R Z5563 u103 103),Z300,Z300⟩,⟨Z1712,Z7355,Z1712,Z1712⟩,(R u113 Z2604 113),Z3763⟩,⟨⟨(R Z748 u16 16),Z5799,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1962,Z7734,Z1962,Z1962⟩,(R (R u120 Z2890 120) u128 128),(R Z4451 u112 112)⟩,⟨⟨Z1122,(R Z6807 u4 4),Z1122,Z1122⟩,Z2218,(R u64 Z3069 64),(R Z5219 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5423 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1396,Z7111,Z1396,Z1396⟩,(R Z2457 u16 16),Z3591⟩,⟨⟨(R (R u8 (R Z375 u4 4) 8) u16 16),(R Z5617 u103 103),(R (R u8 (R Z375 u4 4) 8) u16 16),(R (R u8 (R Z375 u4 4) 8) u16 16)⟩,⟨Z1789,Z7504,Z1789,Z1789⟩,(R u120 Z2660 120),Z3856⟩,⟨⟨(R Z930 u84 84),(R Z5844 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,Z2001,Z2965,Z4595⟩,⟨⟨Z1155,(R Z6839 u4 4),Z1155,Z1155⟩,Z2248,(R Z3104 u128 128),(R Z5244 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5482 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u12 Z1429 12),Z7152,(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u113 Z2518 113),Z3672⟩,⟨⟨Z495,(R Z5675 u112 112),Z495,Z495⟩,⟨Z1832,Z7531,Z1832,Z1832⟩,(R u120 Z2764 120),(R Z4208 u79 79)⟩,⟨⟨(R Z986 u84 84),(R Z6728 u4 4),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u109 Z2116 109),Z2992,(R Z4656 u112 112)⟩,⟨⟨Z1202,Z6890,Z1202,Z1202⟩,Z2271,(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64),(R (R Z5285 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5518,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1505 29),Z7308,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2554 113),Z3718⟩,⟨⟨(R u12 Z568 12),(R Z5753 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1869,Z7575,Z1869,Z1869⟩,(R u127 (R u120 Z2818 120) 127),(R Z4304 u84 84)⟩,⟨⟨(R u29 Z1050 29),(R Z6767 u4 4),(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z2184,(R u127 Z3032 127),(R (R Z5193 u79 79) u84 84)⟩,⟨⟨Z1307,Z6966,Z1307,Z1307⟩,(R u109 Z2313 109),Z3439,(R (R Z5322 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5390 u84 84) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1368,Z7089,Z1368,Z1368⟩,Z2382,Z3542⟩,⟨⟨(R u8 Z310 8),Z5570,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1736,Z7379,Z1736,Z1736⟩,(R u113 Z2614 113),Z3794⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5808 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1971,Z7800,Z1971,Z1971⟩,(R u49 Z2895 49),(R Z4495 u112 112)⟩,⟨⟨Z1134,(R Z6811 u4 4),Z1134,Z1134⟩,Z2235,Z3080,(R Z5226 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5429,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1408 u95 95),Z7119,(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u49 Z2497 49),Z3620⟩,⟨⟨(R u1 Z408 1),(R Z5629 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1814 u103 103),Z7509,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2678 u84 84),Z3868⟩,⟨⟨Z934,(R Z5866 u112 112),Z934,Z934⟩,(R u8 Z2034 8),Z2978,Z4616⟩,⟨⟨Z1170,(R Z6848 u4 4),Z1170,Z1170⟩,(R u12 Z2252 12),Z3183,(R Z5251 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5488,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 Z1446 96),Z7203,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u49 Z2523 49),Z3682⟩,⟨⟨(R Z509 u76 76),(R Z5681 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1853,Z7540,Z1853,Z1853⟩,(R u120 Z2773 120),(R (R Z4224 u79 79) u103 103)⟩,⟨⟨Z993,(R Z6736 u4 4),Z993,Z993⟩,Z2150,Z2996,Z4668⟩,⟨⟨(R u96 Z1229 96),Z6947,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R (R Z2290 u76 76) u112 112),Z3333,(R (R Z5290 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5526,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1565 29),Z7312,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2558 113),Z3729⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z5766 u103 103),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u109 Z1905 109),Z7606,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2867 120),Z4364⟩,⟨⟨(R u93 Z1077 93),(R Z6771 u4 4),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2188,(R u127 Z3042 127),(R (R Z5199 u79 79) u84 84)⟩,⟨⟨Z1329,Z7039,Z1329,Z1329⟩,(R u109 Z2319 109),Z3464,(R Z5338 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5397 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1383,Z7093,Z1383,Z1383⟩,(R u45 Z2393 45),Z3566⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5578 u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1755,Z7492,Z1755,Z1755⟩,Z2628,Z3810⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5820 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1975,(R u113 Z2939 113),Z4508⟩,⟨⟨(R Z1143 u94 94),(R Z6822 u4 4),(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z2239,Z3092,(R (R Z5230 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5441,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1415,Z7123,Z1415,Z1415⟩,(R u113 Z2506 113),Z3639⟩,⟨⟨(R u65 Z447 65),Z5640,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1819,Z7514,Z1819,Z1819⟩,(R u113 Z2719 113),Z3876⟩,⟨⟨Z959,Z6371,Z959,Z959⟩,(R u8 Z2048 8),Z2984,(R (R Z4632 u103 103) u112 112)⟩,⟨⟨Z1181,(R Z6857 u4 4),Z1181,Z1181⟩,(R u12 Z2257 12),(R (R (R Z3208 u94 94) u125 125) u128 128),(R Z5256 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5496,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1470 29),Z7207,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2528 49),Z3690⟩,⟨⟨(R u12 Z522 12),Z5687,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1860,Z7546,Z1860,Z1860⟩,Z2778,(R Z4243 u79 79)⟩,⟨⟨Z1000,(R Z6742 u4 4),Z1000,Z1000⟩,Z2157,Z3009,Z4684⟩,⟨⟨Z1254,Z6951,Z1254,Z1254⟩,(R u45 Z2297 45),Z3392,(R Z5296 u79 79)⟩⟩,⟨⟨⟨(R u8 Z263 8),(R Z5546 u112 112),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7320,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2579 49),Z3738⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5780 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1936,Z7667,Z1936,Z1936⟩,(R u120 Z2873 120),(R Z4392 u103 103)⟩,⟨⟨Z1095,(R Z6776 u4 4),Z1095,Z1095⟩,Z2198,Z3049,(R (R (R Z5203 u79 79) u84 84) u112 112)⟩,⟨⟨Z1343,Z7056,Z1343,Z1343⟩,(R u45 Z2330 45),Z3495,(R Z5350 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5361 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1354 u94 94),Z7082,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u45 Z2337 45),Z3512⟩,⟨⟨(R u78 Z291 78),(R Z5559 u103 103),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7337,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2591 49),Z3760⟩,⟨⟨(R Z745 u16 16),(R Z5794 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1948,Z7706,Z1948,Z1948⟩,(R u120 Z2885 120),Z4412⟩,⟨⟨Z1118,(R Z6799 u4 4),Z1118,Z1118⟩,Z2212,(R u64 Z3063 64),(R (R Z5214 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5406 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1390,Z7108,Z1390,Z1390⟩,(R u64 Z2447 64),Z3575⟩,⟨⟨(R u8 Z363 8),(R Z5593 u112 112),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1770,Z7501,Z1770,Z1770⟩,(R Z2653 u56 56),Z3830⟩,⟨⟨Z908,(R (R Z5830 u103 103) u112 112),Z908,Z908⟩,Z1996,Z2959,Z4580⟩,⟨⟨Z1151,(R Z6832 u4 4),Z1151,Z1151⟩,Z2245,(R Z3100 u128 128),(R (R Z5239 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5476 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u12 Z1423 12),Z7145,(R u12 Z1423 12),(R u12 Z1423 12)⟩,(R u113 Z2513 113),Z3649⟩,⟨⟨(R u12 Z473 12),(R Z5672 u103 103),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1826,Z7523,Z1826,Z1826⟩,(R Z2757 u56 56),(R (R Z4192 u79 79) u84 84)⟩,⟨⟨(R Z983 u84 84),(R Z6723 u4 4),(R Z983 u84 84),(R Z983 u84 84)⟩,(R u45 Z2084 45),Z2989,Z4651⟩,⟨⟨(R Z1198 u95 95),(R Z6867 u4 4),(R Z1198 u95 95),(R Z1198 u95 95)⟩,(R u12 Z2262 12),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R Z5280 u79 79) u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5513 u103 103),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1483 29),Z7215,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2551 113),Z3712⟩,⟨⟨(R Z562 u76 76),Z5696,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1866,Z7570,Z1866,Z1866⟩,(R Z2810 u56 56),(R (R Z4294 u84 84) u112 112)⟩,⟨⟨(R Z1015 u4 4),(R Z6757 u4 4),(R Z1015 u4 4),(R Z1015 u4 4)⟩,Z2178,Z3029,(R Z4703 u112 112)⟩,⟨⟨(R u93 Z1292 93),Z6956,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2305 45),Z3399,(R (R Z5305 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5383 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1359 u94 94),Z7086,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u109 Z2363 109),Z3533⟩,⟨⟨(R u8 Z303 8),(R Z5564 u103 103),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1723,Z7363,Z1723,Z1723⟩,(R u113 Z2605 113),Z3764⟩,⟨⟨Z750,Z5800,Z750,Z750⟩,⟨Z1963,Z7735,Z1963,Z1963⟩,(R (R u120 Z2891 120) u128 128),(R Z4452 u112 112)⟩,⟨⟨Z1127,(R Z6808 u4 4),Z1127,Z1127⟩,Z2223,(R u64 Z3070 64),(R Z5220 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5425,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1400,Z7112,Z1400,Z1400⟩,(R u49 Z2490 49),Z3593⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5620 u112 112),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1799,Z7505,Z1799,Z1799⟩,(R u120 Z2665 120),Z3857⟩,⟨⟨(R Z931 u84 84),(R Z5845 u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,Z2003,Z2973,Z4599⟩,⟨⟨Z1157,(R Z6840 u4 4),Z1157,Z1157⟩,(R u12 Z2249 12),(R u45 (R u29 Z3115 29) 45),(R Z5245 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5483 u103 103) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u12 Z1433 12),Z7155,(R u12 Z1433 12),(R u12 Z1433 12)⟩,(R u113 Z2520 113),Z3675⟩,⟨⟨(R u78 Z502 78),Z5677,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1835,Z7532,Z1835,Z1835⟩,Z2768,(R Z4216 u79 79)⟩,⟨⟨Z988,(R Z6732 u4 4),Z988,Z988⟩,(R u109 Z2122 109),Z2993,Z4663⟩,⟨⟨(R u8 Z1204 8),Z6903,(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2276,Z3319,(R (R Z5286 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5519,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1507 29),Z7309,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2555 113),Z3719⟩,⟨⟨(R u12 Z569 12),(R Z5756 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1870,Z7580,Z1870,Z1870⟩,(R u120 Z2820 120),(R Z4308 u84 84)⟩,⟨⟨(R u29 Z1051 29),(R Z6768 u4 4),(R u29 Z1051 29),(R u29 Z1051 29)⟩,Z2185,Z3033,(R (R Z5194 u79 79) u84 84)⟩,⟨⟨Z1309,Z6987,Z1309,Z1309⟩,(R u109 Z2314 109),Z3460,(R (R Z5332 u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5392 u84 84) u103 103) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1369,Z7090,Z1369,Z1369⟩,(R u45 Z2383 45),Z3543⟩,⟨⟨Z320,(R Z5572 u112 112),Z320,Z320⟩,⟨Z1749,Z7489,Z1749,Z1749⟩,(R u113 Z2615 113),Z3797⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5809 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1972,(R u113 Z2921 113),(R Z4496 u112 112)⟩,⟨⟨Z1137,(R Z6812 u4 4),Z1137,Z1137⟩,Z2236,Z3082,(R (R Z5227 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5435 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1409 u95 95),Z7120,(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u49 Z2502 49),Z3632⟩,⟨⟨(R u65 Z434 65),(R Z5630 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1815,Z7510,Z1815,Z1815⟩,(R u49 Z2682 49),Z3873⟩,⟨⟨Z936,Z6105,Z936,Z936⟩,(R u8 Z2037 8),Z2979,(R Z4623 u103 103)⟩,⟨⟨Z1171,(R Z6849 u4 4),Z1171,Z1171⟩,Z2253,(R (R Z3205 u125 125) u128 128),(R Z5252 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5489 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1452 96),Z7204,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u49 Z2524 49),Z3684⟩,⟨⟨Z512,(R (R Z5682 u103 103) u112 112),Z512,Z512⟩,⟨Z1854,Z7541,Z1854,Z1854⟩,(R u120 Z2774 120),(R Z4231 u79 79)⟩,⟨⟨Z994,(R Z6737 u4 4),Z994,Z994⟩,Z2151,Z2997,(R Z4675 u112 112)⟩,⟨⟨(R u120 Z1231 120),Z6948,(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R (R Z2291 u76 76) u112 112),Z3335,(R Z5292 u79 79)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R Z5527 u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1567 29),Z7313,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2574,Z3733⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5769 u112 112),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u109 Z1906 109),Z7612,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2869 120),Z4376⟩,⟨⟨(R u93 Z1082 93),(R Z6772 u4 4),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2189,(R u127 Z3043 127),(R (R (R Z5200 u79 79) u84 84) u103 103)⟩,⟨⟨Z1330,Z7042,Z1330,Z1330⟩,(R u109 Z2322 109),Z3465,(R Z5346 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5398 u84 84) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1384,Z7095,Z1384,Z1384⟩,(R u45 Z2395 45),Z3568⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z5579 u112 112),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1761,Z7493,Z1761,Z1761⟩,Z2648,Z3813⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5823 u103 103) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1976,(R Z2942 u125 125),Z4556⟩,⟨⟨(R Z1145 u94 94),(R Z6823 u4 4),(R Z1145 u94 94),(R Z1145 u94 94)⟩,Z2240,Z3093,(R Z5232 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5448,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u12 Z1416 12),Z7129,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2507 113),Z3642⟩,⟨⟨(R Z455 u77 77),Z5641,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1820,Z7515,Z1820,Z1820⟩,(R u113 Z2720 113),Z3877⟩,⟨⟨Z960,Z6535,Z960,Z960⟩,(R Z2051 u56 56),Z2985,(R Z4639 u103 103)⟩,⟨⟨Z1186,(R Z6863 u4 4),Z1186,Z1186⟩,(R u12 Z2258 12),(R (R Z3209 u94 94) u125 125),(R Z5271 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5497,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1473 29),Z7208,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2530 49),Z3691⟩,⟨⟨Z531,(R Z5688 u112 112),Z531,Z531⟩,⟨Z1862,Z7547,Z1862,Z1862⟩,Z2780,(R Z4247 u79 79)⟩,⟨⟨Z1002,(R Z6743 u4 4),Z1002,Z1002⟩,Z2159,(R Z3020 u63 63),Z4687⟩,⟨⟨(R u29 Z1255 29),Z6952,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2298 45),Z3393,(R (R Z5298 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u78 Z281 78),Z5548,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7321,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2587 49),Z3741⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5781 u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1937,Z7670,Z1937,Z1937⟩,(R u120 Z2876 120),Z4400⟩,⟨⟨Z1105,(R Z6793 u4 4),Z1105,Z1105⟩,Z2199,Z3052,(R (R Z5205 u79 79) u84 84)⟩,⟨⟨Z1347,Z7057,Z1347,Z1347⟩,(R u45 Z2331 45),Z3498,(R Z5354 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5374 u84 84) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1355 u94 94),Z7083,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u109 Z2360 109),Z3527⟩,⟨⟨(R u78 Z293 78),(R Z5560 u103 103),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7340,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2602 113),Z3761⟩,⟨⟨(R Z746 u16 16),Z5796,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1949,Z7712,Z1949,Z1949⟩,(R (R u120 Z2887 120) u128 128),Z4415⟩,⟨⟨Z1119,(R Z6800 u4 4),Z1119,Z1119⟩,Z2213,(R u64 Z3064 64),(R Z5216 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5409 u84 84) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1394,Z7109,Z1394,Z1394⟩,(R u64 Z2449 64),Z3577⟩,⟨⟨(R u8 Z369 8),(R Z5609 u103 103),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1786,Z7502,Z1786,Z1786⟩,(R Z2654 u56 56),Z3854⟩,⟨⟨Z926,(R Z5838 u112 112),Z926,Z926⟩,Z1998,Z2962,(R Z4591 u103 103)⟩,⟨⟨Z1152,(R Z6833 u4 4),Z1152,Z1152⟩,(R u12 Z2246 12),(R Z3101 u128 128),(R Z5241 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5478,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u12 Z1427 12),Z7146,(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u113 Z2515 113),Z3651⟩,⟨⟨(R u12 Z475 12),Z5673,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1829,Z7524,Z1829,Z1829⟩,(R u120 Z2762 120),(R Z4199 u79 79)⟩,⟨⟨(R Z984 u84 84),(R Z6724 u4 4),(R Z984 u84 84),(R Z984 u84 84)⟩,(R u109 Z2110 109),Z2990,Z4652⟩,⟨⟨(R Z1199 u95 95),(R Z6869 u4 4),(R Z1199 u95 95),(R Z1199 u95 95)⟩,Z2263,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R Z5282 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z5515,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1493 93),Z7242,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2552 113),Z3713⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z5699 u112 112),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1867,Z7571,Z1867,Z1867⟩,(R u127 (R u120 Z2815 120) 127),(R (R Z4295 u84 84) u112 112)⟩,⟨⟨Z1042,(R Z6761 u4 4),Z1042,Z1042⟩,Z2182,(R u127 Z3030 127),(R Z4704 u112 112)⟩,⟨⟨(R u93 Z1293 93),Z6957,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2308 45),Z3432,(R Z5310 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5384 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1360,Z7087,Z1360,Z1360⟩,(R u109 (R u78 Z2364 78) 109),Z3536⟩,⟨⟨(R u8 Z308 8),(R Z5567 u112 112),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1734,Z7370,Z1734,Z1734⟩,(R u113 Z2612 113),Z3774⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5802 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1966,Z7739,Z1966,Z1966⟩,(R (R u120 Z2892 120) u128 128),Z4464⟩,⟨⟨Z1128,(R Z6809 u4 4),Z1128,Z1128⟩,Z2225,(R u64 Z3071 64),(R Z5222 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5426 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1406,Z7113,Z1406,Z1406⟩,(R u49 Z2491 49),Z3595⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z5623,(R (R u8 (R Z378 u4 4) 8) u16 16),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨Z1800,Z7506,Z1800,Z1800⟩,(R u120 Z2666 120),Z3861⟩,⟨⟨(R Z932 u84 84),(R Z5854 u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,Z2030,Z2975,(R Z4603 u112 112)⟩,⟨⟨Z1167,(R Z6841 u4 4),Z1167,Z1167⟩,Z2250,Z3158,(R Z5249 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5485 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1440 96),Z7174,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2521 113),Z3677⟩,⟨⟨(R u78 Z503 78),Z5678,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1848,Z7533,Z1848,Z1848⟩,(R u120 Z2771 120),(R Z4219 u79 79)⟩,⟨⟨Z990,(R Z6734 u4 4),Z990,Z990⟩,Z2136,Z2994,Z4664⟩,⟨⟨(R u8 Z1207 8),Z6918,(R u8 Z1207 8),(R u8 Z1207 8)⟩,Z2282,Z3320,(R (R (R Z5287 u79 79) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5523,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1509 29),Z7310,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2556 113),Z3724⟩,⟨⟨(R u12 Z575 12),(R (R Z5763 u103 103) u112 112),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1871,Z7582,Z1871,Z1871⟩,(R u127 (R u120 Z2822 120) 127),Z4332⟩,⟨⟨(R u93 Z1070 93),(R Z6769 u4 4),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2186,(R u127 Z3037 127),(R (R Z5195 u79 79) u84 84)⟩,⟨⟨Z1315,Z7019,Z1315,Z1315⟩,(R u109 Z2315 109),Z3462,(R Z5334 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5394 u84 84) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1380,Z7091,Z1380,Z1380⟩,(R u45 Z2384 45),Z3563⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z5574,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1750,Z7490,Z1750,Z1750⟩,(R u113 Z2616 113),Z3799⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5814,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1973,(R u113 Z2928 113),Z4503⟩,⟨⟨Z1140,(R Z6813 u4 4),Z1140,Z1140⟩,Z2237,Z3087,(R Z5228 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5438 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1411 u95 95),Z7121,(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u49 Z2503 49),Z3633⟩,⟨⟨(R u65 Z440 65),(R Z5633 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1817 u103 103),Z7512,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2708 113),Z3874⟩,⟨⟨Z941,Z6121,Z941,Z941⟩,(R u8 Z2039 8),Z2982,(R Z4627 u103 103)⟩,⟨⟨Z1172,(R Z6850 u4 4),Z1172,Z1172⟩,Z2254,(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R Z5253 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5491,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1463 u76 76) u84 84),Z7205,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,(R u49 Z2525 49),Z3688⟩,⟨⟨(R u12 Z518 12),(R Z5684 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1857,Z7543,Z1857,Z1857⟩,(R u120 Z2775 120),(R (R Z4235 u79 79) u112 112)⟩,⟨⟨Z996,(R Z6740 u4 4),Z996,Z996⟩,Z2154,Z2998,(R Z4676 u112 112)⟩,⟨⟨(R u120 (R u96 Z1236 96) 120),Z6949,(R u120 (R u96 Z1236 96) 120),(R u120 (R u96 Z1236 96) 120)⟩,(R (R Z2293 u76 76) u112 112),Z3337,(R (R Z5293 u79 79) u112 112)⟩⟩,⟨⟨⟨Z247,Z5529,Z247,Z247⟩,⟨(R u96 (R u80 Z1649 80) 96),Z7314,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,(R u49 Z2576 49),Z3735⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),Z5771,(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R Z1920 u103 103),Z7637,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 Z2870 120),Z4384⟩,⟨⟨(R u93 Z1083 93),(R Z6773 u4 4),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2191,(R u127 Z3044 127),(R (R Z5201 u79 79) u84 84)⟩,⟨⟨Z1335,Z7054,Z1335,Z1335⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3467,(R (R Z5347 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5400 u84 84),Z35,Z35⟩,⟨Z1385,Z7096,Z1385,Z1385⟩,(R u45 Z2397 45),Z3569⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z5584,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1762,Z7494,Z1762,Z1762⟩,(R Z2649 u56 56),Z3818⟩,⟨⟨Z883,(R Z5825 u103 103),Z883,Z883⟩,Z1983,Z2946,(R Z4560 u103 103)⟩,⟨⟨(R Z1147 u94 94),(R Z6824 u4 4),(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2242,Z3094,(R Z5233 u79 79)⟩⟩,⟨⟨⟨Z88,(R Z5449 u112 112),Z88,Z88⟩,⟨Z1417,Z7137,Z1417,Z1417⟩,(R u113 Z2508 113),Z3644⟩,⟨⟨Z459,(R Z5644 u112 112),Z459,Z459⟩,⟨Z1821,Z7516,Z1821,Z1821⟩,(R Z2731 u125 125),Z3881⟩,⟨⟨Z962,(R Z6713 u4 4),Z962,Z962⟩,(R u120 Z2068 120),Z2986,(R Z4640 u103 103)⟩,⟨⟨Z1193,(R Z6864 u4 4),Z1193,Z1193⟩,Z2259,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z5272 u79 79) u112 112)⟩⟩,⟨⟨⟨Z139,(R Z5500 u112 112),Z139,Z139⟩,⟨(R u29 Z1474 29),Z7209,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2532 49),Z3707⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z5691,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1863,Z7552,Z1863,Z1863⟩,Z2785,(R Z4260 u84 84)⟩,⟨⟨Z1004,(R Z6745 u4 4),Z1004,Z1004⟩,Z2161,Z3023,Z4688⟩,⟨⟨(R u93 Z1281 93),Z6953,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2299 45),Z3394,(R Z5300 u79 79)⟩⟩,⟨⟨⟨(R u78 Z282 78),(R Z5554 u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7324,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2588 49),Z3756⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5790 u103 103),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1940,Z7688,Z1940,Z1940⟩,(R u120 Z2878 120),(R Z4402 u112 112)⟩,⟨⟨Z1114,(R Z6794 u4 4),Z1114,Z1114⟩,Z2209,(R u64 Z3057 64),(R (R Z5206 u79 79) u84 84)⟩,⟨⟨Z1348,Z7060,Z1348,Z1348⟩,(R u45 Z2332 45),Z3505,(R (R Z5355 u84 84) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19386 ok19386)
