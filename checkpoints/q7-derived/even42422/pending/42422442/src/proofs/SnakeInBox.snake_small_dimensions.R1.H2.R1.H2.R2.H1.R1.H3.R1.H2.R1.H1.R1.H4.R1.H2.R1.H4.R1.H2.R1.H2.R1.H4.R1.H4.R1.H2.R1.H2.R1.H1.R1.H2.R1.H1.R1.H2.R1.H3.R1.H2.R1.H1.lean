import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s32727 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 738672804677025814) (lf 57349)) (node (lf 999903581552459918) (lf 10201186328) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575609) (lf 11543642156) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 138001997414432) (lf 1843297) (lf 1843297))) (node (node (lf 40134926082057) (lf 3342691) (lf 1071971067906097184) (lf 40134926082057)) (node (lf 11611234469) (lf 900819991501799478) (lf 11611234469) (lf 11611234469)) (node (lf 119311039013001) (lf 105565330604086) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 1130517868833275972) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171593) (lf 109962102112296) (lf 7674737348549831868472) (lf 1171593)) (node (lf 134702859493557) (lf 810734799580200990) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556937) (lf 116555749425230) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 7674521149379438624776) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782161559) (lf 7379409281792660979736) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565532897460) (lf 918839882200645672) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509721) (lf 1130533258238197772) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304157438144) (lf 7674584201973245181964) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1597579) (lf 3178821) (lf 7674674279463350894614) (lf 1597579)) (node (lf 29140078338053) (lf 864778000343236638) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926090784102505085681668) (lf 109962840309806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942040) (lf 1130494776941264932) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1006739467) (lf 3506545) (lf 7231871364596804927524) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 112160655654988) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 7822338327135587500096) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160192310947151912) (lf 1130534361642156102) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1220629) (lf 13087719478) (lf 7674737355146901635140) (lf 1220629)) (node (lf 65424767508519) (lf 7527172388865490616350) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544200348022960848916) (lf 15033303136) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664330421) (lf 972867688592605192) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13745439023113) (lf 10200875032) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056381) (lf 639016) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 891797947900542990) (lf 778323) (lf 778323)) (node (lf 3178765) (lf 1153051256375050252) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 1107975676205760544) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 10469621800) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 117659421818926) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 1130504672680280102) (lf 1990887) (lf 1990887))) (node (node (lf 10537246859) (lf 3539325) (lf 972886382169604132) (lf 10537246859)) (node (lf 12953444525) (lf 123155772211296) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323589) (lf 1008911877164236864) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 138005085618292) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108257235077) (lf 112163273179212) (lf 1071975471858434118) (lf 117108257235077)) (node (lf 105015642742935) (lf 7896161313535881281566) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1130504670667014152) (lf 1761367) (lf 1761367)) (node (lf 135805122822326) (lf 972885280778911752) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 119309428007063) (lf 7895990173451506008088) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074925) (lf 95669054717996) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 882790749048438804) (lf 2056403) (lf 2056403)) (node (lf 3490073) (lf 7231862345302922264590) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 891820483057057824) (lf 4764852231)) (node (lf 3825541157) (lf 1135001674567352364) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 109963242962996) (lf 5436416071) (lf 5436416071)) (node (lf 7852564549) (lf 891813891691561016) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750411) (lf 112163273539660) (lf 1153051257985663012) (lf 25840603750411)) (node (lf 31339638464533) (lf 7527046288075924013086) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465358) (lf 1135017065582559304) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666995278) (lf 1130538762373087342) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 47830836387863) (lf 774704908015599640) (lf 1108015265201700972) (lf 47830836387863)) (node (lf 3825655833) (lf 11543085096) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415255) (lf 140747891343368) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852565098911132447113276) (lf 6051207673089068548108) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269899) (lf 7896071238244798824472) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 7527136367765052981292) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 1130504671606538262) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 828743699054985236) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 1062931982679539734) (lf 155659)) (node (lf 53330676293663) (lf 116558433779736) (lf 53330676293663) (lf 53330676293663)) (node (lf 17248559293) (lf 98967723868206) (lf 17248559293) (lf 17248559293)) (node (lf 1585320401457348640) (lf 129752774836256) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 130856380121120) (lf 79791760605869319544422404)) (node (lf 11611185293) (lf 954868684588482624) (lf 11611185293) (lf 11611185293)) (node (lf 972888033719779464) (lf 100063074959414) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577847527) (lf 1130533261996294212) (lf 16577847527) (lf 16577847527))) (node (node (lf 1712265) (lf 5235040296) (lf 8707800052675719594040) (lf 1712265)) (node (lf 103915996881045) (lf 98966650126366) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 14362001486) (lf 123159329734856) (lf 123159329734856)) (node (lf 8389566579) (lf 828737101985218568) (lf 8389566579) (lf 8389566579))) (node (node (lf 100615985488007) (lf 711652311524687896) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532881048) (lf 12885426216) (lf 105565532881048) (lf 105565532881048)) (node (lf 119311307448473) (lf 698139315632504846) (lf 119311307448473) (lf 119311307448473)) (node (lf 3219847) (lf 9002749775282748817420) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3293509) (lf 1108004265656238102) (lf 872488965)) (node (lf 99517413499013) (lf 954849992890810398) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 918829989012013102) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 891802896575283236) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3408249) (lf 8707610890496253411364) (lf 11476770955)) (node (lf 12819226791) (lf 13691486284) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162573) (lf 112163071557696) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 140754334302278) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981044251920580612) (lf 918844280247222307) (lf 8781587035567761784900) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 109961766567966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530437) (lf 1130480481410842632) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041812513849524) (lf 972868788104249352) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 31337759301641) (lf 774702704026288152) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 14227767336) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 118757658837006) (lf 680011) (lf 680011)) (node (lf 3293453) (lf 675618011578810382) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 936839987327189024) (lf 13221601413)) (node (lf 819750800901554310) (lf 138548935098408) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 7084369478396991160372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 936839992360697894) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093899) (lf 878288798956634136) (lf 9076689887159191650340) (lf 112710479093899)) (node (lf 12886327468) (lf 810734797835272222) (lf 12886327468) (lf 12886327468)) (node (lf 8117504253868195217548) (lf 918844280381472840) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 17181638779) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136348821) (lf 138551552344142) (lf 9076861042636729712710) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 963857189192777758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1130512367248523272) (lf 65426780905495) (lf 65426780905495)) (node (lf 974905) (lf 8707754990291166740488) (lf 974905) (lf 974905))) (node (node (lf 119309428007049) (lf 6715425574329711493144) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559197) (lf 7527082324569524437036) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956932425629850) (lf 1130517865612050452) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473695) (lf 8781388847497343172622) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 1071964470836232224) (lf 9597689991)) (node (lf 11745468587) (lf 954858788983832622) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 918833287546896436) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 118759605100600) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448981879698046982) (lf 117660831678550) (lf 8781478932684030279718) (lf 9961448981879698046982)) (node (lf 93089501971846011145191444) (lf 774706004842872862) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843434573) (lf 1135019264605536332) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040935598) (lf 140754334679156) (lf 16040935598) (lf 16040935598))) (node (node (lf 47832447049751) (lf 918820096091717656) (lf 140753864687732) (lf 47832447049751)) (node (lf 3825639465) (lf 11677319208) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 698140415009931276) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224653501) (lf 882782497342226444) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990895282651873420) (lf 900803493592891416) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 7527172396562072010796) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 138003206029334) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 1062930883167911956) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 6789140491931134230550) (lf 1138821)) (node (lf 303139) (lf 1008889886931681304) (lf 303139) (lf 303139)) (node (lf 581699) (lf 100067235512366) (lf 581699) (lf 581699)) (node (lf 123710025179345) (lf 138005084799008) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13490004103) (lf 3244397) (lf 1108015258624950304) (lf 13490004103)) (node (lf 103915460010125) (lf 1135012669683630144) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 117659958689846) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 140750642962500) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 1597480) (lf 1153035866164822072) (lf 3422724115)) (node (lf 6936804533563976614036) (lf 100066161770526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 117661971955796) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 118756382867464) (lf 8389566517) (lf 8389566517))) (node (node (lf 6715326495144419672198) (lf 819738698689347608) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516147) (lf 963880277192015912) (lf 516147) (lf 516147)) (node (lf 1008925627905638552) (lf 738675560569667598) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3482023) (lf 7674674273965792755724) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1153056754604359702) (lf 1409392645)) (node (lf 1026915284114751620) (lf 1134993977985957918) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 963865983540903982) (lf 117111747289221) (lf 117111747289221)) (node (lf 876611) (lf 936838890701586468) (lf 876611) (lf 876611))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7674674287159932289060) (lf 7453250302387237781643)) (node (lf 16040583343) (lf 138548935098446) (lf 16040583343) (lf 16040583343)) (node (lf 100344827885064449117683724) (lf 12885540928) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 1130534362313244752) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235091) (lf 109964249645128) (lf 9003074065242245660740) (lf 117108257235091)) (node (lf 101717107957911) (lf 918821192918990878) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 698140414741495816) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896983) (lf 7305739390291907379208) (lf 7986896983) (lf 7986896983))) (node (node (lf 31338296188937) (lf 9297933715856727310360) (lf 31338296188937) (lf 31338296188937)) (node (lf 1400987) (lf 138546787516456) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 1130534357884059662) (lf 1810635) (lf 1810635)) (node (lf 3244303) (lf 828740400520101902) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 140748628738080) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 819749700650844204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 864790089736650804) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 1062940781927301158) (lf 1876069) (lf 1876069))) (node (node (lf 11611119757) (lf 963877532842246168) (lf 9002947946860493013028) (lf 11611119757)) (node (lf 12148170899) (lf 86866653413406) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 963880277192065096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598604) (lf 1099008061853302892) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7822230220957885309074) (lf 1135024766928781398) (lf 8781713142954398154832) (lf 7822230220957885309074)) (node (lf 1515577) (lf 1134993975838375966) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 138003205914632) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072827) (lf 140751984984072) (lf 2072827) (lf 2072827))) (node (node (lf 7969822186296669536392) (lf 9297969744653746339864) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16980091061) (lf 810742498443296812) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 1130533258775068692) (lf 8389402717) (lf 8389402717)) (node (lf 3244321) (lf 9076626824669780443150) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 118760543928352) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 900818891990171700) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 1135006070466002996) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 1071957876786708536) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480971) (lf 138551552606332) (lf 1098997067475222566) (lf 10671480971)) (node (lf 101716973740197) (lf 7527055295275178770462) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 9298113888429124780108) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 630578716770140168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87421443301523) (lf 1008892088639291416) (lf 9076897092324469669996) (lf 87421443301523)) (node (lf 4362543129) (lf 954862082686615592) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061571222) (lf 1130504670935449612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513899808129212) (lf 1062926485121400844) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 34636831121431) (lf 7822338305145354944536) (lf 34636831121431) (lf 34636831121431)) (node (lf 1581121) (lf 9298077842039919706156) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 140754333909014) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 7231862348601457147924) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 972867689532129302) (lf 1138823)) (node (lf 1400995) (lf 86871887904798) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 864786793483468846) (lf 1728707) (lf 1728707)) (node (lf 141302345474265) (lf 138005219033120) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110511187370117) (lf 3375473) (lf 1108019656671526944) (lf 110511187370117)) (node (lf 25841409253391) (lf 954873082634993736) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053954476615417994) (lf 900825483825446976) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 925769) (lf 138003206422598) (lf 925769) (lf 925769))) (node (node (lf 14161191059) (lf 13087637548) (lf 9076861034940148318264) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 7896071241543333707806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 1008923971792142422) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 140746615422984) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551489900678) (lf 963853888912687128) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564861) (lf 954875276826345512) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 1130494775464869902) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 8781587004781436207116) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 891802890870751264) (lf 4630683653)) (node (lf 30239724216359) (lf 98966515908648) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 9298113871936450363438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 1062939682415673380) (lf 1990885) (lf 1990885))) (node (node (lf 1207006482449645572) (lf 3416479) (lf 7674728330355460833316) (lf 1207006482449645572)) (node (lf 105015105872015) (lf 14228357204) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 116561118134336) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478765) (lf 129756868862060) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321931657349) (lf 13423370312) (lf 972891882009526342) (lf 86321931657349)) (node (lf 135802505339063) (lf 963857187447881758) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406084) (lf 738675560167014408) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805928259798) (lf 9002839845076273135624) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 101715094462613) (lf 7084333434206809341976) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 7084333445201925619756) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 698140415546802196) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 1107963581577822222) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 118759604289568) (lf 2617319431)) (node (lf 31338833174537) (lf 954857689472204844) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 105565196386356) (lf 1646665) (lf 1646665)) (node (lf 827429) (lf 1130538757541249062) (lf 827429) (lf 827429))) (node (node (lf 112710479093893) (lf 13087506472) (lf 1098997067341004836) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 1134993975837786142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806735) (lf 13422411848) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 1108015258960576620) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 1597552) (lf 9076870055333542608976) (lf 1237015)) (node (lf 3825655861) (lf 900814488306286632) (lf 3825655861) (lf 3825655861)) (node (lf 135804653084887) (lf 1130534357481406472) (lf 135804653084887) (lf 135804653084887)) (node (lf 14020088513050675347548) (lf 6051171644292049518604) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 253979) (lf 819738700300075032) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 819749695416352812) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 137998775877654) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 6051207677487115059220) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 1107994367903711264) (lf 13355901063)) (node (lf 11068532857727317475340) (lf 98966516400180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502125705) (lf 12080513076) (lf 119310502125705) (lf 119310502125705)) (node (lf 843847) (lf 140754334187576) (lf 843847) (lf 843847))) (node (node (lf 11745353871) (lf 89620801503262) (lf 1153056755678101542) (lf 11745353871)) (node (lf 134702322573477) (lf 9297942726354516951070) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396644407632502292552) (lf 117661435084876) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1990771) (lf 666607513789169672) (lf 1990771) (lf 1990771))) (node (node (lf 100615985504407) (lf 711652306692849688) (lf 1153056760912593012) (lf 100615985504407)) (node (lf 101717107974297) (lf 100060793061416) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509781) (lf 1130517865075179532) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249042624) (lf 6125057699778824273932) (lf 17249042624) (lf 17249042624))) (node (node (lf 86441664369572064459407374) (lf 112160387203096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779568160) (lf 9298113870836938735660) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6375989279) (lf 101165472088096) (lf 6375989279) (lf 6375989279)) (node (lf 3522863) (lf 7674674278363839266836) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 891795194289324054) (lf 90117)) (node (lf 8191210140077751713934) (lf 7896161310237346398232) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744825) (lf 138550008840236) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332689952801) (lf 114359611818016) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9740061028098481635332) (lf 3178857) (lf 1107999865461932064) (lf 9740061028098481635332)) (node (lf 15906218155) (lf 1135007172125491254) (lf 15906218155) (lf 15906218155)) (node (lf 972891882211819716) (lf 900819986267308086) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7986798663) (lf 118760410406980) (lf 7986798663) (lf 7986798663))) (node (node (lf 1712271) (lf 109955995164712) (lf 9002902921859335503928) (lf 1712271)) (node (lf 101716973625493) (lf 7896017198347805163550) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 1135023662652096590) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 8707538817509052563464) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 7526983234382605828120) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992472) (lf 954868679756480552) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441666201) (lf 1130537656284774412) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162371) (lf 972867688861040652) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3195205) (lf 8707691947592964833302) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 900806797362266142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 918829986730311726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 828752501791981604) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2885787659) (lf 3359091) (lf 7305658340891777351716) (lf 2885787659)) (node (lf 11745452199) (lf 954875281658249292) (lf 11745452199) (lf 11745452199)) (node (lf 51132727140421) (lf 7896125303430559924288) (lf 51132727140421) (lf 51132727140421)) (node (lf 1925227) (lf 1130537660177088582) (lf 1925227) (lf 1925227))) (node (node (lf 46732801122323) (lf 900827140743299136) (lf 972886384317087812) (lf 46732801122323)) (node (lf 65424767508503) (lf 900806792127774750) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509879316) (lf 16912449648) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 134705544077493) (lf 8707601867903835865096) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31337759301653) (lf 6420241640352802766872) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 963886874261880872) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 1130512367651176462) (lf 778315) (lf 778315)) (node (lf 3195149) (lf 1153052355886694412) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 140748494503968) (lf 13221568645)) (node (lf 100617059360903) (lf 116558702215208) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768226848834) (lf 1135002771931398190) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892547) (lf 1130511269750145062) (lf 1892547) (lf 1892547))) (node (node (lf 11610988683) (lf 3383707) (lf 8707755005684329529380) (lf 11610988683)) (node (lf 1433773) (lf 138548935098480) (lf 1433773) (lf 1433773)) (node (lf 114912724033677) (lf 1135012667536048192) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623630630988) (lf 138005219836022) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117110136316053) (lf 13691805772) (lf 1108004268877463622) (lf 117110136316053)) (node (lf 135801968320663) (lf 954849989938020382) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 882790748243132424) (lf 65426781003847) (lf 65426781003847)) (node (lf 1112522164304265398) (lf 1153029265873731592) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094446217) (lf 783709905562746904) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107765) (lf 6715425585324827770924) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 1130511268542185492) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 7305649321597894688782) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 936856480001851424) (lf 2617434119)) (node (lf 2751766537) (lf 11544002604) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453641) (lf 918833285265195060) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 1130512370469748792) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794827) (lf 10940022862) (lf 9076870031144286797860) (lf 43432789794827)) (node (lf 64325255864357) (lf 774706002561171486) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 13422690376) (lf 1712209) (lf 1712209)) (node (lf 16040935654) (lf 140754334629998) (lf 16040935654) (lf 16040935654))) (node (node (lf 47832447000599) (lf 783712107270357016) (lf 140753327816812) (lf 47832447000599)) (node (lf 35737953542185) (lf 864786790262095912) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164807) (lf 140754333794312) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 7674521151578461880332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 846763051944411276) (lf 864774698855563288) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 7822284272944942678060) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 882790749182656534) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 891794094777696276) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 1107967979624333334) (lf 286739)) (node (lf 53330676293657) (lf 963853890657894424) (lf 53330676293657) (lf 53330676293657)) (node (lf 17248559289) (lf 819750794927980590) (lf 17248559289) (lf 17248559289)) (node (lf 12986944728738600452128) (lf 138004547862560) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 9740205152083657170950) (lf 3342697) (lf 134154915053600) (lf 9740205152083657170950)) (node (lf 15906218149) (lf 963875883843240000) (lf 15906218149) (lf 15906218149)) (node (lf 972891882211819656) (lf 1135007169977630774) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040911047) (lf 1130534361507938372) (lf 16040911047) (lf 16040911047))) (node (node (lf 114358739894408) (lf 13087146024) (lf 8781587028970692018232) (lf 114358739894408)) (node (lf 134702859460773) (lf 7084369466302363254814) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 138546787516494) (lf 5839167571) (lf 5839167571)) (node (lf 7852679253) (lf 882780298318970888) (lf 7852679253) (lf 7852679253))) (node (node (lf 118208171532423) (lf 9297870665461944008728) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 918844280247222312) (lf 516157) (lf 516157)) (node (lf 123709622395033) (lf 698140415144149006) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326211) (lf 9076536751577721241612) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 140751985098774) (lf 1409359877)) (node (lf 125906229436549) (lf 963857192145567774) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 9298077843139431333934) (lf 125907840344261) (lf 125907840344261)) (node (lf 827427) (lf 1130512369127571492) (lf 827427) (lf 827427))) (node (node (lf 13624254603) (lf 3424633) (lf 1153012775078117412) (lf 13624254603)) (node (lf 11745419407) (lf 116558702215246) (lf 11745419407) (lf 11745419407)) (node (lf 59928551661581) (lf 954868679756595264) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 138003206504528) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840614172431630340) (lf 918844288233209928) (lf 9002947964452679057476) (lf 83418980840614172431630340)) (node (lf 93696104703966975552176150) (lf 918821190637289502) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470319301) (lf 698136016694919176) (lf 134704470319301) (lf 134704470319301)) (node (lf 1103514964915290292) (lf 8707610875103090622472) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 18143619751945) (lf 7822194189957278826520) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466539) (lf 117655261069352) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 1062934733740933134) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326221) (lf 6051207674188580175886) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 118758396182560) (lf 11074183301)) (node (lf 1035927981531652258) (lf 1277992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821735768159698950) (lf 7527091336166825705524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925283) (lf 1130517866820010022) (lf 1925283) (lf 1925283))) (node (node (lf 10537246853) (lf 878307490654584856) (lf 972891879727824932) (lf 10537246853)) (node (lf 1466419) (lf 819741997224230942) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 918844282663174216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 17181925592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283269) (lf 1597518) (lf 1153051260267364422) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 9298122870339612098590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12617996332616565440534) (lf 936833943771676680) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 958521) (lf 972891877848776712) (lf 958521) (lf 958521))) (node (node (lf 828746454143238280) (lf 7084360455804573614104) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980123837) (lf 810742496161595436) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 118757658886164) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 9002749776382260445198) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 1107993268392067104) (lf 10134560903)) (node (lf 11611234443) (lf 95667981516846) (lf 11611234443) (lf 11611234443)) (node (lf 4899512329) (lf 9298077846437966217268) (lf 4899512329) (lf 4899512329)) (node (lf 15906676901) (lf 138003206307896) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593097067773902854) (lf 123156242333792) (lf 9076626837863919976486) (lf 9961593097067773902854)) (node (lf 93091568025198314593337380) (lf 9297933719155262193694) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412361) (lf 13690847308) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040902830) (lf 140754334695542) (lf 16040902830) (lf 16040902830))) (node (node (lf 84022336846697872777953286) (lf 85772108152856) (lf 140753998905462) (lf 84022336846697872777953286)) (node (lf 3825639449) (lf 819754091852234792) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 85221546655756) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664527037) (lf 891789696731185164) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414155484147122316) (lf 7896107267041817853976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 109962706092076) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 1062934734277804054) (lf 16980353181) (lf 16980353181)) (node (lf 3326247) (lf 1071938082556870676) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 7231862349700968775702) (lf 1204357)) (node (lf 319523) (lf 1134990677303492632) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 7527136368864564609070) (lf 1614019) (lf 1614019)) (node (lf 141302345490649) (lf 135247849324571) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 110511187370119) (lf 3309933) (lf 140753326932000) (lf 110511187370119)) (node (lf 130303739076749) (lf 12886179904) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 12214730806) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 140754334285892) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570207763) (lf 900827139401121836) (lf 1098997068683182136) (lf 5570207763)) (node (lf 9002857885867424759972) (lf 7527136360068471586846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 1135023662652325972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852433461) (lf 1062924286098145288) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 864774695634141208) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417835) (lf 109958679560232) (lf 417835) (lf 417835)) (node (lf 977398781112287384) (lf 738668412469018638) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3547567) (lf 8707691942095406694412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 747687700647411744) (lf 2483134469)) (node (lf 1026919682161262724) (lf 10604478494) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840311429) (lf 95665028448302) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 1130517866685792292) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3219847) (lf 972878685588095012) (lf 1155085)) (node (lf 16040452239) (lf 1278030) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114947084) (lf 7896161332227578953792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 1130537660848177232) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516339626131) (lf 109958679560227) (lf 9076861041537218084932) (lf 99516339626131)) (node (lf 135802102669491) (lf 9298077834343338311710) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771093) (lf 1130485978969063432) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896951) (lf 7674674271766769500168) (lf 7986896951) (lf 7986896951))) (node (node (lf 10330428900450345598996) (lf 94568200896536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2056363) (lf 917544) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 1130537656418992142) (lf 2056413) (lf 2056413)) (node (lf 3260687) (lf 891790796242812942) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3391829) (lf 882806686598234144) (lf 1105927)) (node (lf 31338833174565) (lf 864785696924631084) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035937878814244998) (lf 7822284277342989189172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893029) (lf 1130533259983028262) (lf 893029) (lf 893029))) (node (node (lf 13758603405) (lf 13087473688) (lf 9076734923155465437220) (lf 13758603405)) (node (lf 16308936883) (lf 954849988058611742) (lf 16308936883) (lf 16308936883)) (node (lf 44535523139655) (lf 1008916274136858696) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135037413930598572) (lf 1130537662727225452) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822230218758660702340) (lf 14362894422) (lf 9003074071839315427408) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 10604118046) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415315) (lf 1062934733338279944) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056435) (lf 9003074032256896827400) (lf 2056435) (lf 2056435))) (node (node (lf 972878684850667656) (lf 98966247473176) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12684992669) (lf 9297969755648862617644) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 140747891441684) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 140751985033230) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 1062958370958917664) (lf 11208351879)) (node (lf 1417261) (lf 918833290499686452) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 12080234548) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 1130534360702631992) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 1597596) (lf 1108004266729979942) (lf 11745222795)) (node (lf 101716973740181) (lf 783713201815928862) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192781) (lf 116561923440716) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211025) (lf 6789032397843495747592) (lf 7584211025) (lf 7584211025))) (node (node (lf 100615582834835) (lf 85772108431384) (lf 1153055660864077932) (lf 100615582834835)) (node (lf 3825541145) (lf 1135006070465789992) (lf 3825541145) (lf 3825541145)) (node (lf 9076770979996205891734) (lf 882790748511567884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9335178535360133824700) (lf 1071933684510359564) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 34636831121423) (lf 7896125281440327368728) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356228129) (lf 112161729380396) (lf 35738356228129) (lf 35738356228129)) (node (lf 6510338079) (lf 90170355646496) (lf 6510338079) (lf 6510338079)) (node (lf 3506477) (lf 7305649324896429572116) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 8707601875600417259542) (lf 1204359)) (node (lf 1466531) (lf 774706007795662878) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 9298023799943902789678) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 17181138976) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13490135177) (lf 3408241) (lf 140753863868448) (lf 13490135177)) (node (lf 34637770711055) (lf 109961632677960) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 900825486107148352) (lf 1679437) (lf 1679437)) (node (lf 925737) (lf 1062958374113345606) (lf 925737) (lf 925737))) (node (node (lf 12013723795) (lf 954870335466537012) (lf 1153052358839484472) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 864777997390446622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51132995510293) (lf 1135024762163953750) (lf 51132995510293) (lf 51132995510293)) (node (lf 134706483601589) (lf 6125057697579801018376) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7896026205551422750854) (lf 1008889885857480728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 112157702848552) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 828747553117241358) (lf 761939) (lf 761939)) (node (lf 3260681) (lf 1153035863212032012) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3440973) (lf 936838887815544864) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 105563585773608) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 116559910174766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1071946881670430756) (lf 1876163) (lf 1876163))) (node (node (lf 9887797121270128132100) (lf 3441021) (lf 972885282657959972) (lf 9887797121270128132100)) (node (lf 131404458746023) (lf 117658214072406) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 963875880890449984) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 138004548747372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339658901) (lf 112163272900684) (lf 8707800060372300988486) (lf 99516339658901)) (node (lf 101717107859607) (lf 86868935426078) (lf 101717107859607) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 747682759421771784) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928259766) (lf 1153022668803866632) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119307280507029) (lf 7379481339386699038744) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575925) (lf 7527055302971760164908) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 85222083526676) (lf 2056415) (lf 2056415)) (node (lf 3211543) (lf 140747018076174) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 1062950674377408544) (lf 4764803079)) (node (lf 3825541159) (lf 963864888726962220) (lf 3825541159) (lf 3825541159)) (node (lf 44535120453701) (lf 7527172400960118521908) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 140754334040102) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 105564056289344) (lf 1108004266595762212) (lf 112711552966797)) (node (lf 1482805) (lf 10603528222) (lf 1482805) (lf 1482805)) (node (lf 43435743043599) (lf 954873079682203720) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413527748780) (lf 1130538762238869612) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 30238247673875) (lf 16913031292) (lf 1153055658985029712) (lf 30238247673875)) (node (lf 35737953558553) (lf 918828887084204072) (lf 35737953558553) (lf 35737953558553)) (node (lf 122610110881943) (lf 1130537656016338952) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675347516) (lf 5534689831825006821388) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286299) (lf 819738702581776408) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 7822239236948668891180) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 738675561106538518) (lf 15101305037) (lf 15101305037)) (node (lf 3260709) (lf 7674521155976508391444) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 140750776483872) (lf 13356032135)) (node (lf 11068532865973856059404) (lf 1135006072613863476) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311039013061) (lf 138550545711156) (lf 119311039013061) (lf 119311039013061)) (node (lf 843815) (lf 891820488761327684) (lf 843815) (lf 843815))) (node (node (lf 783713206178758790) (lf 107212987547678) (lf 7305793459875714990136) (lf 783713206178758790)) (node (lf 134702322573461) (lf 95668115193886) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396716465226540220488) (lf 1135019264605814860) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986913395) (lf 7674512142180183867400) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171548823) (lf 6346391613663047041048) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 963870381587218472) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441764553) (lf 118757658820620) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304157438144) (lf 6789140486433576091660) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 855771350710796430) (lf 963853888912998424) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702560) (lf 116559775957036) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101321431) (lf 107762541953056) (lf 15101321431) (lf 15101321431)) (node (lf 3375413) (lf 972878684514353172) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 936831191234117654) (lf 155653)) (node (lf 35736342749209) (lf 954846691403137048) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559225) (lf 6715425586424339398702) (lf 12953559225) (lf 12953559225)) (node (lf 53332555735073) (lf 138002668584992) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 9740205143286557491204) (lf 3211625) (lf 140751447654432) (lf 9740205143286557491204)) (node (lf 130303739125901) (lf 12215091254) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 918834384776822838) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986798631) (lf 138003206406212) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155209) (lf 109964249595944) (lf 9076689898154307928120) (lf 1155209)) (node (lf 134702591025317) (lf 810734801861902366) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 14227767374) (lf 15101206733) (lf 15101206733)) (node (lf 16577880243) (lf 738665108095631368) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532435) (lf 7895918115857467949080) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717040857240) (lf 105560632983592) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622493385) (lf 1130538755796418572) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 8707601870102859120652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 9076626829067826954262) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 918821195871780894) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 7822338317239982850094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909264) (lf 1130504672546062372) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 2885804043) (lf 3252619) (lf 7674593222366639472676) (lf 2885804043)) (node (lf 11745452175) (lf 112160655933516) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162629) (lf 918839884616663104) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1130538759688732742) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801155093) (lf 107215269249088) (lf 972891881875308612) (lf 46732801155093)) (node (lf 30239992635415) (lf 900806794409476126) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308434414017740820) (lf 129752774959212) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1135041812513980628) (lf 1153011673687425032) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 18143619768329) (lf 7084324427007554584600) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564843) (lf 116555749425192) (lf 1564843) (lf 1564843)) (node (lf 1007711) (lf 936833944174329870) (lf 1007711) (lf 1007711)) (node (lf 3244301) (lf 1153055654421626892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 828753594659684384) (lf 10000375941)) (node (lf 127005338427527) (lf 123155772080168) (lf 127005338427527) (lf 127005338427527)) (node (lf 98530627489893313900199942) (lf 11677859886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892515) (lf 891803996086911014) (lf 1892515) (lf 1892515))) (node (node (lf 13758472331) (lf 89620667891736) (lf 8781541981979301953572) (lf 13758472331)) (node (lf 1581231) (lf 1278064) (lf 1581231) (lf 1581231)) (node (lf 130305886822541) (lf 12885819456) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 17181638683) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626117) (lf 117660831105102) (lf 140751985492038) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 9298113863140357341214) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 1130511267736879112) (lf 47834326425623) (lf 47834326425623)) (node (lf 974965) (lf 7674737322161552801800) (lf 974965) (lf 974965))) (node (node (lf 119307280490633) (lf 9297942723055982067736) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107757) (lf 7084360466799689891884) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 1130512368053829652) (lf 2056395) (lf 2056395)) (node (lf 3408159) (lf 7674584203072756809742) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 118760409694240) (lf 4764917767)) (node (lf 3825541129) (lf 864786796436258862) (lf 3825541129) (lf 3825541129)) (node (lf 4899528713) (lf 7822338320538517733428) (lf 4899528713) (lf 4899528713)) (node (lf 6778560549) (lf 936849887965347896) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863536651) (lf 13087506510) (lf 972878685722312742) (lf 43433863536651)) (node (lf 64325255864341) (lf 7822194193255813709854) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523156041) (lf 954875276826361932) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877742) (lf 1130538762775740532) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238650327059) (lf 864776900563173400) (lf 1108016364713328750) (lf 30238650327059)) (node (lf 35737953542169) (lf 95662746484776) (lf 35737953542169) (lf 35737953542169)) (node (lf 118211661586583) (lf 1130481581190922252) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 738667307118886924) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990878240020267148) (lf 9298023787849274884120) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 864785693971841068) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 891797948437413910) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 936830091722489876) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 140747554947094) (lf 77978150488493595035746308)) (node (lf 1297071879269629976) (lf 9298122867041077215256) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1153027620231151800) (lf 819750797209681966) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457250336) (lf 130852286480416) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 9740205152083657170948) (lf 3359083) (lf 135254426697760) (lf 9740205152083657170948)) (node (lf 15906349229) (lf 1008911880117026880) (lf 15906349229) (lf 15906349229)) (node (lf 972891882211803272) (lf 12214452278) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040911015) (lf 1130537660042870852) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 138551552344104) (lf 9002947957855609290808) (lf 1204243)) (node (lf 134702859460757) (lf 7822239229252087496734) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 917582) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415253) (lf 891787497707929608) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782210711) (lf 86871619387416) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 109956397858856) (lf 499755) (lf 499755)) (node (lf 1008925627905638600) (lf 85221680873486) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3350935) (lf 1153011673955860492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 9076861016248450646038) (lf 2483101701)) (node (lf 810742502000967812) (lf 1008893188419354654) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713432342661) (lf 112161863598126) (lf 112713432342661) (lf 112713432342661)) (node (lf 843843) (lf 936838887815544859) (lf 843843) (lf 843843))) (node (node (lf 11476787339) (lf 3449251) (lf 7231952429390097743908) (lf 11476787339)) (node (lf 16040452263) (lf 117658213859406) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947140) (lf 105560633098304) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1062963871671484496) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657363) (lf 109956397858851) (lf 1153035866970128452) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 7822338308443889827870) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510599237829) (lf 1130481580922486792) (lf 121510599237829) (lf 121510599237829)) (node (lf 1135041811574325428) (lf 1153012773199069192) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 31338296188949) (lf 7895981166252251250712) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466523) (lf 14362001448) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 1130533258372415502) (lf 1827037) (lf 1827037)) (node (lf 3162383) (lf 738668406630514702) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 1062940778772611104) (lf 13221666949)) (node (lf 1035923583015338118) (lf 783720903631814700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 100067638165556) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 118758397141030) (lf 1990851) (lf 1990851))) (node (node (lf 11610988677) (lf 900827138058944536) (lf 8707800041680603316260) (lf 11610988677)) (node (lf 3691421747) (lf 864777994169024542) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 9298077857433082495048) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 1071986464089030764) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6641530511650192507012) (lf 1135023667417153620) (lf 1153056757825585222) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 117658348077086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 1130517864806744072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716105818168) (lf 8707800026287440527368) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 972861642219094152) (lf 7379508360984463310872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 7822230229749414133804) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 138003206012948) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 9076536752677232869390) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 140750642249760) (lf 11208302727)) (node (lf 11745452171) (lf 11678220334) (lf 11745452171) (lf 11745452171)) (node (lf 5436416009) (lf 112162266251316) (lf 5436416009) (lf 5436416009)) (node (lf 16443547845) (lf 1062950677531951160) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593105863866925062) (lf 123158389817440) (lf 1153022670817132582) (lf 9961593105863866925062)) (node (lf 93091568025198314593337364) (lf 94568603549726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434569) (lf 7896161338824648720460) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407344877742) (lf 5460866824533992112136) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517438318590189256710) (lf 954848893110747160) (lf 9076870070726705397868) (lf 84023517438318590189256710)) (node (lf 35737953443865) (lf 864790088797028392) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002144061571270) (lf 738675560435449868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345131228) (lf 936825693675978764) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302559) (lf 900803495874592792) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 7822338316140471222316) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 1071941933532561430) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 1107966880112705556) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 7305649325995941199894) (lf 1335429)) (node (lf 1351843) (lf 10201464856) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 864786791201767470) (lf 1630403) (lf 1630403)) (node (lf 141302345490641) (lf 135250333057056) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10268778629) (lf 3162479) (lf 1108016358136594464) (lf 10268778629)) (node (lf 8707709974640019669132) (lf 918844285615964232) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 138550679928886) (lf 13758980235) (lf 13758980235)) (node (lf 1108016365720617126) (lf 1130517868967493702) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10134659219) (lf 918841537910636588) (lf 1108004267937939512) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 864777995108745246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 14227996756) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 1098953083653980168) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026205551489900690) (lf 900803493189976088) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1007667) (lf 1135017065582231592) (lf 1007667) (lf 1007667)) (node (lf 1008925627905540248) (lf 1130493675953225742) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178761) (lf 7674737324360576057356) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 828752495148040224) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 94568469332008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 11677581358) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 118758262923300) (lf 1892581) (lf 1892581))) (node (node (lf 42334217674763) (lf 3375485) (lf 1153022670682914852) (lf 42334217674763)) (node (lf 96218744414351) (lf 116558702444628) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 954868681635692608) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 1130538760359821392) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 109964249923656) (lf 1153051260133146692) (lf 117108525670547)) (node (lf 105015777091751) (lf 112160789856286) (lf 105015777091751) (lf 105015777091751)) (node (lf 134705007206597) (lf 85221278220296) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 972878683709046792) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428896601853558792) (lf 6641611576436974796824) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056347) (lf 16912449576) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 1130538755930636302) (lf 1810587) (lf 1810587)) (node (lf 3195157) (lf 936826793187606542) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 891813885987192864) (lf 1006706695)) (node (lf 22542605918217) (lf 918828892453175340) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 864790092018352180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 958565) (lf 1130534359494672422) (lf 958565) (lf 958565))) (node (node (lf 13758734477) (lf 107212988186654) (lf 1153035864822644772) (lf 13758734477)) (node (lf 12282388627) (lf 963857187447570462) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806791) (lf 109958679609416) (lf 61028331806791) (lf 61028331806791)) (node (lf 1067481769849749676) (lf 1108015258624950299) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230220957683957892) (lf 15033983072) (lf 9076861048134287851600) (lf 7822230220957683957892)) (node (lf 31339772813353) (lf 138549069316126) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748119) (lf 1130533257969762312) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056427) (lf 9076861008551869251592) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850651272) (lf 7084369463003828371480) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16980091053) (lf 98967589650476) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 140754333892628) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 9076861011850404134926) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 1071965570347876384) (lf 13355835527)) (node (lf 59926403915789) (lf 98966516121652) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013063) (lf 117659824472116) (lf 119311039013063) (lf 119311039013063)) (node (lf 909415) (lf 1130537659237564472) (lf 909415) (lf 909415))) (node (node (lf 10671480967) (lf 86865915215902) (lf 140751985229862) (lf 10671480967)) (node (lf 134702591025331) (lf 7822203200455068467230) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192777) (lf 963882477960216652) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194641) (lf 7305541231908302716936) (lf 7584194641) (lf 7584194641))) (node (node (lf 118207768879251) (lf 1134992878205894680) (lf 1153056760375722092) (lf 118207768879251)) (node (lf 94298575369917379513745432) (lf 12080021544) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9076798002144061472918) (lf 1130511268005314572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224555201) (lf 1107962482066194444) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 86441664369572614550798358) (lf 918817894384107544) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11806208975238779568160) (lf 11543363628) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6376054863) (lf 91269867290656) (lf 6376054863) (lf 6376054863)) (node (lf 3408175) (lf 7674584206371291693076) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 9002749780780306956310) (lf 1597575)) (node (lf 1351717) (lf 783713207050420254) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 105564793733166) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441489) (lf 17181925408) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 900803497552822404) (lf 3457393) (lf 140753998102560) (lf 900803497552822404)) (node (lf 61026049777679) (lf 1135017067730141256) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 109964048269376) (lf 44535388921925) (lf 44535388921925)) (node (lf 7583899689) (lf 1130533262130511942) (lf 7583899689) (lf 7583899689))) (node (node (lf 14161207443) (lf 1135014320561684532) (lf 1153055657374416952) (lf 14161207443)) (node (lf 1499191) (lf 9298023791147809767454) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 14362214486) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 6789140484234552836104) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1253401) (lf 83570400231448) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 1135019264605519912) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 882790748645785614) (lf 761931) (lf 761931)) (node (lf 3293449) (lf 140751985016844) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 118758261948448) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 109961632350248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 963865985285799982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 140754334023716) (lf 1876131) (lf 1876131))) (node (node (lf 1207006484530044938) (lf 3473789) (lf 9076680879959936892964) (lf 1207006484530044938)) (node (lf 131403384938639) (lf 1135024764311535702) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 9298122889031309770816) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930605) (lf 138004682965102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525703317) (lf 954875276826345507) (lf 8781587036667273412678) (lf 117108525703317)) (node (lf 135802102669479) (lf 1134993975838097438) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 1130494775062216712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805928128694) (lf 7305793433487435923464) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101715094462601) (lf 7527055291976643887128) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575917) (lf 7822203208151649861676) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 1130494775867523092) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 6125057700878335901710) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 1107986671322202144) (lf 1543626759)) (node (lf 2751782921) (lf 1008900885000749100) (lf 2751782921) (lf 2751782921)) (node (lf 4899528773) (lf 900818886755680308) (lf 4899528773) (lf 4899528773)) (node (lf 7315693637) (lf 882806692436803640) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980775231620) (lf 107215269888064) (lf 140751985213476) (lf 7527046286980775231620)) (node (lf 31339638579221) (lf 6641602572536254922782) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232104501263) (lf 9298113886230101524552) (lf 52232104501263) (lf 52232104501263)) (node (lf 1957999) (lf 140754334613612) (lf 1957999) (lf 1957999))) (node (node (lf 17044108140551) (lf 711654513232298008) (lf 1071986468182671468) (lf 17044108140551)) (node (lf 4362543159) (lf 94565516541992) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415303) (lf 1107970729612066824) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675216444) (lf 666609712812425228) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302683) (lf 100065759117336) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 9297978762848117375020) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 747682760361295894) (lf 16980386013) (lf 16980386013)) (node (lf 3309861) (lf 8707538824106122330132) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 118761215098912) (lf 7305658333200028598407)) (node (lf 90673421238057828838834188) (lf 12080873524) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455598217) (lf 7527136373262611120182) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986864231) (lf 1130512371275055172) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171597) (lf 13087522846) (lf 7674728341350577111096) (lf 1171597)) (node (lf 103916265447589) (lf 7084360459103108497438) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716473473078771784) (lf 13691125836) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 111830139851395719213236274) (lf 972858892499451912) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 100615582834823) (lf 6420178589958019465240) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 100063074762792) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441764505) (lf 138003205947404) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304157438144) (lf 7231862344203410636812) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 999886538786652302) (lf 83570400542744) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047669792) (lf 963864885774172204) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15101321375) (lf 138001863180320) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 9076861015148939018260) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 118757322391574) (lf 286725)) (node (lf 53328528793625) (lf 9298113859841822457880) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197728441) (lf 9297969756748374245422) (lf 141300197728441) (lf 141300197728441)) (node (lf 1585320401457348688) (lf 14496784416) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9740205152082650513412) (lf 3228009) (lf 129756868476960) (lf 9740205152082650513412)) (node (lf 12684992677) (lf 105563585888320) (lf 12684992677) (lf 12684992677)) (node (lf 936859236700815496) (lf 112162400469046) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 6912794663) (lf 1062957274601717828) (lf 6912794663) (lf 6912794663))) (node (node (lf 1712269) (lf 112163272884264) (lf 1153030368606601272) (lf 1712269)) (node (lf 134702591025301) (lf 9297969747952281223198) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 117655261069390) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 747672307484590088) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 8264852997332330070040) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897432) (lf 1135012667535654952) (lf 105565532897432) (lf 105565532897432)) (node (lf 123709622493337) (lf 140754333827084) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195139) (lf 8781388846397831544844) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3260741) (lf 8707800033984021921814) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 86871888216094) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 7896125293534955274286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214430691536) (lf 882795697320525860) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9597722763) (lf 3375481) (lf 972868789983297572) (lf 9597722763)) (node (lf 16040452267) (lf 1135019266753396812) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 9298077853035035983936) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261412394) (lf 140750777180230) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10182836929063844724740) (lf 13087801408) (lf 8707800059272789360708) (lf 10182836929063844724740)) (node (lf 65424633159703) (lf 9298059819944828796958) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509764628) (lf 698134917183275016) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135041812513980596) (lf 6789149491433807593480) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31338296188951) (lf 7527046284777389129752) (lf 31338296188951) (lf 31338296188951)) (node (lf 1564827) (lf 1135023662652096552) (lf 1564827) (lf 1564827)) (node (lf 778267) (lf 1130517865209397262) (lf 778267) (lf 778267)) (node (lf 3260685) (lf 6051198666989325418510) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074117765) (lf 3490127) (lf 891803990382395424) (lf 11074117765)) (node (lf 127005875298439) (lf 10469900328) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217785703672605851654) (lf 138550143057966) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 1130512369261789222) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049483) (lf 107212853936152) (lf 9002902910864219226148) (lf 95118293049483)) (node (lf 1581229) (lf 16912711804) (lf 1581229) (lf 1581229)) (node (lf 8707854109071898132676) (lf 138551351017536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 17181638811) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108525670533) (lf 13087146062) (lf 8781713137456840015942) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 116558836432926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 891797947497889800) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986913337) (lf 972886380290555912) (lf 7986913337) (lf 7986913337))) (node (node (lf 119309428007061) (lf 95667712540696) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559221) (lf 7379508371979579588652) (lf 12953559221) (lf 12953559221)) (node (lf 1663131) (lf 936833944576983060) (lf 1663131) (lf 1663131)) (node (lf 3440927) (lf 972867688995258382) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3473755) (lf 1062957271447273504) (lf 4765048839)) (node (lf 3154485291) (lf 95667981238318) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 7896125296833490157620) (lf 5436416069) (lf 5436416069)) (node (lf 16443613413) (lf 1130517868027969592) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863667727) (lf 116561320050772) (lf 8707691956389057855526) (lf 43433863667727)) (node (lf 64324987297813) (lf 7895981169550786134046) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412365) (lf 112157702864972) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407344877742) (lf 140753864188020) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836371475) (lf 900805697582202904) (lf 1108019663248212084) (lf 47830836371475)) (node (lf 4362543157) (lf 1135002771930857512) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 1130484879725854732) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719037) (lf 747674506507845644) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990895282651873428) (lf 105563317338136) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 105564659515436) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 118757658902550) (lf 16980353229) (lf 16980353229)) (node (lf 3260711) (lf 118757188173844) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 6125057705276382412822) (lf 1106053)) (node (lf 1297089471455674392) (lf 117657945423896) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 565315) (lf 9297978763947629002798) (lf 565315) (lf 565315)) (node (lf 1585320401323032608) (lf 134150821412896) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 10268778631) (lf 3195245) (lf 17181638688) (lf 10268778631)) (node (lf 15906218125) (lf 105563586166848) (lf 15906218125) (lf 15906218125)) (node (lf 1663051) (lf 116560447045686) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 1130538759554515012) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 1335336) (lf 9076734934150581715000) (lf 1543675923)) (node (lf 134702322458773) (lf 9297978755151535980574) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 16912449614) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 936823494652723208) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782145159) (lf 810731499300388888) (lf 118209782145159) (lf 118209782145159)) (node (lf 499739) (lf 954873077803057192) (lf 499739) (lf 499739)) (node (lf 8265118743802991411352) (lf 738668406630473742) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3449251) (lf 7231952416195958210572) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 1153051257046138902) (lf 4630585349)) (node (lf 1026919682631049378) (lf 86871888494622) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 954858784151945262) (lf 117111478853765) (lf 117111478853765)) (node (lf 843811) (lf 936838892849070116) (lf 843811) (lf 843811))) (node (node (lf 13624270987) (lf 3539321) (lf 7305739405685070168100) (lf 13624270987)) (node (lf 12819226767) (lf 10469900366) (lf 12819226767) (lf 12819226767)) (node (lf 100344237589254090412032012) (lf 1135012667535769664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 1130533262801600592) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190675) (lf 109962102161480) (lf 140751985475652) (lf 99516071190675)) (node (lf 101717107957927) (lf 7896125284738862252062) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771141) (lf 1130484879457419272) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 7231952413996934955016) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 774702706307989528) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 15033172008) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 1071941932995690510) (lf 1810643) (lf 1810643)) (node (lf 3211535) (lf 747675606019473422) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 1107976775717404704) (lf 13221798021)) (node (lf 1035927981061849222) (lf 810742501396086828) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575462789314) (lf 7527136372163099492404) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 138003206160422) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13758472325) (lf 107212584894488) (lf 8781587017975575740452) (lf 13758472325)) (node (lf 12282405043) (lf 900806791724859422) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 112163608428616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 1130534364192292972) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822122132367603810436) (lf 14228676692) (lf 1062968273274765392) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 1008893185466564638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248573974) (lf 118757658787848) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1024123) (lf 1153035862943596552) (lf 1024123) (lf 1024123))) (node (node (lf 972878684850667668) (lf 7822230218754297856024) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058205) (lf 7896017206044386557996) (lf 12685058205) (lf 12685058205)) (node (lf 6510321741) (lf 1062934734143586324) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 1153011674090078222) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 936857579513495584) (lf 13355786375)) (node (lf 15772016811) (lf 864790094971142196) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 98963563331636) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 1130533261190987832) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105864873598982) (lf 13087506544) (lf 8707800042780114944038) (lf 9961593105864873598982)) (node (lf 93091568025198314593222676) (lf 7084333437505344225310) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192783) (lf 954875278705459276) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211053) (lf 5534653800828964536328) (lf 7584211053) (lf 7584211053))) (node (node (lf 84023517546404981246148614) (lf 963856092365504536) (lf 1153052362329145452) (lf 84023517546404981246148614)) (node (lf 4362543145) (lf 900818886352863272) (lf 4362543145) (lf 4362543145)) (node (lf 8191327264458147414166) (lf 1130494775330652172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345000124) (lf 118756651302924) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 18144022421519) (lf 918817892102406168) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819226783) (lf 7896125292435443646508) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 1107970730551590934) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 140747420729364) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 7674584207470803320854) (lf 1597573)) (node (lf 1368227) (lf 138548666662936) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 7822284274044454305838) (lf 1663171) (lf 1663171)) (node (lf 123709890961617) (lf 135248185573408) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13490004101) (lf 3285391) (lf 140753461166112) (lf 13490004101)) (node (lf 1433647) (lf 109961632399432) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 7527172407557188288576) (lf 15772246155) (lf 15772246155)) (node (lf 843817) (lf 118760544624710) (lf 843817) (lf 843817))) (node (node (lf 12013707411) (lf 107213927350316) (lf 140751985377336) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 7822284265248361283614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158341) (lf 138552693194836) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 1107960283042938888) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026202252887867526) (lf 83568118530072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558540946620442) (lf 13422362664) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1008925627771322520) (lf 747682759824424974) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3211529) (lf 972891878117212172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 882795691481792544) (lf 2483200005)) (node (lf 1368103) (lf 95667980976168) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 954858786031042606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 138003206144036) (lf 1925349) (lf 1925349))) (node (node (lf 1206988890263601156) (lf 3391869) (lf 7305793448880598712356) (lf 1206988890263601156)) (node (lf 131403384971431) (lf 1135023664799907924) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 9298113881832055013440) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722712141) (lf 140754334384208) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 117110136283283) (lf 1135017070347386952) (lf 1153055658179723332) (lf 117110136283283)) (node (lf 105015777091735) (lf 954849988058923038) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470204565) (lf 137997836353544) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805189939383) (lf 8707691939896383438856) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84122774184073) (lf 6715398552731947221016) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 6715398563727063498796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 140754333843470) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 118756785520654) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 936849882931986464) (lf 1543577607)) (node (lf 2751782949) (lf 94568469610540) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575395639430) (lf 9298023803242437673012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 827461) (lf 1130537658029604902) (lf 827461) (lf 827461))) (node (node (lf 95118293049477) (lf 10940022824) (lf 1071975469576732708) (lf 95118293049477)) (node (lf 16308953267) (lf 86868935114782) (lf 16308953267) (lf 16308953267)) (node (lf 44535523106831) (lf 1135017065582280776) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135037413930401964) (lf 1108015261108060268) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7822230220957885309060) (lf 1335408) (lf 1153051260938453072) (lf 7822230220957885309060)) (node (lf 31339772813337) (lf 810742494416699432) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610110881991) (lf 1071941932593037320) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 1153051256106614792) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 7379517368183718068248) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 7084369473998944649260) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 85222217744406) (lf 8389369933) (lf 8389369933)) (node (lf 3195173) (lf 1153056754067488782) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 1098987168514752544) (lf 11208417415)) (node (lf 11068532865973856059428) (lf 954862087518715956) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 1135006070466281524) (lf 114912455614601) (lf 114912455614601)) (node (lf 974951) (lf 1130538758749208632) (lf 974951) (lf 974951))) (node (node (lf 11745222791) (lf 878307491057238046) (lf 9076861025044543668262) (lf 11745222791)) (node (lf 99517816152213) (lf 783713204097630238) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461298487368) (lf 9298122895628379537484) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1657386792662171728) (lf 7674476113383164837896) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 87421443301511) (lf 10470227992) (lf 1153056760509939822) (lf 87421443301511)) (node (lf 106115288719541) (lf 900819985864507432) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 1130512367516958732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042656) (lf 140746883858444) (lf 17249042656) (lf 17249042656))) (node (node (lf 86441664369572614550798350) (lf 9298077831044803428376) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1441187619047702584) (lf 954857686519414828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054815) (lf 137999849668640) (lf 6376054815) (lf 6376054815)) (node (lf 3506479) (lf 972867689397911572) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 7231952421693516349462) (lf 1204363)) (node (lf 29140078370853) (lf 810734804814692382) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 900815590502498350) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1013431976714764496) (lf 747687708499165220) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1138699) (lf 3482023) (lf 6789149506826970382372) (lf 1138699)) (node (lf 11142328850567594852390) (lf 13423050824) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551710789) (lf 918839882334961728) (lf 59928551710789) (lf 59928551710789)) (node (lf 598057) (lf 1071965573368102982) (lf 598057) (lf 598057))) (node (node (lf 7748434236364146507923) (lf 13087703092) (lf 1153056756886061112) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 105563719991326) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879364) (lf 138552827412566) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664461493) (lf 7674584199774221926408) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18143619768341) (lf 1134990677302902808) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548443) (lf 13690830888) (lf 1548443) (lf 1548443)) (node (lf 1007709) (lf 1130511268139532302) (lf 1007709) (lf 1007709)) (node (lf 3326217) (lf 9076861010750892507148) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 1098968476816801824) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 112160655638568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 9298122879135705120814) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 828753601303609382) (lf 1925351) (lf 1925351))) (node (node (lf 1207006484530044932) (lf 3506557) (lf 7674737337554715590692) (lf 1207006484530044932)) (node (lf 8781505959233624260750) (lf 14362574934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 117660629778496) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722466349) (lf 134154915373172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516071190661) (lf 954875284275494988) (lf 1153035867104346182) (lf 99516071190661)) (node (lf 135802102669463) (lf 10603839518) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 828747552714588168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1112522164304265398) (lf 7674728314962298044424) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280507017) (lf 7822203197156533583896) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389140541) (lf 783720900679024684) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 1130504671472320532) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 6789140487533087719438) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 140749836845088) (lf 2617368583)) (node (lf 31338833158153) (lf 94568469889068) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 900818889037381684) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 1130511270958104632) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 109964250284104) (lf 9076861023945032040484) (lf 1171471)) (node (lf 29140480991253) (lf 7084324430306089467934) (lf 29140480991253) (lf 29140480991253)) (node (lf 61028197523471) (lf 963880278936961096) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 1130537662861443182) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238650343447) (lf 85772107841560) (lf 1099008065946943596) (lf 30238650343447)) (node (lf 3825655849) (lf 1135001672419213352) (lf 3825655849) (lf 3825655849)) (node (lf 119311441649815) (lf 1130538755527983112) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050138345532) (lf 6051198665889813790732) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269907) (lf 864774696573861912) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 100067101294636) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 1130494776001740822) (lf 15101304989) (lf 15101304989)) (node (lf 3326245) (lf 738671705165398036) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1062963868517138464) (lf 1122313)) (node (lf 11068532865973856010252) (lf 864791194482769974) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502109321) (lf 9298023804341949300790) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 936856485035114564) (lf 7449927751) (lf 7449927751))) (node (node (lf 14026924173) (lf 107213926793256) (lf 8707746009480191049784) (lf 14026924173)) (node (lf 103916265447573) (lf 7527082316872943042590) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078755400) (lf 138552156323916) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577896691) (lf 8707529810309797806088) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879239) (lf 7084261376612771282968) (lf 118207768879239) (lf 118207768879239)) (node (lf 864792845495992472) (lf 12214255656) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509769) (lf 1062934733606715404) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248813248) (lf 7305649320498383061004) (lf 17248813248) (lf 17248813248))) (node (node (lf 999903581552459926) (lf 1134990677303214104) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187618913452064) (lf 117659287601196) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 14967038111) (lf 108862053597216) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 9003083046053221351444) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p32727 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c2aa85c8a5d748fc44152e9842619ec31952e78ec64b9636985758c8e1c922b9c5730b6e15d2971c07b23d54b86207806508ba152495dd2d3257605ba96fc66d0a5e493a43dc41310f54b7602b816f000a022296dc1a520754b6619392bea5af195c85c52d5882211240b692bba57620ca969c6830a921122968c86b0f394b3e0df806b01390d36347806f08a90d2e1a583a306994b3602e81ef02d94b2e02e80a1001948c61089230a5931c941698728a57f084c95f52c7914a1ec2962c55f08a94b0e009800f03214b060078192a57f19ec031823ea57b105422752bb912e1ef218dc07508a50c5e18d839b062d4ae62ec92b78bf6187a8e6c07b23994ad609e85e50a794ace2ae844ea0b30efc1dd83bd17a53f9e82c8199835e3f9a0cac1990036065278acef91e2a0b9c78252b1842a011c11652af87ba17cc91152ad8bb21cb62c2861e8e531cb431c87288db7007c06491908daf1b6c31b86d6a55722f43f8c89f0fe14aa63888713196d4a9e3bc8624a54b099c15052a38d521b92950c6ff0e4d4a7e37f929d8cda1c9a94dc5dd0ef14a661f58344a52f04540c9510ba2161bbc88452959022222a111c211006609d41115291822a054a3a0c7510ef51cf639e86410e8104760ee811d0b91189e09a92908c4b189c2d68624901f0e5c40f880ea5271cd44ee52918bca0ff2947c73b0e720d0c2b7528d867e15ba945c1db03d14a262fe861e84d708641358024a50f495c045525b80b6496a942c4030efd4a0e190823ea5030a5c373527f8d0e49ea93ec2ad0d1a1b9a93dc411088d49e62098439002212628b3d1670e96445293bc40b0efd49d634586e2a4e710440338448a4e30acc374526f859e0eda936c319071149ae026814ea4d3085c346864ea4cf08fc932c6eb0f29498e346806d0499498604387d78fae497e4598796a4bb48fc425525b8822111c92cc08724af20b44588794a4ab11b42308d48a4a7147c928c8bb10ab22b442a489b8e9e226a927c41308fe010c21d47038c9e1d4c38185c8a49b104410987e1105a08fc39a8448a49700343ea88b10f0549262c28780a48f0f6c1fb5245933a1a7c4f648ab91761d343c7c78f1155490e2e88758a483103c21144438822110a91fc8b1105948f62da85c709911e363c6882aa4770844111475b8e9e1d6a3acc74f0eb136e60d581a51b7148ce333876324661b4a91cc2f5076d48de207865708ce108a91ac283076d48ce3bc82c10dd148c61708659006e0892917c7210edd48b608a814ea3170fb48c55223a4461822915c5e108521322914c1d907c2057c0fa520983b20f8c07381f68e3b0f6c90447178e3a1c5c3275227878a1b043af52258c16488e1fd84b590ea21dc40d41ff83ba07fa258c4b10b3a12d2910c5cd0c0d487e2eb86bb113548762a68771a38a1f1a0abc5e70ee105460a8801302ad486e0048005094e02e290cc215008219bc1828232a42f013421b5215801a1e263c487868d5f1abc24c445780f2115a3dfc8ad0f7d115e20a856b0d1e115a909c6590445484610b9210a3f310548fc52118676093a907c34323f90b5e16b83b6a1e71d24879520d859e0d1a905c04d02a548261df83faa40f04540cb4809912e20228fdc41523f548162098215009e0092901c50d0b911ed645987b4912b22c444a4daf9b6236bc2e452018ce2013c21c482990d620a28ffc8b30fad47f637f873ea3f7157c23a8450a3f3157c23a8454822f045c1db51f78aba1cfa3efc78d0fbd47d601280b183c202c28e3c2a905460eda3e1d1c70f8547ce20a8450a3e3105422951eb882a47aa8f0d1e10f851f263c887c8a3df1aa437151eda3aa22d28f5c69308a547a6348824e84a3085c12851e7823606428f2c1150321478e1e981e6908321048f0c8c310d9051e0a381350049050609881410049079e2f281e6a3bf178429d51dd882a115a8edd1c90c15476620a869308ad470e0ed91c2a3af085c34982508f4b22943d247b78f6e04aa8e0c1db238147564618840a3a7209c448c8970f6d200645288908f271e4c40051d18ea21dc28e7c8b310454736349824ea3972244452882490b321b4422c8c310b11e463c888448fdf22e43f751c9916e21ba8e3c8c31169217e43b885ea38b1e3c42e480590be21dc40251bf83b646fa8e1c5e923830f240f4517d8bd245f28dfc5eb237546f641188b3110946ee1eb81e8a3731c441e1875ca36f18d439d51b58e9641628d9c6410c8e1b8a8d8c6350c6e1b8a8d7c6890e7546b634d8b96a3571bdc44ec791113946a61a791a787560afa8d2c21904360eda8d1c75107aa1b3c3b951a1a32a0fe28cfd19507ed047608e81fe8ffb22e43fe519d882e10642e4519b8a16148a8ccc50b0a9909a61678269079a0eda8cbc74f06ce1c441fb875b232b22dc40a5193879e04ec1fe519183d207941e78152a31f0b34194518d828607528c5c1dd02f207fa43dc66d08751bae45887e08dd31ba431f86ea903b1e4c40e47f98f261fe23c2c78510f618ca8c4c3e70ef1461e08a80248403077410051858a1a14f244dc6f70ebe226c45bc8b9116d460e409918191861f0a3e5c8770f9545fe2ce84e0a2fb076c06d83d303d10ffe27785f10c15079e0ed813d03cd0ff60ed81e687170ffc1c583fc8c1f07642f983dd03e9183630785990c1945ee1ad83d907f9) (ReplayFast.packedGroup 6 0x116423590b9082611428fec41323771a3c959485390de1e7645c88528ecf1bbc350428d851a432a399c07923b11a1603d91d88cef0c74193934b21490a3678f828d0a821a142ae90d30abe405c3a490b11c6638bc3a290d521a219dc85292d9064e1f843f388b1112e1e543de92db25b919de205821700f61a4c8e6824d065e471c1808767071215f4394428d8d0a3c7c9249383051a19dc80b92491e3e38bc39990d30e8a435486893690382045429983070b22054c0a887290c3201148dd4733851a1a1433b901700f2492478f833f25fa4cc2146c6850cee405c03c924903823c7c3cb879f0f3a0a34459881110d6429443e882311161fa4109867b047e0c740dc81971fea004c01591fd21a61054399874521aa434435b90b908e24bda35bc40f0cae108c31986a109361a8c35b90cd0cce4d6a8fec07903723fd4347936523fa11c486890b925ff1954973c51d250f103c21246779e3e19dc96d93308cef1e7443587e9051a429496c9377257d0a363cf881111161e5c459882324921a1420a8f1f1c6638bc10b807b0d2611548e6824d08e20cf419782ad238e42e486990cf081e195c01784250cee1a8428a86ef0e8a433486a90d10cce0a349735249a49242c2933c213047d49269248684a49b084c33d932aa4931d24869868f260d1a1678f90bf00b61a1433c8411249a1504224882d11621e54924883510d61fa493385612662434c3a290d121aa102c98890a5042608fc18e93130705499e80b8f1f217e49342a092db24cd02b635680aca4cf19e42088f1f00b64a1a924c19d038e4922926d0bf0d0a4bfc80b81c124ce434c78f805b0cf21d1486a90d108164c44852924d11621e54998903b03563fd418381150a66164c9058486a6230cec1c352ffa4ce434c85f86851e3e016c20892d30a9220b4458879525b602244cc802b038e3fd2933d0bf0d0a499c19f873ca5fb06e498852d784264d3414e92fca4cf42fc342934f214a405c78f92db202e4cc43ce886b0fd24dd495f4685a1624e348529267202e1a142b093728d0b4e3485290b11e3e016c97f879d25ae21ac86987e90d094bfe8588f1f25fe4cc60458f1ea5af084c33c84110f3e1e74408886b106e222c3f48447047e08f418e874b271e434434490cf0dbe4cc4350852f25ad499e78f805b0cf2499a9c6d0b126e619e42088f1f00b64e342a08449105a22c43ca90b10ac24e5480b538da1624dcc9c690b0a72b06a4045539386864e3a9c8c2ab055a3f149a690cea71f1d2c39f86ff21a14e3634893078e964c1a985c66726154e0610b9380a71701e422853898a62071c2c953878e9643429c1c0592706085c85253858b56217642e88ad10c94e0e02c8057214a405c9c0c33b23994dfe05585c8a6fb01d48ee537b8e8a434a9bcc33f26014dde8699375863a1cf2986c69126194dc633c8411089215049b853738e92434a998c6a10e96194432990d1266243529b8c74b0e924344869936f8dfe4db63488738a6d71aac2e453699fea00ac9878088a6b71d8c36852958f3e4a54350456783864d6a2b1c5670ac54d9e22c91f0a6cb105403c856b08a94d8e2f0853c88a710540378452911f22cc447536183da064a9afc1011f891eb645887aca6bb07149adc03f01394d663f088b10f2a020a004c00902d5202e461880b072d4d5e3de88970f354d4612c9266937726049a889ba8cc3198492790b8a6ab0a9c35886e6a6a7191c39c533789be4cdc9a6535187de07ea0b6c02b021e05b4042534f867a1cf29a6c67f09be49ea0b6c79511621ee43cf8811106e1e5c4598787082211240b684450c5e038c00652bb81ce496a191c54906464aea9a5c21723994d260db809ca68f07bc7e249cd9fea42c4868831705ca27329a2cff5033e40ea9a1c73d21a54d06717896703ca17942ef8596a67f104c21d533d80ce04140808f811f8a028426f933b853a4ce693d933781da4cd69638830a66717940f25331a6164332997c1ef159d4cb645887b8a6570c7c11f531b8826012498d46618a6214cc33090b8a6530bfc1c45327860e14cc395532585fe0bcc1db468584261a12991c6a50d89474e8e98424a643043c0b7531f85b60bfc1808ff521a21474087812a8c8b190c3228024a63b104419392d3260646be8d78834a637131421c45638ac61722924c08900563fd2141d24921a902b61528283015a09c2924c40b2491198633090d0a6331c041db437587e20dd291ac8b310fa18ca3b5c6d10daa1dac91a52498ec649243925317842e093a98ad25f01094bb69768386a6270c1c988cff5261f06ac81d528384260164342c6852505023635486d48117022c000808ca61b0cf41275207881e00bc21241b98372481a2bac5750da14c2e37f87630e494c2613783b6a4bf497c4115307a1a24c1637f8738a607084c343823e813f05ac00681ed013e038c07d8fc4a603158439e5267842606a418f926701154bfe0d8903aa50f4a1c22452fd906a46bc11e52fb8a821cf297cc00f003a4bde336852f08754bd6298814ea5e7473c41752f1801e006c977c533060e054a976c40b21a946be43587e88ddb16e4263455b8426117420786a10dde433c2ad87e30fd622cc408887d104620dc211844925a61adc2a090d30c661a2437c87388ab7084c11f92d9047a0c7486982970d1246bc32386ec8aab)) (q (ReplayFast.packedGroup 6 0x5b40e48ff508160e1c1c483330632038c85c847f020a4d02071c655007214748e9931e813f05b40e486791c6638bc04f869b01c60c7411c8385070e0c0417a8401076e111c99e90ce888f0a9c4e140e382da4b7c85c8039021e0724109867908224b8486989db06660ce435b82410fc61fac3f388b31022225c3c388370f7a0034223816b01c64d7a35bc16d249205b496f90b9021e4b8486981c91c6638bc34487310712101435b4731821e4b8486986891c6638bc18086b7876e1ac4940455b82da12ac0828f8085071a2439c409f82da4b7c85c8039021e19e498e90d3013e40ec14192d503de4d7a141c31d25f5027e98e90d30dfe05b40e4899525be42e432b8679013e156c866866705051a8e0b690cb03923fd4208806b23d242e432b80390d4643443a2851d21a6109419f8561104e0e140cb889705b604343db46a39fea05b486591e9217200e433c84110d6e112441788b302da47a485c86570822208c212851508461cc419b8331020a3e0486a84ab0d461ee4866473182da072497646b78a821cc40b690cb02b2072435b869b14291a8e32b816d1c6638bc43e882325d2108c351849b020a3e0425590cd0ed7199c3b55249a19e0a749af46b7842619e435b823ea3fb4de486947b98cce1d8c37c87248e630c7439a93428d6f05b486592df217200e432b86791c6238b43f187eb10ba22cc408873110fa208c44586b721a9027e1098679082205b44428883116622c43c387b90fc220b4006816b0482111c0708297013e01a47e251e9808611fc96751cda19605b4146806d217e07248e6845908ba027402190b8a39b05b414681c900da10ec86982171fea42fc33c8e331c5e1d1486892df21723c7c80b810f0a924b54970831d04920e141c383c705ea0f9c1db903b056a4d1a78fc16d00da10ec869874521a2072410b90bf1c6638bc19d8249049e0e141c3868d078e0bd41f390cf076e0ad47e284df14010c8e14b819503da03e47e2934d09be20c496380ee851b432c85890bf02da0a3422e90b925be4e1a146d0b11fea42fc33c816d1c6238b41469017037e0c8c85c86571e3e4294109825b0e92434c42e823f063a4c0242ec03908221f8c3f588b31022208c41b8423084a1124223851b0a3217d424885ab10ba153278fc16d051a405c03590b126e6273610b834323d10c8e0b692df08fe2732146d0b11fea42fc0b6810f0646434c14690a500da20ca146c25b051920ce85f8691106640ea191c411064520ce10b824f049a0c7415593911f8a20cc0f788970f7a05aa468d2eb0d410a3633c841102da4c74926874b21a61f8c3f590d11166204496f8823111642e432b80390ab610948668515261643520b6cf1f051a0994858816d00b64e0c85f416da1963c7c146826521620974852816d2702405c96d8f1f051a0974852816d00f61a4c13290b11c5e38cc36d840511a20bfc0e3838891a33c7c146825d214a05b403d86931fea4d9c78f828d04ca42c412e90a502da4e0480b821700f61a4c12682ab1f8a473418e903b021e00ac0f7816b26ae02120b6d0cb24923fd485f867908223c7c232816d0a82112441888a50f620a3412e90a5042e099485881c711a2405c19d807724224794124868d03da0a5c15590cf1f8a137c07748d19e3e4b6c85f867908223c7c232816d0a82112441988970f7a20b44588795051a097485291fd00e63f14042800511a147f685f867908223c7c232816d0a82112441988970f7a20c445287b1051a0974852821723fa000c002816f063a093c124868d052e0aac8678fc509be03b2924cf1f00564c3c8fed0bf0cf2104478f846502da1504227844891a34b3481d416d9e3e42fc232828d04ba429410b8265216205b419d80770372093c1248ff50d1a0aac9c8802b219e3f14416883109be22c445287950f6223440ce808491a33c7c146825d214a01dc10b826521620cec12482ab1f8a19de14b819503da03ba0b6d0cb1e3e405c96d901702da3fd478f828d04ca42c433b81c725e2434400d825d214a38cc71788d10a62482c17982ff238e4dec4f5c217067a1a4412548d19e3e0a3413290b1202e05b47fa81c7217e119485c8487005e27ac8fe854921a519de80b90cb1e3e4b6c33b46db842e093c126832f238d19de78f828d04ca42c40b68ff5038e42fc208846504ba429421d90d325a620cc44b87bd0a92085c71788d113d6121c298804d0cee09341248635063a10f40b7810d004a053c2f486da8cef42fc78f828d04ba429415582ad1f8a433c26f89fa82db3c7c85f802b034219dc0b691fd21a505b678f828d04ba42940398fc5034211942a4816ca3fb3c7c232828d04ba429410b826521620cf4348824b089e4e4233bcf1f034200ac85f846508220a3412e90a504ca42c421d90d325a6113e41688b10f2a021221dc21726190a3678f828d08b211ac23290b9217e432c209843b00a6016402b90a5202e1a4c962443b9e3e0a3423590b90826432c23290bf08b219dc298804d087618d433690d1089e15749bd46779e3e0a3423590b92196119485f84590cee157c209938a8cef3c7c7fa802b051a432c23290bf08b2405c08781a123fa15042ae90d30cee05bc3de88970fce4afc97190a4a3fb3c7c14690cb08ca42fc23590b908b247f4869924900f642949ac92d8a4933c7c1468465217e) (ReplayFast.packedGroup 6 0x1044224423d842608f240fc74f23711d763a7875c888b1044222444b8822112a3afc74f0ebd201e40f88068f9b207c3e6484790ee21d241fc877108d204643b883e8f8321dc3e0478b90221e2a3cfc8110f3d20d643588348f5321ac3d4483d913e20f23ffc8ad0ffd1e0e45c8782872f22e41cb4839917220e237ec8c30df91a9e46186a6901b230c40648039186200a3e9c8970fa5213e452884e8fa322943e847a391661e8a006c8b100191bf645186fc8d4f22343534633910218ca432c87f0c6516ae43485aa90c721942d5486190ce16aa406c8610b551e0e43185aa872f20341cb400d8f0600323c5c78b001921763b1866725c920ce32386d2905b1a1c03384d724f5208e0ed93328fd71a2c95e47e780c24d323f0c1c725e11ef62bc92b88cbf019c981434d882a0d3218dc4150635088e32f82228f73019c93f46af882e1aba0abc75102ad1ec62fc92088f570984918478d8826485a3c4c07923f509c603c91f8823f077c08f4219843209c2126c2170499092e10b824a8933105c24c460f8412183a0f1c1db03c507960ed81e483d7076c0f54235842a08d2119c215046508be10a822e846308541184249842e092221bc413086d10f6209843c8edf1d443b7476d8ea21db222ac41508a90b6610d82d88a271064289422d842a08b20fec1dd03f9080e0ee820283f707740fd47738ea21dca21cc413087110d620984348d6f01dc4e646618d1e4d92056c2190159109603d91d68573104c90042b58bce468a146c06100ce3ef20b6c4c3087100163308425217e001403390a5042e01847e2816d051a01ac7178e330d6e42c419d824901f20ae415a91e7076e1e1e1c283c7070d1ade1468425217e001403386b721491cc601286430499198621290bf000a019c852828d02da06f435b90b08ab705c4012442582da0a340358415219611e421244518f5a2082212c55f08a10bee17d83b6884701b410b82ab04990a36211816d21960a34036901700ca100c85f442382da432c146806d000a100e34982f588f247c2146d017214a0a3417a90ca864701bc8ee42f582da018c002806f08f20bd40b6856726890bd60b6935f02da018c002809f21a60c9c109816d0392001423c806f0ace02740828ff5004e010c81d8f81021e42e40f7840f02d64b2c3c487ba851b432c80b90a52162018c002816d013e4dca127c06f047f1a2c8f841e988f201bc8f5409f88f210542ae834c800b05b485f81e9000a117486590b925be43443a5874523fa42c2002d0cb047e42c40f48005033a42fc33c841102da38cc717809f051a3fd48f490b900724de48698745049e435486890a508160e1c1c4833706620c041db810502024cf47c08fc5219e028415386b1059248cc13990cd016e156c3d5878d0845093e0f4823f21620a347fa816d0e8a434496f90b90072435404f806b000a067485f84111c6638bc10b8661067620bc1c383850492093c4598403080e0bd432086430c6a18fc3468823076e433c212842304da0c8c28a849b0e4a12643b28554847f07a40ac8005217e19e40b68e311c5a1d2c3a4837306c2432c868809f25be42e435b90a5047e4c0c42e8ff48d6f1adc86541e9800a405c0f4934486734bcc93d41e9800a067485f816d1c5e00fc865833908b2117485c841325be14c486884370b2e1d2c2ed90b121aa159c3c38105003607a40a7433982da00140ce90bf0cf238cc71787b1214a08fc858873121a643542058787070e0e241678339076e4cf4867868926a91ec60b69017217e085c3dc8831114a041408087b120763e047e280a103de03a4075829709be498c86747b9a17e4dc433090b0888f19a498d426987d609a215dc1ef01d50ade036821724c61a3415b82bb088d1e1e20393288cc305b43db90d300da085c002819d217e19e4208844925a6150480b833b049e09243468323219d027e0b686550cae434496f90b8800b432c04f90bf02da0714002845908ba1a7c85c841325be14c4927921721a218f433486610e961d1485890d321aa102c1c383390f0d1ede036843a800b027c0b681c5217e0014852823f21620a3439890d321aa102c1c383390f0e1a6c80b816d1c5e04047e2903b03f607bc4c44787a02e05b471781011f8a40ec0fd81ef12f11d9e40887ea8e631d1486a90d1060e102c1c4428d82da071401f806b022a4bbc868874521a60cfc2b081b8847f0a3433c84110e961d2412d90d121a6435429986ff2616433411f9017249a1fac40888371116112435085410dde0a0c867423f851a05b40e2867900d604542b0823f050622c486788830ecd00160b6809f038a00fc85f806d0e62405c00290b108764d74869847f0e8a42e48688533060e0e140a9831d021a4b82002c731202e05b4036809f051a42fc208874b0e92434486990d525be14cc85c9371105e22cc411930b219a20cc002855b08451cc678f90b10d6f1d2486986910ac24e4a351c25b249908fe10984110fc220b411f8449063a15040cb4661807e01ac08a922d004a034c2f484950999111e1278333865e0eda146c16d0ca2195c33040e388160e1a04fc28d217e05b471790cb0392027c22e90b925be434434f874521a64354080840b23d240ec7e28387202e07bc19c81fb12f1027e14690cb239a42947fa90bf08221a8c80b809f21a21d1486990d521a2))) (q (q (ReplayFast.packedGroup 6 0x3d84030882d0086028441892c7109e03ac5c687af040e13f427c86f50936334c80d47af8d3627b2269c4fb0d42126c26947a7932a2e440b08ace8a8f434c12d90f2889726545c8816316ed0d362258547000a42c4852834d25be3f343a28fca8897112c03688a501460014868804301391e1e1cc834e8e7f25e48fe899a8897479c00287af1162028c40790b90d3e112a382c5b90c45112e05180050a8e434496f88b1235e32640f781050f4e028422584ed0b2a47f456b444ba35e32640f7867b00ba434486780eb063a0c9c96388310fca08f414e87050896058c4bc91fd0b291c1686290c90d121e1c1c293890e7e1c1418c480f8f5e096c8d7831f235e32640d381ef13220fcc4bc47af88c2428a3d3c4611efd18ae036809c8a8f00148f389cc8147041405142e58d0e019412d86a30e960b943f186eb1f96473c44192df1f8200e485f84e9246d15161e483fc8a370fa40fd44d38ca210e2228c4d717190fce1f681fa85cb0c7c81d42dd85a2047a0f8cc3102d2302a094c2d5023d028e0ce88b1000a0b9422881c503921e9c8f3862b1b26363c7ac8fc11f563e9c7d68fbf1f86019408784a7006a475c33c8ff50a8a151c4108825104e48fc3d287d1112249ec05c80bf0252049c26980a30782146c16e85ab101e0fcc0f8820c8c5722c41728451038a00140ce87a723ce22cc3158f7f1eca135c0f7892f12622c8c04a808f1fbd18ae00288b105ca11440e2819d0f4e479c3d7840f116601740508035094e24b426b8ff3021e02e43d087a5001a20943159240925b103c02e8cd1125a24bc4988095011e3f7c59181ef02ce40e4006878b104220dc31447af916601747be8ff1206e42dc050810f006207bc20884d701d61ebc4969214a36746cc7fa47d380ba3df481b90b7014219e40f784d70f6749ec99a80ea8f4f42948f391fb00ba1e9c22d84d71efa3fc481b80a1006207bc07587af0f661e8c3e980b909e2083a3d3c05d216e3dfc81c8035094e02840f780b90f421e9c3d687d301d613ac10751fba02a116c809445188a23f1a8ebc0350cf23fd48c8d2f3089140762f0853b202316fc2644fd98bb6132462ec5b90c3d0ce601a8ff50cf20ce254bc06d118522ce7b09015202619e426b8061006a0ce47fa4451a3ce001417288b12032017486084d708a11816427882488a342ec7c1903d057600d42288ff485cb010c8c88605116607140e492df1f4e3efc7e5831705ca29c441181e50bd210da459cfc70c0b46440218413116200148f38605038a072496f83171166135c4978c5d011e3f647ef8b2321a607bc54b4fdf83fa16dc8eb4fd99fb24044172901c952f3f7c172903e91670c5c7bf90af1fe6431c71788b305ca07942f48c5a8c0b479c8c888b1000a47ec0e186051c5a47f454b84d7202a40e40f78a22a3fb17f40fe4605800a464486084d70c0a40f215dcf832032028415d51fb800a479c8c888b123f601b446191d323ea2c8c81e81ef203147ee00291e72322430426b8b8d23f342cc12d90a6a3eb136426b90c490f714dc43d51e780de47ca8ebc1fb03fa0e8c1d285b9023e47d28c8c00523ae01bc8c851d7800a47cc8c851d383f60aa41f68248a39b12540584e2b9c5238ac2e451af88c240528c8c9cd039211848c851a987d646a28c8c9cd21724b7c3a590c6a1e7403c0f79032a1a740440f79034952b129c9204629a48218a493d48b19162010c009806b000a434c87991910326065c1f691af152a1adc19d91cd1f86230c4ed51cd89ae43243a490ae952b00fc01e8043004e00148dc8f591f82129c10085ad0b7207942648a94a373135c7bf90b7214602842078ff50426017c4108825001a46d63d2921aa35f464403588b10026065c0c983ed000a010c01e90d3007e46ba8d9c00d104146be10085ad03ca2a5a8d1c45101d5464604a88b0a1a701ac86950f380d647ca86ad1bd217d434e8f990d188c2119c85b50cf80be03ac96387e5219b19ec93348b180d622c404e92cf037a42ca865d0bf0cae00e444291cf250d430e33c927aa17f195c35050b988c242ba858c4611f8542962338fc0a117497427e503b8f72405e8d7865e916322c4967903c9feb129c91b4e2f8936129c25490b72186334e33484389933118481c48b180d647cc967809d036e3fd408288b091670d4418b8ff31166431a458d1f3000a22c44618c9919a6276c7e184d92189334e7168a96993343044ed860599a6181454b81e503c616b41cc83b90792080464c48b1800a43044588cd909ae3ef412d90169163430445881e503c616b42e5839907720f241008e2f1933334c64c88971645405e7168a3c9feb27340024fc5818200927c0d1b305053c7e08a9297032e0fb4719c5fd040138c62ef83cf251538be26b8fc69c5b177c0f249db89ae13547e449cd88c24302461c2ad11731a3412648b385ca29c2458d0a72182096c2308a3c915b18042ca48a58d261152451c0e12429227e348928e912f0824957488d8e9e487a445c1db2321220633f92d690ff1aa4919487da1e6439243bd1b5211505b6209816c90eb1044969486b8422484a0ccc1b1033121a63a7922690cf1d4491741f783b207da3b0c74f0ec1089e1088226844b0844112441f881e107a210c40f0841109e207842683f307640fc41f583b207d2120c213048108ee109823a8893) (ReplayFast.packedGroup 6 0x45c21f9c13b079e0b962f483fc857b116423884752266455437990be857719ec12e823c856f132c2d884d0851b19e4230927b106248fc427888309a505ae15e88b8821b43543d940ef821e068c0b540e38d22483a051c0ef1f8e001405180e301de0aec7e189bb051a3eac6ca8d9100da116433c810d1f7e1edc7e685491f5a474c3a28fcb1f9e0fcc15b89db088627ec1038b38821b03bc051847f1f82001415d8fc3051a3eac032845905ca3f244ed86f309fe0432146c0ef01c601b435b8fcd051a1a3498b833b0e923efa146c0ef0146001407182bb1f8626ec7e3847f0d6e3f340368fc913b61bcc3a48fbf067609240ca83ef040216b42dc8fc1000a041414684c919cd110e7e489db0de6422c2214285850a1ab405444ff806a129c27d884d1096473c91f862888370b3c18842838d220932137c26f0c9d069e08f802481df038c0518005050603bc0d384d700c211643db90410d0649ec41791cf207a11fc81b87b3020a3d920d3c0ef08360724051847f01c61edc002828309ae01b422c88c3020a13fc85e90e31f16195c37987e7094e069a27fc06109ae10fc341927b10624b1c27f91d3089622ca27fc33b0cee092220dc0e301de1edc002828309ae01b486d90dd0816106c80c91d3089707bc2a48b38883706f498840ef81c603bc81a87490e9641049b7903e81df028c071806d0506106c23f800508b2018426b843f00da19e493d8831258e112c34886b7049a0a5c07781051165112e03084d7020a19e493d882f239e22b43a490bd0f663e2a20dc00509ae1164859844b0e921f9c86d88310d221adc963841a89ef4bcc3f3444b9186435a20dc24d20320a5c07744078a6e10f21f9c301080e0e22054c0a9043103be02e80ee8507028c22580e300da116400283f3118604148fa90c505063dfa1f9c06d08b211e449788c3020a435c7c182838de61ecc25382828673127440642bb81c601b48ec40ef83de03ba146c4a7021b04147ac40e3821a3ef40518459000a3f1c23c847f0cf63f0c7e0828d057604147ac87b3094e208441286eb247e213c3dc89db05ca3efc07184ff0c0249dc7e740e38d36499c7e7831d01c50b963a4874b07e63f3215dc1bf038a07247d58fa705ca3efa0d3c831109e20bc8e7841f09ee14543008590821b028c002810d034e135c030809b0576429c879847f2142266c0828f788577018400284d7014611644168831258e0aec051847f08b200144168831109e4b1c41791cf00c2135c21f83390cae1ecc0828f611eca07bc0758003250e14542c8860123fa13f434d903b15aa058c39f434d894a48da19cd013020a1f4a15dd03d020a0aea0d3c10d0146001422589d700be0ce423c81a7020a3dfa19cd03d218240640f7806f125e04144cd8f828507181427d410d814611640028283020a1ebc26b8061069a043419c8f78821b028c21f841b0906018400284d7082201ac082845904261a1c416882f106220dc8e792c70ece043432b880f01d603bc001829d246e4a1c7c384a50a2a3e142c88f1f1ebe14747c6887f1f110d361a690a708fe42821a6c06109ae10fc208806b020a11641098687105a20bc4188837258e1d9c1a6847f1efa04344e6434d869a1e2c8fc47af8f5e275e8518479214d1ebe225841b050601ac109805f0f5e11e47bf80352372203a3d7c05f04263e0c860892f101d112e22584790f5d112e860847321750a0e22c81bf037a429c8fc90b30e9619ec02f874921b2436c14190d711020a7437990c1047a11cc375844b2175273605080ea9377026c05144f98f72497427c410da39e017c10981ed0326065494b810d063a0904070921513763df401c8f5e93771ecc0188ff0834f1ecc0d391b51049069e207805f0426069a4cdc0a123461eca3c5c06b037a04147c180a101d607b40c99297021a3fdc018878a93230e7494543318662065a4c0c0630d4524be26c91dd0d16435a407c40f01421ecc01a880f104122c634591dc901f1eb400680eb021a4d823d7c47f216d112e44190be82cf059c90a43f385063f2a1a6d0c1214e3e0c02f80a109ae20b481d8831063a4b1c0ca81ed01d5069e05080352365028e22581a700da22941a680a3116200143d7809d004e010c01e83f3101d24b692e84fa915b3dec19c90ac901f42dc7bf87b3094e028441287a501711f8609b811e8f6700d47fa42838dfe0a0a3d7c06d114a0274021803d11650fce26b89e919a2058c0b08c8307e62c8a3d3c1630891069e0d3844b91623eac1a680a308961e9c7e3869b0f5e16548fe8b248f5f058466f47a78d3649122a3c531267d069e05191e7069a22c40028105034e135c80a8e29214640e47bf81ef0896096c8578547033e3fcc860803f0ace1f8471790c70caa1a6c45684ff109a473c2c993890a2a107c85b4547930226ec0fd823907da275a225c44b07e61e9a0d3c0a3020a479c1a688b1000a1ebc02e880f034e43cc7bc867901421eca0d3c0051162028c1a691e70f5e2e34082880f13d20174416882f1062473c96381a70a8e03ac00180a11eca3e0c0cf8f5f0ace1f842c993891f1214543e98655250d151e1a6816119a1069e02e854701d602847b281a71ef5203e02e90391efe07bc05089e901d6067c3d68ff32182212c01f8e2f115a13e23d7c0a3020a479c1a688b1000a405480790011166)) (q (ReplayFast.packedGroup 6 0x47aa4e6c0ed1eaa015c265828d1f3e45b448086591ef645547ac91491f0a1e5491f87e713993e1648084cb01da3d541468f9f00ae00a4497c92f01113e0e0148f7f91123df696880869ef700a433a86f31ef34a540434f59a2c211d40768f5500ae132c1468f9f0052240404387950dd6110c265828d1f3e24048b680ed1eaa47c4349810321ee302c7ea44cb9eb240b47bc90df0cb2132a7bcc0ed1eaa3d648168057051a3e7c22c846d22aa11948a4916108d644cc01489011db63b5c33882b9009e12dc25f933f052214c47fe81a1010647cc3ca86eb08853d660768f5508da455423291490e671e248b044cb851a3e7c0768f550052240402b84cb125e020a2a8c4b7097e0a42265c0ed1eaa11ac899916108ca4524236915508b20a347cf802912023b6c76b87970f2a47fc37582250886132c2a88291096e47c431a863f24f1154625f852d086a1e343368ffd05ce45c2221d16d01da3d5403d80750885132e0768f5508ca452422c91f2888743dc4438fd48523155c2a885c8851b24040768f55051a1164236846508d645548a49161226601242618f79057210dc32886350cda437c28a853104e245c40168ffd205a0b9c0d0810f09960892146c29121be19648b6867512020a3422192d111121a84379810722a90a36146914901da3d5402b8059205a43dc8b0855f0e65110e221890101da021c7aa4291888624040768f5501fa3f5402a808701fa3f540768f5500aa011c8b687950dd60a4487b8887853a0aea221d16d051a45240768f55005e44cc01690df0ce23de48aa86f300563ff401386751202110c8b88655110e1a8426c88891faa4b4405380750116424490281a51eb13de6237816c910f009c0768f55005a437c017913300563ff422191710caa0a348a4916d0cea240437986a1110e213c27d849b05723d862389160888719c429b830f087a035411a428da2da19d448080ed1eaa10fc02d844324f6496c4188027005a00bc015884f21be44cc7fe8f610ce2455437988b309f60a3432a849b091645c4299843c8887137c26a8fd501fe4552148cedb1dae0a2411882910cde110c88c4f658a621e327b0c0ed1eaa00b401790df226619c40b6847b22c122ce33a86f309aa22ca43dc04d10f505b6024816c9ebf4a1c92085d30a1612cc41e88609eb304548164f1f860608ca6c9c2e31b2538be60589cc9b2b19949204c0b8d0200a46054d938cc6089254ac6651529363e33f89d699bf040c8aa49d78052275a669c2cf0691132e265812a99a31a0411e4c9980f61b6a641c68100b2302e14e808724ca08f256ac2db070127b633f89d789aa496a480d16d1202009c00780ed1eaa0974132826321ee446486f804f0096011c8998ffd1f3e11ac4f6914900b6275c816833b04920a5c1558fd501424cda4ebc0ed1eaa06844eb49ed8cae03b47aa846b04c6437c132911904ba43dc76d8ed713da4e043498fd5205a1b6c02a81a1050e0bf4042822f0f2e19bc8e789dba5ce45c2480d16d01da3d5476d8ed712023e7c4ed8c0b21be0974132846521ee446456a9148981703b41318f5493b703b47aa89db00523b6c76b825d04ca098c87b911921be2ddc03d807700e645248168fd5034202843f38ffd105e0c0c3d1822d04e602da5bbcacf0db618d4119823105e20a048e383b7066a09224edc0ed1eaa3b6c76b89db22920974132826321ee446486f8ad580f61a4c36d8acf850e0bf411649ed80ea03b47aa825d21ee0aac4f4c6930499276e0768f5513af113c8aa899b139b040c7ea49bb85020eda4cdc02911a1113e33f805b00521354227927a91a30154468490181da3d54480826321bd24be0d29090920303b47aa892f2232240412e90f6925f03b41328f5492033b6c76b829185220a2411892b10c6a18dc17886db238e00641258219066a0eda468c44f0fcd0a4617e8290917300343d080ba9167234493d48ad80720b84112406380c60c7c933486390aa218a426c66f0465212e31a91f0901f035415b47df828646123edc175023d1f4e03581bd0139002602e87ad265a002407447af8b6e187a3c5c82b0fbe0892148c291045918a6966909085eb130c8aa4269a62e09341198269046106fe338823281db04248aa8629037e43dc54b916d00da04047ea82f5229201843f384df105e20c48e792c7109e04147cf80a1021245540768297049a18d437987b309f644cc24d8043087211fc8b0473f8ce208c217ac1bf21ee1a4c03682f522c106fe0df91608d5b0a2411844d1881645d20dfc4d102023f540df847f08f21204899914922aa20b441791cf0f6604147cf4605844a437a0dfc4d10c0a3ff4084810522aa42447cf81bf22320724356819f205a4b3c8f4804122660adc86f84a704ae2e2a356c99512ce095c0f190df07a60f3c33bc041045906fe84886051ffa06b408284d102023f5412d8905132a24040478095037e3f7c997902c89a31344314d16108b211842339149226601bc02192df013a45c40e4874b2231181601f9161038a18148a4806f08f20272302d16102023f540308109020a45548488f9f09ae118431490f7152e18143f3916c8c534584084915508c204047ea84d7020a3e7c8488061105a1816050882f1062473c96380eb03de40b48f487b32265134e8ff8359044913460849154899722443ed44438e96) (q (ReplayFast.packedGroup 6 0x452434386fd04791a8e88c80ef01da3d547ea8055016e44cc01780870f2a1bac22186a321ed0c7e88c80ef01da3d547ea8055016e44cc01780870f2a1bac22190f704521a9c816831f04761bf614b86e88d4f13e4353829b07de0dd2353c22907d61ba227cd11901de03b47aa8fd500aa02dc899802f010e1e54375844321ee13e4351c6a3205913e603181bb22c10bd6323872a8537018c08a80ef01da3d547ea8055016e44cc01780870f2a48fc22190f70322065403c854122921a1c22440ef81da3d5405b846b226502de031844321ee03b47aa8fd500aa3b5476c80b71f3e03948b0853101de437c0168271010e116423682f50f1909c632c802d0cf601543cb879523fe1bac43582250576499c16683c105320a6c088c80b0fda09ea077c44321ee018c02680e522c219ec29880b71f3e03b47aa8fd500aa19c43178547267e126c261914908b2455441684d7106220dc92d84f9258e1e7c00180eb0116081c84840e5888643dc076825d1ea902de8b08063009a02dc22190f70cf603b47aa825d1faa028402a82290a624cfc21b86350c6e126c07287e3250208f2072c0ed1eaa00a43d180b8816f110c87b80ed1eaa09747ea845906821e5491f916108f611c48aa882d2291018e22190f70cf6110c87b80e5223203b47aa8fd500aa3ff40158259035e020c3ca923f0f2e47fc3d590df00c644cc0278671016e4554236882d0d4e452205bc0ed1eaa00ac02a81af01061e5c3d181071f3e028405b82730649018e22190f701da3d54072911904b23ff40158fd500aa06bc04187950dd6499c11e8063205a1e643e8846b06ba03bc8aa87332122452495d820c81df039488c80ed1eaa3ff4015844321ee09647ea8055035e020c3cb91cf23fe1eac86f87b3022209c47cf40638f2a4cb437587970426018c18f810f0c5a08ec45180ee8d4f1d2c8b891610a5e11c499f43258ce2013c11842718f2e47fc8e780ed1eaa00ac089865108d62402089c047046104460768f551ffa00ac22190f701ca446412c8fd500aa06bc0418795247e1e5c3d1827305123e7c05080bb0936129c89982b908b220b47b0914881cb3ff48b0844321ee19ec0768f5504ba0d4401582131faa015411486dd1db2273404387970f2a473c3da91ff0dd64cb415d926705320a6c18e80e5229209c48aa8111021e06841928113226611c435386510cb2195486f8f8b22e11a9e8ba840b15aa03b47aa802b044a04ac86f85150c5319c47ac4113881e195c94392410a3a146424e874d114e1a9c37e878482233f540768f550056015422190f704ba273404387950dd60aec10983510cf6499c14d80e5229208a4345902d00f2157c8ee40e5805601540438795247e1e5c208925b089213740729215021e044c0888329100a1532138c22901da3d54345847504e24af48168541021e068431449cd81da3d54015805504521164236846522aa45243458271257a40b42a0810f0342020c3ca932d0c5124be2ff82009203240445690de801307bc00442698ce2013c13449018ca219c433789db2265202603b92108f3727f42738a108d63012421b454788e2151a2b4c56923b918be338804f0879111614086b10431059e93d844501d618bc0b344cb805e0222221c229055a0dd63748228851b191c31b872a84531e6c87b822906ea3f52114d16d1202132c11490df0cb219d414686a10de6337a146c443205a132c1468f9f22da19d448080ed1eaa222496883411faa01c47d380ed1eaa24041468f9f09963e0a3cdc0ed1eaa45b4480805909960a347cf8c0b1faa08a486f86591ef6337a380c029010d0dd611490df0cb2110c81684cb051a3e7c8b6890101da3d5402a83411ef61e548aa923f0fce27348a4434180520af602a80868453110c81684cb01da3d541468f9f0052240476d8ed7125e1e5c3cd91cf1012275c8998657250e145415e90f700ee0d040258ffd0a3a45c43378229045e1cac14386410e02471c126422980963ff40768f551db63b5c16d8229060a0c2c17c9119238e06bc12482c9063a0dd21a0cf8522e219bc7c29171057a43dc221902d00ee3b6c76b823306160be48e3824904620d044dd42bda2da0af4379915509960a347cf890101da3d5402c8e2e9f0b275c8998657099603b47aa828d1f3e00a44978797239e4a1c28a9161088640b428e874b1ffa44640e381150606054a4ebd16d057a1bcc8aa916122ea1874221902d1db63b5c338804f08f60ae499f84bf096e14bc2aa91710e9616540e09118857b458449792d11112132c1468f9f22da19d448080ed1eaa42fc3508f852266194432a9155009e45c44eb852f22920af499f492f888640b4265828d1f3e45b433a890101da3d5449780531f4f016402d90f7229227348aa86f3021a44cc8b08f8d8abe11c445249cd8d2609c48b0492f899603b47aa828d1f3e00a448080868887132c0768f55051a3e7c014890100ae24bc4e690df01da3d5402b84cb051a3e7c8b6867512021e5c96891cf1112110c8aa89d71ef61ecc8a486510caa44cc8b8804f22c20af4297933e8887110c8b04f8b809e3e1a7c4c04b061e21327c3c30504653e16265916d0cea240435090bf0ca21954899917108f614bc7acc04f267d110e3ca923f0dd603b47aa805709960a347cf890122da040c7ea87e71816452487b844308ea) (ReplayFast.packedGroup 6 0x38e412b88d6a5b70b9c28e8c6491c705946a988e300de3a6c04892d988c24332471c1651aa6138c2e385b5016613340ed88e31d0e129c55048e383b6238c94047ad82ca354c27185c70b6a02cc26681db042e01b49408e87152e129c76684d91541059e1568055118627a403b8e9b1bd6104426b81a9010a1e5c3ca923f0f5a059a316c33b049108ee7c38233060614f20b2c07f01be02cc271810a81d3084c3d686eb047a08ec074862d02ca003296bc64523e1289e0ed81dd150e289c102896aa5ab09747284e7f9cfe4332969c65304ba1a82966c1e103ba01cc07d52cb84ae0012962d18307f14b0e2358e829d3f36846cec4d909ae3a7a6c6c4671b3923ae0ef81e1219a025c04d88c50049236e6c68d6b1bfe38346fa80a109aa19fc030933a918b076c46d88c5041623aa4f4c07b13d14afe236865904c63dea71dc7f1103136be1318e3a9b43171c2de85b50b8636946d784d51b414aee1a78386a573077c0ed92f49b1f118c6c752179a8e11846a18d4b242e353a74bce8308ba3a5a31ec63b0c7a0092909c669008611f49095201a40237ea959c6490c76140c36a52af88c2119c73d52958cf2018405084d726714a3e0ed81dd11c2235447688e511ba08242738e0291af076c46b528183be07842098043004949fe10a8041004935ce0ef81e124c648146b95279a4be10820a6c1df03b6012c18181c70299492623d92489ae700a40178d72a4cb4bfc6e55263805a00a46b64235809608d26a1cd4708ba350a73fd26308d611b473f52639a96119c6a1525980b6496491b524d88f61304924c52f086949160309338a46f016c2245233861e0552918c413082a1222917c6692425489e19e873aa43f07bc4ae521b83be07742af8192a42f19a423d9213898210e2322c1df03c21912908c29d18450c861908b6aa41f11d411f520980ae0684041520188ba37fa8fec61d0a1147ee19d92c2a3f317cc88c51f58a820c7402b81a12641479e2ae8348a3a70f741fc48678bc60f4443342698d2601ec134437f829204f41bf51c3860a08ba8dcc6690cce14e28dac5e5015e029c2e483a1251546ce8df8045215146be0c2818b004908d61878234a347104c20b84c6a33f173c7fa518b8e321c7c327518787da17fc0c681fea30b17bc65f51758c8218d4395517187da05e40fd516d8bfe05ec0fe51618bfe05ec0ff515587da06240fd5149a3c21832899c0d903d544660fb827fa3c2182213cc27f071a09e287bc57d21bd434e2f98b1e919308244644f43a25a11b47a1476187ae1dba399c5d70e661d82807c5eb201d42a62f590d29e473c8c12e90a8a1e71df48b942358cde08d286bc5eb21ad438e09e8822a1630f3c85848698b9e38bc43450df827a14ea86dc17f03a543662ef9192a1af04ec86950d581a646fa869c3d707f940de38883c50d7a1d6c45d88bd0ffe1fc481b50d181a60792867c5fb0b02187a866d1ad19c51fee40187faa147177485150c98d22092a863c5d1103d43161e58775063d43061e591d0a17b0f1c1be840ca17701cc12450b98cc222941a34fdf9fbe22ea85bc77722e50bbe1e0821f06d20bba858c13b03c542be3358230a15b039c3fcc2a10ff21382852c7750ede474417ac66705ea1b52851c77523a142862eb875ea12302cc816503f8f960a8281ec66b045d1f2e3e587f6a07312cc2d18606a06f087c13b839387260baa816c12103c5406e1e4840ca03308bc337866b0ee5405606991c2a027099c13d47618d82175c3b0500f87ae4742800c5d710d13ff61eb81e69fef0fdc1c882ec9feb12442594ff38bf6188a7f8c5330b253f7e42a85229fab090c94c4fcf820202c2066c5050bb6187a061c0cd01853f361b183f68187030c0124fcb859e0c527e4c4c91f8f19a499f4fc3a33e1d727e0c2cd0e2a3e0a7dfd1950ebd3ef624884ac9f070f0c7c14fad8cda10e27d5c68d04953e9e8cf8cde9f170f4c7c54f9f8a1e047a7c5c5df0df93e162fc80e703f13e0e17687ff11761d727bec13b06293d8606891be9eb303440f14f5589f2189276dc49109c13b6662e84cc9dab050c18a4e2f917e211c3034cdf8baa207a605c7c909c12b562fe918a91470fbc4514a118d1e4af24fec8b7103d276e2ea870f0eb9275e0a483fc939b0fa40818e3292031b0456148ad8bbe1512194c1630651228e07c8e328ff31fe4424482d8cde08ba3fac4990b911cce45e883d09651bf6068928a8d4f199c39386470da11a8e29987288c0b012c11644f9820e141c22184d195361a7c52344438bbe47021cbc5df25150dd603c91f2863f0f941bd840c853701041184229835e22b43eb808a82d701c48c340ed8cb200b43cb879523fe1bac435822505760f0413380ec80c7018c11482b306e903be7be87e881db19ec02c82bb24ce0b341ef83970fea0a82072c075047d02de039816a80c70394031829b016e071c8b040b7853603bc0768f551faa015405b9133005e021c3ca86eb088643dc18f9267063a195c27c84d1070513e614d80ef01da3d547ea8055016e44cc01780870f2e47fc03182db0606181218fc4430cf643da14dc0ef01da3d547ea8055016e44cc01780870f2a1bac22190f705360c74866429b863e1a8c27c829b04020a6c031811501de03b47aa8fd500aa02dc899802f010e1e54375844321ee08a42ff819700f2))))) (q (q (q (ReplayFast.packedGroup 6 0x42401e803f0082010c39f80970202180a341c2df007a00fc02080430212171c2da84c90dae0e7c1d685c31ad637cc6fd8dbb1c06129c70d8763063214fc96d8e0e802b0b7c00a85c7008616d401e803f02121324020839f075a1a0c28c473f8b8e0e7c2de85b5075a1324311868388161b5c1c487630631180e2e385b509924334250819f0c06192e0cf81db03ba487c6d2460383ba36340f7898709e2260a250cdc108ce371a00ac2df001e00f401f80410086171c2de85b50212025c16384c9002a18d436886030ec6188c1c4838710ce165c250843b016912860ac83a7075a1282301c39f075a49b2250c34f0d26127674b90cc802b0b7c01f8041073e0eb400a866724d902d605a8e4c802b0e7c1d686d124da005400b918b07110b7e0ac85c70b6a0424041810105be027408286450946127430184c90c7a1b5416181e103be027432285b50c06093432580250b7a128423c861f118a049e0938df28943191412684a30c7a171c2da84c90da2027422c81df073e076c2de83ad25460e2425088eb0c464ab43b1814f0631192e22c8415254612845138da11b3a048c002463d83be078431e46038b7a16d42e1847f250211cc2b7861f042e028c4628126893b05642de85c303ba0b14163840b049a146491e847f250211cc2b780a32546048c093849d03de367447c4519873e16d436b86d50cce1dba251c1df03c2192432580248943236c701449d84ae365a16fc06f00da020c08485c70b7a16d42e1809105be001496c8e2a85bf048c86681d784ae1184722414d84ae3932093c2571be9048e12b8e48816b095c71a4083851642ba014c08300523ab430182df1d0e049c71c866500760844207808308b200a469281d7029a3a6c02d849d0f2e1e548e791ff247e4a1c92085d30cf2098c92d844924c208942fa84910a161c4c4068f5f10a202d42918123242912760a68e9b00b60b7c74381271c7200ec041845904c6021a0a6c083005212747564127810600a475684a3029a012c6e780411aa6009c16f8e870106116402d86570cf21cfc97f92871da2145433787d70f2e1e543da923f246e150434184a1021e21d476b86ff0e560b6c09344a19a4a075c0a6804b1b9e0b7c74380831d72195c01384590e7e4a1c28c92410ba6011c6bf84a10082354c33c87d70f2a48fc91b805b01c217d43c1885b0a82003c0ef81dd1bd615340c981c10e9239b2341c14d0096373c0208d53001e077c0ee86828faf020c0a680411aa6016c0258dcf004e11640ee8087010a4b54132819d034239b48fd8dea8e7f020c33c814d0082354c02d804b1b9e009c007845903be0774410882b247e1e7c91b8541010a1a0e0ce81a1032637aa0a6c0291d5a020c0a686039aa6120475c414d810600a4756814d09473a6c24ec4751d71053616f8e87005e01fc0418459087e122424e92d504ca39b40a68dcf09463b3426e8ed125fe208491f87e725c913763378f8689470b7c74388c30d1a0ab403b824b13d637ac18e8063021e0684970449d8cf20b7c743802f0cae020c22c8d2503ae1274251834124b61e5c3ca92d109ba136c26f91cf247e22249439241246e1a842e9850b101a226401486f6894700a475681031b5512760148ead1afe127407f8daa893b0b7c743808308b200a469281d700b600bc043925b0f2e1e5426e84db239e48fc7af923685bf00a4756808308f63ae2138c5372465020e04190cd05be36ac03a806904e10b7e866808305be37ac035807904e10b7e0148ead05be04246a942df85be4b540ed81dd1c1207bc50c42dfa19a020c03d806d04e33a6c2328d52841f1e943cc41678fae1eaa041c1671afe00a475681df03c204240818d531c1236ac6b990cd01420154232846b1d363a1c75c92051c72196413192d7009a373c0d580830f2e1e8c8ff80b9044a126c1738ed103e719b492441678052041c75640e188be49ea052c52f0e5500a60148d7f020a00a46bf80a50092104c51f8dab0e7e38e469281d71aa600b402a80e125ba0444728927f04e2021a070ca3f1b56354c39f8e39005a3a6c26b846301c239b40b3826324b5059e33f86870d063b347288ed7055a27aa070cd531d36118c51f8dab09ae1cfc71c802d03ba097c92d867f0d0e3b3472882ad15a22d9407081668223077c0f0821700f60092052c73f1c723a1c332803b081e138c2da85c7098e28fc6d58211005235fc69281d703b607840828d5308d2015496e808724c21e5c3cc8273239e47fc3e880dd1b2a4a1c1128045094612741e08dcf0a320b7c0928123242a0294704811104f607cc3f6820f0c06203296ec73f04c638e2930c6650076498491d4a3f805203f46bf473f805235fc2718289008e171c0ed85b503c2037439f84c691af09949ca41658a922512014c1651b564b7401492cd1ca100a646b8d53046e4b5497388d71aa605946d584e30b8e16d405984cd03be076c0f08029240a3a1c2538a3e805300a402c80870f2a48fc37581db03ba01d40388e9b1bd61a1c32f844902d22862973c8d71aa600a40b28d2503ae38e423682630cb24b9c72880591ef603b404352e782ca4b966d592cd85564b3296ec8d724ff11b46a948e384aa021a46bc165020236aa3d6c1df03c249fa0b2c1df03c205946a987ad1ca2238c26c84d71d9a3a6c20a868b00de47c404b8025042a) (ReplayFast.packedGroup 6 0x4bfc173878a844f00ec332923a83e308244ae41ef8cca08a20b7c7d5265a05ba0dec4d724b5053632b9240824f11bc9174111a3b61d7a051c047037902362058778802b013c04140098052002400a808d1a9e0974726408d8052028c335828b011a470c0048083009e012c013801502224b346a78de71b5201547418dcb1d7e4b0c0d0931524c9028e00a80a30012353a088c1df0b7a170c0ee80770d6e0cec9c0856d0335028e00482631c69023600a80091a9e09947344009802a002405192cd0119028e0888d3b04b634fa046c08d0146020c02380150215028e0048015024e028c69f4127801209940a6400983de0a3c004800f0106023400a812683df00240078083011a00540f7849b016a01ec039840305be36bc211822703e2098c00241f189be118c0f842df9a9634ac6ab8d47242e3a7c0f8c7e70de624b20f7c009001e020c046801503b6078406e8127816a03ae039810a8013023400a81df073e0e9c2da83ad03c203ac00480830516011c90291c303de1b5436b863f0ede102c08592cd024e47c48ee85830abe157495d4009811a005405a8009049a27a43228015016a4b3408581f10092121a004c08d002a02d496680eb0586002431f86450daa033c0854009858a005405a808d259a0e7c1d6800902161dfc3bc876303e2162c2bf838923ba0c64243804d257107c600a84471cfd002600a80b5011a4b3410b81df03c2002420980250092042a004c015016a085c04681df03c200240128415024f121c73f4009802a02d498b831d10120b0c16282971186023496680eb073e16d401381ef0daa1b5c323876f264e39fc22c848723ba15042c1812703e20b7c6dc8057010a1e54996800902de043c6c441279a9634d46958d5709b2289a075c08d002a18d431b86690cd618f40f780b5049a03ac1618518816b049c05a41ef8b8e16d406784c881d70b1473f84870efe15fc8ee408d81d6112c0eb85030a0e023409381ef0c6a18dc12682c505861dfc28c41ef8896075c075808d024e0054132814d0a0e140c23d8107073e16d40f782c3058e0934320863f0c8a1b440289327093b1dfc3b741ef8896075c075808d024e0054132814d042e141c281847b020e077c1cf85b503c24acc36a86d7004a191c31f8051264e09343b782c50efd02360eb85070a0611d422c844b01d6040c083839f0b6a19ac145808d0daa1b5c31f81ef238649dc3b741ef9ae604441268297058a09947308e711b36016c0f7444b81d6003c041844b024e01ec8668465044d112e0758107001e020c931810308b211d40938077044e07c416f81a5080636bc468842384c63642201c68d055a4a8a16fc2631bb5089e1318e2883df137c4689337033a02845138d6a81d7040c08380151a6a349c69580a103ae116423a85031a8e01841138d390146095c69f8d3b01d601dc0f78297055a4cdc6ab41ef802a34c46a385bd0b8607744f58d5d0aee112c26f8d570d1a4a8a075c0611186355c26f87e7266e20c414b92c7049203ac19d81ef1a61089e03080150cd6020c145800f011a1b546ab863f266e0a5c14e824d1a750446132811083e3098c6f9414d84c6388a093c25d04c6387a088c25d1c7d02d669d82571a71028e13082651a71005601e81110146433416f821700da4a0400a86930299005601e801505be01b405190cd016a085c9408111262e049c0a6c10904c24abc002412780da0e9c1d6842323b102d610b806d250247ac74b40a3807a0054093806d08b2044401e80b50146100c2de85b50212089a051d2cd080601b422c814d090215fc13080a2822302d400a82df152e39c40f890cd0806044473081091cca135404d8a268223105404b811083e301b410b9281074e0eb40f8934b23b239a4211c55f23cd100e03682c5012e191412642df802a00f409342278c3e05320f8ce6108ba39720dec66b052608c20a6c1db11d605340c8c8dd041223b20a6c1db03ba2352093c12704c2096c70f41279c46095c71f40b5802a37e41308126802b16f42e18015039206f40c880b5042e10ec94085710136229424e40b58322053420a87ad002a072405a41d78d3e43320a6c101002a026c00a81bd0b7a170c0e4856f0322077c0f090cd1d2e484c902814d014506460478014824f00f46f94123853a137c0f88af2802b00540ef81dd007a048c6ed806b0326064419f833b020a387c6b68109000a049c90d8e34824f15042e385bd0b6a170c715856d08c2019c8f491d71c4d048e091801500da01ac12b8ddc8247049c00a85c70b7a16d42e18105044e0b7c201833f0676108c2b691e9024612042bf84c908b2025c251863d0daa0b1c94788ea8247433408481d70245108e00a822705be100c19d921b0299100e2de85c304ae377421d8577080615c216fc1df0b7a170c0ee819104ae377421d934b0aed089e08281df03ba064c6b482571bba2a5c21d8ded1bde19f48ec82172502378c54b8ded1bca11748668227084609346c582970142137c9224227812e1912093c03d002a077c0ee8dd700d6064419d8126807b0104041401585be009c0218041007a00fc00a863f0d52180c13986cb0d9212846b58df31bf619940848e030c96089c3ee88290f65192e6dd82db05ce1a9c70744a18212003c01f8043012e433408082c723e2289c6d084a11b3a192a301c2df0d06)) (q (ReplayFast.packedGroup 6 0x2b2e3348d908b4f169c1b7835d1595478609f8050a13f0ef41df8a609edf47840fa427f8be609fc0fa4dc787ba371a6c4c2fd1b113c762f786089daf3dbc78e825704c63b5a7b7c26504b63b5a78ecf1d04ba427a6a7cf6f20fa422482590871e22194c02c8d4e9c474604711526189e221a2926c5d10b9e329a6d4d1a51b520eda924d1950715491632086350e493c9e1df8f271c4d19160698644a47b17cc1ee8b0b8c1647840fb4acda58a07da2d3cacd06be2c2a2d2c8130b4a169c405523b87b61c747d48aeaa23317442e785cd19e13e1e2d7811e9bc717cc1ee91188dff0c5437f8f871bc548ce5dc83c518351cce36083c50e6548be2f286fca1ef006c007815483f317dc0b481f8a07b193431d872a8ff71fec1764e61a1ee207a14fc267053d16d6192903d25620ada004c5b51cc2002238bc5e30e2e1dba90fd2b10c0a078a90ec5890e51486e34c90cca42f19bc3934d398bca34e2909c5e52515482606b813903c5480e1248d8d00ee072a06cc5e9027203628fdd195248d36ee2ff8dbaa3d702cc8df40d981b207928f3c3bb07f5477e1df875e8e071a3c38143d5a15246cc0a9415787aa055a8edc3670715476633586d0a3af1cd43a651c3859a0baa8ddc7150baa04947c150c187863572730c6b521811a0e36f84e0831b0fb40c64179a2e205e473086829ad70f846b551b78c6a1c9a0dfc04f037d46d6023884c9d7f0f4475f840ca3430ef413b4f4587a23d143b9519fa45a43228cbc3d10e42178c3b95133879e44ca8b3d0c900820c42899c13b022642c26cdc6430d12366c0124f2d84b63cb287bc59b0a99032613680c923990fd61ec83f4a1df15ec28690df8852477a457c6670da5201e40388ae845708ac18b475ba5561d6a864c3111f0e08c2855c66b0da5428e3aa9308a14314342bd85e1085214e2822c63f0da540fe0c4818300493c1e2f092029e0b3c1c12b8f049d7f3afc3b050378e121e126f5c5e9079e37aa7eac6ff236e1c92194c73506513ea61de83fa9f1b1f1c3df81b282273e1c08983109f0f0c4433783149efb01e40cb47cd859e1f327bdc2671b493d7e0d9812121513d16189866b1b5536766ce83b69e4f46541fd418d8bfe06341014f1b8d1e1cea6d2c6df1b493c2639a850b02d21532730ce6106913b5e79382611e3539ee73d828306913b462e085b30a75397672e8f0904ba4112766c15903653afe18390a89d731dfc433473f8bee1cfa756c77f23a13a7e2f590a9060e1dca74dc17d1fa93a5e32186490dc53a1e1f4840c9d0700641244e7f88ba3d1273dc2cf068901c60ff8071040139c61e6814501ae078a736d2510eb1036e2f280da9cd339e41308e3c9ccb39e41328d629cc31a44039824c9cbb096c1328f069ca31ddc2064e4d85ee0eda724d0ed1e5a097c8554e4580e601dc7d44e3f80d6065a71cc06d262d38d616583189aff17946bf4e2b801e09222b9d0c9084a092403b85729c530f641ad83f89c4f0efc3ae4e2390260e2a70fc6e9212d22560a183168dc322543704e09838207fa6fcc36f0715086e10d8da89beb12ac87e4df38b96464a2adc1770ab537be0b88f9e9bdb15f428692b49bd705148994de7843a0c426f2c0770499378e39283149bbb472c3624ddb826605140124d8b8bc2362a6e7c3dd06e24b143644dcb87f6371e8c181f69b8314748654dbba35e07fa1d8d0970dde424a137c3ab073a0ec41374db9825e00926d7c1ff023a065a6d5c313062a012c11847c183661f0440d4da985a200926d2c7b107c640fa6d0c0a30631367624984950431366e13682be84df469413783b69b2f4b149144d95a59643ba4ddc3cd05e226ea6c8c04908790c8e24683230905363603682489b1710a42634d8985e20eda6bfc14903d522662f288989afb0f648d04d7b903a0fe26b9c58921bd35b640e83fa8f9b0fb41db45ab8f9a16aa356c0470d59275e1e789d69ad705a42fb81f49ad320743da40db879a052406d81ea9abb1aec8504d5786da0e2a386c70d2469354e1e783fc9a9f11b47bd44ff88b613fa225c4610895352e33d92d29a8f076c8da4d438b9a148a64cc693193134fe030933691671184459410d88ce0432331c05926a1128e33184a29a77138c74f40e180b6038269cc50d21ed34d6273919e9a6300ac904436986d240da28cc5191a8534ae1e78f7c889f118c227488780b2221a54ac03315290cc608d83309a4f00ec6ca4d258cde470a5b2c03925fd15a634585688dfb0f4c37e49d78bca275a071c56101c5151e0268546947f01e47c64a27882a46ea4f5c3e91c65261e1df9196925b459c3a28749222523e61e481e6880f19b420348eb8796428a3b0c5eb0ec1229603d88a491b70fa48b048c58b9e13cc305489987fa4a2c05381469103034485848758be605a42a6860f0b3609fa3f6c0d321c51f5e0af860e8d4f13bc35347b586e20e2a3d6cd7d1af6172239fd21d03e91b2e1e781e68d9317dc0b081f48d4f082c30645ab8922174c2d5468382f20fb41a2464b877e276a322c5e92515055e3678156865b1d0475b432b865a0e4419542bb80b20aea203c04d080d18f601d8665250d15d633385748c071d8c2b7c61d0eed1466232846b1cf5128e1738224894319a4926444b80ce22ca211c4d50f710eb614e8327182108a6332803b04510b7e03388808453) (q (ReplayFast.packedGroup 6 0x6fc31480db26be119474c852f0afa3a8c455873d1d494d7e92a83a11aa214bc2be8d5b11561cf49acc7451abd49569ac8d4908ba351269bd2551a9a119474a40db81864d0c92a84590b760ea49af846508ba35146a68325037e0ae4314850501b6040c1638d37040225c29afc0c32686495422c85bb0752352474a846b1cfa0c940df82b90c52141406d8103058e08044b88e00a6ab15bc15c53438212030c9a1867126914d0e061803d0212010422c85c50b6608c414484cd05724d221d6c1092691030e22c83b30b8a16cc1d785c1042a105406183ad008201bc01e8109020a040426680b1057200949aa92cf26ba047a2b7c5c50b66005493984cc8187030c23687511f9e4d049af87490e8a4d0c90b8eb31d8215bc774535f8b76105410a85b30eaa17141da86710e061d447618eb50ade3baa7e7c7531d0a2df49bb8e8e96fb1d243a28e5f242e3a32425c6a50dde1b121d6c2150186351433885bb082a16cc3aa85c5076a1c0c6af84590c52354429787451ab5030e20a8755076617143a983b50b760ea42d983af042a11ac425888f0e06193c34580c300f201d40378d33069e0afc6968d3d1abe0eb46ac40c388d60854425888f08b2119c0618d3d0ea61d5420a864f0d1635642dd85b30b8a0ed43818d5f1a9a35441d483af0f1234cc1a7832726be1a7c5be40c3842a10541d985c5075e1704020823101860424755484b88d6116431946fb8e96399a319c66f0cd618d432b840f0636212c029807900f601bc6998d3d1aa235546ad8d2d0cf649d46ac86a5053a18cc9c18d5e8c67084c37d83270c661d9e3b3824081874b3c9ae811f004a030c7e751f78ea61a3c8fb4e75a6de39aa6e0ce5f1cea36fc37a8dc0a5db00bc1a6488f8eaa1d4c20a92ec8e1b223c38686c2a6db1d4c9b64e599c9e485c72b93830e8a39629c1c75326ed3c6e3a98f1aa6f711745b25379a42e356a9bbc68f0aba1ce2149c7550ea2018c6c282932155481e32b846b240d48563a280629d4b1d147524ee18e8a3b820adc15b2429485e3a98751242d4dd63a987511d4a1d147519217860a485a80bc7530e721cec2a0831d202e1a1a9b9c1af09954dc63aa85c5076a16ec2d98e8f1cfa1054381536f8e963b029b5c1af1b9909c60278270a6d31d2403153438ea21d149a18e750a5e49129b3c7510ade4d0a9b2c4ab24814d862978724a6b71d543a8935aa4eb1d5493a535f8eaa1d443778d5526b70a2c85544cb88d6132a9acc46508d639f29abce9308be358a9aace8508ce3aaa99dd33b1cee1d2c772533b8e924cea9a8ceb5151b1d247334a2d8e92397a4b8c1f112e228b41028a8ca69f39e43a48eeaa69b157c1ba5349a69211842338e7ca6933a5422e8e80a6734ce473553478cde1c929a2ce6300ce39029a1c7491cd54d063aa8753042a104c338864ea67b1d2c769533b8e8a39d299cc7491d854cde32b86551d194cd631485010c5d46e61e591b88d5f1abc2e45333829e42f40aa533189e61aec088527b8792078a000c45b094a197493d8001248140462f090110a7d40ce18192b09e0b3c14131825d20654cbe1ee85f324493dee0738f7aa6570f1435e8110a65317cc2e88b0a87eb0d741fa53218bfa0fa40ff531f805e197494351b5860a46d298ec06b007e4d223f2c7a50fc93926724825904a63c92471c02d11c549ce14483248d0f1a1c9394f9782120414002914f04463e5a909c3c924252fde5fb86c119dd2d7e35f8b5e9b770fa46dd531b82be0f8413f51b98eea1dba76ad1b90da21d549b548ab859e0de476a47599156389a24fc70f0bae1d3c28585ef244221b4437879d116e147c3ae8759071e127c4065315877e1af47df8fa8a6271bdc987c89d10e54c361fc930b896a1832984c35307ed4c1e10f8004a60718043bf4c0b81ce302a980c6010efe055a6d2c0e71b493f7e66f87151fbd4bc6116822f001e18d498b4f098bee3c226b9c5e51ae5429610292f083f30f840fc4def826237ba251c037094515a603c856881db097407640e98bba429202ec05d01d121d639a88748223174408850b980f242e297fc8d5040e231a977c55f25dd4bf61ed83d9182123de10388f69e83119c7a052fb878a1d7297bc019001e0372398c2170e611f6e09787da91e3239c38788f0a5eb17cc2f78b4ca5e30f74364529780ee4a5a977c07908a93dbe7b7860aa5db1a4c3274acb898a2b2a35bc6b70ad94bae1df92249e633cbc22e8f30a5d30f443b952e78c1a4b9625a838aa5c312ac7b652dd8bd61dca96dc487082610ac3274a9d8ba22a726bfc3cf1afd0b4628782d0a5af11ac89247cd83ba1f3296acddb07f94b4e20c864d0c861cec2bb52cda59a3d0422e8f46a59b11942359122a597173c2e68ca08fb714443ed52c78b4e0e2a961c2b9086a1e3433683169b5736ac3208724a55f4abc21b4e9f87a23a7a95dc5d10b9a32da95cd1831f5140a639a90289547173c2e68aa2a56b173c2e6893ea5670f448c58772a55f0f3c0a2804903c54a8e0a790c8a51f427c8e9528182b209fa93fcae716961b0459747e1819e0092168c2d10fc10a6e335829a8fb70b443ed527787ba0fea936c5d10b9e2a9a932ca3b0412286255bc5d10b9a2ada6facdf5221136e60228db8a4c744e42328f4a83e307c49318a2103e3082c0f85263840e25926c8c6690869) (ReplayFast.packedGroup 6 0x12ac913882510022d64139884b1d6249f4725825d04b61ee25acc66f046234940208e6704ca35323dccd4d2432399a21dc43b070a1ee425284a701c6036c8c88d8123621ab23dcc0e301b610fc0618b591996121c08080e3087e030c06d8b591996121c020843b0ea21ba48d88ce70d5a08c426b82c11aca1de43dc4b5988764e8407180db23220a4c3a886f51ca63b7412d808d1cdd1ee63aa843b24fa0e1403087b3239e22141c286570cf2030c6db8101273913fe06d919080c3018426b84fe8f6f028405d443b870a10ec07180db23223b3c252843f01861bd46738ccb09ae121c0808db08877038c06d84d50de6339c07180db070a10fc26a80c3087646443798cd5090e129c0828d80887712943788ce6870b038c740829301b6030c3dc83851b3e0cb4418884f23223a2437a8b7d1d1e13f46ba86ad0cde3a343a58e5f08761a1c6a2825d1c8513f625484fa8877030c01e8e890dea3a4c20587410c0213f21c2c293070a397c13287b6870b0a4c0808d4504ba390c039843b07091ee60718e810526135426b8e8b1b3e02dc721825d0f6f04046a2432d80c2135c861429385260cb46ba80a316b23a22196c293065a370c02580e31d02036c0418e8909521ee2196c0e30526036c3aa8751065a4764744432d81862e5c14986790186038c740843f090e0cb431a866f1ae23a3c3db90171c851ede74681210f6e1d2c6e04d7185262df2196c293065a0e165be8e8e865b0a4c32980e31d021d543a98215065a193c34886891c86112c745432d81c60a4c74080db120e12a43568d7485270a4c19680390242038c06d80c30b661d442e083850cde14fc33c8d711d6614745d38b990d76432a6b8c34d237a4cda1c2c29301c6036c94683848f731bd45cd43858526038c06d86ad1af212ac5cf429381c6036c3aa875105264764757429385264ddc196812105263b44071843f0186120c5c7851d1d810a4e07180db070a35c41968293094e2e6428e935b1da50a4e19680e301b60e146b88679024210fc06183a10ea20ebc6c18b650a3a1d144108b8f174e2e64865923f090e1c442748b7105261ee418a8687020a35ba6b8c7530ea24d1a1c2c0e301b6030c5cf8b970b0a2ebc2738ba0865b038c06d832d070a129c5cf4385865a0e1407180db251a35c299bc6790dea42fa6b8cd711e3e0c0c3358605051236026b8cf891b064cdc0518d70a66f1d2c7374d839da6028c6c1528d894a2e7a6f0c5850eee3ada196c3851f12038c75985c10b66378429c80db01864644757832d1af22d660828b58865b12ac5c58585065a3adc3a5840b1ccd37861c28f8901c610fc06187511bc23acc9468487171e1c3c5ca4b5981c6036c21f80c30ea20a242438b9517161b045ac528d9bc2038c94681051af14a366f080e301b60e148c88eaf1f123acc3a884ab173a1c3c5cc5287874216cc18181c302a204149455227806a4d928c8c7550ea247626f0c3851bc2129c2528f89232235c47c480a3267a39ba6b8cd710e96360a8c8cf8901c610fc06187511e3e0c0c33586051da636049d18483038e03440a848638a16218c8cd4de181c637821c2c0e31b920e146f0c0db173d0e1625284a71ba2028c6b340e3870a038c6f08e778e9639aa6f0c0e3070a377e9a1874b1cf1180e06190cc81c7038c32b8653266e3a1474486031d2536fe02d802b035e02223b3c5c50b7616cc2e0935b2715038e9cc838501861d4c3a887670cde3e2407193430e4a14547498e791baa00e4943882b0f3e36fc6ef8d629b7f016c9b940e39f1219bc33c838526ce030c3a987511a6639dc72f8dbf00721c9428a9287104248fc8c880e326da37842a080650891464633c843f01860ea41d793451c82112412e85411a821cf49cf83449a67030c132825b1a6634f46efc481219934ce7c4866f01861d543a98751042a04246af8d2f01c61a44392936d1a66193c2bd857d034623321c2d28d242e0e143b3d3431dd10e169469367070a1b969a18eea8d0f1d4c3489226870b4a3406187550ea64d0c1c28679272e1ce439d85410ac20c7419e8ddf00ce4e9434386e5106e0a5c3b34ddf9c8636f46ef8b6500ca46429cbd28d26861a4472d86890d224a3490b80c326860e149d2831d0e7a15049cb8686a74b4a3490b9343274e019c06193a521864e5e9cb882ea74f4e5c3f153a580ce4a3490b93370cf24d0c0618241274e4e944429397a39e4e5a9d3c6df1dc54e969ce848127123b8a1c2c0c31e3e0c0c0e38635070a0cf40848d631cb6097480b539da73a1a82946d367087e030c3a985bb0b6617047428ec30cf2485c29c8ec1274a373478f86350e724a3439d53a5887e1d4c2e085bb113e393c0338b650a3a2084375923f0f721a1c2a08f810e7a3af418e82410dbe34529d1cb95171e1c545b7538b9d761ab49c553999d824dde3379376a6cf4e649b393958e8a4d0c9ca53a18eaa49f29cfc04109024b3a9cecd632737097472d53998e5e4e3490b934ea72f3ba4749937b1ba93c7e0258f1ea72b485c76053938e8a4ddc76053919cde09946aa53678e5e4d9c9a7538fa6863b729c6c7451dd14a0e12c9282a6ef1d4c3a88f8926ed4e2e25587aca713336436f8ce2a70f1ddc6b153779da21c929afcea926871874752c7510eed036e2e285b30992028c26340c3a686030c22c83a124aa)))) (q (q (ReplayFast.packedGroup 6 0x6c6300877681c7036c271856f0c5e4d542dd85b30e5a036c271856f0c5e038c9aa9273067a08ec14993410ea21ddc37a81b10d124d3a19ec75108fe4e1a149c0db09c64d54071847108e63542071c0e309c616ec2d9861f01b649cc06d85b30b8a01fc27180e30dea1ad43a884cd0c5e08ec3bb8e65067908ee06d8671009e16cc2e0823a81c7138c06d93410ea2038c149868d24e615bc31785850eee1bd49cd833d973612a46c3429381b6038c23884e324e615bc31785850dea06c63a887771b0e06c42548ce683633b8c26a8ea881c7138c9aa80db818608540d884e3052601fc071833d01b627a4349807b111e19bc46182ab25c64774246855d1f9e1bd425292ed104a213c27d843b1dbe13646d9443b88761364770443b8e8a36d206dc0db1f9e038a06dc1b1067a1bd4071829301864bb48e788851a96036c1328e591c81036e19e81b10dea129427180db17350cf60718415052606c406187550ea6085421d833d1d1200bc2538d81008e13fc767868b0c9e19bc76986dd1ca6097402c8289045a021c3cb91cf16ca1d2c6e883031cdd1b7619e80e309fe3b3c35cc07b118513fe19e80e3042a13fc729888f0cde3b4c75d807b0d2647742ae921489ff0cf40d8843b1d12129c6c08293005e030c12e8c8301fa36b221dc29300fe06c4271843b091a036c5cf80e3052606c427180db04ca464473792170d7110ee07182930362138c06d80c31716464412e92e31ca5038e0d884e301b6038c21d91911d3910ee0718e7d0cae06c4271829300fe121c20780db01861d543a884a525da33344948b8b1042099412e8e631c8e485c93e8ea31d421a9433a9036870b1bc499142938362038c1498e7d1a920cf474e81051aee1ecc41287a51aee00d425281011b46028405c433d8362138c27f42938362138c06d8293067a46446aa433d867a4ddc20a87550b8a0ed42dd85b3042a3aec760866b0e8a1c0c761433d818610ea149c293067a030c1c2843b1d090e16037804107520ebc1c2934b0dba230c75e46dd80de11e404f809d259e07241a443858362129402084e301b6030c1c28e551d7a01bc23c8b8b013a096c0e48e72870b06c425286f501860e1421d8e4e870b06c427180db070a096c5cd4385842a1d4c3aa84150d16193c33780c3070a10ee23c90cc870b06c427180db0b66170429c83851d82147467743859cd64a1c6e6433d852610543aa8753042a3564345864f0cde356c3a28d5f27063542149c1b101861a9437882931a8a194c33a84a5067a34a408687b310422094400884f0d860e14696843b1a7a18ce15589e888773514207821304b61e146a0870926f10e163788384867b06c46a284a50dba138c06d83b307521ab407e86350cde34b46ad84d91aa20cf48ee807b1a7a0afc908433d8aba4d62149c2930c6a114c23c833d1d090e1626c84fc867b0a4c33785c10b6611e429c81b1094a138c06d86f10ea233ec677870f1d810a4e02082310512038c10a8385008208c413985bb082a08542d987550b8a0ed4381865300de06c4252884b112620a43d9834d1b0a00e49c98d6708f24d72046c751011906c614981b101c63aa49a18e98836306c414992751dc64d0c75e41b185260cf40d881090cea10ec37786330dca473c37d876708ea180a3b3c43b0ca6038c06182151cd6099435088830dd61d9c746866f111e4dc49418e428ecf030c017814d1d8219bc3b346fb85260cf473b8293067a377a372c6750dde194c06188850d42352c1328e4125c611d473546338876194c0618d410c662214350874b0e92356c6998d508c67351421d86530186473c9138d290c661ab219ec1b1021210ec377865301861b944428883239e1bac90b833d0df635146ad922716ca34a43db8d2e8df7485c8e7843b0ca6030c37d88871c86395c9138b651ade36f43dbc28920651bee21d91cf0cea1a9432980c30f6e084c12e805924ce0c7437d47b79c86366491380fd1add1bee8e7843b0ca6030c37d92171e363a3c772840f263e1c2c91a46e5882a10ec06187550b8a0ed42dd85b3042a1bec372870327061a1c7278d4b0c663f3a37dd217272a4e32372c6e51d8506c6084843b0dde194c07180c31cfa35240d886fb239e22146a58e470d0e4dd237dc0c3244e35dc14491b525623a8c1818b651b8906c633a86ef0ca6030c7318265217e221444491cf25a2489c6bb80fd1b46015470081b109950cf62dd85c10d264d2c03d9381067a47c48ee84750ae118ce6a884750c6510ee9ad843b1d751ae676987452706018a21dd35b271d0e165be93708527038c74a829301c63a5420a87550b8a0ed42dd85b3042a19bc381921726a10a4e75987451d6a4e0c75540e381c6036c149838508761ee475991910f6e1ae46bc8047256208c437d83031b924dec410923f018603f46d387e723623ac237dce6704ca04146a646b981c6036c149838508761ee475991910f6e3abc33c841101861ae430283030df51ae632b9227105212ac75985b30ea217046e4853f0a3a2fb449e8cf10d721c2443247b784e60e14071843b0cae030c75787b71d621a9437782891af212ac6ee92268f6f10ec07187b7051235e23dbc43b01c63abc13983850cae0a4c0618755006a12ac913882524fa1e94725825d1a9a04043db8da68f73195c06187550cde46443568eaf1af2) (ReplayFast.packedGroup 6 0x249a696c413083204f4696416581f205926d9c4a7094a3dc26a6c41708263532474c3dd1f511d1647487450e96447a474d11d0e9245e2280c8e90a0136c6324863b0da6176c30b890d923a455a483c8ff120e21a44864dad8ec214cc85448dd91ba23526d3d06325c241fa6d1d3130c192486490873512a5367e20a8413225a117489f4d999aea36162338f42927f1054209893f1bf935362f48d4c9b070efc6ae4a43877e488a4a8d0a52306474a47bc16112a1232e52184150826418c22e906e919323dc46488ca91ef082c47b4d81882e104c27184c70f4935e63248021076e0b1c10c42e788260b9c8364d4581a646fc6a248e78b9a239a6bac4131aea11746bbc4651e7d35d620a8413127a44824a2c94502c2233a6b8c4590b2e0c8a6b7c8410c0d359e25a83f89acb139c30549fd8c0e27f44374d618be217cc47d4d5f86ee10326a5c8f9079217ac86b903d1a961dca6adc4150bfe05ec8c392d29ab31c4c8cd4d5586ce1c441df881f1f0623041c88d7a9a9b034c2644d4b8c9218ec80a8f610da935262748ff49a8b192431d8417082617a406984cf0dfa1b4a6a0c73521d534f68ca91d28b5717e40ec850b0b564292699c3d70e4d34be1eb81ea9a5b179429f4315878e0c52694c5e921a13336798846508d643ea665c3c706fa42f41d182c7219133261df8fc299070f0c7d34b9b8136075248dc75103b617ac8ce48e98e1e246a30ad12d09563e6a18ac2cf06ee0c5228ec3bf1c51117e167837707ca0d121cfc4e710d10b9e20a845d20f50646173919d1d8e06441cf8e1a874f231c474816111a90e7e2098e91082a3a9c0ed81dd0c2a0e7c2c2845d21990e7e2098e9103b6008c00b814f0a3a374a0c8c41305ce467474884151d4e0e7c0ed83a703ba2e6c0e281c71ac2103470d845f0322162c8664b9b88263a440ed84191ba614fc28ec51d11cd246e388891a8633117c86642e7875e0e840618ecb17360c6464180c31c7a104c74984191baa14fc1734c83818638f40e38e7905c6247a18cc319038e0c4a5cdcb9b0ea21c3c4ad4b9b9d96253c321864d16fa15ec39c938d1dd52df649c84151d52104c00e8017013a4d5a5acc41708323b9c77485c8929b21bc45b8cde925f235404d88dd91ba08144634929925624d4324863b082e106449b86d10d7600a476e85c88c3717743a884170832077430d48f1882a104c49488f0923b256c48e89410d82245a48ec6bb0d7a2452478c323127123b61f4892e91c317f42ef86208c3717f42e44615a5fe23b2191c323082a104c30a91230212119c89c46158212118422e91248a032534389891c8647104c20a92cc85cf1474173891a837317cc1f08f6e82cb0fbc10040db8eae192431d850101b6176c2ef86d111c223bc35d907f09d2239206dc75708b6186c28081650c2a190c31d8023003a005c326841306461ee42c2858b0afe0ebc1d080db0e4a1ce43bc8e111c3223c41fe815306260ddc98b81b9124237dc1938dd88647140430a861f0bf60c8a0b2c45b210a189449c841520f6387422d861b0c92190c31d8023003a105c32684190b0a162c2bf8725213623c42ef85c90e7217f484e86e30326425c80684d502c929162ed91a2911f13544a545018a02185622d89388a0314044a1875708b6186c28086490c761b4430a86bb12b118568498e0b0c29186e0ed88df0a0e076c2de863b0c9a4ab447887251c1d116e20a888f148a186c7038dff08b61d9a522c415127f1174700461b927e105c20c86150c36184c30c85c88c37105423e4615882e106430a861b0b9124fe49f8767211d223e2098dfd20da37ec3dc90648ab315644474a43882a104c233846120c124fe20a841320da116c83d493d88d639fa3b3c7671c0638143dc90849253141c24143238c86104c191488f8c86193439c4887a256187489b47b98c32184c8ce47b78952419a3d3c70f127d1e963d2893b09e6251a3d2c4e709de25023b3c61d1c361d9a3c2c5f112611d9e30e86110c2e38748ce44278a3a109a396c46d0cae00bc920925f0dc90cce19a83328e0718d431f86d48df7049452146f180da159a372c05508da021a301c0570c051b76375923f0f4e499a337c6f51725197632c86a08c0700b40d4825f011115be0508d3e8a6b1c84455452b878a1af42e8875e89ff1974913447da0fa118483844738d3e1a6456b444f89e613bc664443b821e492a19ed265148906460c888d48527211c304423b8982199c21a85350a561d8c76a86150a11038e2ee91b8818708ec0718eab067a14141498f890476373406d81bf060a39ac9a0867301860ae423e846f1aa23a648c8936b0056099402d8ebb0112194c968888926721a8434486ef1d790cf611d8ea51d950a4e11d80db0ce216cc3a885c105263c7c29e93350eee3b2a149c23b1cd64dbc11dc23b01b611ec301423b81b6038c3a893550ade378431740e381b6138c11d80e308fe4d52071c0db01c6005475d423b81b60a4c071823b002a3a7211dc33d09c6036c9aa856f08e208ec317433d8526038c06d867108261d542e283b50b7616cc10a80151d3a39bc38193688527038c06d934124e600546aa8d8105260cf476793911b1d0cf6737868926d10a4e07180db002a4d0402784dd1da60a4c767868924290a4e06d801501c619c478f8dd124e6360422781ab1c15)) (q (ReplayFast.packedGroup 6 0x10564eb80170c7619340f38d331a5910162e88a4286630eec1b283f886470ef48e94191929e192c4ad4111877e225a011c5ff02c9007695a88e70a06353200bc017127204444aa88f1082a104c00e893f1196480430b861123390076088895511e2005c010801d0ea2186c46e81db12361ee43088330803b005c31d811112aa008c478864d003a164c39285fb11e206442ed86170bbe367c47284ed06450076088895511e2005c0108779003a18442fe8d9f11ba18542768d4d064713944a0401d91e215e400e85d916fa4672088c0170c760084326860102220c8c6b8859505ce232447985ff0bca275c179891b0e4e0642173c0210efe0b9a088c021002e248c3c288cd04160dc4088840511bd044649a80211246180474b8781126e425c1df86f30dde0442202c6490c7619348df83d721523d842f580d3080a1b5482d9087264e1dca198c8f10042177430d862311ba17ec8548ff10ec1005e00b844911e23a5c01084150662120c3b387790ea21ee40808e0d1a761bcc4a344838662112428c88f101b61d9c24189488a330cc422488f10a0e15fc30d867e8663112428388f10afe161400b86490c76146436c833103b6177c7c58d4d233a1b5480785aa8a3323c401086130ef2008430d891b125d1126010877f12aa005c74b84150892425c83d8519211e12042ac90848a331bcc0849084802f14644aa8449002d1cc60108926889300846da4017882a104c24480210a32005c22c8e97082a104c3bf909720da41ec78c905f04ca00bc22445198a0e1462198c021066223722d5c0210bfa19fc46e89271a9a16aa36cc5b30b76188a011c0210ef100760108023003a07740ed819311ba231c06d88d511ee375a30ac0210c2a249233fc023003a064c842900d0906251447d4615919e081447d43318bfa188c2ef88f2802f00841c38389082a104c24384890a0e005c8c3859113ae23ca00bc4150826121c28382f30042255400e801711920cc470d8e1d1e32098c12e904316ee4142224c05b0cfe00844aa8413010e1e5c3ca91cf247e11242a085910c2a36d483646158a2a481a2acc4d5128d0cc622c80211d2e105420988c9212e41b483d8f190cfe00bc4f6925b210a137c0818fba85e71dfc010c2c7004109467048e86816b0f9405a41b986ee48320a9d04f212a0a747dc40fb82be06e2010c02111e502d61bb8cd280430bcc0108107237d008607d89550662076c05a82f309c60944324863b0046007400b8021202a040c08482c5020e156411882190e6249ec91881530b2223b46b089071dae1004992433185e6179408391c085b30cc41db412384ca098479240b5803a008c00b8021058a1cc417981090c7608c412889110046193476b80b506f60df416c81228ab303ec28445198826105424342f385e6405447944839d2e105483d84d5212d105e6de860885e703ec4aa82f31262192431d86d5082e0bcc20a913b0826449c22e863b0046007400b8021058a1cc41188d951209105e179891d080a007400b8d75013a352c46c869d11dd1016489892b0d7e24d2179c63b002e0bcc202823100091016324863b0daa0bcc20b84050906105420984870c9218ec36a82f31d2e156420585192216098447f8275020a3e622acc4830dde1466241891704ea104c20a848705e6102c0828f9104c2242a241c4130c9218ec36a82f3082a00a420b848304a214648a98765233a102c88487490ab2018a20bc2f301f61ddc20b45198e96102c8844405802e104c010900f22ae037430a84051f35105e324863b0daa2432179c0fb0f4a2552128c0fb12aa0bcc2d987510c9218ec36991a304a10bce17983231272042491842f3882e040c179441785e6105c20a935e882f0bcc20b93431b6d105e4a58e9709be0bcc9a18ee285e71d44324863b0b66104c20b82f30da6131a202c27512290bce07d895504a319243a8863b0db216cc6c0891d1d5d03ee74b86490c76105447880fb0eea1864309861d058e1b4c522891d0052467474e8ecf111e3aba07dc2c701f617742ec863b0c9a1c9474b841511e2177c2ed8649002e104c01086d901ba24746d8914b1f4245bc89a917309aa129c3d389488247100420282c51af103ee17985fb04a2248401181230c3600740cd86430c9a1ce416280fa84a323c4128812301c60f2c00e8017218a0f942068377207a1614866809d1b310e9e230846d1e790bce311825182461d444788611233a141c8668109082a104c28c412391e2048c30881910c761934392858504a2105400e801708261414494809d24aa14648ce412384a2048c324863b0046007431185fb0bfa064c17986d1058e24741d3902e85e7192431d84170826291426480d50da5094647886430c7619342c085870b161ce439281910c22234c866412387920ff422181db0c9218ec0108f8b202a0b1436a821911d6041c31185bb0bf6048c1f283b720360bcc488895912b624641b4891e824718ec80a8f8b0c921b54475891d0c8619343a1892100c503ee00e864304a2008407d8e97082a45dc8a690311fae048c87c4d99882636625acc5d50a1604947ef419183222d62469c4131b3e36140e487448b57250c4a9894f11a623f44ad894b0e9e16aa49dc943127213944a54887883a221a498cdc1127613c44984dc189ce13ac4954dbd8be2252a6dac8d30416) (q (ReplayFast.packedGroup 6 0x12ec2e381bf009e03ac0d3d34d05a248140b6c075021503ae0618f0d04ca097482a904701d62dda04fc09f04260ae424a84b90976171c24d832504e618a40df91e90a620b44902805300de01a40b6906f1ed641cc7f190031f66028432986f50062043c05d87a10f52003444986310d8905b62088213093609cc12d81a708c205b20d3cfb51eda3f9480280a10062043c45c416d8936030c0b68fb113760ac4374416d89ae0cb4418884f0d3613ea04fc2b9092a12e425d8629037e027c8f482d1240a01bc0368069208e41248268f671f5e118437a84d7065a497427e409f8572124c31481bf0ce2027c43d8f1f10ed027e00b821526c6486438d864f24d21a2443e408d813e02340b681a706424d0c1a3934d068e0ea41d7834523ee0ed4228844f1d6a119c747444f889e119c546444f88a228b21dac34707520ebc1a291f726750eb6298920a868f0ebc69b934925be010c1d492cf068a4cec3a987510eee1cec39e86350f7a493a190c08d0aee069e86681a7013e02340b692e306424d0c69b432187520ebc036828323d20eb20d3c09f02da4b8c10b83b30b8a0ebc2e082ab26860c84036810526ba433405881a726910c8669b90cc834f005c8f48043034d0b8e28582e18baa3f7a14ac043086d0a0e1418349049108ee0168057011105b60b6808d04761d4c2dd85c1113e4ce211dd2e302db023404f83470aba16ac2278e4f1cd60b8c6a880c3076617141da83a10b7616cc1d785c108d638dc7608e850cda21ec11d816d0622373475d82950f5a0b8413a8b5685c7354406183af07421c1c189834708ca38dc74c802d05c6364c19087d50cc21bac4c08de88b57027c3a88777011a0d1c5c98751172a1d542dd85b30c3e14145c586bb1d761b443338e748aef2e5c1a3c0c30aee0d1c71245778186098412d8e208abb023406183a10b661d441d785c10aba15dc98e831126721ca494f853a8aef15dc1a380c30eaa1d447358e4f1bd226043f191cf23fe1eac6e6887b1d0a00ec1138273115e3aec1a68f968aef030c71b455d811a39d21a3c26104ae3902171ce6b05c63b02190c3af07520d1c7358e4f06423b0a2acc5590aba2f2435d8bd08abb1b0435e8c688ab331ac5e986bf18ed0c8612983208a8f2ccc1e28ae08a0301b49ae445b80b2238a229c2ab0c5911463a987510cda4d82227cd5108da3aaa046c08d013d112e33c865c86871c4c11243279a12310436f8d1c85bf4e24610409f9d960d0c754844f1ac6027c2308452813f113c6b1809f064e1a1c72d844b06863aa480b86891dc60b7c0808db6864f0c9c6b1844f88960d0c22d8ea8864f112c04f81c9064e0d0c7548101021247a46db8eb726921142193ceeb06863aa42dd83a9075e17046f885770a92113c72d834f064e2dea227c3431d5201b45c8809d08ba010c749444b86863aa40618e3d04c6358c08492d91d6d0d0e0618e3d0896095c1a1444b8a023b2c2258eeb219a113c75b846d1ac64b7c9c6444f9d9614040618e3d0cb2113c6ea85590fb220042258eeb24ea3b8c2ae84c30a8e361a2aec1f32719151e0618e3d0cb2126c2608edd04ea212a227c0c31c7a19642808ecb0a8e14c4334878d1dba126c2278d8704ea088c3ec8801109649d4771444f8a023b2c298878d0a8e18d486684c31d6e11b42274559818638f401b87530ea2089425182db253a3ba2280d0cd1d2611ac2338d6308a7042475b444f88a6358a225d3831d950d0e9718e5a813f027c73c80c30ea60e843a883af0e964d3c7658ee90e763f5431a844e813f140404f8ea9114a4d3c2ae8eca813f10fc2808e79018638f404f8d6304be00b43a985bb07520ebc2e084650cb20d0c6f883490c061e5c8ff889f089608921a1c50106864d3a280c31d1cf2030c71e809f1ac6097c01683a9075e396c1a383450cc23aa432f87e323fe3b2c22586590449116e2328b96889f4a8429983108897030c71e875105b60b8c1708ee90d463752224c69325dd027e08480c3089e39a49a780171d6e1d543a9809f1cb6085c0828a970d22193c6c384491dc619a433a86f3021a3a4a04fcecb018638f432c809f1d52112c7718689202d113e75b84611d523b2c04f934e88933b7475b80c31c7a0ecc2e283a10b6613346c38295095209d45f4411d823204741cc83fc88330d944a840218042297213cc21f04f1105e00b80c50fc1105600b80cb1f89104e209899306ce263a209c36b06e22db2179c6fb14710b9e0179279010d064600992c081b7126c27884e7089e3352010ca1b0412294a00ec3bb1f99005e2d589550ab21cc400b84130832036c00e895b11e617446b981912392105a00ec0db002e104c20c801d1ae623ca00ec8f301b616ac4aa801d0e62008447e83dd0ab2005c86b891f0776105c1b38d6681b724e42d5855905cd0086479841511e6005c01090d701b640f417987608043005c06d8d5b0042156400b86430c76193439c877b0e4a427484d89210a020b3c1bc8d2a81b7156422480db0c36116c49b45598ab216ae22490cd11e6105400b90d9207a23c4209894f123e351438989431276221a2acc73112aa082447e80171ab6254c47984151a8a4ad46de87a50c0e21bc45b879d11e610543988017129e064428590d72152247c09087131a85112622480168a3303e48b8448390aa20ea224c58b11e1) (ReplayFast.packedGroup 6 0x3fb42518223213212840314031824e018c01882750177041c7ba4031824e018c12b8fed006e08dc8468e151c3221ac3ea87d90dd6200411e8297006242540a986c5105a126c31a843880631a2c37392bd0c6e155c294400da11a3fb470a8e19009e19c435682311eea09cc018833708b218a415c852d0936137478b825d08ca41e4006829109f63ee49a680a1201634c410780ba89bb11640e4809d021201bc841846120f10cde027808300c6423419b825d1e2e11fc08081c9013a04247dc806f210641e437a84d719a90cde02786710462385411987b90802020c03184dd213242347f683371e2e11fc084866f21050cde32a909d066e022c96888890d421bd4841861d25090cde0ce81a1070e0cdc80546b98cf619d482786b9212922e60809083065a3ee244fd2e3209d2266084908290cb21fc84e482d88de0c6a225c46508951c3697190788e13234484a41bd88c606f2370c1032105107e2519098813f027c07e8f74813f037c7098e1702023c5c02c846d257e027a0f4d2df02571d2c84c400ba106093c84a4007800e3fb400590991a4a20b418582f920ba459c01cc2651e2d002e01c86750cae103c38787090e221d2c432908d20ba084c005904f02564e0480581a103d23c5a003cf890c0a4264181874b20b9000625286a50de619d42338657081e13543708001069a349c20f882f000e00e4820870d1fda3e2484c46e189aa1a943708820909b2a5c84a905d04c24104020803d00c6423423f848120d6420c252874b21323e24426830b05f23fb48b3803904e60d348e586c4912701b402087a8911f003c8f9488787ae4b722adc1fd03f616b42ad452988724cfc25f84b70a52172243ec5c9052218442c7487788d2022a43ac013001e065a427c0410c551d7e1e292490ebd212e4af8a19040a28ea424c3670f4120c6277860c8d1315f4344441987761062134c0c304d1109e01c84268d8b194c425453588ce24f227ec6c509f906e61f281b8897b0f4429a432d88c20cb2137c3a504dd02ae25e80aa849f11dc127407180e236ba076c05901d91fe63488d9a81d30f2c074444f879e113a3f0c20924791f7e1048de286530d8419447b9818626ea3d6c20910e907be12f81ee8f53030c5bb47a793ae4aba1d9c0c31b1109be1d9826e8f4b17445da438d87b616642ce84e10ff221241c68d6c8f43359c30445ab8b5621b23cdc8391a91144e28987f48f0b243c34d895680bb135c02e47838a0a1b623b9c5fd03fd1d9e1028dce8eb3175438787588ecb174410483bf06ce34f440f4755a3923c72368c6d1072246ea3a4c2cd23751d0e2f992288e7717447134731916e431a393c5f30e4b1744304471b8bd634ba38bc3c5266106b628392ac8333066479a81ad1df906660cc81ab1ff51bee10f90e08db3176c76c46d199be465419846038bee058430146c583b61d441eb91a48d57371c1c546a389d23b6a344c7210fbd06be30081af0f3627d20d7c4ef09e627ba0d1c1a31e0240840d78fda8347068c77d81a91ff1068e0d181a11e650b661f485fd00e24c844f581dd0ea20f2c4758775081a02b416c468782d20d6439a83e1231d19fe96281f48c87006400786428cc311048a1465f8e9e17543c1465b895e16a429044b98bfa12e2327c16104fd19361f780f903f519262e7820907ba1b0430a46438bfa0a6407a81fc8c370f242ef83970c360ff231dc20100e209aa318c5ef097518b638985228c374c8400b89ea8c2b0efc7df83fa8c0708141ee85d99f1a07d22e0c20512a116ae8c087b08aef302c3d8433b8a0e189204cc33b1b19024e04c80930049005e0538045002d1576100855b87324a2a14dc32505360ada27ec5dd0bfa0f5c1fe8397236638cc0ff80a7002d08ee0d0823a89f701d48f944d3877e49da25dc5cd0c11106610284188973176c2828622893305cc0be841688fb1a341568333049505ae0248acb087a19b43b940ab8d5602ac24c4017802e05aa228c0171b75113e00b92d4876b005c959421b802e086a1d7c0171b510e1600b8716868f005c6dc4321802e376a168c017207d0a6600b855a84df005c137426b802e226210ac017235d050600b8140837f005c8c54147802e051a0d3c01704d505b600b864e804b005c01240eb8cf6016412f802d01d6499c0b68361011105b632c84d30f2d03ae02c865904be00b43f187e923fe4b44112836b0111027e02c80ed08b50176230908b0659003615c8495097212ec2dc849b064a09cc31481bf01d614bc298809f02da47a4168920500a601b40378069208e3dac83990771fc6400c0fe8fb30426196c018810f014202ec3d087a900ba003444982990c62242447a8da50d8905b6075809f057212dc25c816d20de41cc786846d0cdd05b631482b9092a12dc25d81a7037d03ae19082b9092a18a40df80eb026e481483882b9096e12ec0b640eb802e0c8431482b9096e124c25c84bb0b8e16fc02781bf0ce2030c10a9363060a1c6c8c6864f01d609a43458e5d1a9d03ae786847d01d63f9c4ca4321802e0ae424a8629037e013c10a8321013a009416887db06ea41c2190c06f20e1027e15c8495096e12e425d85bf093618a41928273037e14bc298832123d20b44902806f00d241bc7b5907320ee3f8c7d9865b0062028405d87a911260e1404f9074864318a415c8495096e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42fc01b80630dea1bbc005403784ae027c83c806f017603b484c87e3046e04047dc805f10ca00da076c00d20d608a4846935d1fd902ee04f9079001a41ac01d82570cae473c8ff814d0c7a21ac112849b04e602ec44186eb01da018c381810f21061ecc045410f846e093c18d8fb900be00da076c00d20d600ec8e7834d113102ee16d82730a2a126c33d800d20d642fc35f80ba81d70034835803b04ae19ec32b882f106a473c8ff8889029a18f44358225217e126c28a82730d7e0b6c05dc71300c60bd484c40a5821222e204fc899001a41ac08281011eea3ee43d992f30659022e0828f7480ff13dc84a406981fa3ee2029c063009f13fc05d4037a09e42540a98cd080672a5c84a403182023ee2006c031001a3c5c23f908c801b00c40278053006e413c019803100fe0034841848b011614c4317904080a700dc827803320f200c422c800d085601a4841808b2082014c78f807300ee41747dc900b065a495c46b408b806e413c01990790cf2098c01681bd1f7201cc0294069809e00c201bc031006e013e23d908c806f00c4027842b00d2003401b8f1f208100de841804f006e4b44444825d0cf600c422c807f0cba027c37a8063098a042a027c25d00620034846853108e211ec31790792106013c82040378062116401b845b208100de0348037001901a612e803108b2003482e80eb2082022c0348f75051208d4095408b801a1e5437589810e96402c84c8115080e08d48be827080d3016422c8700806701ec0194053801a013470a805304ca098c82e87a92081014e02988c32129014e0199079211a016c018800d0a6211ec84188b31b1e194c7ba8acb00c500ce01884591c2a11bc84188c3212a19d437982692082098c016865d11124b4437286331f7100c6006887b21321d2c0068031208218a4298908c806341740198f1700a6413c01884650e1900c6029904f042e00c4006887b21320134034908d0a621e3499f8fc7171e18d431b85970bb61c3c3898b95076a2dba029c00d00a601a60e3908c80a7423403480331e2e00340268e151c3214c43c6933f0c6a014c232846d20f2420c2a8845480a7003402685311f8e018c3c680331e2e016433d80311c2a38644ca808b00a6130c25b84bf02323dd443e822320f21f5436e81152015022e78b80590cf600b4018800d10f6426432a90830dea3de2034c00d009a006c8468531075a1e340a782ff0c89014e0268531075a1e340a782ff098612fc945404f8cf600b419b4033842200c4006804d0de21f4c2b381c3209e402c029806900de3ee483c8411021204148418f7508c20cb426b80a100662654417815b207500c6006803120ba00dc820826304ae3c5c378904e806f19c478f4031801a0134132826104b63c5c820904f109e19c4314814304650036846800d20ba00dc018826504c2096c78b9041209e010c96f884f0ce218a41188233050e0b0c4558d8c8063003482e812b006e00c483c800d20ba42347f692df0a5e3c5c31484651b7e059c8204037806241e401b800d20ba42347f6845908fe11ec78b908304ca016c6df87970f2a4b448ff923f11121eac861874b2082135484c909d212a14bc027865300c60a2c42e404f8d4221fc37a80628063003482e908d08e200c482086290a5e04aa018d08d001a417401881e91e2d00c601b800d20ba013c827803101d5013e846847125c500de006905d211a3fb470a86790cf619d483c904f212a11c41348a3f114a2a5c15690412016150478b84250f56015c0d0810f063a05ba006c00d005719e435c9078801b42347f68e151c32003482781271e2e00dc0159041009e19c456782690f5208c483c807300ee0a042328fb9201611f40d08708806f4234006904f024e3c5c32c826301163dd410788c3212a029401b847108f641e4841805b1165029684681271e2e098c7f680ed08da1eec84191ff0986128c0f99098806f0034827908d024e3c5c10788c3212a098c0458f75088e018c35286ef0cb23fb401b82111206197444291ff246a128c11286f921320b6c33680a4841f098c7f68037211a01cc03d80771f7241e48058465037a08ec841879708f647fc97c841e824f010c23f81c90c55022e006904f211a3fb4045909925be3c5c093843904760d048058fb91c8a114a093cfed01da11b43dd908323fe049a045c00d209e42347f684a30faa4cb4045820f01db1164232907927024d2c45291f52015022e7f684a30fba4b44108800d209e0ae478b823b01164274805819d08164c42006cfed042600348208257047a0ae478b84a101da01247ba8213001a410412b823d05723c5c02c8701087342342978fed006e1e5c8ff886b044609cc031885d213903b6109800d2082095c11e82b91e2e01647f68037211a384c70b84391eea10ec84c866d0a5e4cfc238847b20f2420c6c781bd01da1c0221dc25708763fb221cc213001a410412b823d05723c5c7f684390943426421dc4a30fba4b4422d443984ae3fb401b908d0cda14bc21e933f098611c48419079066f027c0de8fb885733fb401b908d008611fc96f8101039247a404e8105120642647dc900b00a63dd425180a1087508f60069041211a00c4107cf1700861372018c45904ae08dc846805908ca11b483c90830062003c024920f1eea049c3ea86eb047a040c0a94127a11a) (ReplayFast.packedGroup 6 0x1caa034c3cf0c89018635e806080cb13bc36f80e7071a1f82030c4ef0ba2226a02fcdb31ed1016e7a18d8508d63d3a02bcda71b661eda029ce4921da42d412a8f3a809f095c8284047a1ea437412a8f50808317447178cde807322ec46087ff103a3fda01bc39107ed00ce1b38cc88063174430a402b82824792006d34b0d6d002e2bf92b6800f43c43b190f480030034835800108d63c5c23388988003003483580071e2e00bc0199083005641740008797239e053497687b30936018c7ba909d051e1b5c3b1812a80030034003800b00661234243908320d63c5c01780010dca3ee403a803700b2413c34980308057002c00680070066121c8358f17005e00040378f7f000e3c5c005800d0066121c037802b210641ac00090bf0de61bd484a8063213a102c01b87970f2a47fc37580b700820b2201bc00d000e41ac78b802f0002021a019c00d20d6001c78b802f000200dc83c805b010e00dc83c8679001a001c271906b1e2e00bc0008e131c2e1e5c3ca92d1239e48fc4449207029a00cc91b90bf0ba6124428585f510c2227408181071f723dd43f384ff0ded00de0058475211900ce33c80e08063015c8ee855f2015001e000800d20d6001c031810921061bd401b867b0cea00cc8274007913200f48208007212a2a5c82780eb0016423423c9079065a49c47dc4007801a41ac00086570cea001c3508883247e00c48418037821a022a018c00b08ee00c483c40078072002a000c00b0002018c0039095006e3c5c02380398de6420c240908c806f00e48278e151c320994131905d006e4102023c00100c600e4827800b000e4254006906b008e4104130905d211a11e424090792106041426a8f75152a01844108fb9247e0aac861809900ca402a023c00100bd001e003904f0073097412b8f17007a4102003ce151c3200e401b8a972082098c78b40018016003483586570002413c12e825704b63c5c820905d211a486423c84810202426483c90831f721bd4252832d00c220bc7ba91cf05124ac421383031fd90006005800d20d6001c82082631e2e423454b84790902425483c80012105001e0058039001a41ac32b8e15009e230c84a86750dde1a9444987a91e2e011c7ba84ff095620844128827105248fc400889126461b0c139800720f202240704039a0ba213401c404f801a41ac70a8e190032003c039806d00f63ee478b907904ca4174567804f05120a047ba847d00fe13fa027cacf045a08c417886350c6e471c1258219066500de335828b010608bc008800f05fa0bc436d91c70c7e086419982488017014c84e800b1e2e0034835802f006e473c0a69083094e3dd41a68063014a027c32b804f212a19d4350888925a21b94034404f801a41ac0058f17005e00dc8e79083069a018c04f804f20f2481c32b8e151c32039443f8fb9213201543a58b650e1e1c4c82e8fed19c2317c015876906063de464c8f04813f0034835800b1e2e00bc01b91cf029a126c90391ff0cae1a6c0299083094e1bcc1a68f75212a018c84e828f0d5221fc36a90990cd61c4c112904080a742340058f17006e0034835802f239e053424d809e809f0034835800b1e2e00bc01b91cf029a126c90385150cf2013c827825d211a014c85f80bb013e420a05dc02f09d2496a04fd1fd2139014e33c805b1106222491f92d1246e132c2a0819d0b25013e006906b00163c5c0178037239e053424d92070a2a014c82e874b2132427404f806325da013c841409f8ec615d2029c00b1e2e016c006906b005e00dc8e7814d0cae014c84a809f210622cc253834d0175027e02990950cf20034835800b1e2e00bc01b91cf029a126c903851523fe027c0838f75016e1c0c08186d710123ee48df900b0ade266c14b81a1049a0b247f6801b001e102c2009332816f00348358273051641041318226813f00348358037239e018c37786a509fe3dd40058f17001a41ac01b91cf240e195c2078b931266098c91a90410e1646d484c405380163c5c02d800d20d600bc01b91cf029a126c90391ff0d1a02dc46182ad04963ee4007832f066a027c86188370f3e03b48418053001a41ac01786571c2a386435480830ed6410484c8263068503b6006906b005e129c1a686e501773dd403180a584c6028c820409f801a41ac26b840300a6420a01bc00b1e2e00348358e151c321f8c417803704ca0974131869720ba413c82092e320f2038404490951186010400c800f1f562b3c222833281131f9c26a86e11f7100de01b908c80df016402b904f2702402a01bc797001a41ac0058f17005e427401b819d0112016402b805b209e402c224907880830a5c15682bb209d00de4428797001a41ac32b80370d4219e433a90790082425201bc797001a41ac0058f17005e00dc83c8041212a1bcc841861d0b2a157c8058057010d0106006906b00163c5c01780e5057a3ee201bc797001a41ac0058f17005e016c04340318fce00c2005c03720f2002c827800d20d62a5c0828101021242547ba8fb921061bcc0304037913e002e0059041008200dc12d905d013e41e4037809d0392423204fc00d20d6002c820803d00c604147ba84ff104248fc05240378016410401b805f807a018a01bc00d20d619ec32b80370d4222148e784ff011500de37a8898801719ec006906b04ae027c83c80bb110a)) (q (ReplayFast.packedGroup 6 0x2c7c300801f152504764f3811d1952081c0c581f1163a2c542f8886915be0f4c9178335962e130c58d418ba49a32c45498cc70be2181c434886f17ce22dc37e80d10a5216c416e8e7106060bfc0c54145879e05140f1411d93ce081c58f8a93015717fc3a8900f0bd646fc8d980ab023a0cd200fc5ff03b61dec3a085eb07ae46fc85491b3066a04cc313811d003e02ac146468b881e26ca344cc010d76300a33dccfd0a5633fa33ac40f13f119c62078a008a2308041d285110ab9117689e845d2251063685d818c84070f946af418d831a3a0c101466f8be23b6a16bc3e505ad19a62d686ec8407063471582028caf0d841b58b6a8427173455c42118cae084c1084287850e3cec12e90ec815f0fa42ff81dd03fe053c05785548ccb3f9c788465da0ae3c3c12c9048822f077c08b46598ba2173c4fb465784263ca2063c025018e02c232ac7bf1d99194e073855a8b5716ac1ff46438bc61a2231ecd6910f118ee347848a8c730f6458845978b2e41f20a3c5e7028d18ce66f91c907fd18be2e88a908ae31734544456d8ae215b40bf823e8c57461c1c1822d20bd186e837845d08ca418c0218f0e8c2b17cc30445758aea11742358f0c8aeb41842328f0a8adf0f748f34567853a412a2adc5f31615155e116838320ad0a361468886845b156c11685568ab708b41b883671391155e4ea836b189115469548c570e1e314a298c5311a7114ee2cb908e8a633eb46f6438f871e197a291c70f0a4514be0618e4c8a5b14d46bb91208317062c07081a701610d4e29089dd06a6274a294cc59218e331a292c3bf18f514861ad8365189913de27b8c72845f049411745118b6202c200fc01f0a221fd2287c81d09a5131643c881d23cd035e0bf84c4818f031c06b44d78b9a135a27fc5d10b9e33fa27bcc8d1a0a128468744dd8b9a173c59644d78b9e33ca26ac715165908a61a987150451132e2789220898b05d401244c389e6173c38786bb248622ec45e88bf10aa20f442386070b46168425990911a85121622684848127160c012809321b512fe2f884e7244112de2f884e7008112be42092208947168417044a186ae1d2224cc5cd0b9e33b206bc0d7004904d6287813489071c4c0928d4289031b7c952447f8efe421223ec879103a476a23bc6df0d4511be31c883288ab10b415b445387a64822228c5d10c164724800444f8f861ec2143c2651e590a061408287076d11261e28406888b1aec35e8bee887b0f6464842d78ea60b5a21dc11f004910e61ee8b4c80af015c6d3442b8d621e347164045879e0112213c3db188101861e28060883f0f0c99844178be23422208c411208510561ad8d968823102c81a40338e2200ca0bcc2cf02f1092685d824900ee146a053c0b5252e06e2022c5df072e0ff402283ed0116029c71942d98bf21b7c07387b10f921a8a138c591211d09462fe83e907961dd416c825104e1103e1b892e6880f276c8e484ba88070f6c91243f589de4caa1dac3e309de039c99443ad90da1c9209ac13521bd0ea63ba8ebe873f10b424641d18b12074200bc3e90bfe005c476438d821a07ea101c5ff01c2080a1c2c3bb07e90d3635e875e8637079c871839b0732032c060831a853334a406985e901b204b414c434782761f6c858815b02fe023c0e6407f80fe45b409c812d05fd0d0e2ff850d0bca076c0fe82010aba03841d4937e86830f4c7ac407f82f645848b6807f07460e6407a83fd1f0e056a19ac5ff05fe07f419a855c852302ac14843378bfe23b41f491bf2152005e00b81fe866b030407043338be20e7a197d1fb20010b76288818502660b72196c4ef0c0d0c860b9817d02b50c6e6f782ff01da07ea181c2ff0ab50a66945839905fe07ec2ae8177053203b217fc0f501e20092178c81d1f510b4615e83ed0bca07ec10081830b72056c02f82b4857b03d48aa42b98ba21d5440f42b5814a208a14cc5b900bd09ae07a826a82db0f241f4816c82d70f5c2f5816b0e360134203843d0cd2221a147c23906550a2e2829288851312bc241852084e317743ba862084d703c40528d2884d302ec01284310a75095e39082b484ab1c54929424f877e13a4127425390be206a127c6df111901ce39e8072849b17f42ef86228497177c30f423d813607320e8c09b03a108ee1e3926e846f14942cd8526846b465c3908da084670d9c368422f99be0b8445f85a1108e12ea116c35d06c20d644e54229877e35f4713405f82b62644058405780ae017a113c12d02b5022e2fe810d03fd00ee01d808a844717cc5a3411d83b604742e44217820a085613680b08427084c79a82552165084e12982591e410846853825f21c9083e1e9928a83e70e8c8d341e99ec24354381900e839329c44b38125153100ae3c2802a802f1e1400b41bf8f0a190a049c785012505be3c2849882db1e1431d41678f0a186a0adc7850829054e3c28416829f1e14228414d8f0a113a0a3c785076905063c292da82571e141c241198f0a0d1a087c785064104363c282d081db1e1414c40eb8f0a1fe2072c78504d503863c2821481771e140a040b78f0a06fa052c785028d027e3c2816c804b1e140124099840e4c6a045c63d0cca1e2a044d3190edd021e7e4878280ff078c0f283990b5a07fa03dc5d10be213ac4fe40738e6a0002037cf2304c6095c795406d87a2) (ReplayFast.packedGroup 6 0x17fc0b69187066e173c0a284f70be2139c35986df1ade1a8a359cd231a2a12dc63c434380ae081c345801f06862d4c3458f6115da1afc8df80b309e61a94450866f167d1a962e78847102240e21a1c20716a613cc5aa86a515da0d0c36f8b3e8d4b2d545a983c9245e130c5a3468da1521d441e481db07ca08ec08b83d48d17015c00f8977040e28cc47680df15662b142f886df0d461e444398ab309ce17c42e786068b330ccc59f44e189ce2cfa26fc6bf12010b7e3608d228363139c2798aae830f17c4224405780ae30b402b801f030e33f40d888ed01be16642ce8ceb09de1b7c270879110e618320d8c5990b3a33ac27786df0aee2cd20c3c05719d6061c2778cfc830f007c02b8187036233ac4768cfd0dd21b7c08190808363015c59a418787c61a2c67540e1966213bc59540578d1a015a057cb5520022bb202bc1b1030e02bc00f82c70dae1a9416f83e90bfe23b407881ff020603f40708057009a49ea16fc2c70c020b7a23acb5120022ba216fc777211e421484984750dd2040c16f907b212e3eec26f8b3a8d4b06c4057801f0c021ddc36d8a328763311c8008bc0836306c42e785f30c1621bc45b80af003e0b1c1d886a520022edc04c89a28763007c1f280af058e1b5c0d885cf0be6182c43788b70c021ddc53686e90792103484983770ab20ec48638c42836317cc2e7860b10da46043d8886f116e02bc00f82c70362173c36890010d6506c62f985cf0c1621b48c087b10c020f940d886dd878e0ddc72841b190de22dc0d846d1991602644ff46b397b202644d446a5938a026460741b198e6431c6874187830e02bc0d845679f6e159c844422b8e46052c115461b8d660862255c9af2002284a16fc6bb0d7e2baa0c3c6010a124212057c18701b6183443691810dd218042848751003e12ac2f180af0dc2420434c82de8b2f2acc3d88a32815f1ba41f485ff11da07fc83e80af2102157c30d82de8957036c3008596830f1a3400f81870db612ac8424187830e1a94255c6e50dd2041c8df86dd2112368c7b9847b095641a2352c1870da2007a32ec6a30dbe271a0c7c5f10cc9061e00f865d0c1a21b433e86a50dca102c374908120ae1b748df81051e1e06a4802818f030e056a372c60d10da4604370cc4516a61ec468646dd94da1b7c55946a58b9e1834436867d23021ba435290810dc21b92352c6a50dba1ec45a946e59822026457d46e18dbe2cfc04c8c8c8dbb2bdc04c8c0c8cfb46044e38a010f62263232ec01f0dd211641f485ff210223b40ff918701e2038401380971e1e197483e85410ac2157c000906f0cfa496232ed0bb0816197236dd0850da3040c47646ad99fe1ab459a468f966213d4590466f89d21a3a063c1a7018d01961048064846b0f4411a46658b9e359232bc4e70cdd06660cc86648a5f0dcc32b4309861214ba1fac5f107e9103e105840e84770f9411d408b87da022a225c26308951b1610387268c730f7431c467f87ba19fa361c209265d1ae61b091d68c9f081c32746b787b60f7457846ab87b60f7457d465387b60f7457b40ab87b2324a00fc653003e02ac355820b0412260a356c5f308091aa62e886a88d5702ac67585f10156194c35686b7185a0dc407386aa8d6f02ac4fc46ad8156007c59a46a9877e1e82352cb3b01323222350c5cf2445155e1de9222803f194c055801f041627e200fc01f0156194c300877b0aae33ac350926d0d2e17c491146a1877e2a9a00fc0ab003e2aa234bc3db185902ae055868d89e6139c686468b81ce47e2329c653195119c61e880b70edd194e05584e709e632b22f2ca8f09de2a1a07fc6bb23bd02ae34680ff015619c207fc5e501fe02ac20740ff81fe173c4fc40ff93ce03fc4c687e101ce2802018c6bb006118ae63f900117ad08a61f1865281ff18ac34680ab01fe30b41ed89f904521a2c67442298be208a434b860b0ba233fa34bc879103a1a4c5f942298be208a4305832f90f220746ab8b9e845349b4917911881ff18ac34680ab0d2e08a407f8c350be2311c2288bc081ff0f6c0a2832f230e03fa292c3bd1c5108a6055868d0c561a5c2e7922f028a461c97e832f04524c2c1988c050a3a301a114c9c5137e26d411489b6865f461c0a285cf065e13dc2e785f11aca0d4c43c881d066214941fc469794da1a5c1ed868b158d1a5e50083db0b9e17c49758a168d170efc33ac371261918ae346862b015619d2315c0ab0d1a18ac338c40f138d18ae3158f610d1a02ac33885cf0be2359443c881d0d161a4e1ed8fa88c571a34055840f12ed155e0a2862a81ff03fc2ab468f8dbe1572346cc1d0bcb1ba4300877f0156425c65886df1989157635f86f6865f17fc50b832f05ba03d407880e5056a0e6406580e103fd0cbe0a2918706a60cbc4ee89d3141226cc38a82cd07a603448168f82845b47b466f411d877a491a055c11d0412082c4c6811d041615743009187003e051411683830ef6444407f85e5015503fe2ff850d05ba351c07a80ff05691796394911d0e221c3c4e740ab8e5218044e88a070e261e0488e401f8c02007c055455d823a14a61058976865f0efc19745118c96472425f4343878a223216ec5e50bfe0d0c065855c828b17fc16e81450196030417f80e103f905162ff82dd028a0c0c07082ff0a21062e4f38207163d047608e89e7040e))) (q (q (ReplayFast.packedGroup 6 0x2c421b6c5ef0416182443c881d25fa0ec41ad836c87632f7c3498c1086db17bc105860910e21efc3d083bd077e2f7c60181631ebd083e6488bff06b60ef41d88417041d0a7e14f836d0a42082c2e783b10bde1e8430483d90c7221c43df864d191a05642738f5f0d150ec6105843d19220fe4409881b2302211c3eb8b4d02ca34242f68664853f0db4290820b0b9e4bf414f85ef0f410db61de83bb17a90a7e97e820b19222ffc63a8c41059a0ef4107838504ce1692119c5cf0466120c1e9820b01a20a7c2f7864f0c1221c443c87bf103a0ec473881e3024204cc1818159036645ec1b68b7e8763082c8bd8b10853f03441e9820b19221c2c1ad8f611a3e39c40f1851d024204cc40b8655060508ce24185210416173c11985ef0f420efc1dd8f6118f508ce1058c751ec248bc68f82331a21069e1c7810f0416173c00f81a7053e0ec437b8bff082e0f54213c0f902ca0af432685ad0b72060c02f814c87ab0ef410585cf0872488a1d8c1a70416173c1ea85ef0c1221b44378879230222dc40e90a50b660af41d885eb237e03040a643b184160ec4349871d18050f5610585cf17fe109c20b8556853f007c087838f034e082c2e784510bde1824436887923022074852820b0d4213dc07c864d05a2060c1ea838b06da0a7a27bc20b09ee2c22350c20b0d4213dc60446a187b61a4c1988bd48b672bb43498afa88a3069c1058bff082e083c2d9843901f2193468482d10306139c1ea84511a3d16ce20b83bd04161a82107c3bd0416173c2139222834f082c2e7870d0bde182443688792302207485286b304161c9c06883d31ce2083c0f182bd0b6604cc0d387cc8e4f355c56d46b385861c342e785ef0416182443c881d10de22dc10586b306620f6c7b0922f188e08cc61d46b38b9e3d849178c7b18e603fc359470d8416034420b87270e1a31d46bf8d11097621e440e8d5717591c9e16184268e1b082c198881b108e1994684438f803e0e3c08746f78bde18f631e860889ef0d941c5448385864bf21c7cabf0b9e17bc105860910f220746ab8a4a853f2dd45d9841f1769086639a8b7e821f007c398810f230a32fc6628cb10b9e13cc303886f1072124410c8be70d7e21a469a91eb198d086645b8f61245e331c65c8d5d0a160e3a087c01f0e1a043c1638219058a17bc2e7829f09e6181c438878f10de20e44368845090646fc05984f70d7e34d42598c8d0b521ae60b187350a9913de5fa86b917bd0a7e2f785cf1926343460084e70666181c691886f10e246fc41c878f0e4d086616382c5053d043e16382bd058a13dc14f85ef021e0864241c5cf09e6181c439889d10de22dc1d884830cde21a4687448397ea1a2436f86f6821f17bc27b82c70b9e34346008d1509ce0ccc28586071a4621bc8df90a90f3a0304087848318f10a7e2e78d1d1a120c9c5ff84f30be20a7c2ae470d803e173c1638741058a4bd427985cf0e92181c43887bf10de22dc38690a902421d2c3aac69b15b51d2e10381610df206cc1b98b688e1b173c38680ae8e931a6c5d647419a3a0b143a04219a37e42a434680c104320a14087828c8e832d4c37c8c448e631cc454985ef0b9e2b14279860710e6227456282c5156629b43378733858e298a398c01f157d1c9e05986b99a6a1ad444387070d711c8e8d987228b1f163c8474723a52242a2386c6f90761150e2a1880c8e17324404c8b4c8e1317bc20b46f987c6193a00fc1f1003e27e2378c4f50c191bb62e893148db70f7459a46ad877a0eec5e4401f803e008c36d86ed03e21ab47b08bf3077a082c59a8cfd19d60f7437846ad8db6082c28b81f10d5919d610586748de713bc55046f189de19d2376c1f115511ab66548b3507ba1ab2375c73110dd1b9e97283fe8dcb1afc66141f183e217fc0b2801e8d1717c4332868b10f20f641ad8d7a8dc30efc99841f18dc207c44c646e18dc208240f8801f058a279a370c5170be607c400f89e7142a231443c881d11d20b0c4d946a387d649ba345cc9508a22f7a338c5f116791386279860c83e319c4105868b03e21384306468b8ce221e440e820b0f6919c628b81f1163d128607980f7004907c62e785f3040e18240f882070be621b48c09229192613cc20781f10a2e081c2f9886d230248a464041f18942007c0f886db05860fac0ed85170c021a2c1eb8671003e1b6c1618879103a173c351468b840e17cc1ee82c30b9e1a2a36dc5170db519c616790a30efe17ac80787030ce11b6e66286d18d362e22351c20707ba0cc42f9855717a91a2e91184050caf0ef460141f183e228ca191c8e9149d07c6191851703e10c8e161801e83e317cc0f885cf0c1221e440e8a9314c60dc41918a928a2f0b1400f44f78792484c313815a8943081c2f985cf0c110cde279886880c31b7c030429fa61e181a116c6bf028905b63888732828b13cc35287f32025015e1ef829e803f08b402b801f13f2081c5548b35066e05142ff918719fe31b40b68c87094233ca14fc239053d08b602b801f045a271c1038a6d15f60cdc0a285ff230e311c604816d1822128461d43439f7a145c921422d803e1a2c1a184f711da037c50a85ff02da282419b8a17028a28044e986df045a195a32ec26707c6124436f90ac89ef0d0c50a898d140213cc2f985cf01ce35bc32e4343803e1a2c1a188ed01be) (ReplayFast.packedGroup 6 0x1acc2f984bb10f220743c2475f8c1a21e440e8a650ebe1e164748a4c8ee32bdc2778af28ed723a45db475f881e25f23adc5d102211d6660b8c1b2466101a08fc11f16d21a6c622474b9372043c60947318c8246da08fc11f0a8b31e434d8b74849345f40334239955e1a6c52041878e621fda0bcca91150e294c0c38a8882af2ad41958ac2823f047c2a2811902ae1d2c46d837d049205e43748c91064e2eb41af823921d11d366848d1d17fe018468f474b82322a4a398c847107e45fc303417986fa236c1f481790492292c39e8a8506be08e46a0462b8c5631f22a2c11f0a8a1c3652586db8d362b122a2c545202a17a603381b48b8b27bc80089a88a8b279c03380691525145e36f8cb0802f145c2f48545002e4a2a229cd150d362ea21a0c5c51b39047e1a0811f18110d0608f83f10c021dfc22986db18e60d0453e80c7071d1b6e229811f0e190d761ae86da8e1b0a6453e4453823e114c639870d21aa29f2386c70d0416274a386c5f107b6101463d445380ce274a1a0c5f114fa31b463d80c709ce21a45ea40c786821bf4229812d0b62031a08fc11f0e1a0464536470d8dee01a453646b3937e30dc3598c2e8de730bc61b8c3907ea2ef224fc1b10de5051655a84ef1555047e1f88601028a04640ab877f158a2a1408f8abf0e7a1cd43748ab30dbe45da08fc119158a047c2c18699153d0f3667c8735190d055e1f6849e828b0f340ab81451ec21c9a0a2c1450799055e1e683f10c021dfc0ab870c8d2f139c30343cd8e620f3434b806713f225dc50b8a1513ae130c50446978e6245f44bb873122fa1a5a398c73100ce1d2a398c0690e621a5e10586968e9725dc4eb89f91402285c2888a088d2f1d041ed86968e8317c4559473192ea25844b5806112e5115628180f505fe054c22a472780ce25da0a2c70d00ce27e44d98977142a0ef435f91bf01660512386c3f10c02179c86a851d12ee298c56286b504161a4c559881909de1b7c8d5470b80ce285a0bdcd0f0dbe348a08cd1932162032c0608118823f047c09f811f02f602540e646f780ce271a36dc7350eb11b362f884ef08051ace277840e8d430ef4531463d8b9a18f234bc405158d1a363008595211d195e1df86568d1738bc07f467b877a26c233cc7110e9a229c4548845116e3982332c3e31f091976343880723ad193e871813d082109a62f0826887270f041c9864e88770f2490f41c3812a070c21d465584d60b72327c75b04ed18e61cd87868c07004c007819a837b19e40de425b8c06096c1328f2a8c073cdc12e90e68bdb3d047a54091812e024401245b3822a49aa2d2c50b270a3c222abc1cf0396026c2c641ff83a60c1c0e641fd80ee074a08fd16d0fb60bfa08cc0ed0b5e16b40ff81fd074603d417f8119023d153e8e6802485ab459c0e5413185aa04c47cf454d813616240ea438d87da0e32292c1890306054a291c01b001e4a8a20ac3d9040a1052241c4831a41148639090a08a3b0f4475644f78136140c085449f86f205e2241c69b175d114606f845083f3039c36f81f90f964a92228d2b903ed10f61b88602828f1b340a3443984ce1a4c71d91a087bf3c243b881f886070de41ef40c781a20bfc1818177018d105e09c81e488230c840e542f58efe0bd2147c73506be05a47848805051d0fe6047802487bf0b3c89943d581ce11da097c12f027e00921c7c5eb23263ff417ad00f05ea1d821abc5dd0eea188a197c3c512c10cae285852286530dbc1fb42d187b600ca15dc507243504761b3811c84f313a42fc865c84430f3c6a9813302b64a2a0daca150d3626820a6c9d906ba277a0a4c2b50b360262077c3bd0ecd01ce35e852b255609e2033c10f003e33e40338ca9041601cc0778c8702c60d6c55483d70bd60ff41c581210f8103be087801f19f2019c0398ca904162aa4077814909ae1bda077c10f1552007c67c8067195201cc077820b0bde31b41dd836501ca0db426b86970f4103be59a86db0832193c6368aa90292135a039cca9041617bc67f832f0e49019e087801f19f217bc67e8073040e2cd467584ef15520534643816300ce275c26b8cf30e6a181c42c919880cf043c00f80731552081c59a814d058e2fcc63683c1190e0d5c1668cf90bde33f467584ef05a242a409081630e6a019c303859b0a9a216c3fe82e9043e2e7a033c73507820d5c16681630bde21b44378871100621143fe87bf06520cac2a782e9036a0f7c03382bb0882088410f80ee85a333fc33d85d11c5d05366758cfd029a0b1c1628cff17e601846164073803e043c1688c8700e633e2168c01f021e0e3c1688b35029a2aa2168ccf915520b440a484d70df20b1461642d1955231b41b58c6d1ec246fc5f98b9f25620b421c7c01f021e33e467f85d11e3a21bc45b867b058e2fca1b6c0e50e461932146c7211e8905362f591bf1ec2039415e82c501821a3414280a9029a0a32168c21f08210ad61f087350e7d039615e82d101e2039415a80a50736032c0ad810d1f3d0a7e27986c284e30f6c198423587b600c20a4c2cf029208d46bf42338c0209c2114c4e70451083e273849e836709b435141a78d560cc2087c38f021e082c2e7801f034e08cc14f820f0bde1824436887110f246043df881d214a0db41ea83ef041603e40fd820102b216b46a9812106e206ca1eacaed0a4a)) (q (ReplayFast.packedGroup 6 0x1be4510427d802a044408f8279053a09f44b283db213e0fec409918112ba1ec44b983db13fe174498a896084fb0a7413e85d10ee218bc53083e32572429213ec6f904f90a761af829d07c617bc240852113ae1262290c5ef0b9a488c3ad867a8933281c50286ed135512064f189a513ca174439b435f853a275c1f186c9230221b440986f90c62174495d869317f10a7613e89d7043509f678e886f10f222dc40e923b16362b7c2958b1c84f300542a080cb8c021dfc06541f182420f8c2f785410df205842cd85d90e7e0d443978cd3252e483204cc9d7202a126404c833c80b7019c5074015802a016c088811f169a07c4103827904fa220455f427d878e282c4b789d7202a3d8450189f30986283213ccb4d040e0f8c0ec83c704f20df413e829d17fa346c55d874f07e604ec8588cf501660d7a14ecb4d040e09e413e83ab14b62af40308aac84fb2d34103848104f326b4505896f202a27cc13c89fa83e3016c1638111023e016c00a8b4d07c617cc0ec83c703e2126c14e837d09021b5c2908bfd1a36099c3a78abb027642c4059827c8a432ffc27986bf265641fc55e81072161120686b8abe853b126c0878a0e83e3047c088805b002a2d340f88cf88133283c04c8c9083e3405455d8a5b1ef62ab2065c8670465005602d8111023e0054163829d093607c41be80cb158a298c13c8ab286bf099c13e429d893607c41be80cb146509f680083c50d8209f2049c09309361b5c5618a5f148e324c360835f20b5024e1f185f30b9e13cc462855b10e6227424d86d701261a6c51a409389be157414e904c802b016c088801501261204554837d019513365628ab300c22b1a240c3f30e660fcc172c3e30be62b1455980e7090213bc36f818681971f6c09d90b10182032c0ad80d7011e072a049c01500b6024c103801f202a25da049c05b002a024c088421194a2324c31e8a808127007c80a80930ba20f8c10891f88127007c80a80930423039c5594093803e17cc1f181f7230221b404991f90c1a084c2908a9f09ea2b12049c5f303ee4604436860d158613bc558401580b6044408f8795166a0df41e38601002a1ddc18f82c70c021ddc37487b322361ed4587835f15b100562f387ab06fa1f6c17285030b06026c09f81d3012606042b980c5092a1334264801504222b6a3dbc09507f11ed65a98aed00c22cfa3d9cb3f0dbe2d4a3d5c47316511e5e86b88f91666151c2038b2c8f2b016c08f801f05974054519427d916a22f440587f10596379c13e40578f96015a3c8c5d10b9a345a3c7c20915251e2e0738cb08f0f18bc1f191f901ce2a1a3b8c5d114611d7e1e290d3080d103e0338a0a867b019c4c241b183622a92183c5d10b9a344a070c4f301c1086e2e885cd1689016e08f821b081e082c104805b1692261451586cb07e60f3c86b8b41165e130c5a5405b881e08241058601060e28bc02d8988860f0cf420783070a130824519440f8c02103c58d8cbb040e278c547805ba1ae1e0402d440f881e2c6410389e115161b2c1f983cf21ae32cc65184c31979103e207833d8c021e0419e805b8c020f3c4eb8645003e1f6c85883470196056c2c18437011e4334284805a881f0c1c300833d8d360cf210dc111081e047c10d87710ebe2b143c2c0650eb62ac23afc1110ebe330c2e887848ebf1d7c0884771881e047c088821b0ee21e1c557878b01ce2a942e787de8f172abc3d880e723021f7c40985cd0d262ad412b8a5e8f0f04440328ab28ee3047c088821b0ee22a3a3c2c3e323f2039c65647718222103c3b5c75919611d7e54387598f6213bc8a4440f823e0444519821b881e17cc164821b00d2220403389f3141627844628879103a37e44cc474b8ba217346814743880a346a207c74316922c643a58ae71102103a3a5c693102a22dc2958b4b21ae103e4c2840f09de2ce23a1c2c90437220410d4307a1ae086e034801e8223302405bc0b7023e086c0888743060e23e4536463d8ba214ac27a8e2e860f18f45de8a4d060e2efa31ecafb0be617441e2863d14d229ac4ed88bf108e1dc43034743910229b239bc52b0def0a4c45f463d8eae0eae300813b24f6032c3bb8cca860f0f1c1f984c317750b962c18b9a8223086c05b811f02220b941048a1d0d960fcc57a8af10a222bca172ca65079e19144408c1317720ccc60a4111823e02dc10d82e514d6047c10d8afb0ba2044418342e595f617cc3ab86010f0217441e7813b0d960b94440863d0dae0f741df9093080e2fdc98a8bbc843702dc37b8c4683eb0df41e381f503ee056406f81cb05aa023c04a83ab239a086a25ac4b51bf11bde86b8a6c816f02dc60446b387fe2bca05bc0b7138e019c80a8a6c829305840a4454f8ba2173461c40b7823e02dc2a7801f0e96019c4e0897d138627144de85ef04121b822a7c601016e04cc2a78afb0be60f742028c468c7b2bbc2f98758816f1bdc3008133016e095c034854f12c628742f9863d14d1153e60c83078d362d8a099c06912e102de3008eb90ebe18042f3851d0d8e0f443bf876f016e3ae41728307183a1aac57d8133134626fc123c3bd0f0904ce2f981331bd6034c12384bb0d65091e2f9886d10f2460440e860f214a1d0c0fb81590ed6037c12387371881091e669834b074a091c2a747858b9a225a3b8c4ef14cd1d7e3af8a650ee2) (q (ReplayFast.packedGroup 6 0x86c78e927e83c30bc443c403b829a00040a482c500762c720ded281039506ce3448bf2835f2f743258bda829b05340a482c5035e1e4408641af8be64aec304886f116e06a6662852b198d05362f98149058a05345f341958ba217345fc414d97f6300c32b8406829300b486b812794c6049c0008a32824f049c1238ab882830b145494127824e0b146624127858a1b42091c4ef196104361de889681ff174453040c38626030c02a40cb962e112456f40859ad61f1c8e287ac8107020c0918f3a8107048c13190b480ab0b3c74d8055025d01663218143232e1c840e583170c0642ba02ac1e1036500060168001009f19340b285b901f2025410b80ec800300b432682c50c0200040e0877f211d000600083d1005a19340bb81650b7616b416283ef03ba180402a81d5025e09b4027849c80ab00041e8802d02ca16ec2d6864d07de458407c82c503ba18040dd877f0a3a219c78c905f0ede3fbc02c858d208611640f7906d08f62b2c0854001858a18043bd908f005a0b14300877b1e3203e482f851907de458439e800102ca16ec326811903ba06ec02a80592086097c14640599f760a5c18582f9064a0edc089810b1eee0a9c3c480a1212e15d469f907a80ab417c3a3909a809f0c3417d402d85b60524161802c80772b7c3af8b16805b00ec016804f00ce196402a85ef1e3a21bc43c88b7103a016413e848104f223a44d880ff134d01664c1898b200225ea02ac067003e0cf44f9840f135a28342f98716809f00b400f827d019500be40d88471e3900b615a802d05b60524162868d1c3638740348601211e14ec2f088670a1a0a340178f1902120414041829b20be410c1c3804f059e140409391c7060214fa017ce1b04ca0974131905f20a2410c154810c805b0ad4281908508b20b6c0a48297211e00b4082810108f23ddc7dd929520f500b615a908f0a06421422c849b00760b6c0a48f19005a145443384290af641b40178421104248fc02a80f701fa0aac159814120a2425c211907a80ab3c64017845909361084415879f058a140c7dd810b00aa033c1738085037a0e1c0ca905f03524032016c2b51e320b6c0a482c50a06421422c8e1b1c3a01a401d8297005a03f415582a505663ddc828909700b21a040a6831d0d4609043f492d108b61c04821825905fa417a0a6c387035e198c82f402d9e32423c1628503210a126c7dd810b019e053401681bd9c36020c12e826320be414482182430f5100b6396906d064a11c4821907b005a06f20a6cf19070e06bc82f81a9029a13642779097133a0ab414340b98fca02e20d7c145035e09fc1f08ab309de324a0d7cb5301e713bc55940c584da03cc24a80c501610626281922a82972af46b58a82828b17340a241478c6a18dc0a341378d763522086c2a30765020e130826520863c64082829a80b7150439e92930c0216448b5403b85b6052407c823313ae0ad411988670076016c2f782db02920b0c0d7403b85b605241f7803b03f501462d685b707de07740a5822b0a7e014436982f9214500ee15a805b0a820b6c0a486010466219c01d818903060b0c0a98249021a052c21880830a061a32041c1370b2a407201dc2330bc2145415a805b0a820b6c0a483ef10ea0b141c382010d1a417c2dc84590852140c91584c720da04140418f192086097c01d4137826e01e40a04233856a016c2a08232835f019c0d7832f0e1506be0338659035e182c43788b712e61c2c2e28d5d07ea269a15ac60104fa1dfa146ca49148e29041fa8a3480b7016c13ec2db058a052202dc2b500b609f43008781211e0b6c0a4827d056a18043c085910b2a1784281842902ca19348428d090b720a3429284c8828310a491582b723ba124c31a86d2826f10a4124922b056e124c23788af0da6404431a814b026e05040868e3e856b0b6c0118148851b17c42778cbb01561d0a13ec2db0292008c065424984da4732099c015023e04cc0a441f189e61a2a099c13312ee15044eb86010b2204cc13e82490eee26340c9819503e240aa13ec13312ee15044eb86010b2209f40998249051a0a760ca873d13ba05a4814427d82662632124c98d0412279a101c0e707bd04ce10380670596082c10386010266043c58941498292092400a811f04060ddc1f283c70c0239441bb82cf078e150414e8721232e0c54189866b014e0b1c13e86d50e064d4a14ec541051a19f4436863112d90a363a88377059e076c16385eb047646fc8548f4501520a3405342818ba225d213cc4ab13e9080e0a480150222047c2a0873d032a18044bb89d70b2208cc80380010a9241c421287770bd6088403a86e90acd07c60b489dc83bf35ac0b4918110da3c742cd82b483270f1c1014149802a0924088811f029106465a1852b15c905261e3854104f20f8c0b086f90b361cfc397814907ca0b3c1bb81f1016a06e40c880770326077c18880c3050243220a4c279053a275c0a48a84853b1be42e68149191d0a3631f930484fb0ddc16785e1051909e6519901500cd092600a8111023e09f413c8249053a0d7c1da875b12e90ed61ed85ef080a262a1afc29d13ae0d7c3ad8a070c6221e440e838b06de267a1afc3db0bde086c521898a853b278c4bf89e5076a277a124c29d04920d7c37c85d115860194558435f8ee23c7443c881d0e3a28c214ec2490c5e) (ReplayFast.packedGroup 6 0x55c0bb8c31184e144461f4177986a30b41078c4682af0fc43868299029b000430082f48297300c25b8bf280bf059432680f90b5a16e40bb817102b6017c20b80248293299c1688ab0824f0f6c536411d8e2a3c9a08cc00114f9032e39a8a848127139c3038879103a047202dcbfb1a0a34540308d1680a31d2468e404f998e0b8c65f401f998e32c4662806117cd005613384ef07b61b7c0c382a0800300542e685cf003e0004033896913ae27c2000c2db003e04cc1628001009e275c00f80150ba20144140820b15210146093804f802a01a4109401f802a007c2e591930b9e2aa200fc2db003e047c049401f80020054162801f0b96464c2e685d10c02013c10485711d7218ba027ca311d7228a200fc0c5058a172c8c98601009e0594326817702e2054c1098eb900a10056065814900ce005400f89890d3625e200fc0cb02920b6c099801f084e1c9a00fc60101321dfc065801f00ce04644eb805b141d046604c80cb0232000204bc0cf0a06025c08541498196000404c8069023314a454940ff893e06c2065c09305b6047c326817102ee05942d6851901f2013c08c83ef22c2026430080cb018a054c076812f09ee042c1ba84e30efe03fc02887090c0e0524436405182ee04bc07681710b7216b42db82690862070429f84cf23c20c2c02841498e7a1c24300858d047245ac7648ec51fa6451455f84db0a8503fe3bf83d11d7214743b7858d0982075418291e081970b6c049811f0a320fbc8b0864d02ee05942d6870901f2046404c860101962b1c07f8149155103fe5f380ff14a90526199813b866e343207fc1f114bd032e3bf83d10a3a1dbc38191ef0e321c7c1379317057d02de5a880cb0d7e041c8ab4093812602dc1f990d7002a2d5459a80150b31032e5a884f3166502de00a8a32815f0ef4194409985b6026400a8b53002a1d5204cc2c5023d024e00a8aec807b0a3c523402f8c7a433200ac03d000200bc00a80690412331c5f38ca9066632c201ec03d002b00bc00a800113ae081c0f682db0c020eac0998093202a007c2c8829d0131024e1f386dc810b133453140158002081c4bb802f05b6180416280150a8202dc1be83c703da1ddc18f90bd0746021455c81431996180c16a4085950a0a3c525402f805e00041048207010a435c4f34085805e00f63c78000805f0b6c01e802f05b60b1405b90d705c9016634d8a4a805f0b6c017803d858a04ca017d0d714c50006017805905b6000408f803d14650166365802c807b00b401786cb010a174402c803d05b6000405b862f01fe1a4c40991810f622ac2042c02f005a1b2c16d8001002a17bc3048879103a02dc1f191f901ce016401e8a570d261e1a02cc2db005a0df41e3802f11f200f40a18001002a150402c85d1010a0b3c1f2841b0a9a0b5454e9167064a42e42ba405985b600b41be83c7005e23e401e8001016e0f8c0a180150bde47e4304827f01ce21b40ac8169230206f416a82cf2406041404981f5190900f602c82db005a00bc365803d232e1ad425e872107a2000405b83e303b2050c00a85410b3e07bc05782670d260ef421c88131016087471a40af83be294202cc2db005a00bc365803d097a000405b83e3002a17bc304827f10f205a440e80590d2629fa02cc02d005e1b2c25e8a50807b0b6c016802f097a465c3908001023e0df444a803d00b100be16d8001002a17bc08f80b7029200bc10d860910f22074057923b019502be16d8001023e00b400a85ef029200bc09d83f30436182443788b7015e1e5a09dca2914361124518402f829200b40a5802f05b6000405b83e3029200542f7802d0c1209fc437887902d222dc40e814d027634a4181862b0d2606ba0a6c14d0d2605e20a6ca6114b2192c529402f85b600b40a4814b000202dc1f180150bde150430091f90c1209fc073886f02b21e7445b802f024204ec0a6860105b600542a0802f027604840a581570a562ac20a6ca61065629620a5cdf3156d0526000802d21ae084c16d8015016e17bc08f860910da46042cb40cb81962c7201dc5c7068100be1be8556800300bc016803b00021b2c51940859506077c55e402f805a00ec365814303c205341ee8085097a0de40178fa910264604307815903a205242e88a9d0d322b0a0a4c03b005a02140a686cb03c212f4086802f81fe296c51a802f1bf102160a683dd03c200b401d86cb040202147d48813102a460445b814b0292174498a8d6b157502160a6802d00761b2c0f08084840300ec1628126810b29440428a5a829b00b401d86cb058a17cc10084bd0c5e182401d802d058a080425e8be710de22dc0a6420183c200b401d86cb058a07be53f81df15150786016803b0d9617cc0a1857d0c8607841ee81ef0402174498a872510f22074947836f148d08061ee8fa91036211c30a87a50d362b0a0f7d09f01fe29840f78a5f0be6143499883ff09a6205445b873b0e0e4d8c55041ef8a1e21e20f0c02d00761b2c16286430c5e14342be814314a607840f788bf108e0b1431785f30bca182a0f7d2fb200214ac383936319490786661869b170d06a61ee81e0829b0b140d44149950614ac6494127a606219a01dc02d024e0c0c09d8d29029200ec1f8814d000218043c086d721264b1c016813b1a52205440d88b7108e07bc1a385830c1a1a3c279847483df))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc32485cf077a0a7c104836723a6206c423818f1a1502be2e783bd053e192463b402f821a0084024802f00be00040b680af01c106c636b90f2815f400445d87ff0d8202bc0e181b115a60d9c388821f072506c680088bb0ffe06c42888ad0815f4004460881d02ea06040bf85a70702056c8718729039e2b4c58683d9015d073e80088bf108e22f441e86c10e1e07dc8668583222503860b6810d00420124017801500be0004300820f01c2070e09e857d0a1a079c41181cf039a0e6c060808f0385083e02f810d02da0084024802f002a0004300817502fe056c87180e1968a1ca438980e08403095480041f789e2173c20e84cb0b4612b2086c04903ee173c08641f7804242a48df802f016604847fe8049002a017c0e88b4703df070459441d1a15246fc113808f1ffa05ac2c1844d091107062e784f1083a070443786070b46168414441c190721e7432d4049805e005401080490002017c00a81a9166a08242f983bd223207040bbc3dd041205da0e0cc6b080e3192024c13d0afa34e44118049018214c406b823c83631c541de821f06c60bac1c88c828353008400a814d9ffa0532070c6d716a21e0435f9172816f0f64984402f816e017c00a8021005e3ff409e882301c24bd400084ff035206c437b900083630f747fe83bd109231ea0d4cffd19fe1d94636419599fa1af467f40b78002005401784d700be008408692f509ba182443780b70f3a42a40908b4d161235645a340e181662d5459a90010d8222f441e8d35167d02de43788b716aa400439d84d515fd00be104802100be4bd400a860101c204f47fe88230efa1b5c05b8b53032a162401741958d7a458a05bc0b716650386104805f002a065426e81ef117e211c0704195802a053401040e181c2137459881b11675038697a80e10c0d05e600081d08257479c5e540d987ae403c363812a80c32534318403986aa470a01bc71519be494429340158592005402f802121a619141ce8d29025a036486a80d30fda128427b820f219a138c0bc8037008232d434e8b82806f330c34e8b86802b0084322839d077234a409680d921aa034c3f68015006e17cc1ee8039032a06a40e040398c8a0e741dc8d29025a036486a80d30fda0f742f980390ba2070406f84a103ee1f148c088b710261d7434986f30e2a044201cc3dd0be600e403084510383083c271922480c30c1c3a580650a9d00e625084f7041e138c36185cd060e1e9434e8cdc806f00540108d29024243543f6805f0002086c01b8add1aaa2baa01bc05f00421fb486a821b002a19141ce83b91a5204b409080d901a600dc01c8b3d16a21b3457c4039800206441008061117e1c5442381c11e4d00de02f84a109ee083c271803716462c941fa8b26802b082401090d50fda017c000801515ba2ba45718aeb15ca17c42778040802b008402f87ed21aa082410d8645073a0ee4694812d0242036406980010426037c250801503220804030871506ce00e2030cb0516020184088401584122cf45a88af90be20052109c05f041213dc10790cd09c600da100cb43166e018457a40378436000401b8191117e211c10092210b4217c41708b00840308045a14037967a2c1c5a28ad90be2488410f836310de21e43fe881d006e0ba2107d1cd07f2042a0c8c0010321080634e8ad2832314ac3ae81910e2a2c120f7cb530a562d520f0c3e31839055608a815483a312ec5e641a981be372a098c173026105de2f98848828b329c1148c1a81e703cc53e41198b9e08a2079c21f149500865498021028a000407981190b9e29cc0f780ff0c19046608c80f38002017c0e88a1e80430514010817701e6297c0d4860d09c6078454d809b0852162424641e189d62aba079c1e101e607bc30684ef14ad03ce0d480f30c19078600083231036211c0f0860c82ef051402f8b5302ee13bc02f8b3e83eb017c57641778c1a21e440e838b06ce017c000817683e304442d58c5083df0f7426241e189de29d20e8c05f145e289423e84e082db017c0b641c187b61acc32941bd8be20cb2010ca9300422a8c0a28187023317cc1ee860910f220748f38118836317c434b417790f220741c5836f1591051602f8508804300840bb8a93030e05140d7c3bb112d061e02f8a3282ef0004010817718aa13bc628417780be000453b8a4f048e287a0b6c001161100860b680210c0211fa010c05f000205dc30080210b6a4c1c932416d80be061c3068879103a05b4549850300be15bc2398a2282db000462c805f0a06061c3068879103a05b402f8001064611ca0c3c509152505e60008c5718aa18f45e2417794de082450f416d800231820abc00117a9052e248816c80bf017c18d870c82771a6c5b44093830e181a03fc12105c1017e22980930e1a055c03f8709053205dc02f8bf50276343a02fc1570b9a017c08f807f0e120a640a584e7096e181c439889d0cde348a0bbcbf319fe33ac0308cfc82af017c14c807f02ee3102049c0930e1a017c08f807f053242a48d991bf024204b406082ff01da146c2e68cbf195206bc65840938e1a0a6404981571a2e2fec682833319e5024e386805f023e0a64049815702962fd2049c1790e1a017c08f807f0532055c38483db0b9a06c404980331a1d024e2e68092836300cc67f41af897e061e4298d5882f31c3402f807f0532) (ReplayFast.packedGroup 6 0x478c1e980db04121bf42e5803301fe0b445aa40ff95ea130c57c403396661adc01940db84122bfc5828b070222093c58040b79526142400ec01d002a031c549401d802a031c56280150586031c09380af000602dc06d8d831182207400e8a4a81b700540638aa8816f0054063800301fe036c2e78015018e1d043038015018e1d0416180af10da02dc8ea917101be2acc23b8a6c808313d40204003802a45f4549801522fa142424d801522fa000a01bc5d5006d01561bc80548267109c1b6412b8baa0caa087c5d51f8104362fc8576802f0f2400b40e187ba078206ac19d005902fe16d8132817b126c0874067833a019a044c7530111000e00a82c303da035406d875704e60674300877d0dd20384547820d150e29943e786df0f463e8c05f80030179038656280db0eae005405782c30ba2038408684ef029104363a085d10c0d038600a86eb015d036e5548ac701af4c0400a40b790f2207454983bb016e2a12057c2c3023d008635f8194802b005401088f91496005401088f90db501ce2f7863c804300840398bfa81270f0c2034073812601cc0008729015e008400a90150c021c4c36b8777036645ca039c0211802024c00a91bf016642a409080af202a00845f984f3038201cc5f581d117fd02be010815681270084531407b89460102039c5cd0bde024a023c6050cee075201cc603039500be2778d04804300bc01c801500be00043008021202a0f2416286d70eee0c7c21d807b0be602bc0238073043e43742c181d680e701cc5d94047878218043bb80d70136160c8b1857321ba011c13a8b9d176208b45b340d783ae2ed2057c6010eee1b5c000855922c6160c86680af0c7a31e2057cc77021a31aa03dc6010eee2c2459a8b550d821bec56d4073866e2e7a010c02f0072005400086010eee00841bd818107ca0c7c1cd82c5068a0a0c04790f7039500860008039005e061c03d80af0c021ddc0008729158e01cc010858322d102be162801480e71c44563402f80e617cc00a8039005e405485491bf024202cc0e884d7015e036c06b8d150382338a06bc60710de20e435f869b09622ea420e8b96815f333c34f8b9e805f00bc039c0150072017c0008187202a42a48df8b09024202cc0e88b3503de2d0c1118072807304ac2f980d70072173c0a680af10d234540ec80e10a163472057c14d015e348a0a6c015015e0b1409585f301ae00e42e786bf09e60cdc303886f0fde311c1e08267176a087c13b412b815e00e402f92f516aa0cdc5a940d78002017c01c80af01ae17cc0008c79021b0cdc63d40e1a00222d43a783390401035e58185ef160e0cdc58240af8072017c000870d215246fc97a8121016615140578d1d215204842e78d150e26356442b879305de2eca057c5cf0d7e13cc34d860710de20e43ce84b30b5202bc3168ba2815f35645d440738b9e1afc279869b0c0e21bc41c879d096616a43168ad28073005401c9015015e000430086d700e6035c6338ced19ea33dc22287150e5242da06bc015202a000406b80e119de33c41b48b9881c30054300816d079240543bb831f190d035e2f99015223231a46358c650a5618f445a88bb18b6211442a809b06563c240908c4b24f60dec2084073815e005401c90150dae44641f8805f033a000457f854716622cb45998b2f0e2a142c0c882e30d7a01842f788bb02420834020885524f61f44347851f01661e6404d807310ee1ca47a940af802a00e48548121202a02bc67c901519e640542e687131ab2215c3c982ef173d02be0008015202a31b203dcab714f629dc53c83c513b622fc42381bd14e900e60c3802f802a0b141728a6c804317cc0ec821107c2008455a863d15310086166874f0782337c38a88b51176202c3ff8267007228da00ac02f17ce00bc00a802100be000430080e10eae01ec36080d7021a02bc3948551036104368669001117a20f445f88470d8207dc27888690d4a17cc05990e3162d035e02f802f01c201ec08680d70eae005400086d70eae18043c086c1066e458c62a85890e221ca48b9410d81ae4984866407b81c200bc00a80010c0201ec8668c4f0e221d5c65286d70f021af48b1921d22e501ee627807b193d0386017801500021804070812b021a1b5c3c0804922c615f40ac410d82560384017801500423ff485491bf03a20484059810d219904ae01780150042053465340e181c204aa0b6c71306b21972070c0010042005401780e10c0206a436b87810092458c2c481598e5215448b9412b8002008400a802f01c243346638ffd215246fc09080b3021b070465c40e1989e329c6518ffd21524b2c65081210e26356442b879305de2e0206bc5ef0be62c62024c6c10dc900e61e0821f007100be06b802f002a008400080e1021a173c10485f300920a4c40d40498092000482c83dd041217cc5e98407075a2f348c0813d1046183c0ac81c3179e077c5e186a902620d440ad808f0c9d04365e4876517e1038601080d7005e00547fe810d0b9e06bc00a802f01ae00847fe810d0b9e42a48df80b302420f7410485f3000205e45e680e110de21e40e888390f3a20745e7919b0e0e221c35a8d350255043600086ad17922fb42e6817681c300045e681c1178d035e01781f4815f04f469c81c3104610bc06080d680930f7410491e6805f0124000810d005e)) (q (ReplayFast.packedGroup 6 0x1b9c59f402f802e00cc1b28067003a00bc68a8d1722fa17441a68bfa805f007400b800700660eec1b283f10b9a08bc68f8b550bde01043d083d9192900760798016800f005c03380d3005e00542f9803307760d941ee801d01be03248e9881b108e19fc0ae841508320fc40ce80bd052e18043bf804f006e1aa4306807b01b21c6c3b0900f0ce6029438385330a6e0914003404f9a3a20c4684402f8066005c2f983650776474c40d884709763454017860c806b056400b4007a25e3e740038fd3014200d405c82408083005c2a08067033a005430080c501f204cc1c6877d012e163a019c145006633140208c810246174400b8015009e32fc01180fb163d013e00b80670bde4cac8be8be68083005c019822f197203940a48b1e8067005c033814501a646fc66340319972013c62c4017818e000c01689d3028a000c00a8a17015e279c50787650046263200ac015028a005c00ac01514d9005e0188067002a00cc08f8c45183a30d43538879103a43548be83850762039400b4031800600544e34017802a00cc08f8c47045e30ea00ac031002a005c3ab82c7010900c600a8033023e005c0188a92802b005403390150082005c2e88757002a019c019811f00b209c440d88471e3a19548be874c80b345f400f40418066047c00a8017045e1d5c033917d00b5005e02c801700660054020806703ba2b1c3a08ab30ea2036c5628abf09de17fc476860d1e0e037c436848f23aa1a0a02cc041002a0674019811f05b6054455c8ab3024a2b1437486df1fd5010600b8015202a019a00bc0150066047c00b8a9307762acc56283db02ad005e00a80670c0243543be817b1c3d005602c8033023e005c00a809301ae09ac16e8a0e802f00cc08f804101260534504806119be283c4608017103a279c349917d13650106019809322fa017c05b4033806628cc0198b3f000602fc584898d028a2c7c5a986ab0776055a019c03314da00cc61a8003138e04442f98093028a307420c81a71882206c42384bb187600dc020860c806700cc5628759156500ce0a28003017e05b40bc803302ee019404983e30be60eec0d383651036007442380e71a12343401b86f119b100de0698503026900ce6628517196200cc277803682f3000c05f817902ee01941f185f30776069c1b2881b003a211c07384bb1a0905de001817682f3051465c85cd006505b60b6817900cb31e40328c7282f3000c20c8177942a0194500416d828a1dac6624159a2fa019a0abc4ef0ce900568f18014829b45f400a413583121254877857b085204d404884850149052637586c4828b405404940cb81962afa094c41d0401049e958860503c9047686a8f61071d04661f081f880eb47cc1ba807503f503fe0b9812881e7435403340db8dd22b1427781190126000c30080db01e62b1a06dc5410e7a29b436f80cb22ca036c8ac40f3812617843748ac509de000c05f8601057a29b436f8a9307960474281842901fe406400280f314c504762a0859523e64504220869b14790466070820b023e2b140938331021b206c42386a7156503fe367880e81c3000c06b811f13a60b0c00040d781ae000c50a8a010ba217bc27789fc81b7140c2ca40d78126000c05b80598006016450a40d18006279a04cc0030c0225c450f8099017d031e86a809281330b0404c40b7a1aa285a057c2b9142d024e00185e880f701ec27584ef19c101ee66b84f51a15010627584ef183d00ce07091f90f163072018c3db23ce4654863401d84122b32001c015058e0054001801d018e034437e888105860f4c7b081e323c645f42e58121006200cc2f98041196a31540498cc2808317cc0f88041083e0514657403395fa2c6c58e8b1321a6107a018c01d002a1bf42e5917d23c63d841618881000600c4019807b07ba02bc05b81191a16047468040b79866310c61b894d031d02be6148cfb19de339c2278cde80f70444634811918dd00ce01983bb053e0f7403d806519d20474672407b985630943198c22806717cc088806518e21b846314031803a005406883d303c6048437e85cb1ec22204063800300622c146aa8b508063005437e85cb22fa3d841618881018e01ec1dd803309e602bc1ed8403006219c2057c01523c60f4c07f407b82222c1c11a8afe806f1674086401d95262b1400e85d1158e00742e780d715510076001801d077601ec3a08ab309de100c536401d958a00dc00e807b0f0a044201bc003003a00dc03d811105b22aca03dc2c3002900de00a8aa90be60b0c088806514ea095c5558a41096a12ea00ec015015e28ca001c0150c02000c00e80b71ec2034437e888105860f4c0f191e30b96048401b80db029217cc03d8cb51986329466f871505c622fc65d88470996053464d407b8be600547b080d111020b0c8f186fd0b960f4c0f180db02420104279807b02ae38bc860415789e617cc6578cb7095e0f5203dc4f3183601ec60b40418be618046538ca10e2a0b8c0208ca3192e05362c187810e5245a20a4c003003a005405b8f6123c60f4c01b8b1d066a2c4a06dcc4f15fa315c62a8c530222314435d85f303b213cc24883d5108620e445b83430cbd00de05b801501a20f4c0f1812123c60b0c4408f61003a000c300820901b605245a88b4316621c543c08729006e01ec2538fa4829300547b088810586) (q (ReplayFast.packedGroup 6 0xde3de85fb058e0b141e382cf06ee0f946f28283016a006429181db0bbe092c0058553011a08ec30d85c8802f18d46d54007840a33f40038035198a005c56289d71a29005e3ba8d23158a22b47c581210256215445d90011801001e10280371a2a001c6628035006e34540c982c519263d5400b85df0142348a01bc9d71589001e67e85d70e9e17dc10281d9000e2a3c0498059024232b4248870f10c5001e67e8193000e324a00bc03d14d5001e2eb874f0bee07642d284911a19000600081b5002a001c00b80850636025a00bc007002a0fc42c3801706363ff43f6922f13ae438c59d8b51254e2cc45748c790166138c0a54017802a161c0038541145e2abc56a81bf0192324c8f980371535001e0008015000e3ff43864015958a01ec00a8045000206d42c58d15002e46fc854805b16a5005e2858001008231e47c5804f002e2b54649835d1a45005e5748b2516a2005c598404f853234a403f8b50809b43543bc4045802a01ec00083f116a623843bc91bf2152016c0da40378e6a00da00ac00103b217dc01a8007008243548548c79024233f468a83670776142c38985d31a1a466c248885110ae20343c9839505d9001e6918ac5006a17dc0208c7906ce06d40038073192605a439a8678800f3e2c1f883bf18f20d9c00a83dd19060f740038986802b31e438885050c8a1fb469492a707360e643948121038a162c0e381bb05c6005479c8cdb221a324c2318349144e440a020d0d90369000601a8001158a3e2c02090a9024210f45a9404196a6195c3b3401d98f2049455a4001806a010400083ed09fa2b12000c035008200746498ac502c60d6c0ce8d150e6a0f5c8d985410e7a0fc44eb862707060bfc88a90251fa236b430e8f7d221e0004882404187e21de41b88035003a06742a083f100820114649873522d6447c1c18ac5049a275c06340458a822b1402288e08083150439e83ed0ee6115c19f9107222e0104022c24d01ca031a020caaf156a11040648a9a803b01ec00e83ed158a011427e8c7916b2348a00ec50b192602ac5628f8b18020ef41ad8d0d0bea007435c403b8c4a4a6c30f4031809a00ec45183e900ea1ba406a80a501ae0384020850500622afc02f91ac80830b1c36b802101b21d2201dc8a30dd2035406b89cd007612e4020403b939a1ef445183e9230e06344f580f1029e4c840c288db009a1ba407a80d5014a035c0ee808d00e2176c02781530ac2157c2aa869509261ba408082c70816102401d808b056e42ac76b8091132e2e345bc83611999024606d8b96811716cc31484331dae027c96482d3003e2e8436f8fff0d320722038c9cd11461ba406a80d700830b1c020404d8a0e27ac07880d52642035c45186e9058e01c4026818301160244020c041006102464f580f10122141c06a8455085a02f49be848680831b7c36b802122a213a40204071858e228c374850701aa035c005857f0bb61b5c01886df00424572026c2c711461ba428380d501ae013425c80e6809b037c02682c711461ba4064850701aa035c03880e780621b7c36b873d0042454403184e9079901c64f5932101ea065c45186e901ae17f42ed807101c31b7c0184071823621d405283e9081610248cf803b0a5e39cc03840df836a013628389eb01e24c840b880ed0f6e162c246833b009a102c5cd40db8dbe13b422e40d9a28e2acc2208a9e81af228c09d40d593d617f4081835681a346fc3bc40c98bfa06b2063c5070b25030e16780c31f95030671c81fd262d02fe02a841a8153191c05482d6817b18d482240218366008416f8cfc8173295435e8aa6816f297c26f8aa4815f1a8c30183ae814b059c01a40a18142331468a8d0d04a22d4c5628d1d07520f9c1f28c450406324a050c3d10ede1c1c8e886b50bf615fc311805d89c613e46568cb5194a326c2e9841d1f7a20ec42a8237151e048402c40018002017204cc0011a31025e0008b4e81270004660408580022b0203dc0011a4101ce871813d0262161c06083210f6e0732033c1430e4214f2032c38908260bcc4258fe080c32a3c1028a2e80bf1104276913c80b704b40df815a808710dc35880431ded01662ef8d52809f176c14540418d362e7a01bc73d0cc100d600084828067119c86640318d362e82017c4291b161d8c29c402d8d7e2c4a011c5ed08da4b5a00fc01f174e1c445b8401f8e1e1c4c5b9401d84a60fda00bc5d50251005616683590ff61a1a003cbf70d7a1aec5f640038d7a1aec5f04001802a024c00180070002082c1048977131a283c06380691a5219548c38a1713a6048450489dd06a6043a00ac003000e0004105820901c22632000c0150006000400b82c5000e25dc103801d023e026200ec5d11566431c45f8847037a2b1200bca930003051400e8017004632fc00a80d100ce45f40698017003a008c0b285b91a5204840008757198a00c45f380730312327200ec145012645f400a8757003e307200bc0030316001a00ac015198e05145634015818e1c32003c007000600b2003c00714fa001c00a81410006001c4bb8365158a04341c54007806a0074003801701aa31e45ea8c7b07ea31ca003c015002e019c01983f106ca00bc300801d0efa00dc0038b5516a617441a682c315d900de0728d2906fe417a017c007002e00cc1b28015005e008c5a38b530b9a) (ReplayFast.packedGroup 6 0x11e1f588a521724a62016c04f005900e60dd83211c5900de01a80118b02162c008400d8e1a003401a804100120e02016d1f309f602fa001c729009e1b5c00480030aa20122014cf5722960c6489a401f95be00b458d400f825a38b2006c1b5001a003c04d8105003e00a40e280351c5a0042014c00902124a9c01a401f820a46fc04d80118012005a007c011006a06d42c58053001a161c01c800f00be187400f8029006e4c5c348804a806f013c0da800d006a00442c58587001e014c01c805f0c3a00a436b873d050e00da014c009008d007e01a858b00a6161c01c805f0c2e18740838009003e00a4023c11d002d00a639e804f0dae00a4041803780ea016c0314029801202ac15182a9009e4bc40548016803f00d42c580530b0e00e402f8103020e002403e81bb1c5a005a007c035036a00442c5808d0b0e003402788a5003e184430e861723e64af400786410c6a18fc381823100da024c76b80750051007e01a81b50022162c006888f00a606d401a800d0022162c2c38039008e229401a804f23e613ec95e8019021618d406e8231008207a476b8731003e00da023c1b5001a004401a858b011a161c02786130c32011a024d1311ea6035c8a94047a3e613ec95e80190216190431f80dd03b6024a01cc4370f1a00e2008c1b503a60034029809d022a066c03b8079002200d40da809d009e177c0208127027a021476b8107237e0392015c16b254d00460e98053013a04540cd80770c06013c5258ed7008e42bc18782f700f6012412d400d806a06d40298009009e17ec2c080ab0122011c04c85070212041c08181d302fe05d4015801104da031c2df8497001a029c76b82bf07320e5c525402b82ea05fc2c0809d005600943c680b90b02027409c8047125a45d406080b6817315ac0224091801206d405580350b0201043ed80910202041408487b700420852048c7db001202ac01a85810bf6013c0e9809d02fe04fc09784a104da02642838107042a16fc0488497001a029c15f81f3231201ec18780b79dae292a053c2b10ada03ac37140998012026401a40a580123312051c0090ef10286004804f17cd015e02b80a70149025e00480aa81170024549407f812e06ac0cf8eee809302dc53186bf0171000e004804f198e000c0248be480bb017403f81ab033e3c0a03fc07f1fb9012635e804919f900c60188f0e8113453c89d92ef204d015600e80df05e5014e004808b015500c606d90628013028434d8009009e00c403a8053017a00d402a8089078a404c0598443149502263f888bd20022e7a02ac04f16c100c6018805480a70024050869b1769002600480318d360282004c0a1006a0aec00480350eea17740508031017a013c7f98055011203a40c98052811300d43ba86250142161490d4055a02a292a029cadb16fe2e8408c8bac8013013c5b08035009e00242218a62801300d43ba800911d6038c33382c5079617743a880a1020a041c142862500a6100402a80890e56161406f4053814610341f28053088e039c76b40538146161456580e700a502860788d2301da00d4027877501423d52078c0ed19fa02f401a80f104ce1b041e29001117a1fc413d80b308862b12078c04f180102860508dad158902862ee83f1014203a2076d015158902fe97b810a817b0b1462282c5027501562009238807b0f443a885db0a0a0b3c1bc80bd00aa02fc089832509920adc3b1803c81cf27a46c6805e81cb1b5c3948075003e457a048c5b10121031e250821480df01bc06340e18a0a189406685b70bb6031c3c187630a7a3f1a06fc69d2199036e23590cc81b3139486640d788d2433206ac4652199032623690cc8153076c05440c78a0a3f6205fc379017d01ee03d8f448187175c09b40bd86f2030a033c5e300cd00c60188034816b01ec974403f8bbe38b401f888a8157013c164406da3a201b43b640a9879e0c240f5409d83aa06640da401b8b8616fc2b18565069d004e009801b0139008e011848d2199029e2548df48103020486640858916021486640a580ae3e3c2528f9080bf121c02f90cc813f107486640998bf6160401d40979eba3bb40d28f5a812747cc00c801b0a2502462dc86208117228c01a4085a4c611b42308f4680ff069477f407b8bba00d203ac07500f62d7c5ce407b8d7a1aec5ad407599fa2d743608bb0809f013c01a40718b5e1eba037cfc70f0501ae1b88b8880cb0544032405f8a5a14d41d3405da0123c4c0d08fe880b708645d64057a1fe44242538f92809f3e2c386404ba48a1d12022d2cd2199005e00b90cc807b16c43824037a2b600cc89b40218b62317200bc69900172a3c0008aba800f01ec00b800b000e081467e84f90a0e2a3c65d89d70bbe3e2c2fd8cb50c422f940508049198e1c3c02e4017958a002c1028007002e064c649815f058a008404c8bab187a3e2c683832717fa015c3324021801600842ef807a80433fcc01a4017951e024c65d85df1fe5002e1028cc5081607b40ce8007006a1dd400b8c9302be347401084f906c22b142fd85df04960884005855f00d643343d38ccc80430d845628f8b0dae00848114017878e0ddc16782c5058e00dc55d81db13ae22b42218017014e02a439c4037858e1b5c1e382cf06ee13e42fd87bd002e00dc0dc845f0ac21bfc125922d148e02dc025803f00dd)))) (q (q (ReplayFast.packedGroup 5 0x275c034800b001210f40078cc7002e1c3c09585d51cd9005e004804f19422f8c65a83c51aba22f441e80c31955003e005803500b2048421e89d7001232e40348ca90ba6142c662816b02c217dc0068e31020a041c059805f087e152c658879b10b500364eb806900a60024027800d003e005457686bf1669003601a8059024201a40058009009e10f45f38cc50d7e32a2005c1b5002e003c01a800b0b0e00540078035036a00342ed8505219e347200bc0a5001f00d40da800b0b16486a005c1b5006a00340078041012e00d428280cd004219a400b80cf0c4a01c400c801b0bb6433c004804f254e00f40a380b50e7a4cfc0ff800b0196018c24585690dde1bd48ac4021802e00d4282862500e2006400d8acb0045005e01a85050c4a01c400c801b0012005a00dc0350a0a00842ed81050136025404340198012019c3bc4017815600d428286d9021602b406685bd0b76176c86780530012031407b82af025e073405783d1254d00460298009163d003e01a800d0a0a0024007809b073e02ac0088d2901a604b425084f680230024055800f006a14149538017013600d4282839f019a16f42dd862509ee1b643b48010802f00d42ed85050c4a003c038802100124a9c01780ab0136433c1cf80fd002e074c0e6838121ee021434288b123ba18ec8d4401782de0e040aa81d480230a9415784a1076e045c08d81cc801f00d428286250012003c0808105012a023c055806f049202ec0708778801f00d42ed8505219e002404292e306ea13ec0e980ab002e0e02006c1b5001a0044007401794221fac1ba91a8801f1c34007803500e6002400b85070056008a00bc0350bbe076c004842b00460114083810325c60e5c055839b07320e741d082bf047e1fac00c85fb00361aba007c035020204140848095011e0e5c0078021004a0e740584011802e003401a81b50012013c2c5858100220424083861d0c2e02ac024802d024e46fc1cb8e2d0dae0e6c0e380470052020c03a402d806e06d2008c035036a00340088039006d00460da800d005a004402f8049806a161c2c5842b0e1900b601a802d0bbe162c2c088a50092071c1fe8a110c71012601a858b0b022294508834a805b00d42c58581005a004601a8105038a38b40084017801a00d40da80090082012404d804b0b02005a025c08f021204140808035009e01c4010804b0f6e04bc07f404b86f20b3c0588215074a0e748b381b71cf501260da800d06f201240e9918d0302012c02d86850109016e01a850725860dd4022404b86f2074c0be809d025e04fc0b98181001202ac1f584a104da48347c082be809306d401a80410021) (ReplayFast.packedGroup 4 0x13c00a8019000a007c04081a1044a47fc442844b0112006c7b1855f1f29007e31480051b220a540218f4d003709d45314019806a15fc00580c925b200642af801b0952017200dc55f00fe3bc200ccef509523d2200ac00f006a15fc00a800b00a6002403040159fca032477c4013806a15fc2bc842b086a19b47b28629052a003c0058053001231e4030801301923c52009c0551eca3f92001c00f006a15e42bf800b00060a547b28d910d6233f400a8f3303460354009401581923bcc2548f36800700d42bf800320ae00cc8294003801e00d42bc857f0016014c004804f00060054082801919f9000e0018cfd020a002c0298009009e006602b800780c246fc36b400380160674029800919fa018400c8b1b196a001c04f80030e463cbc0d2901e8033014c00580d9040a2cea00bcb85040a2b5a00acf3321fa069418c90210027157c88040118016067401a8105002600fa007c0350afe486a006c00b001201aa000c0010016014c027800d06e21a842e08a32801b022c000c00f0016000400680ef0149003e0058001001a03bc00486d0801b0004006800b0012013c0078bc5040a0dc471190a4801f002c000836b01420eec2e04001802200040298754801b014c004800d163e014c00689d70eaa0052006c00d006a38c405980590242)) (q (ReplayFast.packedGroup 3 0x2c0ce8053001200d400b8065174a0e24215809f20a5000e0058005001e00d4001800d00d215fc268400d806a003400180090bf6176c0268622801b003c01a857900160674029800900c2054400e800b033a00241c48fe0800f001400540038016000c002c3730019000e01a85790afe000c008870c800700d42bf8003000a017c0038031019200cc7854007806a013c36b85dd0afe0024046800f0016014c030800703b60a42001c0030026005401a85fb0bbe028c3114015801606740048e9f0711004e0078ac4800b003c67e80350afe15e421a8d91002618a47b282db085618d43288437004e1ac414a800f0016) (q (ReplayFast.packedGroup 1 0xea002cac5000600d42fd80090bbe092c310810701a1000e01a857f001e000c08381d7000a38c45234005806a15fc2bc800f0006075c282800719fa) (ReplayFast.packedGroup 0 0x40288035000a000c2fd80090576)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32727 : (runProg 6 (evenMask 217) (s32727,get4 s32727 0) p32727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h44 h52 h60 h63 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have good : Claims4 f s32727 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R Z7293 u80 80),(R u1 Z3 1)⟩,⟨(R Z774 u80 80),(R (R (R Z5035 u63 63) u103 103) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u88 Z1637 88),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2435,(R Z6316 u80 80),Z2435,Z2435⟩⟩,⟨⟨Z161,Z3774,(R Z7464 u80 80),Z161⟩,⟨(R u88 Z1122 88),(R Z5128 u14 14),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1862,(R (R Z5662 u63 63) u127 127),Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6540,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4274 u84 84),Z7697,(R u88 (R u72 Z385 72) 88)⟩,⟨Z1346,(R Z5239 u103 103),Z1346,Z1346⟩,⟨Z2067,(R (R Z5819 u103 103) u120 120),Z2067,Z2067⟩,⟨(R u113 Z2928 113),Z6771,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z548,Z4927,Z548,Z548⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5364 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2275,Z6084,Z2275,Z2275⟩,⟨(R (R Z3316 u120 120) u124 124),Z6951,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,Z7345,(R u65 Z30 65)⟩,⟨Z900,(R Z5062 u14 14),Z900,Z900⟩,⟨Z1734,(R (R Z5550 u63 63) u127 127),Z1734,Z1734⟩,⟨(R Z2484 u80 80),Z6352,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3831,Z7491,(R u1 Z195 1)⟩,⟨(R Z1172 u24 24),(R (R Z5157 u14 14) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1931,Z5718,Z1931,Z1931⟩,⟨(R u52 Z2651 52),Z6588,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z459,(R (R Z4512 u63 63) u127 127),Z7733,Z459⟩,⟨Z1369,Z5268,Z1369,Z1369⟩,⟨(R Z2158 u44 44),(R (R (R Z5865 u63 63) u120 120) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2991,(R Z6799 u44 44),Z2991,Z2991⟩⟩,⟨⟨Z567,(R (R (R Z4951 u63 63) u84 84) u127 127),Z567,Z567⟩,⟨(R u93 Z1488 93),(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),Z6134,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3372,(R Z7030 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R Z7409 u80 80),(R u65 Z64 65)⟩,⟨Z962,(R (R (R Z5080 u14 14) u84 84) u103 103),Z962,Z962⟩,⟨Z1770,(R (R Z5576 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6408,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3879,(R Z7532 u44 44),(R u72 Z275 72)⟩,⟨(R u88 Z1229 88),(R (R Z5183 u14 14) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1962,(R Z5743 u120 120),Z1962,Z1962⟩,⟨Z2754,(R Z6644 u44 44),Z2754,Z2754⟩⟩,⟨⟨Z500,(R Z4608 u120 120),(R Z7778 u44 44),Z500⟩,⟨Z1403,Z5292,Z1403,Z1403⟩,⟨Z2189,Z5988,Z2189,Z2189⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6841 u44 44),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z601,Z4973,Z601,Z601⟩,⟨(R u29 Z1505 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6194,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3437,Z7085,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R Z7444 u80 80),(R u1 Z101 1)⟩,⟨(R u52 Z1004 52),(R Z5100 u14 14),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u52 Z1824 52),(R (R Z5616 u63 63) u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u49 Z2530 49),Z6498,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z314,(R Z4156 u14 14),(R Z7560 u64 64),Z314⟩,⟨Z1321,Z5213,Z1321,Z1321⟩,⟨Z2001,(R Z5784 u120 120),Z2001,Z2001⟩,⟨(R Z2808 u63 63),Z6696,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z519,(R Z4906 u14 14),(R Z7825 u44 44),Z519⟩,⟨(R u60 Z1423 60),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2225,(R Z6026 u64 64),Z2225,Z2225⟩,⟨Z3183,Z6918,Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5006,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z5455,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),Z6252,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3498,(R Z7191 u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,(R Z7302 u80 80),(R u1 Z12 1)⟩,⟨Z787,(R (R Z5041 u63 63) u127 127),Z787,Z787⟩,⟨(R u88 Z1647 88),(R (R Z5520 u63 63) u127 127),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6330 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z165,Z3799,(R (R Z7470 u44 44) u80 80),Z165⟩,⟨(R u88 Z1133 88),(R Z5141 u14 14),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1868 u116 116),(R (R Z5683 u103 103) u120 120),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2612 113),Z6552,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z4283 u84 84) u103 103),Z7707,(R u88 (R u72 Z398 72) 88)⟩,⟨Z1350,(R (R Z5246 u63 63) u127 127),Z1350,Z1350⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z5827 u63 63) u103 103) u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 Z2947 60),(R Z6782 u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z555,(R Z4933 u120 120),Z555,Z555⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R Z5372 u63 63) u84 84) u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2283,Z6102,Z2283,Z2283⟩,⟨Z3320,Z6956,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R Z7381 u44 44),(R u1 Z36 1)⟩,⟨Z926,(R Z5066 u14 14),Z926,Z926⟩,⟨Z1749,(R Z5555 u120 120),Z1749,Z1749⟩,⟨(R u49 Z2490 49),Z6366,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,Z7496,(R u65 Z226 65)⟩,⟨(R u88 Z1179 88),(R (R (R Z5164 u14 14) u63 63) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1940,(R (R Z5724 u63 63) u127 127),Z1940,Z1940⟩,⟨(R u113 Z2708 113),(R Z6600 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z481 u14 14),Z4553,Z7744,(R Z481 u14 14)⟩,⟨Z1383,(R (R Z5276 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2164,Z5956,Z2164,Z2164⟩,⟨(R Z2995 u124 124),(R Z6811 u44 44),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z573,(R Z4958 u103 103),Z573,Z573⟩,⟨(R u93 Z1492 93),(R (R (R Z5402 u63 63) u84 84) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),(R Z6142 u44 44),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3378,(R Z7053 u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R Z7415 u80 80),(R u65 Z68 65)⟩,⟨(R Z983 u84 84),(R (R Z5086 u14 14) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,Z5587,Z1789,Z1789⟩,⟨(R u113 Z2516 113),Z6418,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z282,Z4056,Z7537,Z282⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R Z5195 u84 84),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1972,(R Z5753 u103 103),Z1972,Z1972⟩,⟨Z2769,(R (R Z6651 u44 44) u64 64),Z2769,Z2769⟩⟩,⟨⟨Z504,(R Z4644 u103 103),Z7789,Z504⟩,⟨Z1409,(R Z5299 u120 120),Z1409,Z1409⟩,⟨Z2209,Z5996,Z2209,Z2209⟩,⟨(R u60 (R u52 Z3061 52) 60),Z6851,(R u60 (R u52 Z3061 52) 60),(R u60 (R u52 Z3061 52) 60)⟩⟩,⟨⟨Z611,Z4979,Z611,Z611⟩,⟨(R u93 Z1529 93),Z5434,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2328 109),Z6204,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3464,Z7091,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R Z7449 u80 80),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z5108 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R Z5621 u120 120),Z1831,Z1831⟩,⟨(R u113 Z2554 113),(R Z6506 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4168 u14 14),Z7584,(R Z321 u8 8)⟩,⟨Z1328,(R Z5218 u120 120),Z1328,Z1328⟩,⟨Z2033,(R Z5794 u103 103),Z2033,Z2033⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6708 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z531,(R Z4912 u14 14),(R (R Z7831 u44 44) u64 64),Z531⟩,⟨(R u60 Z1428 60),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2233,Z6038,Z2233,Z2233⟩,⟨Z3199,(R Z6936 u80 80),Z3199,Z3199⟩⟩,⟨⟨(R Z721 u80 80),(R Z5013 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1582 93),Z5464,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),(R Z6268 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3505,(R Z7197 u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7309,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5047 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5531 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2466,(R Z6340 u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u72 Z174 72),Z3813,(R Z7481 u80 80),(R u72 Z174 72)⟩,⟨Z1138,(R Z5146 u14 14),Z1138,Z1138⟩,⟨(R u45 Z1873 45),(R (R Z5697 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),(R Z6566 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4312 u63 63) u84 84) u127 127),(R Z7711 u64 64),(R u1 Z414 1)⟩,⟨Z1354,(R (R Z5257 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u109 Z2122 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2959 60),(R (R Z6786 u44 44) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z559,(R Z4940 u84 84),Z559,Z559⟩,⟨(R u29 Z1473 29),(R Z5376 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2291 u124 124),Z6114,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3335,Z6984,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R Z7397 u64 64),(R u1 Z40 1)⟩,⟨(R Z932 u84 84),(R Z5071 u14 14),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1756,(R Z5560 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2500 49),Z6371,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z244,Z3866,Z7514,Z244⟩,⟨(R u88 Z1183 88),(R (R Z5170 u14 14) u103 103),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1947,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1947,Z1947⟩,⟨(R u113 Z2720 113),Z6616,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z489,(R Z4560 u103 103),Z7760,Z489⟩,⟨Z1389,(R Z5281 u120 120),Z1389,Z1389⟩,⟨Z2177,Z5966,Z2177,Z2177⟩,⟨(R u60 Z3002 60),Z6830,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z582,Z4964,Z582,Z582⟩,⟨(R u93 Z1496 93),(R (R Z5413 u84 84) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z6156,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3385,(R Z7071 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z87,Z3707,(R (R Z7422 u64 64) u80 80),Z87⟩,⟨Z988,(R Z5090 u14 14),Z988,Z988⟩,⟨(R Z1813 u103 103),(R Z5600 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2522,Z6430,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z287 72),Z4100,Z7543,(R u72 Z287 72)⟩,⟨(R u93 Z1286 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,(R Z5762 u103 103),Z1976,Z1976⟩,⟨(R Z2781 u120 120),Z6678,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z508,Z4688,Z7808,Z508⟩,⟨Z1413,(R Z5308 u120 120),Z1413,Z1413⟩,⟨Z2217,(R Z6004 u44 44),Z2217,Z2217⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6868 u44 44) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z615,Z4989,Z615,Z615⟩,⟨(R u93 Z1533 93),(R Z5439 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),Z6216,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3471,Z7126,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R (R Z7454 u44 44) u80 80),(R u65 Z125 65)⟩,⟨Z1091,(R Z5117 u14 14),Z1091,Z1091⟩,⟨Z1846,(R Z5630 u103 103),Z1846,Z1846⟩,⟨(R u113 Z2558 113),Z6518,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4184 u14 14),(R Z7615 u44 44),(R u72 Z328 72)⟩,⟨Z1335,Z5226,Z1335,Z1335⟩,⟨Z2041,Z5800,Z2041,Z2041⟩,⟨Z2843,(R Z6716 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z539,(R Z4916 u14 14),Z7846,Z539⟩,⟨(R u60 Z1432 60),(R Z5345 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2238,Z6060,Z2238,Z2238⟩,⟨Z3208,(R Z6941 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z730,Z5022,Z730,Z730⟩,⟨Z1606,Z5479,Z1606,Z1606⟩,⟨(R u45 Z2384 45),(R Z6292 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3531,Z7205,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z7313 u44 44),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5057 u14 14) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5538 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2473,(R Z6344 u80 80),Z2473,Z2473⟩⟩,⟨⟨Z182,Z3826,(R Z7486 u80 80),Z182⟩,⟨Z1160,(R Z5150 u14 14),Z1160,Z1160⟩,⟨(R Z1920 u103 103),(R Z5709 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 (R u52 Z2645 52) 60),(R Z6576 u44 44),(R u60 (R u52 Z2645 52) 60),(R u60 (R u52 Z2645 52) 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4368 u63 63) u127 127),Z7725,(R u65 Z441 65)⟩,⟨Z1358,Z5262,Z1358,Z1358⟩,⟨Z2145,(R Z5853 u120 120),Z2145,Z2145⟩,⟨Z2979,(R (R Z6792 u64 64) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z563,(R Z4946 u84 84),Z563,Z563⟩,⟨(R u93 Z1484 93),(R Z5383 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z6120,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,Z7012,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R Z7402 u80 80),(R u1 Z44 1)⟩,⟨Z941,(R (R Z5075 u14 14) u84 84),Z941,Z941⟩,⟨Z1761,Z5570,Z1761,Z1761⟩,⟨(R u113 Z2508 113),Z6382,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3875,Z7523,(R (R Z269 u8 8) u14 14)⟩,⟨Z1191,(R (R (R Z5177 u14 14) u63 63) u127 127),Z1191,Z1191⟩,⟨Z1956,(R (R Z5737 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2743,(R Z6634 u44 44),Z2743,Z2743⟩⟩,⟨⟨Z496,(R (R Z4588 u63 63) u127 127),(R Z7769 u44 44),Z496⟩,⟨Z1393,(R Z5286 u103 103),Z1393,Z1393⟩,⟨Z2183,Z5974,Z2183,Z2183⟩,⟨(R (R Z3046 u124 124) u127 127),Z6836,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z594,Z4968,Z594,Z594⟩,⟨Z1500,Z5420,Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z6170,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,(R Z7080 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R (R Z7437 u44 44) u80 80),(R u1 Z91 1)⟩,⟨Z997,(R Z5095 u14 14),Z997,Z997⟩,⟨Z1818,(R (R Z5607 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u52 (R u49 Z2526 49) 52),Z6444,(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩⟩,⟨⟨Z291,(R (R Z4128 u14 14) u84 84),(R Z7549 u44 44),Z291⟩,⟨Z1304,(R Z5206 u84 84),Z1304,Z1304⟩,⟨Z1987,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1987,Z1987⟩,⟨Z2785,Z6683,Z2785,Z2785⟩⟩,⟨⟨Z512,(R (R (R Z4720 u63 63) u120 120) u127 127),Z7813,Z512⟩,⟨(R u60 Z1417 60),(R Z5317 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2221,Z6016,Z2221,Z2221⟩,⟨(R Z3179 u64 64),Z6887,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4994 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),(R Z5446 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),(R Z6236 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3491,Z7174,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R Z7459 u80 80),(R u65 Z129 65)⟩,⟨(R Z1118 u24 24),(R (R Z5123 u14 14) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1853,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1853,Z1853⟩,⟨(R u52 (R u49 Z2578 49) 52),(R Z6532 u64 64),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4222 u103 103),(R Z7632 u64 64),(R u72 Z334 72)⟩,⟨Z1342,Z5233,Z1342,Z1342⟩,⟨(R Z2052 u8 8),(R (R Z5806 u63 63) u127 127),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2893,(R Z6749 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z544,(R Z4921 u84 84),(R Z7852 u64 64),Z544⟩,⟨Z1442,(R (R Z5355 u84 84) u103 103),Z1442,Z1442⟩,⟨Z2269,Z6072,Z2269,Z2269⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6946,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z750,(R (R Z5028 u63 63) u127 127),Z750,Z750⟩,⟨(R Z1629 u64 64),Z5492,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u45 Z2397 45),(R Z6306 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3543,Z7240,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R Z7298 u80 80),(R u1 Z4 1)⟩,⟨Z776,Z5036,Z776,Z776⟩,⟨Z1639,(R (R Z5508 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2444,(R Z6318 u80 80),Z2444,Z2444⟩⟩,⟨⟨(R Z162 u8 8),Z3793,(R Z7466 u80 80),(R Z162 u8 8)⟩,⟨(R u88 Z1125 88),(R Z5136 u14 14),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1865 u116 116),(R Z5664 u103 103),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u49 Z2589 49),(R Z6542 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4275 u84 84),Z7702,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1347,Z5241,Z1347,Z1347⟩,⟨(R u72 Z2069 72),(R Z5821 u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2933 113),Z6774,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,Z4928,Z550,Z550⟩,⟨(R Z1462 u124 124),(R Z5366 u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2277,Z6092,Z2277,Z2277⟩,⟨Z3317,(R Z6952 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,Z7348,(R u65 Z32 65)⟩,⟨Z906,(R Z5063 u14 14),Z906,Z906⟩,⟨Z1735,(R Z5551 u103 103),Z1735,Z1735⟩,⟨(R Z2485 u80 80),Z6358,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z200 1),Z3833,Z7492,(R u1 Z200 1)⟩,⟨(R u88 Z1175 88),(R Z5158 u14 14),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1935,Z5719,Z1935,Z1935⟩,⟨Z2681,Z6592,Z2681,Z2681⟩⟩,⟨⟨Z469,Z4516,(R Z7734 u44 44),Z469⟩,⟨Z1370,(R Z5269 u103 103),Z1370,Z1370⟩,⟨(R Z2159 u44 44),(R (R (R Z5871 u63 63) u120 120) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2992,Z6801,Z2992,Z2992⟩⟩,⟨⟨Z568,Z4952,Z568,Z568⟩,⟨(R u93 Z1489 93),(R Z5397 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),Z6136,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3373,(R Z7033 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R (R Z7410 u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z979,(R (R Z5081 u14 14) u84 84),Z979,Z979⟩,⟨Z1786,(R Z5582 u120 120),Z1786,Z1786⟩,⟨(R u113 Z2513 113),Z6412,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3881,Z7534,(R u72 Z276 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5188 u14 14) u120 120),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1963,(R Z5748 u120 120),Z1963,Z1963⟩,⟨Z2755,(R Z6648 u44 44),Z2755,Z2755⟩⟩,⟨⟨Z501,(R (R Z4620 u63 63) u127 127),(R Z7780 u44 44),Z501⟩,⟨Z1406,(R Z5294 u120 120),Z1406,Z1406⟩,⟨Z2203,Z5990,Z2203,Z2203⟩,⟨(R Z3051 u127 127),(R Z6847 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z605,(R Z4975 u120 120),Z605,Z605⟩,⟨(R u29 Z1507 29),Z5431,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z6196,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,Z7086,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R Z7445 u80 80),(R u1 Z102 1)⟩,⟨(R u52 Z1005 52),(R (R (R Z5101 u14 14) u63 63) u127 127),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1825,(R Z5617 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6500,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z315,(R (R Z4158 u14 14) u103 103),Z7562,Z315⟩,⟨Z1322,(R Z5214 u103 103),Z1322,Z1322⟩,⟨Z2030,(R (R (R Z5785 u63 63) u120 120) u127 127),Z2030,Z2030⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6700 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z522,(R Z4907 u14 14),(R (R Z7826 u44 44) u64 64),Z522⟩,⟨Z1424,(R Z5329 u84 84),Z1424,Z1424⟩,⟨Z2229,(R Z6028 u64 64),Z2229,Z2229⟩,⟨Z3195,Z6924,Z3195,Z3195⟩⟩,⟨⟨(R Z718 u80 80),(R Z5008 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),Z5457,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2361 109),Z6254,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3500,(R Z7193 u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R Z7305 u80 80),(R u1 Z15 1)⟩,⟨Z796,(R Z5043 u120 120),Z796,Z796⟩,⟨(R u88 Z1650 88),(R Z5524 u103 103),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2459 u64 64),(R Z6332 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨(R Z166 u8 8),Z3800,(R (R Z7471 u44 44) u80 80),(R Z166 u8 8)⟩,⟨(R u88 Z1134 88),(R Z5142 u14 14),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1869 u116 116),(R Z5685 u103 103),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2613 113),Z6556,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4300 u84 84) u120 120),Z7708,(R (R u72 Z401 72) u80 80)⟩,⟨Z1351,Z5247,Z1351,Z1351⟩,⟨(R u45 Z2084 45),(R (R Z5833 u103 103) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2949 60),(R Z6783 u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z556,Z4935,Z556,Z556⟩,⟨(R u29 Z1468 29),(R Z5373 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2286,Z6106,Z2286,Z2286⟩,⟨Z3327,Z6957,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R (R Z7382 u44 44) u64 64),(R u1 Z37 1)⟩,⟨Z929,(R Z5067 u14 14),Z929,Z929⟩,⟨Z1750,Z5557,Z1750,Z1750⟩,⟨(R u49 Z2494 49),Z6368,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R Z7500 u64 64),(R u65 Z227 65)⟩,⟨(R u88 Z1180 88),(R (R Z5165 u14 14) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1943,(R Z5725 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z6604 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z483,Z4556,Z7745,Z483⟩,⟨Z1384,(R Z5277 u103 103),Z1384,Z1384⟩,⟨Z2170,Z5958,Z2170,Z2170⟩,⟨(R Z2996 u124 124),Z6813,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z576,Z4959,Z576,Z576⟩,⟨(R u93 Z1493 93),(R (R Z5404 u84 84) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z6150,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3380,Z7054,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R (R Z7416 u44 44) u80 80),(R u65 Z69 65)⟩,⟨(R Z984 u84 84),(R (R (R (R Z5087 u14 14) u63 63) u84 84) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1791,Z5589,Z1791,Z1791⟩,⟨(R u113 Z2517 113),Z6420,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4080,(R Z7539 u44 44),(R u72 Z284 72)⟩,⟨Z1254,(R Z5196 u84 84),Z1254,Z1254⟩,⟨Z1973,(R Z5757 u120 120),Z1973,Z1973⟩,⟨Z2770,(R (R Z6652 u44 44) u64 64),Z2770,Z2770⟩⟩,⟨⟨Z505,(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7790 u64 64),Z505⟩,⟨Z1410,Z5301,Z1410,Z1410⟩,⟨(R Z2211 u44 44),Z5998,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 (R u52 Z3067 52) 60),(R Z6856 u44 44),(R u60 (R u52 Z3067 52) 60),(R u60 (R u52 Z3067 52) 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4980,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1530 93),(R Z5435 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2329,(R Z6206 u44 44),Z2329,Z2329⟩,⟨Z3465,Z7092,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R Z7451 u80 80),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R (R Z5111 u14 14) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u52 Z1834 52),Z5623,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2555 113),(R Z6508 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4170 u14 14),Z7586,(R Z322 u8 8)⟩,⟨Z1329,Z5220,Z1329,Z1329⟩,⟨Z2035,(R (R (R Z5795 u63 63) u103 103) u127 127),Z2035,Z2035⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6712 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z533,(R (R Z4913 u14 14) u103 103),(R (R Z7832 u44 44) u64 64),Z533⟩,⟨(R u60 Z1429 60),(R Z5340 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2235,(R Z6042 u80 80),Z2235,Z2235⟩,⟨Z3202,(R Z6937 u80 80),Z3202,Z3202⟩⟩,⟨⟨Z722,Z5015,Z722,Z722⟩,⟨(R u93 Z1590 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2365 109),Z6274,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3506,(R Z7198 u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7310,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5052 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5533,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2467,(R Z6341 u80 80),Z2467,Z2467⟩⟩,⟨⟨Z176,Z3816,(R (R Z7482 u64 64) u80 80),Z176⟩,⟨Z1140,(R (R (R Z5147 u14 14) u63 63) u127 127),Z1140,Z1140⟩,⟨(R u109 Z1905 109),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),(R Z6568 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4332,(R Z7715 u44 44),(R u1 Z415 1)⟩,⟨Z1355,Z5259,Z1355,Z1355⟩,⟨Z2133,(R Z5848 u120 120),Z2133,Z2133⟩,⟨(R u60 Z2962 60),(R Z6788 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z560,(R Z4941 u84 84),Z560,Z560⟩,⟨(R u29 Z1477 29),(R (R Z5378 u84 84) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2292 u124 124),Z6115,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3339,Z6987,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z7398 u80 80),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),(R (R (R Z5072 u14 14) u63 63) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1757,(R (R Z5562 u103 103) u120 120),Z1757,Z1757⟩,⟨(R u49 Z2505 49),Z6372,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3868,(R Z7515 u44 44),Z247⟩,⟨(R u88 Z1184 88),(R (R (R (R Z5171 u14 14) u63 63) u103 103) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1948,Z5732,Z1948,Z1948⟩,⟨(R u113 Z2726 113),Z6620,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z491,(R Z4573 u120 120),Z7761,Z491⟩,⟨Z1390,Z5283,Z1390,Z1390⟩,⟨Z2178,Z5968,Z2178,Z2178⟩,⟨(R u60 Z3003 60),Z6831,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4965 u63 63) u127 127),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1497 93),(R (R (R (R Z5414 u63 63) u84 84) u120 120) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6160,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3386,(R Z7073 u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R Z7434 u80 80),Z88⟩,⟨Z991,(R Z5091 u14 14),Z991,Z991⟩,⟨(R Z1814 u103 103),Z5601,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u52 (R u49 Z2523 49) 52),Z6432,(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4120 u63 63) u127 127),Z7544,(R u72 Z288 72)⟩,⟨(R u93 Z1287 93),(R Z5201 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1978,(R Z5763 u103 103),Z1978,Z1978⟩,⟨(R Z2782 u120 120),Z6680,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z509,(R (R Z4692 u63 63) u127 127),Z7809,Z509⟩,⟨Z1414,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1414,Z1414⟩,⟨Z2218,Z6010,Z2218,Z2218⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6875,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4990 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1534 93),Z5441,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2334 45),(R Z6230 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3472,(R (R Z7157 u44 44) u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R Z7456 u80 80),(R u65 Z126 65)⟩,⟨Z1095,(R Z5118 u14 14),Z1095,Z1095⟩,⟨Z1848,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1848,Z1848⟩,⟨Z2575,Z6520,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z329 72),(R (R (R Z4188 u14 14) u63 63) u127 127),(R Z7616 u44 44),(R u72 Z329 72)⟩,⟨Z1336,(R Z5227 u103 103),Z1336,Z1336⟩,⟨Z2044,(R (R Z5801 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u52 Z2846 52),Z6720,(R u52 Z2846 52),(R u52 Z2846 52)⟩⟩,⟨⟨Z541,(R (R Z4917 u14 14) u120 120),(R Z7847 u64 64),Z541⟩,⟨(R u60 Z1433 60),(R Z5350 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2239,Z6062,Z2239,Z2239⟩,⟨Z3209,(R Z6942 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z732,Z5023,Z732,Z732⟩,⟨Z1612,(R (R Z5480 u63 63) u127 127),Z1612,Z1612⟩,⟨(R u45 Z2386 45),(R Z6294 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3533,Z7206,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,Z7315,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5058 u14 14),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨Z2475,(R (R Z6346 u64 64) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u72 Z185 72),Z3827,(R (R Z7487 u64 64) u80 80),(R u72 Z185 72)⟩,⟨Z1165,(R (R Z5153 u14 14) u120 120),Z1165,Z1165⟩,⟨Z1924,(R Z5713 u120 120),Z1924,Z1924⟩,⟨(R u60 (R u52 Z2646 52) 60),Z6582,(R u60 (R u52 Z2646 52) 60),(R u60 (R u52 Z2646 52) 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4444,(R Z7729 u64 64),(R u65 Z446 65)⟩,⟨Z1359,(R Z5264 u120 120),Z1359,Z1359⟩,⟨Z2154,(R Z5858 u120 120),Z2154,Z2154⟩,⟨Z2982,Z6793,Z2982,Z2982⟩⟩,⟨⟨Z564,(R Z4947 u84 84),Z564,Z564⟩,⟨(R u93 Z1485 93),(R (R Z5386 u84 84) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z6126,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3355,(R Z7015 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,(R Z7403 u80 80),(R u1 Z45 1)⟩,⟨Z957,(R (R Z5077 u14 14) u84 84),Z957,Z957⟩,⟨Z1762,(R (R Z5571 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u113 Z2509 113),Z6386,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3876,(R Z7524 u44 44),(R Z270 u8 8)⟩,⟨Z1192,(R (R Z5179 u14 14) u120 120),Z1192,Z1192⟩,⟨Z1957,(R Z5739 u120 120),Z1957,Z1957⟩,⟨Z2748,(R Z6636 u44 44),Z2748,Z2748⟩⟩,⟨⟨Z497,(R Z4592 u103 103),Z7771,Z497⟩,⟨Z1394,(R (R Z5288 u103 103) u120 120),Z1394,Z1394⟩,⟨Z2184,Z5978,Z2184,Z2184⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6838 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z595,Z4969,Z595,Z595⟩,⟨(R u29 Z1501 29),Z5422,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),(R Z6174 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3424,(R (R Z7081 u64 64) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R Z7439 u80 80),(R u1 Z92 1)⟩,⟨(R u52 Z998 52),(R Z5096 u14 14),(R u52 Z998 52),(R u52 Z998 52)⟩,⟨Z1819,Z5608,Z1819,Z1819⟩,⟨(R u49 Z2527 49),(R Z6448 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,(R Z4146 u14 14),(R Z7550 u44 44),Z293⟩,⟨Z1307,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1307,Z1307⟩,⟨Z1990,(R Z5770 u120 120),Z1990,Z1990⟩,⟨(R Z2786 u120 120),Z6684,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z515,(R (R Z4732 u63 63) u127 127),(R Z7816 u64 64),Z515⟩,⟨Z1419,(R Z5318 u84 84),Z1419,Z1419⟩,⟨Z2222,Z6020,Z2222,Z2222⟩,⟨(R Z3180 u64 64),Z6901,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4998 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),Z5447,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6238,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3493,Z7180,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R (R Z7460 u64 64) u80 80),(R u65 Z130 65)⟩,⟨(R Z1119 u24 24),(R Z5125 u14 14),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1855,(R (R Z5652 u63 63) u127 127),Z1855,Z1855⟩,⟨(R u52 (R u49 Z2579 49) 52),Z6534,(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4224 u103 103),Z7688,(R Z352 u103 103)⟩,⟨Z1343,(R (R Z5234 u63 63) u127 127),Z1343,Z1343⟩,⟨(R Z2053 u8 8),(R Z5812 u120 120),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u49 Z2895 49),Z6756,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z545,Z4922,Z545,Z545⟩,⟨Z1445,(R Z5357 u84 84),Z1445,Z1445⟩,⟨Z2270,(R Z6074 u44 44),Z2270,Z2270⟩,⟨(R (R Z3313 u124 124) u127 127),Z6948,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),(R Z5030 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z5493 u63 63) u127 127),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u109 Z2409 109),(R Z6310 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3563,(R Z7241 u44 44),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R Z7299 u80 80),(R u1 Z5 1)⟩,⟨Z783,(R Z5038 u120 120),Z783,Z783⟩,⟨(R u88 Z1643 88),Z5509,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2450,(R Z6320 u80 80),Z2450,Z2450⟩⟩,⟨⟨(R Z163 u8 8),Z3794,(R (R Z7467 u64 64) u80 80),(R Z163 u8 8)⟩,⟨Z1131,(R (R (R Z5137 u14 14) u63 63) u127 127),Z1131,Z1131⟩,⟨Z1866,(R Z5672 u103 103),Z1866,Z1866⟩,⟨(R u49 Z2590 49),(R Z6544 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4276 u84 84),Z7703,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1348,(R Z5243 u120 120),Z1348,Z1348⟩,⟨(R u72 Z2071 72),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2934 113),(R Z6779 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z551,Z4931,Z551,Z551⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5369 u84 84) u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2279,Z6096,Z2279,Z2279⟩,⟨Z3318,Z6954,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,Z7351,(R u65 Z34 65)⟩,⟨Z907,(R Z5064 u14 14),Z907,Z907⟩,⟨Z1736,Z5552,Z1736,Z1736⟩,⟨(R Z2486 u80 80),Z6360,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,Z7493,(R u1 Z206 1)⟩,⟨(R u88 Z1177 88),(R (R Z5161 u14 14) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1936,(R Z5721 u120 120),Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z6596,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z475,(R Z4524 u103 103),(R Z7741 u44 44),Z475⟩,⟨Z1374,(R Z5273 u120 120),Z1374,Z1374⟩,⟨(R Z2160 u44 44),Z5935,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2993 u124 124),(R Z6805 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z570,Z4955,Z570,Z570⟩,⟨(R u93 Z1490 93),(R (R Z5399 u84 84) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2304 45),Z6138,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3375,(R Z7035 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R Z7412 u80 80),(R u65 Z66 65)⟩,⟨Z981,(R (R Z5083 u14 14) u84 84),Z981,Z981⟩,⟨Z1787,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1787,Z1787⟩,⟨(R u113 Z2514 113),Z6414,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4050 u14 14),Z7535,(R u72 Z277 72)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R (R (R Z5189 u14 14) u63 63) u120 120) u127 127),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1969,(R (R (R Z5749 u63 63) u120 120) u127 127),Z1969,Z1969⟩,⟨Z2757,(R (R Z6649 u44 44) u64 64),Z2757,Z2757⟩⟩,⟨⟨Z502,(R Z4628 u103 103),(R (R Z7781 u44 44) u64 64),Z502⟩,⟨Z1407,Z5296,Z1407,Z1407⟩,⟨Z2204,Z5992,Z2204,Z2204⟩,⟨(R u60 (R u52 Z3054 52) 60),Z6848,(R u60 (R u52 Z3054 52) 60),(R u60 (R u52 Z3054 52) 60)⟩⟩,⟨⟨Z606,Z4977,Z606,Z606⟩,⟨(R u29 Z1509 29),Z5432,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),Z6200,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3462,Z7087,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R (R Z7446 u44 44) u80 80),(R u1 Z103 1)⟩,⟨(R u52 Z1009 52),(R Z5104 u14 14),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u52 Z1828 52),Z5618,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u49 Z2532 49),Z6502,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z316,(R (R Z4160 u14 14) u103 103),(R Z7581 u44 44),Z316⟩,⟨Z1323,Z5215,Z1323,Z1323⟩,⟨Z2031,(R Z5789 u103 103),Z2031,Z2031⟩,⟨(R (R Z2835 u120 120) u127 127),Z6704,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z524,(R Z4910 u14 14),(R Z7828 u44 44),Z524⟩,⟨Z1425,(R (R Z5332 u84 84) u103 103),Z1425,Z1425⟩,⟨Z2230,Z6032,Z2230,Z2230⟩,⟨Z3196,(R Z6932 u80 80),Z3196,Z3196⟩⟩,⟨⟨(R Z719 u80 80),Z5010,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5460 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),Z6258,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3501,(R Z7194 u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R (R Z7306 u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z798 u8 8) u14 14),Z5045,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R Z1655 u80 80),(R Z5528 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6334 u80 80),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨(R Z167 u8 8),Z3801,(R (R Z7472 u44 44) u80 80),(R Z167 u8 8)⟩,⟨(R u88 Z1136 88),(R Z5143 u14 14),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1870 u116 116),(R (R (R Z5686 u63 63) u103 103) u127 127),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2614 113),Z6560,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,(R Z4308 u84 84),Z7709,Z406⟩,⟨Z1352,Z5251,Z1352,Z1352⟩,⟨(R u109 Z2110 109),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2952,(R Z6784 u80 80),Z2952,Z2952⟩⟩,⟨⟨Z557,(R (R Z4936 u63 63) u127 127),Z557,Z557⟩,⟨(R u29 Z1470 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2289 u124 124),(R Z6110 u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3328,(R Z6958 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z7390,(R u1 Z38 1)⟩,⟨(R Z930 u84 84),(R Z5068 u14 14),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1751,(R (R Z5558 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u49 Z2497 49),Z6369,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,Z7512,(R u65 Z232 65)⟩,⟨(R u88 Z1181 88),(R (R Z5166 u14 14) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1945,(R (R Z5728 u103 103) u120 120),Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6610,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z486,(R Z4557 u103 103),(R Z7747 u64 64),Z486⟩,⟨Z1385,Z5278,Z1385,Z1385⟩,⟨Z2173,Z5960,Z2173,Z2173⟩,⟨(R Z2998 u124 124),(R Z6817 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z577,Z4960,Z577,Z577⟩,⟨(R u93 Z1494 93),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z6152,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3382,(R Z7068 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R Z7418 u80 80),(R u65 Z70 65)⟩,⟨(R Z985 u84 84),(R Z5088 u14 14),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1800,(R (R Z5597 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u113 Z2518 113),(R Z6422 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4084,Z7541,(R u72 Z285 72)⟩,⟨(R u29 Z1255 29),(R Z5197 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z5759,Z1974,Z1974⟩,⟨Z2777,Z6674,Z2777,Z2777⟩⟩,⟨⟨Z506,Z4668,(R Z7796 u64 64),Z506⟩,⟨Z1411,(R (R Z5302 u63 63) u127 127),Z1411,Z1411⟩,⟨(R Z2212 u44 44),Z6000,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6858,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4981,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),Z5436,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),(R Z6208 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,Z7093,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R (R Z7452 u64 64) u80 80),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z5114 u14 14) u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u52 Z1837 52),(R (R Z5624 u63 63) u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u113 Z2556 113),Z6514,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4172 u14 14),(R Z7587 u64 64),(R Z323 u8 8)⟩,⟨Z1330,(R (R Z5221 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2036,Z5796,Z2036,Z2036⟩,⟨(R (R Z2839 u103 103) u127 127),Z6714,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z534,(R Z4914 u14 14),Z7844,Z534⟩,⟨Z1430,(R Z5341 u84 84),Z1430,Z1430⟩,⟨Z2236,Z6046,Z2236,Z2236⟩,⟨Z3205,(R Z6938 u80 80),Z3205,Z3205⟩⟩,⟨⟨Z724,(R Z5017 u120 120),Z724,Z724⟩,⟨(R u93 Z1591 93),Z5474,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,Z6278,Z2382,Z2382⟩,⟨Z3527,(R Z7200 u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z7311,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5053 u63 63) u120 120) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2469,(R Z6342 u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u72 Z178 72),Z3818,(R Z7484 u80 80),(R u72 Z178 72)⟩,⟨Z1146,(R Z5148 u14 14),Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R (R Z5707 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2626 u116 116),Z6572,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4336,(R Z7716 u44 44),(R u65 Z434 65)⟩,⟨Z1356,(R Z5260 u103 103),Z1356,Z1356⟩,⟨Z2136,(R (R (R Z5849 u63 63) u120 120) u127 127),Z2136,Z2136⟩,⟨Z2965,(R Z6790 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z561,(R Z4942 u84 84),Z561,Z561⟩,⟨(R u29 Z1479 29),(R Z5380 u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2293 u124 124),Z6116,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3351,Z7001,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7400 u80 80),(R u1 Z42 1)⟩,⟨Z934,(R (R Z5073 u14 14) u84 84),Z934,Z934⟩,⟨Z1759,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1759,Z1759⟩,⟨(R u113 Z2506 113),(R Z6374 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z257,Z3873,(R Z7521 u64 64),Z257⟩,⟨Z1186,(R (R Z5174 u14 14) u120 120),Z1186,Z1186⟩,⟨Z1950,(R Z5734 u120 120),Z1950,Z1950⟩,⟨Z2734,Z6624,Z2734,Z2734⟩⟩,⟨⟨Z492,(R Z4576 u120 120),(R Z7762 u64 64),Z492⟩,⟨Z1391,(R (R Z5284 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2179,(R Z5970 u80 80),Z2179,Z2179⟩,⟨(R u60 Z3009 60),(R Z6832 u44 44),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z589 u44 44),Z4966,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1498 93),(R (R (R Z5417 u63 63) u84 84) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z6164,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3413,(R Z7074 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R Z7435 u80 80),(R u1 Z89 1)⟩,⟨Z992,(R Z5093 u14 14),Z992,Z992⟩,⟨Z1815,(R Z5604 u120 120),Z1815,Z1815⟩,⟨(R u52 (R u49 Z2524 49) 52),Z6436,(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4124 u14 14),(R Z7545 u64 64),(R u72 Z289 72)⟩,⟨(R u93 Z1292 93),(R Z5202 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1983,(R (R Z5764 u103 103) u120 120),Z1983,Z1983⟩,⟨(R Z2783 u120 120),Z6681,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z510,(R (R Z4708 u63 63) u127 127),Z7810,Z510⟩,⟨Z1415,(R (R Z5312 u63 63) u127 127),Z1415,Z1415⟩,⟨Z2219,Z6012,Z2219,Z2219⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6876,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z617 u80 80),Z4991,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),(R Z6232 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3488,Z7165,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R Z7457 u80 80),(R u65 Z127 65)⟩,⟨Z1114,(R (R Z5119 u14 14) u103 103),Z1114,Z1114⟩,⟨Z1849,(R (R Z5642 u63 63) u127 127),Z1849,Z1849⟩,⟨(R u52 (R u49 Z2576 49) 52),Z6524,(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4191 u84 84),(R (R Z7617 u44 44) u64 64),(R u72 Z331 72)⟩,⟨Z1337,Z5228,Z1337,Z1337⟩,⟨Z2047,(R Z5803 u120 120),Z2047,Z2047⟩,⟨(R u52 Z2852 52),Z6722,(R u52 Z2852 52),(R u52 Z2852 52)⟩⟩,⟨⟨Z542,(R Z4919 u14 14),(R Z7848 u64 64),Z542⟩,⟨Z1434,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1434,Z1434⟩,⟨Z2240,Z6064,Z2240,Z2240⟩,⟨Z3306,(R Z6944 u80 80),Z3306,Z3306⟩⟩,⟨⟨Z747,(R Z5025 u120 120),Z747,Z747⟩,⟨(R Z1627 u24 24),(R (R (R Z5487 u63 63) u103 103) u127 127),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u45 Z2393 45),(R Z6298 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3538,Z7207,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z7317,(R u65 Z27 65)⟩,⟨Z883,(R Z5059 u14 14),Z883,Z883⟩,⟨Z1723,(R (R Z5541 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2478,(R (R Z6348 u64 64) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R Z191 u84 84),Z3829,(R (R Z7488 u64 64) u80 80),(R Z191 u84 84)⟩,⟨Z1167,(R Z5155 u14 14),Z1167,Z1167⟩,⟨Z1925,(R (R Z5716 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u52 Z2647 52),Z6584,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨(R u65 Z447 65),Z4464,(R Z7731 u64 64),(R u65 Z447 65)⟩,⟨Z1360,Z5266,Z1360,Z1360⟩,⟨Z2156,(R (R (R Z5859 u63 63) u120 120) u127 127),Z2156,Z2156⟩,⟨Z2989,Z6795,Z2989,Z2989⟩⟩,⟨⟨Z565,(R (R Z4948 u84 84) u120 120),Z565,Z565⟩,⟨(R u93 Z1486 93),(R Z5388 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z6130,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3357,(R (R Z7021 u44 44) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R (R Z7404 u44 44) u80 80),(R u65 Z62 65)⟩,⟨Z959,(R (R Z5078 u14 14) u84 84),Z959,Z959⟩,⟨Z1763,(R Z5573 u120 120),Z1763,Z1763⟩,⟨(R u113 Z2510 113),(R Z6400 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3877,Z7529,(R (R Z271 u8 8) u14 14)⟩,⟨Z1193,(R Z5181 u14 14),Z1193,Z1193⟩,⟨Z1960,Z5741,Z1960,Z1960⟩,⟨Z2749,(R Z6640 u44 44),Z2749,Z2749⟩⟩,⟨⟨Z498,Z4593,Z7772,Z498⟩,⟨Z1395,(R Z5290 u103 103),Z1395,Z1395⟩,⟨Z2185,Z5980,Z2185,Z2185⟩,⟨(R (R Z3048 u124 124) u127 127),Z6839,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z599,Z4970,Z599,Z599⟩,⟨(R u29 Z1502 29),Z5424,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z6184,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,Z7082,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R Z7442 u80 80),(R u1 Z99 1)⟩,⟨(R u52 Z999 52),(R Z5097 u14 14),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u52 Z1821 52),(R Z5609 u103 103),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u49 Z2528 49),Z6494,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z298,(R Z4148 u14 14),(R (R Z7551 u44 44) u64 64),Z298⟩,⟨Z1310,Z5209,Z1310,Z1310⟩,⟨Z1995,Z5772,Z1995,Z1995⟩,⟨Z2787,(R Z6688 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z517,(R Z4904 u14 14),(R Z7823 u44 44),Z517⟩,⟨(R u60 Z1420 60),(R (R Z5323 u84 84) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2223,Z6022,Z2223,Z2223⟩,⟨(R Z3181 u64 64),(R Z6902 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5001 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z5452,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),Z6242,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3495,Z7183,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3767,(R (R Z7461 u44 44) u80 80),Z139⟩,⟨Z1120,(R (R (R Z5126 u14 14) u63 63) u127 127),Z1120,Z1120⟩,⟨Z1857,Z5654,Z1857,Z1857⟩,⟨(R u49 Z2586 49),Z6536,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4252 u63 63) u127 127),Z7689,(R u88 (R u72 Z382 72) 88)⟩,⟨Z1344,Z5236,Z1344,Z1344⟩,⟨(R Z2055 u8 8),(R (R (R Z5813 u63 63) u120 120) u127 127),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2916,(R Z6757 u44 44),Z2916,Z2916⟩⟩,⟨⟨Z546,Z4923,Z546,Z546⟩,⟨Z1451,(R (R Z5359 u84 84) u120 120),Z1451,Z1451⟩,⟨Z2272,(R Z6076 u44 44),Z2272,Z2272⟩,⟨(R (R Z3314 u120 120) u127 127),Z6949,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5032 u103 103) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z5495 u120 120),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u109 Z2412 109),(R Z6312 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3564,Z7285,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R (R Z7300 u44 44) u80 80),(R u1 Z6 1)⟩,⟨Z784,Z5040,Z784,Z784⟩,⟨Z1645,Z5519,Z1645,Z1645⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6322 u44 44) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R Z164 u8 8),Z3795,(R (R Z7469 u44 44) u80 80),(R Z164 u8 8)⟩,⟨(R u88 Z1132 88),(R (R Z5140 u14 14) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1867 u116 116),(R (R Z5679 u63 63) u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u49 Z2591 49),Z6550,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4280 u84 84),(R Z7704 u64 64),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1349,Z5245,Z1349,Z1349⟩,⟨(R u72 Z2074 72),(R (R Z5824 u103 103) u120 120),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2946,(R Z6780 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z554,Z4932,Z554,Z554⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5371 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2281,(R Z6100 u64 64),Z2281,Z2281⟩,⟨Z3319,Z6955,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z7372,Z35⟩,⟨Z908,(R (R Z5065 u14 14) u103 103),Z908,Z908⟩,⟨Z1737,Z5553,Z1737,Z1737⟩,⟨(R Z2487 u80 80),Z6362,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R Z7494 u44 44),(R u65 Z221 65)⟩,⟨(R u88 Z1178 88),(R Z5163 u14 14),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1937,Z5723,Z1937,Z1937⟩,⟨Z2705,(R Z6598 u64 64),Z2705,Z2705⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4552 u63 63) u127 127),Z7743,(R Z480 u14 14)⟩,⟨Z1380,Z5275,Z1380,Z1380⟩,⟨(R Z2162 u44 44),Z5954,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2994 u124 124),Z6807,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z571,Z4957,Z571,Z571⟩,⟨(R u93 Z1491 93),(R Z5401 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2305 45),Z6140,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3376,Z7039,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3686,(R Z7414 u80 80),(R u65 Z67 65)⟩,⟨Z982,(R (R (R Z5084 u14 14) u84 84) u120 120),Z982,Z982⟩,⟨Z1788,(R (R Z5586 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u113 Z2515 113),Z6416,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z281,(R Z4052 u14 14),Z7536,Z281⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R (R Z5192 u14 14) u63 63) u127 127),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1971,(R (R Z5752 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2768,(R (R Z6650 u44 44) u64 64),Z2768,Z2768⟩⟩,⟨⟨Z503,(R (R Z4636 u103 103) u120 120),Z7787,Z503⟩,⟨Z1408,(R (R Z5297 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2207,Z5994,Z2207,Z2207⟩,⟨(R u60 Z3056 60),(R Z6849 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z607,(R (R Z4978 u63 63) u127 127),Z607,Z607⟩,⟨(R u93 Z1527 93),Z5433,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2326 109),Z6202,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3463,(R Z7088 u44 44),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3738,(R Z7448 u80 80),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),(R (R Z5107 u14 14) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u52 Z1830 52),Z5619,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u113 Z2553 113),Z6504,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z320,(R Z4164 u14 14),Z7583,Z320⟩,⟨Z1327,Z5216,Z1327,Z1327⟩,⟨Z2032,(R (R Z5792 u103 103) u120 120),Z2032,Z2032⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6706 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z525,(R Z4911 u14 14),(R Z7830 u44 44),Z525⟩,⟨(R u60 Z1426 60),(R Z5338 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2232,Z6036,Z2232,Z2232⟩,⟨Z3197,(R Z6933 u80 80),Z3197,Z3197⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5011 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),(R Z6266 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3503,(R (R Z7195 u44 44) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,Z7307,(R u65 Z19 65)⟩,⟨(R (R Z799 u8 8) u14 14),(R (R Z5046 u63 63) u127 127),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5530,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z6338 u80 80),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z172 72),Z3811,(R (R (R Z7473 u44 44) u64 64) u80 80),(R u72 Z172 72)⟩,⟨(R u88 Z1137 88),(R (R Z5144 u14 14) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1871,(R (R Z5692 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6564,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4310 u63 63) u84 84) u127 127),Z7710,(R u1 Z408 1)⟩,⟨Z1353,Z5256,Z1353,Z1353⟩,⟨(R u109 Z2116 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2958 60),(R Z6785 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z558,(R Z4939 u84 84),Z558,Z558⟩,⟨(R u29 Z1471 29),(R Z5375 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2290,Z6113,Z2290,Z2290⟩,⟨Z3333,Z6982,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R Z7391 u64 64),(R u1 Z39 1)⟩,⟨(R Z931 u84 84),(R (R Z5069 u14 14) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1753,(R Z5559 u103 103),Z1753,Z1753⟩,⟨(R u49 Z2498 49),Z6370,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3864,Z7513,(R u65 Z233 65)⟩,⟨(R u88 Z1182 88),(R (R (R Z5168 u14 14) u103 103) u120 120),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1946,(R Z5730 u103 103),Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z6612,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z488,(R Z4558 u103 103),(R (R Z7753 u44 44) u64 64),Z488⟩,⟨Z1388,Z5279,Z1388,Z1388⟩,⟨Z2176,Z5964,Z2176,Z2176⟩,⟨Z2999,Z6829,Z2999,Z2999⟩⟩,⟨⟨Z579,(R Z4962 u120 120),Z579,Z579⟩,⟨(R u93 Z1495 93),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z6154,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3384,(R Z7069 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R Z7421 u80 80),(R u65 Z71 65)⟩,⟨(R Z986 u84 84),(R Z5089 u14 14),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1812 u103 103),Z5599,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2521 113),(R Z6424 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4092 u103 103),Z7542,(R u72 Z286 72)⟩,⟨(R u93 Z1281 93),(R Z5198 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R (R Z5760 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2780,Z6676,Z2780,Z2780⟩⟩,⟨⟨Z507,(R (R Z4672 u63 63) u127 127),(R Z7798 u44 44),Z507⟩,⟨Z1412,(R Z5303 u120 120),Z1412,Z1412⟩,⟨(R Z2214 u44 44),(R Z6002 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6862 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z614 u80 80),Z4984,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1532 93),Z5437,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2331 45),Z6214,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3470,(R Z7094 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R Z7453 u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),(R Z5116 u14 14),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,(R (R Z5628 u103 103) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2557 113),Z6516,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4176 u14 14) u120 120),Z7607,(R Z325 u8 8)⟩,⟨Z1333,Z5224,Z1333,Z1333⟩,⟨Z2038,(R Z5798 u120 120),Z2038,Z2038⟩,⟨(R u52 Z2841 52),Z6715,(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨Z536,(R Z4915 u14 14),(R Z7845 u64 64),Z536⟩,⟨(R u60 Z1431 60),(R Z5342 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2237,Z6052,Z2237,Z2237⟩,⟨Z3207,(R (R Z6939 u44 44) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z729,(R Z5021 u103 103),Z729,Z729⟩,⟨(R u93 Z1593 93),Z5475,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),Z6286,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3528,(R (R Z7201 u64 64) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z7312,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5056 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5535,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2472,(R Z6343 u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u72 Z180 72),Z3823,(R (R Z7485 u64 64) u80 80),(R u72 Z180 72)⟩,⟨Z1148,(R (R Z5149 u14 14) u103 103),Z1148,Z1148⟩,⟨(R u109 Z1917 109),Z5708,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 (R u52 Z2637 52) 60),(R Z6574 u44 44),(R u60 (R u52 Z2637 52) 60),(R u60 (R u52 Z2637 52) 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4356 u120 120),(R (R Z7717 u44 44) u64 64),(R u65 Z440 65)⟩,⟨Z1357,Z5261,Z1357,Z1357⟩,⟨Z2144,(R (R Z5852 u63 63) u127 127),Z2144,Z2144⟩,⟨Z2978,(R Z6791 u80 80),Z2978,Z2978⟩⟩,⟨⟨Z562,(R (R Z4944 u84 84) u103 103),Z562,Z562⟩,⟨(R u29 Z1483 29),(R (R (R Z5381 u63 63) u84 84) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2294 u124 124),Z6118,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3352,(R Z7009 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7401 u80 80),(R u1 Z43 1)⟩,⟨Z936,(R (R Z5074 u14 14) u84 84),Z936,Z936⟩,⟨Z1760,(R Z5568 u120 120),Z1760,Z1760⟩,⟨(R u113 Z2507 113),(R Z6376 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3874,Z7522,(R (R Z268 u8 8) u14 14)⟩,⟨Z1187,(R Z5176 u14 14),Z1187,Z1187⟩,⟨Z1951,Z5736,Z1951,Z1951⟩,⟨Z2737,(R Z6628 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z495,Z4584,(R Z7767 u64 64),Z495⟩,⟨Z1392,(R Z5285 u103 103),Z1392,Z1392⟩,⟨Z2182,(R Z5972 u80 80),Z2182,Z2182⟩,⟨Z3045,Z6834,Z3045,Z3045⟩⟩,⟨⟨Z593,Z4967,Z593,Z593⟩,⟨(R u93 Z1499 93),Z5419,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),(R Z6168 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,(R (R Z7075 u44 44) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R Z7436 u80 80),(R u1 Z90 1)⟩,⟨(R u52 Z993 52),(R (R Z5094 u14 14) u103 103),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R Z1817 u103 103),Z5606,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u52 (R u49 Z2525 49) 52),Z6440,(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩⟩,⟨⟨Z290,(R (R Z4126 u14 14) u84 84),(R Z7548 u44 44),Z290⟩,⟨(R u93 Z1293 93),(R (R Z5204 u84 84) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1984,(R Z5766 u103 103),Z1984,Z1984⟩,⟨(R Z2784 u120 120),Z6682,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z511,(R (R (R Z4718 u63 63) u120 120) u127 127),(R Z7811 u64 64),Z511⟩,⟨Z1416,(R Z5314 u84 84),Z1416,Z1416⟩,⟨Z2220,Z6014,Z2220,Z2220⟩,⟨Z3158,(R Z6877 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z618,Z4992,Z618,Z618⟩,⟨(R u93 Z1536 93),Z5443,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),(R Z6234 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3489,(R Z7172 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R Z7458 u80 80),(R u65 Z128 65)⟩,⟨(R Z1117 u24 24),(R Z5120 u14 14),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1851,(R Z5648 u120 120),Z1851,Z1851⟩,⟨(R u52 (R u49 Z2577 49) 52),Z6528,(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩⟩,⟨⟨(R u72 Z332 72),Z4212,Z7625,(R u72 Z332 72)⟩,⟨Z1341,(R Z5231 u120 120),Z1341,Z1341⟩,⟨Z2051,Z5805,Z2051,Z2051⟩,⟨(R (R Z2864 u24 24) u64 64),Z6723,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z543,(R (R (R Z4920 u14 14) u63 63) u127 127),(R Z7851 u64 64),Z543⟩,⟨Z1440,(R Z5353 u84 84),Z1440,Z1440⟩,⟨Z2241,Z6068,Z2241,Z2241⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z6945 u64 64) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z748,Z5027,Z748,Z748⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5490 u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2395 45),(R Z6300 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3542,(R Z7208 u44 44),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,Z7343,(R u65 Z28 65)⟩,⟨Z894,(R Z5060 u14 14),Z894,Z894⟩,⟨Z1733,(R Z5547 u120 120),Z1733,Z1733⟩,⟨(R Z2483 u80 80),Z6350,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z194,Z3830,Z7490,Z194⟩,⟨(R Z1170 u24 24),(R (R (R Z5156 u14 14) u63 63) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1930,(R Z5717 u103 103),Z1930,Z1930⟩,⟨(R u60 (R u52 Z2648 52) 60),Z6586,(R u60 (R u52 Z2648 52) 60),(R u60 (R u52 Z2648 52) 60)⟩⟩,⟨⟨Z455,(R (R Z4468 u63 63) u127 127),(R Z7732 u64 64),Z455⟩,⟨Z1368,(R (R Z5267 u63 63) u127 127),Z1368,Z1368⟩,⟨(R Z2157 u44 44),(R (R Z5862 u63 63) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2990,Z6798,Z2990,Z2990⟩⟩,⟨⟨Z566,(R Z4950 u84 84),Z566,Z566⟩,⟨(R u93 Z1487 93),(R (R (R Z5389 u63 63) u84 84) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2300 45),Z6132,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3359,Z7029,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R Z7408 u80 80),(R u65 Z63 65)⟩,⟨Z960,(R (R Z5079 u14 14) u84 84),Z960,Z960⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z6406,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3878,Z7531,(R (R Z273 u8 8) u14 14)⟩,⟨Z1200,(R (R (R Z5182 u14 14) u63 63) u127 127),Z1200,Z1200⟩,⟨Z1961,(R (R Z5742 u63 63) u127 127),Z1961,Z1961⟩,⟨Z2750,(R Z6642 u44 44),Z2750,Z2750⟩⟩,⟨⟨Z499,Z4596,(R Z7775 u64 64),Z499⟩,⟨Z1396,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1396,Z1396⟩,⟨Z2187,Z5986,Z2187,Z2187⟩,⟨(R Z3049 u124 124),Z6840,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z600,Z4972,Z600,Z600⟩,⟨(R u29 Z1504 29),(R Z5427 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6192,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,Z7084,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R (R Z7443 u64 64) u80 80),(R u1 Z100 1)⟩,⟨Z1003,(R (R Z5098 u14 14) u120 120),Z1003,Z1003⟩,⟨Z1822,(R Z5613 u120 120),Z1822,Z1822⟩,⟨(R u49 Z2529 49),Z6496,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,(R Z4152 u14 14),Z7559,Z300⟩,⟨Z1315,Z5211,Z1315,Z1315⟩,⟨Z1996,(R Z5775 u120 120),Z1996,Z1996⟩,⟨Z2797,Z6692,Z2797,Z2797⟩⟩,⟨⟨Z518,(R (R Z4905 u14 14) u84 84),(R Z7824 u44 44),Z518⟩,⟨(R u60 Z1422 60),(R Z5325 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2224,Z6024,Z2224,Z2224⟩,⟨(R Z3182 u64 64),Z6903,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5004 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),Z6244,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3496,(R Z7188 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3773,(R Z7463 u80 80),Z141⟩,⟨(R Z1121 u24 24),(R Z5127 u14 14),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1859,Z5661,Z1859,Z1859⟩,⟨(R u49 Z2587 49),Z6538,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4256 u84 84),Z7692,(R u72 Z383 72)⟩,⟨Z1345,Z5238,Z1345,Z1345⟩,⟨(R Z2056 u8 8),(R (R Z5816 u63 63) u127 127),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2921 113),Z6759,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z547,Z4926,Z547,Z547⟩,⟨(R Z1460 u84 84),(R (R (R Z5362 u63 63) u84 84) u127 127),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2273,Z6082,Z2273,Z2273⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6950,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),(R Z5034 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z5498 u63 63) u127 127),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u109 Z2421 109),(R Z6314 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3566,Z7287,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32727 ok32727)
