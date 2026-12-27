import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31674 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990895282651824268) (lf 8265006115321614434320) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4094074909) (lf 8855446056262632734764) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 134151425392676) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760533807327459983364) (lf 900809545872900120) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999399) (lf 9298167903037351002136) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 117659958689846) (lf 15503777927) (lf 15503777927)) (lf 68727060930637)) (node (node (lf 9731956871) (lf 95662612267043) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260774) (lf 123155772080156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583899665) (lf 7969732104954111623176) (lf 7583899665) (lf 7583899665)) (lf 1112522164304265398)) (node (node (lf 84022336846697872777953286) (lf 1135024764781297750) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968418967) (lf 9297933724652820332584) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509769) (lf 127553416003606) (lf 123709622509769) (lf 123709622509769)) (lf 3473693))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 138548129792016) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 7379562416274619760686) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 118759604551736) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 774708756574732316) (lf 110511187435657) (lf 110511187435657)) (node (lf 828755251310133384) (lf 9297915703657241051164) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259970569) (lf 117660629778496) (lf 57729259970569) (lf 57729259970569)) (lf 1135037413930598572)) (node (node (lf 1224988445433233416) (lf 12080930868) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1482805) (lf 7895981169550786134046) (lf 1482805) (lf 1482805)) (node (lf 16443400341) (lf 8707908112678497615880) (lf 16443400341) (lf 16443400341)) (lf 1711436585663037500)) (node (node (lf 118209782210711) (lf 7379382255796850196496) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772715033) (lf 900812289551695912) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 127554355527716) (lf 1728715) (lf 1728715)) (lf 3457321))) (node (node (node (lf 11074117765) (lf 878287698908119056) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 7379454317788934766616) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 7896026217641687826484) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 9002902921859335503928) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 819744752982736926) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 95667980976156) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258696) (lf 14362001484) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16175194349)) (node (node (lf 1220629) (lf 1008911876090257472) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 7379517371482252951582) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 90169349013516) (lf 65426915254343) (lf 65426915254343)) (lf 16107962560)) (node (node (lf 48929945329673) (lf 711647911062257680) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719529) (lf 6641611587432091074604) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338135) (lf 1998964) (lf 6510338135) (lf 6510338135)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 1134986279256612880) (lf 9597689991) (lf 9597689991)) (node (lf 100616656707719) (lf 9297969744653746339864) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 123157382692916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132506789388457)) (node (node (lf 6346382602072256233604) (lf 810742501865848876) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 105563585773596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040648847) (lf 8559919828922833928200) (lf 16040648847) (lf 16040648847)) (lf 16980549875)) (node (node (lf 99516071190661) (lf 13422362691) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 1134993975838081054) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 135249460641806) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162383)) (node (node (lf 828746454143238280) (lf 6715398548333900709904) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516139) (lf 100067101294636) (lf 516139) (lf 516139)) (node (lf 843877) (lf 135253218738246) (lf 843877) (lf 843877)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 1288081174635470870) (lf 8855337954478412857360) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8389107741) (lf 131952938975276) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 8560181053094384680996) (lf 7047258149) (lf 7047258149))) (node (node (lf 92918464454791) (lf 963859940656201752) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112224777) (lf 6641539521041959993372) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964805) (lf 138550679928886) (lf 48933166964805) (lf 48933166964805)) (lf 68726792233005)) (node (node (lf 96217938911371) (lf 11677319203) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 6346436652957855711262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271053890682896) (lf 7969741112153366380552) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 7986913337)) (node (node (lf 118207768879251) (lf 1135030262339436640) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 95668786282536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 6789149499130388987926) (lf 15101272217) (lf 15101272217)) (lf 3408159))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 7895909108658213191704) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 105564793733166) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 135252279214136) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379382255801213173892) (lf 864780749122306076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936279962468488) (lf 6715389547731715719196) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502125765) (lf 131954281152576) (lf 119310502125765) (lf 119310502125765)) (lf 132507192090799)) (node (node (lf 79724123619464) (lf 963870386754863158) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987297813) (lf 94568603549726) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449541) (lf 78074720927756) (lf 16443449541) (lf 16443449541)) (lf 16980549869)) (node (node (lf 7896026205551489900690) (lf 83572547584016) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953542169) (lf 1080956277062467624) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389402717) (lf 107763280150566) (lf 8389402717) (lf 8389402717)) (lf 3359023))) (node (node (node (lf 13221798021) (lf 810737552788455440) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 8264916047727113371672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575609) (lf 8265006135112823734324) (lf 12953575609) (lf 12953575609)) (node (lf 9076870068535266164902) (lf 9002902928456405270596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143965709) (lf 1134996726899245086) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 9297969746852769595420) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 16107044940) (lf 1663115) (lf 1663115)) (lf 7986913395)) (node (node (lf 29139004465157) (lf 1135014321366990912) (lf 29139004465157) (lf 29139004465157)) (node (lf 6936804533563976614036) (lf 100066161770526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 134149814779916) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3219847)) (node (node (lf 10330573028832560988180) (lf 7379454313390888255504) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288703129) (lf 783720898263105580) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843423) (lf 118759604551736) (lf 1843423) (lf 1843423)) (lf 3408193))) (node (node (node (lf 10134610055) (lf 734172511369134104) (lf 10134610055) (lf 10134610055)) (node (lf 127005875364007) (lf 100065759117336) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495621) (lf 864791189114060854) (lf 13490495621) (lf 13490495621)) (lf 1080992019110461608)) (node (node (lf 774704907278172292) (lf 963864889196724268) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 9298059818845317169180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855441318030) (lf 8707529810309797806088) (lf 130855441318030) (lf 130855441318030)) (lf 139104664461493)) (node (node (lf 10537312389) (lf 123151745384515) (lf 10537312389) (lf 10537312389)) (node (lf 93696104703966975552176150) (lf 9298122870339612098590) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288983) (lf 101165002326036) (lf 6510288983) (lf 6510288983)) (lf 3277077)) (node (node (lf 972878684850667656) (lf 8264925050528321617936) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548467) (lf 8855301941074556616748) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 134154915053656) (lf 1990885) (lf 1990885)) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 104464276177038) (lf 1080943082922934288) (lf 104464276177038) (lf 104464276177038)) (node (lf 16980123837) (lf 8264952088618760306734) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 127554489745446) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261111943) (lf 1134996726496591896) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 8855148809891132719132) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047028807) (lf 109964048269376) (lf 7047028807) (lf 7047028807)) (lf 139104396091621)) (node (node (lf 10671480967) (lf 864790095440904244) (lf 10671480967) (lf 10671480967)) (node (lf 92487031301390908245950482) (lf 8264898036627138740254) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728659) (lf 134149546344456) (lf 1728659) (lf 1728659)) (lf 7047159865)) (node (node (lf 100615582834823) (lf 1135039058432458864) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 7379517376979811090472) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 9076626829067826954262) (lf 778333) (lf 778333)) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 6346391613663047041048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 11677564974) (lf 12953575583) (lf 12953575583)) (node (lf 7986798663) (lf 130855172161606) (lf 7986798663) (lf 7986798663))) (node (node (lf 7379454317793767399556) (lf 107212853313564) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3154468875) (lf 9297933718055750565916) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147913) (lf 1135017065582264392) (lf 128106595147913) (lf 128106595147913)) (lf 16040943791)) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 8855220868584682405918) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443285653) (lf 91268860657676) (lf 16443285653) (lf 16443285653)) (lf 16980517089)) (node (node (lf 1253401) (lf 7084252365015470014480) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 9298122875837170237480) (lf 3825639449) (lf 3825639449)) (node (lf 8389369885) (lf 130853024677926) (lf 8389369885) (lf 8389369885)) (lf 3391797))) (node (node (node (lf 1543577607) (lf 89619861962768) (lf 1543577607) (lf 1543577607)) (node (lf 30239724216359) (lf 8264925054926368129048) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 109963242962996) (lf 581699) (lf 581699)) (node (lf 7584161833) (lf 8707908156658962727000) (lf 7584161833) (lf 7584161833))) (node (node (lf 42334217805837) (lf 810740302842593320) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532865973856059404) (lf 8264961085922410414108) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5167947789) (lf 138552827412566) (lf 5167947789) (lf 5167947789)) (lf 16577880275)) (node (node (lf 99516071190675) (lf 109964249628744) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 105563719991326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 81373390077966) (lf 122610110881991) (lf 122610110881991)) (lf 3318163)) (node (node (lf 101715094462613) (lf 6420241635954756255760) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 810742496027377708) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826975) (lf 108864805060676) (lf 1826975) (lf 1826975)) (lf 3522881))) (node (node (node (lf 13355901063) (lf 774702703288090648) (lf 13355901063) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 8855337958876459368472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736542807803314182) (lf 7896107283534492270646) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040960235)) (node (node (lf 25840603750411) (lf 1135001672419213347) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049810471) (lf 1080949679992700956) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510190665) (lf 1114120) (lf 6510190665) (lf 6510190665)) (lf 2023543)) (node (node (lf 1237015) (lf 138546787221571) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 123155906297886) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401625) (lf 129752305074196) (lf 5973401625) (lf 5973401625)) (lf 3375385)) (node (node (lf 1279072873654419468) (lf 8264952072126085890064) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1466539) (lf 109962706092076) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 135255768875116) (lf 1990887) (lf 1990887)) (lf 3408215)))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 999903581552427150) (lf 9298167898639304491024) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12684992669) (lf 7379517380278345973806) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 8560262118987189125158) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325701) (lf 10201096216) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168319113) (lf 756690504405811228) (lf 101716168319113) (lf 101716168319113)) (node (lf 5973286981) (lf 1135012667535753280) (lf 5973286981) (lf 5973286981)) (lf 1135039063399416036)) (node (node (lf 1187857) (lf 963869282075697204) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 6641602572536254922782) (lf 12282388627) (lf 12282388627)) (node (lf 14564352197) (lf 9076680864566774104072) (lf 14564352197) (lf 14564352197)) (lf 1693418338057388088)) (node (node (lf 118208171532435) (lf 16912769148) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 100066832859176) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 91270471270436) (lf 1810643) (lf 1810643)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 9297870665461944008728) (lf 125905692598437) (lf 125905692598437)) (node (lf 864796144030826654) (lf 9298239972726016966702) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638257863) (lf 135255500439656) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 1134996726765027356) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 7379481341585722294300) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258756) (lf 131954818023496) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7584211053)) (node (node (lf 14161191059) (lf 963875879145439267) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 8264952079822667284510) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098997070428668052) (lf 118756651761676) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 16913400032)) (node (node (lf 31337759301641) (lf 9297861653864642740240) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825541145) (lf 123156577386536) (lf 3825541145) (lf 3825541145)) (node (lf 2072797) (lf 1769560) (lf 2072797) (lf 2072797)) (lf 3424567))) (node (node (node (lf 2617368583) (lf 1008885487811190800) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 7084360455804573614104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 12080218164) (lf 1630403) (lf 1630403)) (lf 132506789404873)) (node (node (lf 86321394720901) (lf 1134999476013858856) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125925) (lf 7896071240443822080028) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681671) (lf 138554572243056) (lf 16040681671) (lf 16040681671)) (lf 2007157)) (node (node (lf 12147925139) (lf 1080973874818842696) (lf 12147925139) (lf 12147925139)) (node (lf 65424767508519) (lf 109961766567966) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 90169483231246) (lf 135804116066455) (lf 135804116066455)) (lf 3547567)) (node (node (lf 101715094446217) (lf 774698305845559312) (lf 101715094446217) (lf 101715094446217)) (node (lf 516157) (lf 98967589650476) (lf 516157) (lf 516157)) (node (lf 1585320401457348696) (lf 118760544075846) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 878300893584719896) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 10201169944) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 1135007169977614390) (lf 13490512007) (lf 13490512007)) (lf 16040943787)) (node (node (lf 96216999387275) (lf 13087637548) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 9298122869240100470812) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510190609) (lf 118756383326216) (lf 6510190609) (lf 6510190609)) (lf 135805189939383)) (node (node (lf 30238650327059) (lf 622659) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107859607) (lf 6715389554328785485864) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973286937) (lf 1228822) (lf 5973286937) (lf 5973286937)) (lf 3522841)) (node (node (lf 103364630315148) (lf 8264961079325340647440) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362575917) (lf 11543347244) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 8707610890496253411364) (lf 1925315) (lf 1925315)) (lf 3359067))))) (node (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 105562780467216) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 9298167914032467279916) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 9002839860469435924516) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760605864921497911300) (lf 900803493190197272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 123155503644696) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 9298167919530025418806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68727060930605)) (node (node (lf 96217938927759) (lf 95668450983982) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071952929991475342) (lf 9298239962830412316700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7584096273) (lf 8707601867903835865096) (lf 7584096273) (lf 7584096273)) (lf 135805122822326)) (node (node (lf 84023517546404981246148614) (lf 14362632278) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 94569274638376) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 129752439291926) (lf 123709622509721) (lf 123709622509721)) (lf 3490077))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 5829873772398985314328) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 864786791067549742) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 127555697705016) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 810737553593761820) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044936279962468516) (lf 92369446043676) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047159881) (lf 9298167925027583557696) (lf 7047159881) (lf 7047159881)) (lf 1135039063399366828)) (node (node (lf 79724190736521) (lf 12080144436) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412517) (lf 8264916051025648255006) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832836805) (lf 9076842994153359736840) (lf 14832836805) (lf 14832836805)) (lf 1711436585662906428)) (node (node (lf 118209782145159) (lf 684626313297985552) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655849) (lf 8265042157312772997160) (lf 3825655849) (lf 3825655849)) (node (lf 122060556353738) (lf 135250937036836) (lf 122060556353738) (lf 122060556353738)) (lf 3375405))) (node (node (node (lf 13221601413) (lf 878288798419763216) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 8264898033328603856920) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028284) (lf 8264961099116549947444) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781959) (lf 9076689898154307928120) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957888523) (lf 864780749256523806) (lf 24740957888523) (lf 24740957888523)) (node (lf 24741897609229) (lf 7379508363183486566428) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296242312) (lf 1080987063388209228) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16175194345)) (node (node (lf 15944596496403) (lf 1080969474624847936) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025301) (lf 819741998700740638) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 91268860657676) (lf 48934106488855) (lf 48934106488855)) (lf 138554573062336)) (node (node (lf 48932092846101) (lf 9297870661063897497616) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719513) (lf 6715398563727063498796) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338079) (lf 2015350) (lf 6510338079) (lf 6510338079)) (lf 3506491))) (node (node (node (lf 10134560903) (lf 10939924496) (lf 10134560903) (lf 10134560903)) (node (lf 127005875314855) (lf 98966247473176) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940559313576148996) (lf 9298239976024551850036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 128108474212521)) (node (node (lf 702640716170477700) (lf 819749701120606252) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062952877763674276) (lf 900805692481929244) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040845455) (lf 78074452492296) (lf 16040845455) (lf 16040845455)) (lf 139104664576181)) (node (node (lf 10268876933) (lf 13423370312) (lf 10268876933) (lf 10268876933)) (node (lf 93694038668630720082395158) (lf 10603823134) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 9076626824669780443150) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244303)) (node (node (lf 972861642219094152) (lf 7084333429808762830864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 417835) (lf 864785691555921964) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 127557845188696) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1288081174635470862) (lf 9298059812248247402512) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953559221) (lf 138550008840236) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 8560262117887677497380) (lf 7315693605) (lf 7315693605))) (node (node (lf 110510650499207) (lf 963853888912908312) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 7084261378811794538524) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 900825483691229248) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091627)) (node (node (lf 10671480971) (lf 11678277678) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 6420223629252828135454) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8707610875103090622472) (lf 1728595) (lf 1728595)) (lf 7852597337)) (node (node (lf 87421443301511) (lf 1135030259721961539) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076626847213796245654) (lf 7084360464600666636328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564270233) (lf 9076545764274534137878) (lf 14564270233) (lf 14564270233)) (lf 3440927))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 8264843990133075312664) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 109962840309806) (lf 4228243487) (lf 4228243487)) (node (lf 7047274535) (lf 118760409858116) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 900809546141335580) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962452104) (lf 7084324429206577840156) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147973) (lf 138551351017536) (lf 128106595147973) (lf 128106595147973)) (lf 16175194343)) (node (node (lf 9731948684) (lf 963870381587324982) (lf 9731948684) (lf 9731948684)) (node (lf 93089501971846011145191444) (lf 783713201681711134) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564237461) (lf 78074720927756) (lf 14564237461) (lf 14564237461)) (lf 16980484317)) (node (node (lf 7896026202252887867526) (lf 5829873768000938803216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543157) (lf 1134999473396219944) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 108862791794726) (lf 6510321693) (lf 6510321693)) (lf 3408175))) (node (node (node (lf 7231862348606289805445) (lf 819734300642795536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 8855211858086892765208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559225) (lf 105565196386356) (lf 12953559225) (lf 12953559225)) (node (lf 1908841) (lf 9003056050843736145988) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 10940039198) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068316684945203691532) (lf 98966515908636) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772246155) (lf 16912449612) (lf 15772246155) (lf 15772246155)) (lf 7852679219)) (node (node (lf 10182836929063844724740) (lf 12886237248) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 864777994974527518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 7231952416195958210572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227907)) (node (node (lf 10330573028832560988168) (lf 756683907336044560) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101716973658265) (lf 8855220876281263800364) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101321375) (lf 127555697705016) (lf 15101321375) (lf 15101321375)) (lf 3440961))) (node (node (node (lf 11208351879) (lf 878287699444989976) (lf 11208351879) (lf 11208351879)) (node (lf 127005338427527) (lf 8265006119719660945432) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907571875973) (lf 8265006136212335362102) (lf 125907571875973) (lf 125907571875973)) (lf 1049465172316979368)) (node (node (lf 774704907479523460) (lf 1008900885470511148) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062952877763625100) (lf 109961632350236) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783528078) (lf 82472499068936) (lf 130856783528078) (lf 130856783528078)) (lf 16980549813)) (node (node (lf 12147990677) (lf 123158389325900) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 117658348077086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348761) (lf 107762072190996) (lf 53332287348761) (lf 53332287348761)) (lf 3293461)) (node (node (lf 972878684850651272) (lf 9297942718657935556624) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548459) (lf 9298023798844391161900) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 135254426697816) (lf 1876163) (lf 1876163)) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 122056462221454) (lf 1134986279256686608) (lf 122056462221454) (lf 122056462221454)) (node (lf 12685058221) (lf 9297969756748374245422) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 134151559610406) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 1135014318682636312) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168335497) (lf 9297870667660967264284) (lf 101716168335497) (lf 101716168335497)) (node (lf 4899528713) (lf 963875879145537600) (lf 4899528713) (lf 4899528713)) (lf 132507057823917)) (node (node (lf 11745222791) (lf 878307492533633076) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 8855193846986918133790) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 9076626821371245559816) (lf 16309215443) (lf 16309215443)) (lf 1693418338862825560)) (node (node (lf 118207768879239) (lf 16107462768) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558581) (lf 8264961092519480180776) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 8707745990788493377558) (lf 761939) (lf 761939)) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 711652309108768792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 8265105211006091182126) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 129757942218856) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 963859940924637212) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 94568469331996) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 13422395464) (lf 128107668906181) (lf 128107668906181)) (lf 16040911023)) (node (node (lf 3422724115) (lf 12214362166) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 9297942726354516951070) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854691524) (lf 1146892) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16980517057)) (node (node (lf 13745439023113) (lf 7379400270195359711248) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953443865) (lf 117659019165736) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843421) (lf 1507384) (lf 1843421) (lf 1843421)) (lf 3424565))) (node (node (node (lf 2617319431) (lf 107212048007184) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120685952419553314) (lf 8855220865286147522584) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 614467) (lf 1008905279020564532) (lf 614467) (lf 614467)) (node (lf 62129453998121) (lf 8781713156148537688168) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321394720907) (lf 819747502097350696) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421238057828838834188) (lf 9297978754052024352796) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7315496973) (lf 9298240000213807661152) (lf 7315496973) (lf 7315496973)) (lf 16577880243)) (node (node (lf 10268876947) (lf 963880282359513160) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 900806791993557022) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 82472901722126) (lf 135804250415303) (lf 135804250415303)) (lf 3416479)) (node (node (lf 101715094462601) (lf 6641602564839673528336) (lf 101715094462601) (lf 101715094462601)) (node (lf 833265998702641304) (lf 8264952087519248678956) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1843297) (lf 118760409858116) (lf 1843297) (lf 1843297)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 783715955561054232) (lf 13356032135) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 109961363914776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504384708614) (lf 109963377180726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15906726091)) (node (node (lf 25840603750407) (lf 11543085091) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 1134992876326453276) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583932489) (lf 101164197019656) (lf 7583932489) (lf 7583932489)) (lf 7986798679)) (node (node (lf 30238650343447) (lf 138551552344140) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 9298239963929923944478) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 90169885884436) (lf 6510288969) (lf 6510288969)) (lf 3408153)) (node (node (lf 1279072875734867988) (lf 9297969740255699828752) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 104466222563498) (lf 963864884029259820) (lf 104466222563498) (lf 104466222563498)) (node (lf 1892547) (lf 134156391448686) (lf 1892547) (lf 1892547)) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3277173) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 123154966773776) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 819750794793762862) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 9076770953051996094502) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 13087473688) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160357) (lf 7895963154052764991516) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028805) (lf 12885524544) (lf 7047028805) (lf 7047028805)) (lf 9298240007368016167084)) (node (node (lf 1140973581) (lf 1008905283517022260) (lf 1140973581) (lf 1140973581)) (node (lf 16308953267) (lf 6715389548831227346974) (lf 16308953267) (lf 16308953267)) (node (lf 16443449555) (lf 8707754990291166740488) (lf 16443449555) (lf 16443449555)) (lf 1693417238545760312)) (node (node (lf 118209782145171) (lf 16912449603) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558569) (lf 864783492532666408) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810635) (lf 1343524) (lf 1810635) (lf 1810635)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 86871619387416) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 131953073193006) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 130857722298476) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 10940022812) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 783712102170083356) (lf 15772016811) (lf 15772016811)) (node (lf 972888033719779464) (lf 138551887888456) (lf 972888033719779464) (lf 972888033719779464)) (lf 7584211049)) (node (node (lf 12013723795) (lf 963875884313002048) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 8855247890182446678046) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269451923604) (lf 127552744914956) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 16913400000)) (node (node (lf 48929945346057) (lf 85771570872336) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719541) (lf 9298239969427482083368) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810589) (lf 1900648) (lf 1810589) (lf 1810589)) (lf 3506487))) (node (node (node (lf 4764852231) (lf 1008913528579162128) (lf 4764852231) (lf 4764852231)) (node (lf 100617059377319) (lf 810731500911099928) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 117659824472116) (lf 1663171) (lf 1663171)) (lf 132506789404841)) (node (node (lf 95117487743109) (lf 11275624488) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 8265006121918684200988) (lf 130303739125901) (lf 130303739125901)) (node (lf 13624729743) (lf 76974940848136) (lf 13624729743) (lf 13624729743)) (lf 8389566579)) (node (node (lf 86321931657349) (lf 1135017070347386952) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508503) (lf 963857187447865374) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 91268994875406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761)) (node (node (lf 119307280490633) (lf 9297933711458680799248) (lf 119307280490633) (lf 119307280490633)) (node (lf 499763) (lf 7084369473998944649260) (lf 499763) (lf 499763)) (node (lf 15101321433) (lf 127556637229126) (lf 15101321433) (lf 15101321433)) (lf 3293509))) (node (node (node (lf 40133852274697) (lf 819744752580083736) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 8265105198911463276568) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 12214435894) (lf 118210990497927) (lf 118210990497927)) (lf 1071986469458493610)) (node (node (lf 9731956875) (lf 819750800632234030) (lf 9731956875) (lf 9731956875)) (node (lf 131404458746023) (lf 117658213859356) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583932433) (lf 127552476479496) (lf 7583932433) (lf 7583932433)) (lf 135805928259798)) (node (node (lf 47830836371475) (lf 1597516) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669479) (lf 774711499985092648) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 101165136543766) (lf 15101272279) (lf 15101272279)) (lf 3375389)) (node (node (lf 120956816359564) (lf 9297978747454954586128) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362575901) (lf 8855401020266358947884) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 101166076067876) (lf 1925283) (lf 1925283)) (lf 3391835))))) (node (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 1288063580368977934) (lf 900799095412162576) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4094009373) (lf 123156845821996) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 7305793448880598712356) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605869320014209030) (lf 89620398833688) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 131951596797976) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 123157516910646) (lf 1646665) (lf 1646665)) (lf 62129722466349)) (node (node (lf 10671497359) (lf 1008901984982138926) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176664260750) (lf 131951865233436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513271053890715720) (lf 91268592222216) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 7986913385)) (node (node (lf 87421443301523) (lf 14362001475) (lf 87421443301523) (lf 87421443301523)) (node (lf 7010591510958326464662) (lf 7084333443002902364200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441666201) (lf 135249997512726) (lf 119311441666201) (lf 119311441666201)) (lf 3522845))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 6346382606463792283672) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 7896071250339426730030) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041038983332) (lf 129754720993336) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261243017) (lf 819744752848519196) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 6420241642551826022428) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5973286921) (lf 123158187999296) (lf 5973286921) (lf 5973286921)) (lf 1957999)) (node (node (lf 79724123619464) (lf 864791188308672547) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638464533) (lf 8855211861385427648542) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482329) (lf 8781713103371979554824) (lf 16443482329) (lf 16443482329)) (lf 1711436585126035516)) (node (node (lf 6715326495144419672198) (lf 7895891089861657165840) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655833) (lf 109962437656616) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 1359910) (lf 1810525) (lf 1810525)) (lf 3391789))) (node (node (node (lf 11074183301) (lf 756694357259911184) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 92369177608216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028280) (lf 100067638165556) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577781927) (lf 7969885260326791331908) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932939) (lf 107212987531294) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403964965) (lf 8264952078723155656732) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 1135030259721961548) (lf 1663051) (lf 1663051)) (lf 16175177961)) (node (node (lf 29139004465171) (lf 1135012667535654947) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702859460757) (lf 8264961087021922041886) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 101164465455116) (lf 65426915254295) (lf 65426915254295)) (lf 3162371)) (node (node (lf 48932092846089) (lf 86871082516496) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107875993) (lf 7084333445201925619756) (lf 101717107875993) (lf 101717107875993)) (node (lf 6376054815) (lf 107764488110136) (lf 6376054815) (lf 6376054815)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 9664225296) (lf 11208302727) (lf 11208302727)) (node (lf 127004935774343) (lf 7084369463003828371480) (lf 127004935774343) (lf 127004935774343)) (node (lf 11953940561512599404548) (lf 131953475846196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 132506789159081)) (node (node (lf 774698310208405636) (lf 864785697394393132) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 7896107269240841109532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528134) (lf 8707502788712033533960) (lf 130856783528134) (lf 130856783528134)) (lf 16443662517)) (node (node (lf 12147957909) (lf 117660831105100) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855654) (lf 8265105202209998159902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 8707908115977032499214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375377)) (node (node (lf 972878684850667668) (lf 783705505100316688) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1414164371881738282) (lf 7896071249239915102252) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1892581) (lf 129756868477016) (lf 1892581) (lf 1892581)) (lf 3375437)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777367054) (lf 109960827043856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559213) (lf 7084360467899201519662) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 8707908128071660404772) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325703) (lf 963877532842246168) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920940896786378440712) (lf 711654508132024348) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (lf 132507057873069)) (node (node (lf 11745222795) (lf 11677491246) (lf 11745222795) (lf 11745222795)) (node (lf 3691421747) (lf 7084306415907579953182) (lf 3691421747) (lf 3691421747)) (node (lf 1761491) (lf 127552476479496) (lf 1761491) (lf 1761491)) (lf 7852597305)) (node (node (lf 100615985504407) (lf 15033172035) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 8264952085320225423400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622395033) (lf 101165136543766) (lf 123709622395033) (lf 123709622395033)) (lf 3473695))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 9297861658262689251352) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 1008901980485681198) (lf 12953575607) (lf 12953575607)) (node (lf 7449927751) (lf 130855037943876) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454317793297612932) (lf 900827138327379996) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1400875) (lf 774704902915325980) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 963880277192048712) (lf 128107668906183) (lf 128107668906183)) (lf 132507192058031)) (node (node (lf 9731948680) (lf 1008906383028650038) (lf 9731948680) (lf 9731948680)) (node (lf 93091568025198314593337380) (lf 7895990176750040891422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449493) (lf 81373255860236) (lf 16443449493) (lf 16443449493)) (lf 16980484285)) (node (node (lf 7896026205551489900678) (lf 6420169578360718196752) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638497305) (lf 11274911784) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369933) (lf 118758396592166) (lf 8389369933) (lf 8389369933)) (lf 3457327))) (node (node (node (lf 1105927) (lf 864780748316999696) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 9297933715856727310360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304824) (lf 900818886621462580) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274537) (lf 9076843027138708570180) (lf 7047274537) (lf 7047274537))) (node (node (lf 24740957888517) (lf 10603749406) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532865973856059428) (lf 7084369465202851627036) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551710733) (lf 123159664394326) (lf 59928551710733) (lf 59928551710733)) (lf 16577896691)) (node (node (lf 10182836931262867980292) (lf 12885450816) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424759956) (lf 8265006123018195828766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 8707691942095406694412) (lf 119311441748167) (lf 119311441748167)) (lf 3260675)) (node (node (lf 10330573028832560971784) (lf 8264898028930557345808) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288604825) (lf 95669054717996) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827031) (lf 129754720993336) (lf 1827031) (lf 1827031)) (lf 3473729))) (node (node (node (lf 13355835527) (lf 711652308504789016) (lf 13355835527) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 105563317338136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026930679425286276) (lf 9298023804341949300790) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1080992019110232232)) (node (node (lf 1171471) (lf 1008900880973979692) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 963856087936237596) (lf 1433647) (lf 1433647)) (node (lf 130856783495310) (lf 90169080578056) (lf 130856783495310) (lf 130856783495310)) (lf 16443547829)) (node (node (lf 12147925125) (lf 131954482479180) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 8855446048566051340318) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 108861583835156) (lf 5973401673) (lf 5973401673)) (lf 3162391)) (node (node (lf 1286173) (lf 95667175669776) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 105564659515436) (lf 1564851) (lf 1564851)) (node (lf 1876131) (lf 129757942218856) (lf 1876131) (lf 1876131)) (lf 3244369)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 122058542669974) (lf 9664299024) (lf 122058542669974) (lf 122058542669974)) (node (lf 12685058205) (lf 98967723868206) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 135251071254566) (lf 15638241477) (lf 15638241477))) (node (node (lf 92918464454789) (lf 10200834072) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160359) (lf 86871887822876) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745223) (lf 1008911876090331200) (lf 57730333745223) (lf 57730333745223)) (lf 139104396091565)) (node (node (lf 11745353871) (lf 98966985867316) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 9297915704756752678942) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 7305793433487435923464) (lf 14430134419) (lf 14430134419)) (lf 1693418338862825528)) (node (node (lf 118209782161559) (lf 16107044931) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813353) (lf 8855256902879259574312) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558297154291384394) (lf 8707754997987748134934) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 8264852997332330070040) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 117659421818926) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 130857453863016) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 1008895937198424092) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 6715398554930970476572) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 117661166649416) (lf 128106595131529) (lf 128106595131529)) (lf 1080995317913796782)) (node (node (lf 10134659219) (lf 900825489529700416) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025331) (lf 95668115193886) (lf 134702591025331) (lf 134702591025331)) (node (lf 990910679371776148) (lf 101164465455116) (lf 990910679371776148) (lf 990910679371776148)) (lf 16980385985)) (node (node (lf 31337759301653) (lf 702640711807500304) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543145) (lf 8855446054063609479208) (lf 4362543145) (lf 4362543145)) (node (lf 16980386013) (lf 1605700) (lf 16980386013) (lf 16980386013)) (lf 3359031))) (node (node (node (lf 4764803079) (lf 963849490866397200) (lf 4764803079) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 95667712540696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 1080962874132234292) (lf 680003) (lf 680003)) (node (lf 7047028777) (lf 9003074085033454960744) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743115) (lf 900827139132686376) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532865973856010252) (lf 100066027552796) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551661581) (lf 131956428636256) (lf 59928551661581) (lf 59928551661581)) (lf 16309182643)) (node (node (lf 99516339626131) (lf 963880277192015939) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 7896107270340352737310) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1163278) (lf 119311441649815) (lf 119311441649815)) (lf 3449251)) (node (node (lf 119307280507017) (lf 7084324422609508073488) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845495894168) (lf 8855247897879028072492) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510338137) (lf 127556503011396) (lf 6510338137) (lf 6510338137)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 810737553325326360) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 963853888912982040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 963870381587398710) (lf 14430052551) (lf 14430052551)) (lf 15906726059)) (node (node (lf 9961448974183116652550) (lf 11544059948) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11142112669538808283150) (lf 10469605404) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5167980561) (lf 107761266884616) (lf 5167980561) (lf 5167980561)) (lf 7986667575)) (node (node (lf 47830836387863) (lf 622627) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091735) (lf 131951999451166) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287234073) (lf 127553281785876) (lf 53332287234073) (lf 53332287234073)) (lf 3424537)) (node (node (lf 1279072875734867980) (lf 98965710602256) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1548349) (lf 1008900880974053420) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 91270471270436) (lf 1892515) (lf 1892515)) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 16980091037) (lf 8264961095818015064110) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 8707908129171172032550) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111941) (lf 711654507528044572) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447385737) (lf 8264898035527627112476) (lf 128104447385737) (lf 128104447385737)) (node (lf 4899512329) (lf 8855401031261475225664) (lf 4899512329) (lf 4899512329)) (lf 1080994218402152620)) (node (node (lf 1140973577) (lf 1008913530995081268) (lf 1140973577) (lf 1140973577)) (node (lf 16308920467) (lf 7084324430306089467934) (lf 16308920467) (lf 16308920467)) (node (lf 14564352149) (lf 8560262102494514708488) (lf 14564352149) (lf 14564352149)) (lf 2072701)) (node (node (lf 100615985488007) (lf 16913031292) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558553) (lf 8265006128515753967656) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 101166076067876) (lf 1827027) (lf 1827027)) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 125906229469349) (lf 6641584554839210524696) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702584) (lf 138550143057966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 135255903092846) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 10469531676) (lf 13624270987) (lf 13624270987)) (node (lf 15771984011) (lf 7895990175650529263644) (lf 15771984011) (lf 15771984011)) (node (lf 1044945627757707400) (lf 1008923970718318668) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7584194665)) (node (node (lf 14161207443) (lf 963875879145463872) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 9297969747952281223198) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854576788) (lf 129751768203276) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 16913268928)) (node (node (lf 48932092846103) (lf 6346391609265000529936) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107974313) (lf 131952670539816) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980353181) (lf 1933420) (lf 16980353181) (lf 16980353181)) (lf 3522871))) (node (node (node (lf 2617434119) (lf 1080971122617221136) (lf 2617434119) (lf 2617434119)) (node (lf 96218610196615) (lf 7896017195049270280216) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 8855446060660679245876) (lf 1728707) (lf 1728707)) (lf 128108608430249)) (node (node (lf 95118293082253) (lf 783720904101576748) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884133) (lf 8855301932278463594524) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040681615) (lf 76974940848136) (lf 16040681615) (lf 16040681615)) (lf 8389566517)) (node (node (lf 99516339658901) (lf 13422362659) (lf 99516339658901) (lf 99516339658901)) (node (lf 30239992635415) (lf 1008893184392658974) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 101164599672846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227913)) (node (node (lf 119309428007061) (lf 94567664025616) (lf 119309428007061) (lf 119309428007061)) (node (lf 499755) (lf 8264961094718503436332) (lf 499755) (lf 499755)) (node (lf 15101305049) (lf 129755660517446) (lf 15101305049) (lf 15101305049)) (lf 3162439))) (node (node (node (lf 40134926016521) (lf 864780748853870616) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 9298122867041077215256) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 8265105215404137693238) (lf 15503909063) (lf 15503909063)) (lf 1941613)) (node (node (lf 87420906365063) (lf 864786790262095907) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384938639) (lf 8855446047466539712540) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096329) (lf 129751499767816) (lf 7584096329) (lf 7584096329)) (lf 135805928259766)) (node (node (lf 30238650327047) (lf 1008923975214694486) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802102669463) (lf 8264916056523206393896) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 108861718052886) (lf 14564384969) (lf 14564384969)) (lf 3391773)) (node (node (lf 120958896808084) (lf 100065222246416) (lf 120958896808084) (lf 120958896808084)) (node (lf 8389140541) (lf 9298122878036193493036) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 127554355527716) (lf 1990851) (lf 1990851)) (lf 3490139))))) (node (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 1288081172555022350) (lf 8265042144118633463824) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8389107757) (lf 9298239971626505338924) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 8560172045895129923620) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432583) (lf 83567984533528) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 138548666662936) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899528773) (lf 131953610063926) (lf 4899528773) (lf 4899528773)) (lf 68726792429645)) (node (node (lf 11745239183) (lf 1008913530592428078) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664227982) (lf 138548935098396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513271052548505616) (lf 6789149491433807593480) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 7986913369)) (node (node (lf 100615582834835) (lf 14362894422) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 8264925063722461151272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 91269531746326) (lf 15101272265) (lf 15101272265)) (lf 3359007))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 702645109854011416) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 8265006131814288850990) (lf 4228309039) (lf 4228309039)) (node (lf 7449944167) (lf 130854232637496) (lf 7449944167) (lf 7449944167))) (node (node (lf 6198790635083801870468) (lf 819740898585133084) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 6641602571436743295004) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7047028745) (lf 9298239982621621616704) (lf 7047028745) (lf 7047028745)) (lf 16175194347)) (node (node (lf 79724123619464) (lf 864791194952532022) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864357) (lf 9297933719155262193694) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832836757) (lf 9003074032256896827400) (lf 14832836757) (lf 14832836757)) (lf 14020088509751603462204)) (node (node (lf 7895918115861830975622) (lf 9297843639466133225488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542185) (lf 1008898681950797864) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321741) (lf 101166210285606) (lf 6510321741) (lf 6510321741)) (lf 3457325))) (node (node (node (lf 13221666949) (lf 774708755769425936) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 7895981166252251250712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223011896) (lf 864790089602433076) (lf 175926223011896) (lf 175926223011896)) (node (lf 15503777959) (lf 8707755023276515573828) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 1008893184392585246) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964941) (lf 8855247889082935050268) (lf 59926403964941) (lf 59926403964941)) (node (lf 1925323) (lf 15033172044) (lf 1925323) (lf 1925323)) (lf 132507124990184)) (node (node (lf 29139004497941) (lf 1135012670153392192) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 8855256897381701435422) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 127552744914956) (lf 65426780905495) (lf 65426780905495)) (lf 3195139)) (node (node (lf 10330428896601853558792) (lf 6420223621556246741008) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703145) (lf 7379481350381815316524) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321431) (lf 108863999754296) (lf 15101321431) (lf 15101321431)) (lf 3375425))) (node (node (node (lf 13355786375) (lf 13087408144) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 8264961083723387158552) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369576645) (lf 138550545711156) (lf 15369576645) (lf 15369576645)) (lf 1080992019110461640)) (node (node (lf 774704907479523466) (lf 94568939356204) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1062952877763674252) (lf 8265042150715703230492) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122059348295822) (lf 81372987424776) (lf 122059348295822) (lf 122059348295822)) (lf 16980549861)) (node (node (lf 99516339626117) (lf 123156241842252) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 8855401012569777553438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1212436) (lf 1777753) (lf 1777753)) (lf 3178773)) (node (node (lf 7969822186296669536392) (lf 7895990169053459496976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564861) (lf 8265006130714777223212) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 130856380121176) (lf 1925349) (lf 1925349)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 105014031999119) (lf 1008885487811264528) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559197) (lf 810743595539005486) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 101166210285606) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370119) (lf 1008913529116033048) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335525) (lf 8264852999531353325596) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973286983) (lf 8855337980866691924032) (lf 5973286983) (lf 5973286983)) (lf 139104127639725)) (node (node (lf 96217938911367) (lf 13087653934) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691405331) (lf 756691603917439006) (lf 3691405331) (lf 3691405331)) (node (lf 1990867) (lf 130851011411976) (lf 1990867) (lf 1990867)) (lf 7852466233)) (node (node (lf 118208171548823) (lf 15033983072) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 98967321215016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905540248) (lf 135249997512726) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 85772107743256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 1080959575597350958) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 135253084520516) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399558) (lf 89620667269148) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3154485291) (lf 8855211860285916020764) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 1080973869248512072) (lf 119310502125705) (lf 119310502125705)) (lf 16175194287)) (node (node (lf 9731932296) (lf 1008913531129298998) (lf 9731932296) (lf 9731932296)) (node (lf 93091568025198314593337364) (lf 8264925058224903012382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832672917) (lf 90169349013516) (lf 14832672917) (lf 14832672917)) (lf 1139544861982818492)) (node (node (lf 7896026205551422750854) (lf 6715317483540607893520) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639465) (lf 8265105207707556298792) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 127554489745446) (lf 6241755165) (lf 6241755165)) (lf 3309875))) (node (node (node (lf 1006706695) (lf 900827137522073616) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 94568200896536) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 8265042163909842763828) (lf 565315) (lf 565315)) (node (lf 7584161865) (lf 9003056051943247773766) (lf 7584161865) (lf 7584161865))) (node (node (lf 42333143932933) (lf 13087522846) (lf 42333143932933) (lf 42333143932933)) (node (lf 11068532857727317475340) (lf 819740899189112860) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7315497029) (lf 131955757547606) (lf 7315497029) (lf 7315497029)) (lf 16443662515)) (node (node (lf 86321931657363) (lf 13087801408) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 8855301933377975222302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 9002893890470824935436) (lf 119311441748119) (lf 119311441748119)) (lf 3293443)) (node (node (lf 84122774184073) (lf 92368640737296) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992488) (lf 6715425585324827770924) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14967038111) (lf 134152767569976) (lf 14967038111) (lf 14967038111)) (lf 3506497))) (node (node (node (lf 11208417415) (lf 774708756306296856) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 7896107267041817853976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279)) (lf 1080992018976014504)) (node (node (lf 25840603766799) (lf 1008913530458210348) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841409253391) (lf 1008892084881031196) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770662473870) (lf 91268592222216) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1135041812513980596)) (node (node (lf 6641530511650192507012) (lf 138546787221539) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 9298167906335885885470) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 127553281785876) (lf 48934106505241) (lf 48934106505241)) (lf 3211543)) (node (node (lf 1279055281468375052) (lf 7084360451406527102992) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1564843) (lf 900814488574951468) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 134155988795496) (lf 1925351) (lf 1925351)) (lf 3359063)))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 122058542669966) (lf 117657408552976) (lf 122058542669966) (lf 122058542669966)) (node (lf 16980091061) (lf 7084369475098456277038) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 9076626837863919976486) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499205) (lf 10939990040) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447402121) (lf 6715371533333206204444) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 1080969471202000960) (lf 57729259986953) (lf 57729259986953)) (lf 139104127590573)) (node (node (lf 6420178585566483398790) (lf 963869287243235380) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 92369580261406) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 8707745983091911983112) (lf 16309182611) (lf 16309182611)) (lf 1693418338862694456)) (node (node (lf 100615985488019) (lf 16107724912) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813337) (lf 9297978760649094119464) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 8707836062781040951318) (lf 1827037) (lf 1827037)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 8855148807692109463576) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 123156980039726) (lf 12819226783) (lf 12819226783)) (node (lf 16577798375) (lf 134155988795496) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 1080971123422527516) (lf 11476770955) (lf 11476770955)) (node (lf 15772000427) (lf 7084333436405832597532) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 123158724870216) (lf 128107668906121) (lf 128107668906121)) (lf 1974385)) (node (node (lf 12013707411) (lf 107215269232704) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 810734799445983262) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269854691476) (lf 107761535320076) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 16175079617)) (node (node (lf 48929945346069) (lf 8264843985735028801552) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543129) (lf 9298167911833444024360) (lf 4362543129) (lf 4362543129)) (node (lf 15101304989) (lf 1622086) (lf 15101304989) (lf 15101304989)) (lf 3408183))) (node (node (node (lf 1543626759) (lf 963877532305375248) (lf 1543626759) (lf 1543626759)) (node (lf 88859811120682653817520134) (lf 6715425574329711493144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 1135006070465986612) (lf 1614019) (lf 1614019)) (lf 108807456308923179341512744)) (node (node (lf 95118293049483) (lf 1008913530189774888) (lf 95118293049483) (lf 95118293049483)) (node (lf 95119232770189) (lf 864776895462899740) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 138553498501216) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1108019665060905138)) (node (node (lf 10537312403) (lf 1008916278633300040) (lf 10537312403) (lf 10537312403)) (node (lf 31339772698647) (lf 8855337962174994251806) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 101164599672846) (lf 135804250415255) (lf 135804250415255)) (lf 3514795)) (node (node (lf 119309428007063) (lf 7379472327789397770256) (lf 119309428007063) (lf 119309428007063)) (node (lf 864792845361676440) (lf 9297969755648862617644) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510321753) (lf 129755526299716) (lf 6510321753) (lf 6510321753)) (lf 3195205))) (node (node (node (lf 1122313) (lf 810731500307120152) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 1134990677303197720) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 1008906378532192310) (lf 15503794375) (lf 15503794375)) (lf 16040943819)) (node (node (lf 87420906365067) (lf 11543273516) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971431) (lf 8855401011470265925660) (lf 131403384971431) (lf 131403384971431)) (node (lf 7584096333) (lf 108860778528776) (lf 7584096333) (lf 7584096333)) (lf 135805995245751)) (node (node (lf 47832447000599) (lf 1335372) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 138549069316126) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288921) (lf 8707908119275567382548) (lf 6510288921) (lf 6510288921)) (lf 3490073)) (node (node (lf 10478164998020038557708) (lf 7084369458605781860368) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362575925) (lf 1135001672419475500) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 7969741127546529169444) (lf 1990891) (lf 1990891)) (lf 3539287)))) (node (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 131951059927056) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 100067235512366) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 107764488110136) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 756694358065217564) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160329) (lf 8855193845887406506012) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745221) (lf 9298122889031309770816) (lf 57730333745221) (lf 57730333745221)) (lf 1135039063399415980)) (node (node (lf 1140957193) (lf 1080962877555081268) (lf 1140957193) (lf 1140957193)) (node (lf 8929043885775664726162) (lf 774706002426953758) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14161584277) (lf 8707836055084459556872) (lf 14161584277) (lf 14161584277)) (lf 1711436585663037532)) (node (node (lf 118208171532423) (lf 6641512492847125954576) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543159) (lf 105564391079976) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 118758262374436) (lf 1827019) (lf 1827019)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 878285499884830736) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 7084306412609045069848) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 7084369478396991160372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 8707746009480191049784) (lf 16040911047) (lf 16040911047))) (node (node (lf 909820592747806859) (lf 13087506460) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8633859947400709554314) (lf 8855220867485170778140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262138234951729288) (lf 1135024762163740748) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507192107241)) (node (node (lf 945853788350218387) (lf 1008911880586788928) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101716973625493) (lf 98966650126366) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 134149814779916) (lf 1761367) (lf 1761367)) (lf 138554573062336)) (node (node (lf 31337759285257) (lf 6641539514444890226704) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974297) (lf 138549740404776) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 1949806) (lf 1826911) (lf 1826911)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 1134996725959720976) (lf 4765048839) (lf 4765048839)) (node (lf 127005338443943) (lf 8264952076524132401176) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953832472922519257092) (lf 9298167918430513791028) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 132506789388489)) (node (node (lf 95118293049477) (lf 810742494416699427) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 9298023790048298139676) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907023) (lf 6789032397843495747592) (lf 14966907023) (lf 14966907023)) (lf 13724936101522781798452)) (node (node (lf 10537345173) (lf 13423108168) (lf 10537345173) (lf 10537345173)) (node (lf 65424633258023) (lf 1080950779504328734) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 127552879132686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326217)) (node (node (lf 119309428007049) (lf 6641611572038928285712) (lf 119309428007049) (lf 119309428007049)) (node (lf 516147) (lf 9297978762848117375020) (lf 516147) (lf 516147)) (node (lf 123709958095064) (lf 134153707094086) (lf 123709958095064) (lf 123709958095064)) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 878307490654584856) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 117657945423896) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430036103) (lf 8855401025763917086774) (lf 14430036103) (lf 14430036103)) (lf 68726792478797)) (node (node (lf 96216999387271) (lf 900815587817930787) (lf 96216999387271) (lf 96216999387271)) (node (lf 855780147877691534) (lf 9298167905236374257692) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510157841) (lf 90169080578056) (lf 6510157841) (lf 6510157841)) (lf 135805928128694)) (node (node (lf 47832447049751) (lf 1008923977362178134) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418983) (lf 8855211866882985787432) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384921) (lf 118757322850326) (lf 14564384921) (lf 14564384921)) (lf 3440925)) (node (node (lf 120958896808076) (lf 864770298393133072) (lf 120958896808076) (lf 120958896808076)) (node (lf 4094074925) (lf 117659287601196) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 129753378816036) (lf 1990819) (lf 1990819)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p31674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16842b24815844a0dec322826e8c53089440a452f9d3e10f228fc52f0a3d095610e82f304a90e0e037822507063d12238c62908e13b3e1128ece9f8f043400f4ecf86f23b3a7d4c0b90b4520563228fa88ebf1d7c40a86569f8707647e14f8d80e23e322acc51d0b45137e26f85a289db11640388559090513a6274859f09d91d8641587609f8b076c7e1c03901591efe41e87bf07c93f0636686fa9f7f184433886bf0d3917862f084709f7b00e40544f9f80be3e7c12b453d844a3b3a29cc5390b3214f27cfcf9f0f3d3eee30986c31e353ee631b86689f5716842cf855a905b0fc417f47d78fae20b402f8faa88c70fac17f4033806604c423181830faa1db6415876c9f6f115c021846c867b0cf419983f29f6b1b4c37e4fb39e7a3d2a7c6c63908b212b47c64fb186de0fca7d7c19503d13eb61128272895718e425586150cd53eae3ef881a9f530dec1394ef183a23bc27d3c6330fb93e96083812c9f471df43c44fa185760fca12bc21d0c66095a7cfc7c50fc6206a7aec4351eb93e7628685649f3718f475985638bee1ad22b0c5610b3a158a7ccc57f1df13e5e366861f0c013e560ea8f9380c602b21c6c64300ce120a1c5c38b07da0e327c8c03702461c0a3b1c81d0ec53e3e2fe85f11f1b15542414f8b800e000c0d24f898006069a7c3c29f096e02ba1a9c23b02da0d3e1a983e9069d3e162e684750ab53e0e2d985c70bbd3b3e0398ece9f03057c2dd8536835b00dc053800d01c906a60d6800f03513dfe7bf8f811b420a146e54f8185120a2c6ce4f7f99f633cc1438cec9efb088c02082449ef710942e18efe9ef30ee41da8a589eef04d40b746a38b66161c2ef469f8d46179c34f4f758b5a032c780868905a23dce41b87a790321e9a7b8c4ed09ca02f408b4f6f8c4609327b6c5bb03f5147e28f85a29ed719c435a4f69816a03827b3c6cd0ddd3d96366861f0ddd3d8e1f38f618b96085a7afc10b003d3d761a883d09eb70ddc1b883f29eb316cc2ef4275886a10dc13a4f5788660e127aac135034d3d4e2f28f518bce1ad240ac7c510293d3e2dd81fe9e9b05ac1a64f4b816a045a7a4c5cd0b451c0e05a80e48dff1bfc2f887029d2f3a5c2d14f4782ae3cda7a2c64504e93d0e2178ed89e83165c2cd84e49e7f16cc7834f3d8ba208523dcc8250f713cee37a8a689e7316ec29881fc9e6f16ec0fe4f3585c60bac15a80e29dab10dc76a4f338b96177a3adc0b501c518c611382b5003d0216318805508e21d6c04247dd80aa1f72798c42f08993cbe080812c9e5b143c36b4f2b8022180240dc63308e311442384817902e206a794c31307e53c9e11286410c013c962e484e69e470a4c320806504e13c8603080ea9e3f3c443f447dd88a211c4041875b8fba20ac3ad4f1d85660bfa78dc6350cd120c6211843e8ea720c43a98f19900a176278bc3fb08813c5637a8823906a1c5c3aac75510453c4e22784609e2320ac3ee4f0f9b3636ec13e8da49e1b018c0544f0b8a36168a390c4030e413c2611286410c02004c1394f078b92177a075c2b30176045a073c0e7000a03aa73cc4351cf13bfe77f85d89e0b10a40b982089de7108c7794f038dce1b843004f01880e1a243924eff88863bf6404880b0f9d3bee2a587498fe61e2a058c223007618841a08299049502be0588003015d1d1e00087490e8d1dd60e688070ed720943ba47518ea21daa77cc50d0abd3bde18d83f29deb0c4c1c34ef387fa110a778c13503553bbe22b82230092007a776c623009211b23edc8010fb51e5641687949d9304dc1f947879d921e1a775c237003d3b7676e87869dd3187434e4ee7844a09d2772c13b03493b8e09a81a49dc304541824edf8832111a76ec83d10053b6e0b48157003d058e0a98163003d3b661598304888f16ec2234ed7879a3ab276ac5d1022a085a769c2250c8e09d23b4c8170ed13b4641687d69d9f191c13947ef907a1fba766c77d10091e9641987a49d9739c44024ec9907a20ba3fac80b0fe91fce3aa87f29d8f103c0ff4ec5881a3a92761c5bd083a07fa760c6dd08061c8a75fc651045a37f275ec7b3104a20d275dc2b30601373e31b86668e1b184c37785f10ccd19be337870b0e1a3722337cdcb0e1e378a336c66d0bca19ba388cdcf1bd21c446f74eb9845a367275bc75710713ad6060867d1d493ace31e86fc9d6301e46784e8f880a3a3a757ce711d453ab6206844c9d4710047514eab879a1132754c3c91ccd3a9e113822907e53a9615982e69d4716c436e87229d43108473f4e9f8f921df6419877c9d3b3a1c21f4e9b87a236ca74cc23508260b8274bc13d04291ec641987b09d2b116c22e85a29d270cc47454e9182821b6429b4e8f8b621a0c3924e8d86263a2e159841307e53a262d881f29d0f39c43e44e85882a05740fe4e838846108460c4e8184a2369273fc30d06cd39f62d887229cf705940f54e79831a085273bc7930f3720ac3cd47d181de35523acc7590fa11eb640c87ac8f5320f43d44e75826a007a739c50d0a6d39c641988309cdf1f1c736c83d0f0d1e3e405878e9cd703041734e69878e399e205844c9ccb104c1714e63883207fa730c42307f6110c06387cf0f0707d43abc7570f05397e20e85bd088f057c0fe4445888e0f642224e5d8b560fec0f94e5b8b8610941044e59814a07aa72bc4c709c9) (ReplayFast.packedGroup 6 0x7f2877c64504dd43b62d48ec0a1d70abc38850e98a2a04fa873c42f1d5543962078446a1c701ac13650e18a7a13a286fc4ed0ff60e1a86ec4c9017d436e0ae81f8a1b318741245071828241c286bc42f1d51158e2f88562a1ab16b439250d38b6e3c1a868c25d04ce0f4a867c6d32061433606082d2a1971efc3d182cca1770f6c1b14ebd9d7a0cb20fbd0bb1d6e07da864c40f1e6d431e1f1832ca18b18f435a50c3848e4306310861d0e5d42fe15782d0a17b08b419650bb8d1216b43934f018b5a3c0285cc6af020e13aa85bcf47003d428e26490a2a16b099c7ab50b38d261a3430050b1812604ba7f7c42d1fdd42be08382fea15b0f0422650ab846a0c541a45083883203740fc814f02b6021c04f86312105429606d90a4a15308d41a450a78c76199a852c0d5003d428e07d80bea14308d4150509f86260d3212cc6f504b1427674e8722a13710fc84cce870e49425e0b28536a12b05c40f15093885217140bf86f5041a0d9c3dcc7b90f15424630f846ca11f1904137508588324212846c5b520d1422e18c9008a11309ec70850878eb220a2842c5b72091420e06e81f905ce0b840ad90818c3a092a83fc4090b6219f4392507d82ba0d3283dc23520f21ca41715079846a0d2a83bc50d0ab941d606e8ec2a0e711f430050718db20d321b2c25106c941be2c18f06a0db05941a6506b8b6641a62c48f06a0cf172c73c5053886e414a832c14703e5418e7388ec0a0c30d4482fc3f105c541760b581fc96071a24581505b885e0c1282cc5b71f9d415e0bb8366a0ab0c8c169505382063d82828c1030609413e31d826ea09b1884123504b906a1d5438d504981ba07fa823c2b70d31411629980471039410e21683bb1ccd41060228244a07f05c43788388a07b096c17f503b8c2e091a81cc5b703fd40de0e78f54a06b185c750c03b049112c62588ea09ceb01a473a5033826a157a818c137063d20060358800a05f185c334455980d61562816c7bf0f460b42815c0410491408e0229022a053173c10b50278006092a812c6cf063d3b3e03783791f591d7e2168ea88cf30afc1f946278cf20afa041c28f1d9d008e0118627023e1aec3af80828aa315442a685a289bf136c26f50238536185c19f824aa0430c9c8104f138c1e3c4a810c60d046138163078e04a03f0c4c1c4501d826a085280dc615096619aa80cc64704e1405e03280ac9e1b07547865015896e00ec14e8f949ff3188412548139ff2204a809c31308660e22808c5e50491403e2098ea4a01b0594739500b831204fa7a4c50d1e914026288813e9eeb18d47ba500780760b92802c6230495400e206844d20030fbc1734fff8c46092277cc5cd1df13ff603181d3014d3fee01d82449ff31e541184ff780ce12c40554ff5807a12d40554ff38f6e0d9a7f8c5d30e81200617e86411dcd156617e88008a4f149c2ac4fef87861132788c2db1da319d47ef47e98bb21ebc40245e18a0e1fac3f48ed11e2217827f6c31306913fae32282709fd30aec3004fe78b3a16842754fe58bde1a627f1c6451f813f8633c8fdf816e0afa35fc6350c221afc3344fdd8fb2141a7edc77d1cb93f661f581fe86df0dbc0d54fd78b921a8a4d2c5770ad22692638cf1110352d560ac813e96832d045aa817318e12d060bb817516813f562f2846c8e971d2c07a4fd38d5e13a27e8c6370cd53f3e20781fc9f9b10d41084fcb8172038a7cbc315027d3dd636186669e3f18dc7e04809863204fa3b1c8091bf51d2e3b1874a8fb31fb43ec4ea180ce1f4a704c03d14dd381e2e8821288bf3b4422f4e0589a23c4a2f0c5e11e2520964128e0909363812537c61508d920f62b4857714dd20ce26484ea8c0f181c32b482b8c7e120a284cf1f0a11209624884871c0d207630d846c903316742d084e6901f034c00f480b8b6e10540ff41fb8b6e07ea404cdfd050237d2400c64104e11ffe3b480008ffb069c0d584350ba2085a3fdc64709051f4e31c8482806706dc019402f889e00ba388c4071ee919be33787108467115c7cb421b843608ca117c21b045d08c610d823088bf113c22f4465889e119212cc3931d41087610e825884a70874129447388a211ca3dec7d30f791e463e987908f0b1f4c3c247798fa61de23e0c80b0f811fe640588088eef202c3bb474f90021d3a3f0c8010fc11f9e40c87e68f4320643d047b3904a1eca3d7c8330f5d1d36419874c8f8720f43e147b5907a1ed23f6c81d0fd91d1641587448bc7203c2f145958ffe16523e1c7f90b291f063fe85948f5f1fec2ca43e58f860f923a6c7c107c90c463d7831080031d34000474b8e9600023a2c74500011d3e3a780009f0715ec7c14f8f80e23e3a7c3c1df1f0d095e02f825684eb089413a4f6f84463dba40dc05f10353f262178eac857f089c15f4271844a09c2137c22504dd0936111824c8497088c12542478446091a124c223049109b6112826c89071164241431f84520c7a122c223048939f62048e7c88db115c23644ed8c8613b2769c0731da53bb622b8eec85d7061400f42e585ca0fac1754f5d8b3613aa2a9c10702550e3625784590aa60e32791c3ed07ce3d72746c03d09711f162cb859b09cd0bee30d8fb685ef10cc7464273852601941128f230c820bdc17d82728f3f1f143cf427384e611861b683f2805f00bc06584609e8b)) (q (ReplayFast.packedGroup 6 0x40227afc1111ebd3e062bf850d1f0149a62d88724a4cf10ac10552659ce21c927e3c1131f8d498e18a8e8aa4c316c4204925903e5497e2b381e88213043c084525d847e05841a7525b9aba438c70751df81de10ac8ef52599d6e39f292bc7a70f0149560b28348a4a708fc3ad52519cae13a408582bea49f037c00f51f98cbe09048fc524d82aa059c00f51bd8cca46f2925c3b7073e299a924c6d90e2d491e74f8442a48b06348bb52439cde110a920c425076e456c8c351e38cca478a91fc34f1ffe14e27a6c4151e9948f6737820aa4770ed41db8a42a47305941a75237a26a085291ac177039148ce128839b1c1d48c61f883eb1fd129ee53d817f146948be1f883eb06950426084801ea45b054400f514d88b6453274bc2151d2e06aa63eca6718fa05d45a2522b862e1b5a914c34b069a011412448ef91d623bc300522783921dde3bb87cea44b1a0c5fa5223898e19ea910c315003d487e17a835d0409487620385b1239e3adc392521ba2ce0d4290cc5a109c9484618092110609485e02184c2a41f07f490781fe9fd33a9c7f483f2a42b10942108b44a403108c900521380d618a2908c06b1f59483e01f80e4a41b07fc0fe803f0e05482e74f8444a4130f54903c23505494816699811b1aa9480e0758f4b1d3148062108c1ca3ff0c5c1f951fd88ae116425c51fb82fe08128fcc4670dda18928fbc3f31d4e0adc30049b388b626ca8f4c41323d147d65d39179153947ce12082e4a3e333c46d291ef80ca09b2749c2b308263a4c17051ed8a1e14ea8f5c0bb057d47a617191e786620fca8f2c16b0401468e2dd91a2a3c7096c05282a8a3871a248e151e182821b6429c50f98b1643e28efc5c504154776212820aa3b705cc10251cba3962c028ecc3fd1e021c4441d83e10eb2110a8ebc43507e54756580905d882a41728e9d179198d47460bf85c50411435634090d4a39f16c488b51cd9ffe092401d84c2a3973a3c2d88eb7222d47261d98444a38f08f430051c587e20ba28e1c0cb05a1470635386ab0c0146fe20a81fca37b02948ddc235055546e62e684eaa36f104c12091b585660b8a8afc6a90d5a1802841d1992105008e2538022a13718ac8af430787fa426a118c60d046102360468306a233143488c514981fe442a83ec5c5229141e620a907ca0cb10048324e05882641e2016c02d1c090dbe09d836e907b15cc41e431184420c428d9c405228d45ee204917a9e2700d4789516f8c7a45ba81bc063206d412620c9048a0bb16ec82e51b188623d828cdce9d0e4145de2e8919a86d718741b54339867245da7ffc0491ffd40d614e90349c1312d470447fb80e61fea7b7c0491edd46be2189120a35b097c75d50c7a18e0b2a8a3c5af228d46ae2d784411d3e451a8d4c5ab080215dc2ec8ecd2271469e77682fb05c146960ff913701c9468e0fe81ff016a3b6a8d0c169040141c620485b10efa39c40f990711cf9467e20b81650dd60d327abc25b1ead46761fc843ca2f316bc8bc519b886e045410c519981ba436a8cbc25f0d5a3aea8cac5c30ad205fc2a58e5b0b260b528c9c1731cb546462e085ab0bb1463e1db8444a31b06847e64efb9df608228c5c3ef07ce0b8a8c4c415088d1ffe059802b0ffd461e2e28175041146160828126a30717448c0c105042d40f6219903ca2ff063421a8384a2fb0fc41f4823505c5417e209905f069545ee2d881f4a2f303240fa436b80820b7c126436986d60f7c1b4427584ea08528bbc137204945d60318135039e06aa8b9c04301d108c61948230a2e30f341504f2b80263caa8b7c6710d821ad28b3c04122cd1f7630887dca2db011429c516b832a07928b4c1cf014d459e30e82df04914596394853aa2c71bac1a85161807e03a27ddcfbb0e5d457e30182830cad45762d884090e49456e7378440a03301cc80c49d78f4e1f323ffc7ff029526ce22c84e48fbb1b143344799940a26cc06889d68c5b18b43ee446588ca1e62898c0452261456606889d0a2af15fc2414f77808e3dda8aac6711e4d12fe22b8459097d454e11f82e08fc317bc350479d8ace14d2239c79d0fc211ca8a8c03d007214d28a7c5c307b91f6e31d827088cb1f6c232514d88b213ba8a5c425088145260ba8206a28f03440fa514584b60f14154514382ca0f2c0f3514188ba11642ae513f8c361864299509b8b52426a7e9c475022a3f4a33bc6770b4544f6113822505fd44ee2dd80bd0b4544e62d59064a26f3b0c01f90f0a26b06640cf801ea26714342be8534a2630d1c87f512f85720c12896c6910d161802895c6e30dd21802894c4350b9e068410a51278b823282892c435031a0842891c5cf031e084a890c5cf031e085288fc435033a084288ec5ab222d446e2d591171dbb3b342ec43dd84160b5676e85d8859f0b541ee82cea23315fc87c4f458b9a3d142775117880a031c0fa51158b862d42889c4310e8142de2f985f5216d444612d8302a21f040423f84e8a21b03b4095510b811204b2884c52d1e0d43c62de90f0a173165c2cd90b8a20f0fac87d510587f242fa6fccd031c1a0a0c6fc5103813e04ba880c06d0ac943fe310824ca1e716f48794307878a09841504303860e0fbc18150fd82be3db286dc41521b543ee08386af06090836076820ca1f3057c29a50f7832607a287ac5b71d0943ce0ae90f1883a) (ReplayFast.packedGroup 6 0x381a682cd051bfa42246864d059a0a0a0c1448df49d6319643634e8b8d663eb417f4d5f832242d219bc3f1066e0b8a5a2d23b173a0ee45354a518826070452883c7089a0f1c20983ed07de41ea528cbb90382357c528842f056647a434786970e660eec7458ba3062e2d1478d8f091e1d2d166af8a51085e0acc74983c902320c047a1806b25fa3ac2528cbb91abe0eec1e491ef1abe4b441dd83c90382104c4838a51168a1ca45d18039255e47d28f7c24f23de47c2528cd5f25a20eec1e48907168a08fc01b82e4920f33c4483807914a12d166af83bb079204647fe80a71e7a2d125d1c41306622e8a682ccff04fa3412968c4491abf3f246af51f5882608fc97051ef80f22a0a6afc41325b2357a7a2d26f0d69357e5b88d5f208632126afcbb906aa47d41278ed304de423c87790e304da47bc31d806f1abe03bc7a252798c6e49e437e426b819207c20e0d2d1038209ac2178ca4a5df167c06b80bea5cb10248bc52d38d5e0c0a135d2d104d63292959cf5f1c0d4a162048e889ac311dc274426b8382112439c81c1085a4a14769843107de104c08c8d61046a0b8c36286c1055609ac2744d61838210b4942843123de3582942c1c107de104c39c9285046a0b8c36282a2a50b0704216924fa3ea3212911d0b32407488c30051f597723a0461b426b80c2480a0e0d2e523ea0f1c1e492b303820acc08c928504d6493c5dc8eb19d622a0a942c1c123ea0eec1e382b3250a4842927c41325fa493a959c1c11d764a163578738a49f454c05351f59f92070278ac3130709070696892ef0382329412783c9078e0eec8f7826d21c601bc96992ff23e2355494280ef00f228d2638c07b0af2072a0e0c1c125c9307641d872697470b641f941c1a5de0eec1e383c903822e8c5a2cc71168a307452892b3165d2d168fa80611aaa4a140778e81168931c6031806918e12e8e20983bb078e0f2408c8f15249e2e8c17080eb24092e8e08c8f4b25fa2e8c97fcb87183a2944597807902e633aa927c3c9078e0eec78a8119047e029c92791f5920e290c5c992b316213c5608c8f8b034a029c00a811718e3493c5d1c907250a35520e0c1c10ba21e52483ce811d62299a3cac21500d2085a0e0d05d03810cd6209816701be07e2117c0a725fa00e40fc41c19e7a47d419a92ef078e0eec483841307920e4466b82c106421e5475383f30382001c01081ab1b4a33c46cd827b045e290c3c9807b18e22e8c23a8db683830ad42098631226a04d41a886d91b4a33c46b38d9b04f6290c5c98a9d175e070478a8e7c8f2b0b041908119015e029c2428007004200f40d58475043736946cd8db51b6e206c30787df0f2a086a179cda51aaa0bcc6df524f970e3ac452851f582324bbc1e383c9047e029c19a841307e60b5c497ccf1023e34ca19ad2ef078e0eec48384130792335c08c822907e20c5c18a8333066a0cc417182e123ea493c49751f59f660842497c9070356173c10b80b523e9241e483892f1d02235a8fac01f008647d42f285ef08fa1a6436286c10c92155c29c51f58fba42cc78791f515394bf601b80a69a573d7c10847878f0e1c7a671cce3023e34aa92dc7890411358680c824f04de423c877826d21c618ec0378d61186d3d165c38c1d074638a437a8f45186535866b08d5f01de2d147a283a316ca1bd47144d6197264a146a9925b06b6358297dcce3023633726afcce324b60a2c6af52f980c6069297bc65b0c014bd60758f4b05cd4bce23a85cd09c94bc61f882e0a5df104c226873ca5db00dc054529f8b9a4a7a6d7c64500d609c26ccc061050a029a676c06101560a16002811684ff33b4142827f1b3133b6677827919d90a066d7828104fe33ea6d7cdaf051633ba93cc5e90cd147d620481ed23ea3adc93c52e98f6a1dea8bfc18d25d245fa975c14103cd4a8e2e882152546085a974c3890c8a09c403582109a0f09441d08d06a5cf018c0d552e5a5a23292971c3a514d54b8601b82e0a5bf090482f52dd8746496a96dc26906014b66218844ca5af0c1417f864125ab01947d652d384da438c0378210a49f035c92752d188761cf2967c30b06a14b367c58ffca5970acc77052c9886e3a2a8dbc693236d3b8621b8ee0a58f037c17052c582e60d9a961c171042947962dd91e4a56f423c95b52c18b5a134c39252bf902a423c769826d21c64af60378f44a57720642ae52b9a1de3b4c136806f0ac14ade76990e309d14ad6210839d08814ace0b98d78a5630c5409a8348a55f0fc41a852ad87fa1c8a770c6af1dc14aae1f6831525533d7c10b52a78b721cba952c3ed233d471620991c5069145ae1df916aa54706147af52a18576488a94fd2190ab9474e8e9815d24da43c466b529d93ae441294dc4750975487e077921ea533491c8bc5297877e0c4c8cf5295876a36ca949c0c71a654a4611d8348a51f08ec1a7528d84560d2a943c5b9082e4a1a945c4210a5e45e28e9d1d3077e474c9368313233e335a8e9cc8508422c041fd839f08821f243be91d2a5130fec8bc52878dd61cba942cb8701de2c42941c06100d2078a8e5d1cb19a94a0623a84e8a4ff08ac1a7527d876a111293dc229244149e65da90d5174d49de1348ebaa4eb03b41825273831e45da938ceb722f549be15b83f2a43f39b43d4921f0f7d0bae0c582eaa4db1c7439e526b830a))) (q (q (ReplayFast.packedGroup 6 0x419272cc58b1cb14e3620d83f29d5f1004757538b8cc24bda9c4c0170022045a1b3c39706cd4e1e33e82e4a70b192c03b82a4a46b15c491a432b8802051c1959064a70700fc0b746d58daa145418f53818726472a9a8d38126a231229c0c3ab073231aa9bfc31b070d4df6186832c9ebb165c7ae537b84b64de62198eba8da31bfc368855ca6ef145c36b53758b624d829b9c31d07e54dc600a800701c54dbe11b82a4a6db143c29b536b8566045481e50ad885a42b29b4c6650b0a4d9e23a84c0a5330fec94c53658b7214342bf84df0ab94d8e20190d4a6c30ea42979064a6bf088c11282a2a6bb00dc0714eab88623aaa999c5b126654d6e2108c84a68f0a8c9a382a894d70eac1d88a6aa6b3171466653578c42010412653558dfe141471453538d9a1bf252fcc49076e297a9a8c39f1885451e85f9257228d4d3e81e83f11ead4d363579110a63f4c7c3bf4eaf9d5e1f249a5c3ab08814d261568ee085f30c647ab40bb85f202ea9a3c03b21fd4d1618c83f2a68701049a0c61704954cfe0c39008a67b06542e68f98a6674ccc7514eb5881216c43be8e711d69474621491d0a6771b7492c53398bca1bba75ad17b1d6a1c9299bc77d03e54016024900486571dfc3d9832a8f7305fc2e283670f72082299ac6130ddd0e6e1cd8c43074e31aa1cdc39507363122999c8390eae4192998c007001e029a60ec5b1081230748bd4ff985ce0b8c0208ff8a65f005c00480e2a65b00fc1a8532b88ba115c2995329808200fc1a4531d990a141637a8ccc805f141401752e3823a33c2966c3f905994a4e2e88e94a4970fe416851d3882e002c8958f73869a01141a54a8f801a000c07241c18cb211dc25e402f805e3b540e04a67a496474a528c24900760d220e0c1c119ad28d63428dcc8383070439e422f82ba4c7486d41c1a0861cf482e81c114a23dcc1e383c9081600bc0e08119180a28d45338cf1151e08bc032806125a52a3e5338cf102322b449959292946b41741e483c71772070408c92cd146a2a3c03c8d33265633c2966ca83023205cc03c8d79259a33c2925d24b25c5474e9258c6a94a3474c9948c85194a29445415329805e4bee2058f30a3a7474c754802f085e474e8e98ca4a57747fc3004cc38d12330a8e5c42108793a2607282008fff102474487ff22f5438623a8f3c9ee7472c6024f3d8b9a4aea5b2c17702e62d92745d0e10605320e15c90dc8603089c1128300970f14540d24b23898e3d22524ce251bf60b246a24a2b8f720d8a124c34926360922483cf7305a51f6612f83028f471ac435986008e2306740cb801e86ef086c03782fe868700fc020834e84373a2c182402f83821e8c017831307761c4420b821b0b7a43c476183430e5e370476883f306ee1d046e186c50e0a36ea10dc1c12652086a388c7a3005e0eec39e46278992483a017c02f0a0b07044838ec304372c8c6994121990a2ee41288c36805f00bc205873c805f00bc39e40bb8176189a017c90703821e8c1e483c7024210c451585970f2a09b401780770e2100be483812103821e8c1e483c71456165c699832108621e541368215023233c439c80af1ffa1adc2428007004200ec01e81ab1b3636d423a860f043600bc26887d90a0928ae69981ff170e29240638a2b00f22a725c3c431023233c40578f3d1ffa018c0038039007a44cc0d541218382048460280cb198d241e0e0905d25f51c4667889071492320c5c382af0e222e9a641cc8315014cae97e8037001a0382524ca4900f22df2533ca6700f22e4a994c1c125f70464073412183821e8c1e483c7186e301454182af19ae101c0908b7099c74bec08e8ce2a53b4a7499250578dea415a993c50d0a7614dc2be82faa52310540b39290a553174474a92a8a64b0fe422153238dd63d32990c78b263f1dac0e4507389d613a4263907292d7259c4b5801ea63b4c6c8158348a6370d24310834ca5571744955531980e206aa983c4c901c9475e18991d68f4741743d153018ed64bfe0e492e1828243c2947ce6d20f9471e0b58f4d069e0c5c8e35229858e1d3290fc34b0c3a48a2641c079176d1d9615182ab00ca3b9a090c0ef23e2487c5dc876500f204823d1cb011906105c9808c3725fe101406382af0f464c1c970527f82c24a3a8e7c1a11e29320e5808c830e793c2603481a4990730dc20593010382473c6018f09080a0abc970830b0f46320c60182af26251e8e202877b0f4607bc93f82caa5c310141a5834d0456050497051cf986e102c980840925fe031c15791cf0ef61e043d382cb04560d2c983c30b06264c1c3df531782b20d32970d2e103dd49fe0a0927ea62b01840535313884e1efa988ce8708854c3e7a580031ed14c367438e7c9e27133c789530b8862085a641c31319054c2637686e52381399e2188e66a6031bac9805307884e3212982c5d11cf1487e90f8c84a607191437e53018db24bfc5808cd724b349648e752ff83823012970d25705954b762188ea8a5b3094496e52d1850e384260ec785183948ee0c683131e2a36bc1c451f188562dc233cc0bd098e19e2784cc03018e2bfa591cb01018e3012547cb23018e2a3a140c28119e6369c1418dca94a30e746d941c194a2070478491ef8d2a1d0277dc5c51df542d67a580030eb542262de90f106861cba784c1c108261bac9534d0d8316) (ReplayFast.packedGroup 6 0x1124205905d0222042c36380e7125e516c2e889b30a1a518425584e50ab650347e854618cb2174428684751f0a49448ff86fca5ef17444d9905d022a174c39e8417250e1b1434580e723d624bc8eb83d510c6517c97b8798a8bf04440858f5f244214441078b54a8bb130423a945b934a36e2a2cc73d1a031a5494346039a02180a427c85309e2213aa2bc45d0bfa17cc37e855aa8ab49340fe545399f2378c6cf82891391403e209810d0566403c171804101c54976209823f24ba0cdc1a4545187f607d2a27c22705c5180e67c8de3094e180aa26ca1509e22832145cdb319e236ec14589c8a8970d0c381544985521b1c3f08ee6941746cc3c2883b1e0213c450554478ae62b8a55cc57315714afe27f84f9196548668718feb203d2e860ca8f14939748642b249c993962e844e451a58b7a3b0c05a91a4970f17340359213257e156c2b08115170d51162e8811502220854272836f0cf1510e20b9088a88339bc992509b95c2326c0648a029027204ca20839f21355106501912715c2446c5f6509b888a10843e787f90bb217046608bff279e2bea409cc6f13fa2f8460f8e6115a9180e6f18cf91bca36b46cf86032136009c409543f885a10bc769543d97124f9c58b433788260cdaa1dd14f119d46ae20291aaa87327141ee8a02a86f105ca1ad12b0e5d50ce175820f1d4d4dde9bb8600a863105493d834d0696088c926528f8b86453c2ec8429100632049478a68a85f1cf42de85a2a85b4ffc8a5542b8706156aa14c1711c312e1619f8b84a84b10ac70c42a7844608941534e598796059472c52f788d2509293fc3cb281208ec93f82ab0dda1b9497b500b8a22402a13ac645070609d2a04c2232811509e776834ea84b05b411d804a8f33039c6dd8d3319e2129c08f8798a83b4ca407453eb963a46cc5454b859dda50725aac31516a92c362d485ab15412c2ea1283df16160f742158b8496172c2458693eb161550968a78b09161a4a745855423877e39eaa08c5ed0bf61a82750c61d1d41402e18a900a8fc317943f044ab8c7212ac33585ed0dda14e40b69410a8430c540ac81a9027d507e37290b285ab170c16a8206a83b0d0429d49e793c247444f353f5867e4fd2a0dcdb91b7633c46d2828314815066376834aa82f16a42d585a715e550563728f2ca82716a42d38a12a823056400f540f8986119c350540d8b36168437686150a654ed65208db89e17001400181168a4b149478543458b36168429a853302da05641a293b4996313e46454a0b941613e4658540b8dca4c5a8fbc41323ed48b62b9856915c937ae051812c968300fc9164085907a06a46ec8dd31bc635fc6f58cf909162d040425409844a0a82a03c77d236541862099060a80b04e426f532da65a03a2a01c03906a150061c88440a5b336f46da84cf25b14ffe1fd83f907fa2ac29f6c11b023a336a8f3d2e31aa9382e07392052032382c17984ab1e1e271a70cc5c305aa0822705c0e7240a34cc17993ed1b6937de212923c86770cec8f349f797b627dc88d8acc9a3b3ffc9df84c29a1305840a88f5e939713fc27889ca9a033474680827d05123422680cd01050637da68ece0b1a3a09ec70c4a418aee15cc520460587e20fac1a840238c0a008a180c60106024eea957cf3505ca0b8c01f92aea7fb0c540a8813ea7f7063c2c2855ca7f309e46cd53f78b524ab29faceed068214e29f9c4ff19614886753922107e52ec62b48bb0a7e33a1c22253ef8b861f0a988c3fd26224ab296ccb2b16864b6458753ed89a227929f5c42307f20abc9f19324a7d3456c10553e78856453a9f2c39f16354f8e3df87c6974313e45d04365884e0d929f0c0dd025d4f7e2b48a4687bb170c21283dc89df168427753dd8aee1c629edc5c11dfd4f663448306a56308d495853d79f4647429eac10522454f4e082912486c710ac1b153d189d6168c28787a2a79f46cc74f9324a79b027c09653cb886a460a9e4c42516e1451e0688685228d4f160ba857108564f129c3c2e7008a42027a8c2690d660c0a78dcf1b0c6a3d42934c4090efa39c48bd926901824e1a9e3c57102ea4f1699091869e6f050479b53c38b764122191c3230e3546062e8843123010d8e73687b50f7e08141778362a783096c8574c7d9efa41040fc436d87e60db417f4a7b94f631f288cc5bb22314eee9c493bb0c010a16030828501512d969de8f0894f72d9453d439b87362e4c5c6839317394ed67538f5ea58f08dc9634a6b81be056c0fc438187024ed252fca6b14bd4efe01d80a6a77b00540078116a7773cac00c8116a773138425c53b785460a8405286669a8f350c66e82831a8d4ed609d93b0a7670f2c11d809905414ec6369831e8f7310a43dc53af82260c0a9d0d0f1029e4e8489253ad845a2e729d5c5b90a650be60c382f8a7533a1c41852c38ba24b0a91bc5cf246d46862dd841901be46829d3c06f1dc92ed65da822d18014e961168d9aa7470fdc1fc8bd2a74344dc084539f834245da9cec47f00e94e6e1fe8724a7333b0c89b91a50e0644ba9cbc5bb1e914e5654792ec9a1b3d7c686801ea72710a46425391855e0ffc3a652c58b5a3b02912c30d072e4b12393c4030e4d1d962f2861d0ec9330e1cb832e859b1e943a683230599300e6618cc518061a146694cc399861a049124cc3998630029c7c3a92416)) (q (ReplayFast.packedGroup 6 0x1cc2598165170b509c29d44b38ba2163c2aa821280e7174427584c90b4213a4943868b0b721bac5c2807301ce3b5425982a51a0a338c4e74ef1817617440418e890ba63b86985873c9d134a1c37585b90d8213ac2d0833fa08a0cfa041c0bb0ba6020a19fc5a10b3614da041c5d12616174439e92870dd616e436084eb09d2168423a8479010614dc254853a810705940ac87fd1c0d01ce20b85d1229a43cc19f8ee1060645dc21b913d07e2020c039924d06a10cfe25982bf23ae0f54152833f04763a2274bc40503e51b4620b872e8cdf13546da46498992139a291c3ed07ce0d2a259ced3231a1fea120cefd088903ae00a800701c902ee07680eb0d821b0c35784e10d561a9c27180bb08264a1c25992f523ca01a403585232376417c140824127760c5c7968f4d161a174c39e90430da2159ca1e45238d8241742e992870e7a0eec20992f500d24794785866f1e6a0fc412093bb1e5a1b4437f857d102512ce05d84131de210c422680eb09c63bc4218821507760f2405d86c10826417408886ab09c21374361866f0a4612cc32482411fa20b5c497884e8967104c73384b323da4c22291c4c1097a15f42918e96a4231b0418044b3a7ea12ca8f6c01d28ae06aa733c223289d19be20982e324a60b9a259c413255d045608a873c849316f439740bb81d6138c35386ab09ba1abc36186c101764a1c2598f0b23ca47ac2059043089a20041f682a90492149c33744b39cce12ca8f5c5d30e79272614089c8a3cb1bb437293baa16b162c2604115a85e16f422e943481773bc4224840b01d602ec82e84e10d8647fc08a4ef181d61b04259c5d306010456073892f289a12f422b846710c64702075c0eb0ba612cc680873d1f9212cc2e98d010e7a04540758ef10d8a46ec82e9043216a438c497900f8502273a7c6c06b24313bc6259811501d63bc2574cae918564f9c5ac4ef18ba6340439e905d216a400a505c5a90b4e2eaa259d05d01ce282c08a80eb01da174c497879925f61cf4a1c92870ace1b142594a0ba0ba04547c68a0b1e1603ac807840b0e66410c22683ed23ca092490f81650a5a3bc28f2c2a900d65122807d05d022a4c3c4978799141603ac07685d30e7a50e42b384b29f1b1b1c505c6c5250e417408a930f125e282c2e986c5250e1cf4821905d022a03ac73d9282937316a42d589b895d316a42d58ae8970f4a3c4e24ae38b9a26ca409d2bf28991a36209868d06960d3c114816d25551a3620981110216088c11f8f5f24f64c5a25fc40917d504560758e6702290a2e27c84ff15c5045682e81150ba203ac2e9873d082e4a1c37585b91a021a2c74a86c5289647ac49784b30d1a0a2ca0484be8d1b159c3cc91d7022a15f440944bf86a6517a259c6eb1a02512c49783419cf612ca199c41523c90c06943873c81d70ccc2e9905d1f1a0f241e383bb08921ccc20583410d8e03ac1809417097e163c2e6868d016a42d40718ebb1f16484c29e8f9c8d1b24bca2644bf8ace03b42be928f138a24bc05a90b501c60b6c23481c124210c0682e80e7125e28544ee89bb01a234ca075c6c7201e1a3434980eb27ea514c41e8a411e1e14f45c340eb898212fc036847701d647fc180500fa0ba3bc6073892f09673bc46dc43419f1a0eec22483c90e66102c2e9833320ba1b149da936d201e3c2c85a92f51e6a0b9c036824106820cfc15b8f410966163c2868b848967196425991ed1e554db682e900f1e164bd479a801300da4fd4120833106820cfc7a0865926da47da9dac0e7250624bc505c0e71376277450a8a0b01a212cc9bbcd3d099e34da941c0e7125e4a0ca2649a18ae62682941c6591b7226942e6850d08ea41dc2ad8f4100d23b8c9a9853696ab14445aa4f8d8ba60ccc82e80ed0e7a4a1c37585b91a021b14073892f0f3250e42b38f8d28460594941853703c6143428881ae9f1b159c778c57328ba26862bb89a08f3316ac2d389b48667174c2e8810b20ba0ccc0b283c90e7a105c94385b91a021b1474a87990b16130c0f18469286519261728f35007e1494830434599e236ec1418da4866704542e885d313660ccc2098d010e7a11241dd83c7042a438c1a28f8d0d8a3bc42c785550aae192475390b325ef0c5ca0a4ef18d26104c088857d0dfe06ac778836f003649447e892f6a4a311dc3244f8d868a174c1998d010e7a0eec08a83c721c617442248215136641743638f8d24a23d0427285a1281d0d162e885d30666340439e8449042a0f1c1dd89b320ba0d14362937727ea04548718f0f27694dde34984130222130423b84751fa206ac778836f00364bdea0f8350868b104c2e889b30222042c363925109564fd427282e51e6a010c1a252518826196432f8fd105ca3cd4171803f07e2418437291f69fa3104c0858223047e0cc41a091351ebe49bc37f9376866717444d9905d0222042c08a85d325ee102c399844907760f1c10a8fd128b651142c7855524a2139472b86790d42488419d80e70666186c02554458ba20854088857d03565114778836f000e136c86c852506a1516e7e892f7077604541e390e30ba2112410a840b0d8e3e347a084e5288a16842be940f970a33c46d28d9b04f627227e8d2f7077604541e390e30ba21124399840b136604440858fd10d8a506ca06c4c3281e11a433a92209fa34bdc1dd8115078e) (q (ReplayFast.packedGroup 6 0x20f4255929e857f008c1a183c7077604b4083812f08ce1b1436180fb020203b4060844923021ccc20580731b72148c2e689b3057e406c4f3865f0c064bca4f3c9e715d120068a7842b0852307a3edca9527ce2b0215fc5cd136617bc54c82bf1f164882291c2bd282e2014947877d1652045454a446786860f1c1dd8023025a041c87180fb020203b4097844923021ccc205807308ce1b1c27085231e1e2c348a64523808203a2233d1671e1e2c34a1e856714820a9ca06434380460d0c9f083431a02119c8f544c3820a04b2233c3430046148c36184130d82399c35386ab0d5e01cc0978f2f01aa036c8c091bb082609c414087db0ace130c52082a7214a49ec233940b0c011f6e8dd82710502505c09680ed2879148e011834327c20d0c68085d30e7a008c1a18fe9020e040429187db0cb642848218ee68fb7008c1a184130a461b1473391731fd204040398801089a0fb43ed85671a0e19648dc91cd88ae116425d51b988264294a0584b29a0f159c335883d0be618e431b85cd253e429409e855a8fb70d0c29186c50826008c7f48801089a107c1f694172086040408387db1cce45cc076918100e650ec68390a50cb212cc209940a9a0f45cc335943d15d2341c16a928f02e22a62683ca3b00fe2d246838b348a47008c7f4810701da46041a1841300e61b1c8dd941710020b7c821844d0a46438c1f68281069214c4a1e84c38ace130c52051738c264b7a4d2c55513494536a1e856709822902770c4230842307a1a1c023025e04b407d8ee120ba4a1c394834301d13b8677091eaa12f15a42bb8a7ea08b15dc9ef4ee180463fa407d840b100211341f68ee0a01f101c3914ee1a0ba5072180c4c901d1045620281f480e7174c03986c1022a0f2418048d5883e0fca08ac1151cf520060978022854f47f42b988d4822b01cc35386ab0d861b0401185d31fd203ec26e84e31dc20f2c15382a923760aac400823b0ebe1cf420b8115201703a40974ee180e6174c77083c92421189620b800b0012010c020912b0c4a4aea770cfe900e6138c26e86c10ba6402c18084131d520fb40b28ee0a01701cc7f4802301f61b042e9830108163aa409783ed045e507225fc405097d3fa6096802296170ff493249b9801a000c074452f8a5e07d2039c5d300e61cf44dc8023025e43cc09680b502ca1bac68091730a7119e60a8900a8c07180c33c4a998b9a18e44e5c6371395279e678849d1b6926e6011812d020e0414076812f016a03042e980730e7a43cc2b38165250e1bac2c58d010b7219f4362868b05f603a429d800b008216742d0927f09ca40647878b0b0b56169c54c4073879201cc73d42bd8176505c2ec4073a0ba008c097812d016a102c1e4844d07da4ca40748733282e159c076841f2086460486b81650b164c6c1a4846d05be08d403940bb8b8617045b54073a29e4b62011d05d13ce0af4011856700e602ec2e991e724221ccc82189b91dbb3c5c4e285d9100639b44d48f0513f9279e2e989e71dba3f46879873c9dbb43944f3c0230afe0af436092870ba61cf415e86af0d82008c2b3807308161ccc1e490431fa23c5c76e89bb144216ac20489c50bb2200c4028e6d0efa382c83889e722f62774185842b24513f4605d91e69e5b03bc9f34f178b86271276ed4131db93bc675b8f009dbb26ec51084090e4a20e43fc9191142d39ae21291869c171df48bd80c108260b9c1f890709a7341c48bd83f11cd50af615e80230ace01cc05d85d31dba34e415e80230ace01cc05d83bb078e112427486c71d16406482e91e71c16273c5d18f0e9a730af4011856700e602ec2e98d391dbb1cf436391e70d2a4174705c799138a382c2e18edc9dc314941a64e89884a3c5a705c9dd137637a68d98a149a730af469c82a90176102c226943f09d134e615e80bb0ba634e439e841709d21b1c8f387290d2a487c189853d201d34e615e80bb25f613a480c828123ce273a256c7fb09d10d060779266857b008c05d8d1d095a479ca2640238176008c15e86c323ce0d0215ec0231cf60af2027c6c70d2a1cf2011c0bb004634e468e804f0d5e37a41dd83c70792423ca0d404f817613a4011c0230ba6382c05d804e9c170f24a2c4de98046379e2e994589a73130468ec6c309d111e62e6855c8047008c73d847889df167427749a580e2120a301c2290c0511e601180bb0d6e0c842e989a50d821b0c943873d081611348f384791342347467c4479898250fc1548478934b02ec82e89a51b7226840738ce29a3b378c2538a0c934b13a423a8db923ce26925c3c5370a6a1bb47db467b8aee15cc5394629a372120a301c3f1062e480a011c0bb0d6e0c8401183c907760f1c31486c10d861abc84791e708f226846dc4479898211d423c8d1d134a180a314c02307920af605d84e9009f36e48f389a108ea2692011c0730176174c39e8417250e1bac2dc86c50d821a4499580231d1236e42ce85cd212e20f2011d05d01ce338c3cc84e908ea0af413b83cb077a26945c38de31bce33e46f48d39009e008a15ec4e908f2358482e91cd1c160c0c74584330c520c4c7968fe881070af433d407380e6174405d85d3010512ce30082b72445020e6808ee080e702ec2e980730d824a1c2e88ee080e702ec2e8930b0176174477880830ba61cf494386eb0b721b1427584e90b42) (ReplayFast.packedGroup 6 0x21ae449801310d5478e7dc8f0e941310648f14a05941213dc5024efd9dfa11028fed407100947ee73691d0a3db169c49b5063a0c620124b9c5a90b4e25ca3fac42b0fe922c62d585a7116122362bb85691119479606e812aa3c7037475251e18d2a46d2743ce872295473620e86eea3731074100519b8b7614ea8cac0dd066540a62059028a30f105c1a6517d88ae11748b4c6eb0b7214ea246c48d19f51ee618683990dea1ee28b3c3a304a2385a8b2c72b22c942761fe909ca29b173c9fd5141814207aa89cc45708ba43e62dc8534a15316f474a5097a2fa3812814c31307760d3278ec313077610b41c2495992a213dc4ac48538a06214a13fc27f195d216e22c845710b523e64bd8f0111f13ade2a08d7e9c5710c48144cf9885e3c72247ccf9091e115c75b84591ba133e622b8cf91c5541ee2cb81fc9c5711646ec4cf9890e38aa039c5f300e522de22b845d27550d1e1a382e4915b374c6ec848d19f1210621b8216907f004c38e85f90bd6116422b883f115a41ec2ee85b70d3222c425d88b70d02375c26884fb1a7a210409187c4a0f7004c45685871e0d22b677888ad0b6e116c22e85c90b4520fe83d883f08b2115c25c86c3136541ee7788962936717244d94ef19de2116c22e8eb70bb617742d14eb788b23ada778c45908ae3744247883f1ba53ade24c84871bb1004e0098d4f88b2353c2438db69a9f115c6da4d158932123c68a4c839d6e4a125d0c313082642a24bfcef1236524761df8ba091af087c110874c911f102c18983bb20e1216e05084ba8027004c4b1483f8bba176c74a4013802620fc2c3898e90af116422d85d110ad20fe00985670b6225ec8368805107d215e08284e6907f15f442b85d88027320c22b8459097243e4332883f20f620843b9864b097601dc0f6871d0bd60074009800b0bfa006446b896b212e25fc44780a110b6247407180c9005e1b743778d4e92ff0ee489c8141250a071c0e6878502e215c441d897f1cfa450436c8597265544e622c845708ba14e429a86d90b2e1c5438d86f10ae2156c4bf50f9907e115c22c84b9097607b438e85f30bd6007400585fd0cd202940518c8310b600bc377816f0a71247642d802f123925962698dd6907f115c4b290f9107d25962df85c310ae450422c94570342233a42bc5c1130d20fe41f85b10bb2116422b84bb0ad215dc4b2888d09f2028442b483f8b6220fc2ec506d881223163be8e7110874b048bd483f88ae41b43c4845908ae12ec4bd845b08ba173423c84e702e203b410385770b9a13e441f80a1113520fe22c845d107e4fec42184f9118943e6402906d8efa39c4836509789a2133c84b4eb79d6e4572641c45708ba16cc641853521bf1b640a092609907115c22e8c82a18f030484bd27122b941ee738877d08ae41b673e91e1250940ce01b921688c30dcc23050278bca17bc34e4de1890a18446e7465780ca3f0a304c6090cad361620386830b521c922a2c40f234515062a08d7d0a8a37822a0c5430a823612810c44d08221ce2143cdbb050e36ca3ebc4870fae3c4a80dc4091d3a45727cac5d30e7112be03384af071a02b47ca81df071111c6031916880b7016c238479f8f3e087250ec61f104d284680d8a1d0d12284280dc6850d06284a7f4c40f03f13f861cf91ca9f47172c21882149da305cc7828397264139ce1eb83889a0f01840544caf9b3a369c13d8cf298bb491c72e4bb5976a3172641c5b30a652c362078f4e94132c3450484f114212c3627f84f9195d281627e850314091196232902095d31a145c04a99886248da520c3f70d06466a4f3c17308523862413c5b30af639ca400cfa304111fd68328fa3230d1f6e18983bf20d91ac62068fee8d171fd4413465b8cb61b1a32fc3f7269518a62e085690bb1189631484e884df09bc13685e5204d180e1228247000617947d6426b8b5e09aa2f0c5bb21f114be1e291e2897f0fec25f4523885247ea17cc3c505f112ae0a9926a846300c41184477880244e2233c10d19050d0e35892a086630ffc86342db882641ea15fc4870bc100ce2278032857b1bd48ca42a780e2437a011d05d004501ce2f5866a80470a9c6f38023098601ca0e0c3fb0a5d01ce01185d3054e04b407d812f06861cf40398313077a4a1c20b872922ce4cb2039c5d3054e1cf403980858d8a4a1a039c2a70046174c096810708721cf407d812f00e61b1c35586a71fc218940744073854e0d0c03983d504ee008c2e9812d020e10e439e841701f604bc08c868b0d223b4407491ff1d4e0cec00580431f16180415281c10c8e191404285cd1f3902162e9858f01090a9e1a18023081646041dd83c7089204bc0968101057e0af41538567068601cc01186c30d8a399c16d86590cbe0cc417183f1239a159c85291f70a2e508423a8f8508f24d4c771906085b7399c2b38d07107a0cc42f485eb0bca184c2e686fd214a418428a9032854f159c011812d020e438c080812f00e60d1452082a70982138423b88db0d8e429416d937321650af63998023068604bc15f9417078e0eec096810701da11248c0840b00e650f43ed8801147636e42338ae906622ddc93488050afa0af2198c33105ae0fca233c07f19e10afe15f856706860f1c011812f08ce1b0c09680fb02020eec8c0807301d2002c0218f8b09564a6c84b44ab8ace))))) (q (q (q (ReplayFast.packedGroup 6 0x3e9e05a803f00153e2610b8f5f87ce07fa793c6eb264e4a1a73ad20b222d19c6338863f0a11002e0058e749533002c54c4f0380165152778c00b28613bae00591f68967002c2594edb801650da737c00b24f51a36005868c9a13002c6844db1801648825a0c00b168136ae005924c9a9f002c9e8471180161c42686c00b1a190bae00582ea9a57002c9594d1580164e823d1c00b0f45318e00591c698ab002c8394bd7801647025eac00b1a552e2e00592a295c7002c7e34a3f80163d7a084c00b021128f600592309367002c8d1499d801645524cbc00b2165263e005915e92f7002c89a41638016058a4b6c00b2259258e005912a929f002c76d49498016429249bc00b210518c600586309227002c793460180163c0a284c00b0c01007e005801e823f134c08f850680b71244284805a921f129468a454580161512467c06503aa027c45fcfeb071209b229acf650a6922de45b88bf17a21a045ea48bf8d121a0c62a48b798ae2f5c3428c629163002ca04938a8d37184434d489b80ca0a5c7e2469b8d8a1a6a43fc29305fd21e641586c690d715b466648678072018c0e780a890bb179437d485b884a0fec2d5884fa48e07d241fc3a91125203e286857b0a651b3600582e705c602d477541f7881203440fb466f87e20fac1a442cf845a0b3a2fec00b01b2203a2f5cd7b19e606cc6b444e389c628fc1d58a3c89c70ec41db8b8a891f19bc699445d801618748aa4459800e3e2222bc6cd26fd009e1d3844480330efc80940138a8e3762005c0270032004c4678425107e263c005845708ba17842c58459117d009e6a789628027009c009848f1339009e01388be891f16e4949445980320fec271845908ae117462e81411e8214d222dc75904d70fec7f042418566123a014c1032249009e82e800b0bd617f422391cd2335006600c894e801700a400585d3109e226a005c019129e002c45f8027113626741db85a90482116a013d0a90b7e009c4068759231e226a013c97b0bb100762d48e6e801707b4005802710b5002e2b3800b0aee21aa005c01d001644e445b86eb02dd009e42e8019002620143be802710fe252423b891322fa05041358936804f16ac01388050efa07b41fd91ed03e9216e2d5845b89c6116422d885a90bb009c433485b8bb216fc27248579fb62012316c3f7075211022f9c3f92295123e21b9050857f0ff47bd42958b9e210202ac49d090e33da014c83f131d009e0138963004e20fc247858f09c62b8a013c83f004e263c01488b109c6116c4b680ed10ae4bcc90c885b121d00a600c873d1d86048c4b64027804e20fc01482950032263c01187408053006408c845908ae37146e38cf3005201543a086b7097a1b146e684cf057d0a5614a8019076e0ec44894295803221fc1d58878804f0064271802707ae0a544d98023131d0a5601385f30bd6485a013c027052a480a013d20304ee121408c84e308b2115c14d80271b5233bc6d58db1005218b2013cd9b19e211640138fa71b6d006600c8997107e21744c7497b8b4e25ea3b1c42d0ec525ce2178eba92db138c22c84e892b7037417040198032219c41f898f09f225ea00cc01927861ccc90f495987621c6a3b1c3bb203d09e63b1926b04f24b424a8c5692235214e0838302909f15dc4c745f98aee1762039c40f1fdd006641f898f10a625442fc884f08b6138c22c84e50b9a002c00c807312c6123c2c7910321ca03a24a8c96d12b123e6074892e90a711642718f411de2214c22d84e50b7e256c2b3883f131e10ec4b989510e6623e24b9c567107e263c914897311f13bc6429845909c613a4076845b09ca17442df92f312b6159c41f898f0016006407488b1121e261e050812e921f17644018e6d121e226a429c45909c6116c27285bf1e82256c2b3883f131e214c005801901ca20fc4c78ec70e66505c47cc8f90bb117e627185f90bd61b1c39986a092b7261c41f898f12b61ccc429498788b2138c7a084e912b6487c207920c92b7138c22d92f3107e263c42d8db8921f233c83e8986907f26cc271c4e3121e20fc4c744e3921e263c79f8ef112b6243c4c784e30b9242a2778c90f1de2263a938c1db03f9256e2c3895aa4d7383c13e8e22a3db25ec45f80c910cd138e487898f09c61cc490f495192e61ccc8f6488d87863f2242dc56710b62232427c84f09f213fc4a8490f92f6243c27c8866921f138c361926b12f6169c357885724e2243c21588cea4e3215c467845908b6115c25c84bd0ace028444d914f1c3203b40ba84e70b9a261a935c96309e225ea8cdc45708ba057c8cd5267845a3502125c24b05c521060818840a4cb0304095525389a2133c69e5237884a4c92911c0c10251485e33492028fc7108c22144e389c61f8c41f899c9d2b028409647e389c61ce23cfc79f0fc525b627e84f112d9138e2fc85f31d2a172491186b509c6485c20d812d0e8233e41398fc8a42f3a5490b8597244648a4271800b003203a409552298bf217ac20e907521e21a74296872ea4473a542e492229d2b17cc2fc86b508b2116c27381071d2a16d4911c853131d451e2029146a43f267400988bea433170c46748f9900a39c447c899ca42f3cfc4c7899710bb13dc4bd485390a6217427c896ca423103c226520388b2115c25e485389ee214a737c3fd1dfd224e7358e6f2295) (ReplayFast.packedGroup 6 0x8a4111881786961b2e86f83488c1b22ec40b85ff0bea1bec4cc89830d960894114822307220edc1d58387112e183449046cb8b62089c111882711ea21a43be8e7122f6457476080c10cfa1b2c490486987f6089411487730f92452c22088cb083e108c8338387071e242c44b817120a64ccc2b881cb10c6248403c83bd11b5209e2d883fb1cea218c41387c922961104465842320a6242a413c77d236625da40bc5ff0bea1bec45d83fb0452088c4cc89831262205c2d884210dea09ac0e0901b11c21f2436c86dd0efa2484942814106a2104c47a82c91b45205e1cf89308f2f162479946df820a1ff2365c41305d11b262e191f68c1b0f9c92a44658b520c3e1fe83ab1d0e3b020a6c5a927ee00d6765862880630d5c114822302820d4420b873d0452088c0a08351082e0fd401a83cb077a0e4419082771b363704222803104621f1c3e487970f6a1df47388769102e119430688a508420534413830f20ae22ca306cdc10446366c30681410bea17fc43486cb22ba1b7c364886f8dfa370a365c60d0012088c00b82c9058a23ec8bd80e10dbe230436587be90d317d42ff88e3104e1c04474860b8dea370a232c22310de21a4448917b0c1e457201ac22904460d2c20b8917123650240518223069e00d42958db31b821c3c6dc4035a6be17d42f686670d8a088c13b8d9b1b6637046de8db50c1600d42678464923750249af83570012004491480a8922f088c91c49159f0e34f447dc60f1a65230621084231182227c47d490f88821f2c3aa8225044615dc3bb93850e352386986844091b30fec468c5c30b5611040e087c7018239b410580ed025123062128421118122e62e18577115f16a42ec48ab92fa245c4c085a90dba4ab2451c5711c29227e1128227086e4a82444c3f707f22382442c8af110a11dc48a41ef818e07ba440c8a50dea22ca424c4bb053e12e234dc667054915e6444857912a50d6e2b8856d11010d662de91b886af21241ab869b085e10b421883e70bea004400d85ff0452088c37e88cb12160d640d283c924a90d661128359078e0f2446d889704a205cc6c34359913e0d6c1ac8d8c86b70d841ad8e0e913f38a41ad8d8e90931a6c216893086af1a6c21888cb0d3610bc2168431044a00441118017124223d4498890b113e228c46d8991079a212408b886301de35646ad8d5d06ae354c19281cf1aa1228e112822304a208b46fa489f8d3610b4498889702e6006c0088431034a35e2424c09f1321211636e89208d37243c34d82270452112c1f9469b91ea11347fb869a8f0717d42f686688d37211434d85ed0bfe088c1fa840b081e2664424889f11a216c43778ff51d461e0c6a148498d0617fc9af9335109217d42f680090446005c48d86671a86028c07048498bfe4d7c99a864b0012088c00b86650e6e212445188b5115622e42b985a91a86403c0708835013e1d544ac8868909324840048223002e236493f80e11a8621240638d3491b3002400d816f11b2225a6a1cd490592380247cc2250446350c66e827b1a8123660a38d66908b089c11483f3081e23e422588450446089413f484588965024207840b07ea227c46888d9108a16c40978ea30f0703043c188389a233804709827b1a214a8608182fe8d373a9c9508223044a3c3c2fd869aa543102c2f685ff2542234446c92a38dde1b746e052a1889617ec9af869b8d3636f247cc009002e23e28b8c0e1125d2646112822322e122e636e88b8923f089c114840d07e5246e48f86dd1321217e48d86dd1311212642f86dd10914a4e218890f88223a9a21fc83710761e9c3ac924b07c210fa456c90f115949ae192926aa51f17ec2f6841925071a64733527f813e502293dc425119549ae19392609c2b17140ba8e14a49b228406588aea48f10049b05243883a3a9a69acd2f064e34d22a1c1190012005c2a180e51a6548c62d48628a453199439d4ffd91c221bc0a388a09fef48a46d94ff591a21b7446c4df79bee11122a1c8f50a86088c7c3cdbd0c1f0b246cd4543818e032c06094111d8622ba02ec18d0df60e3a019c2251b4a088c6cd82251e1e09dc004801104f633c47fe8f870156029c7fb8ff51af236e424281d91b6e36d402e85431ace183c0195229844a088c9fc8da486cf0c341b3445d88660acc182841907e60c6418d845d01ae037c00f5221813208dc150500d8dd6403290fc25b1de9486606580c915652676182899d05fd281e0178a06939b00bc4e65217801a000c0715203a63e4a1273fc17f07321bd42148e7ea3ef456c10451ed86260efc1a651cd8b5e03240e051c788464f3a8e0c42524860d028d8c1750ad638628d1c1051c0d466e21b8103042145f62d3842522bf1a24841515582e2081289cc42f1cd144d62b585d8a14b103c2db9039214a07f2896c5d12257085c3ca89b29b3f08b46cf50b38ad64642854d2e7000e3c32852cfa31f4e46c284cc5c30681420e1fe9099088541ce23a847888bb0acc22e505185663b6422ec2ff1d4a1174170501f8566035c08690dca02719f49434f778a6e3ddc2994777839a1ddc2204feb9cda396a748c3f726e938562129321041136b61db83fd11250b763be8e71250a3a4439142d985b20b741f9435b86b60d5c70a43599b1e0d646c347d79b3e37946e98dad0fae37627edc09b011e007a7e3c8191f09)) (q (ReplayFast.packedGroup 6 0x20ec7518e7d12421b641e59238858b251c11182c50796209c93f88fb243a2132162c9470bda17fc951891080bb252c02e822911b617d42f6822504460b14151927f276e1cf445d8223040a225c997884711f621443628d3c858b22ec1e583910bf617d42f685ff058a0d7c44b896711dd0d7e1fd889110be2382162c3fb07960e442f680090bfe16ac22087c90f9e1df473887f91cba18a40a082c512421bbc4558ea30afe232429c86c908da05c405281e2858b081443185ab03820304881405d8452236c2fa85ed044a17fc111805d276e0f144a5835f0e02370c1628881125a24a41fd85ab0ad24f6a1afd121041e1cf2162c6f51305017611488db129622ec2fa85ff00ba1bf46e1873d112e23d41fd82250446214434d8d9b1b4a36f422182c50f8e1f243df877d06be04542d5892c90a3081406080d12206214234dc6c50d360e449af4543912e0d5c102884d24fe0f1449383cb12220c3404f83910b6a04b483780ed1276424c46182e98e620ba2114c22906ae150c144c94b24f6246c44f8862845308a44a5841f123d08a620f8897133222ec2fa85ed0bfe08a411192691b361f24775844524d6248213ecdf904fa387413d8d2084fb0a2413e8d0a80bb17d411285ff045210d4890805c91d705c48fb43a7874e46aa45ac8b511d6259e8d5896692cb494c4b24885910a259a82bc3af1ef141461db919ca02f170c8e0500d8dba4c422c6c58d1e0d3fd62d490829fbb08941118cae9f8f08e48da4f679ffe45b27afc1631dc53cce12e93ae9e4f332c8bc8b069e270aa401d82a29e07088c00f82b90c624044138474b80ae02cc3a54efda0f60852765c31921d117de2fb869c9d0f07548544e15899e3c4c35c8fdc904716a436e88231d81092620e82489c270f0c37f4e0f842608442cb8f5e8357001c00181aa9c0300ec80b4da381aa25240b1933e9b1b10cc89e82b305fe099c22e82f7207a3634829918d224a2e3c5518bb9176629146c7c4771d9a42ca6c6c2b3207a363c58b8433227a0acc17f82671b1a0fcc1fa845d05ee361c81e8bbf171e109436e83ab11c22a8a6c7c433227a0acc17f82671b1a0fcc206903d173d363621983e906320c6c4a490509b0f10cc15982ff04ce106c6c393451291361e20d843305663bdc8284d5d87f63bfa6adc3ab121506de1fd87c70f9239b43be8e5b036e07ca6acc897251d354e2bf900c9aa316e4793483f87ee20fa0fbc5af03ed11c601c8470901f16cc407489b896e226a32bc2930cad35263098f66947b0fbc51e42cd87fe0b321b6c43306d9350e2e6936498ab173462a4d3f88464a72696c16124b92c2e20a8f0289672f5c25947658c221d924c9c3a520ad26261d2923492ef00248e9496b880e470a4adc61122e5254e2149224926314342be907292173bf42ec4897912e240e20d8952912f089c114889691a70f9c8c148a18d8a11249af4897841e4e32437cb0b0f911a6e00480110036005c0e08d350b5625aa1b0c41912b50d7621993c0864717ec2f6928285e30fe41fd88a085d3172c1b085de841f34b420f83e712fa17ec2fa8323113e10d435a82e910de1a6c1fd84410f92225c10788dd279e240a107cdbf044a369421a841f05e20bcc3a6820f1af20d744984897864625f41f38d2d086a0ba4437869b083e089c11182e1018234fa437c99112950ba64c8894b12fa1a6c45d897d132217ec2f690750d3a0ba46d9469b9a86234a191c9910646252a1b0c5f50bda0894111809f0b1a1a6a191cd2d12fa0c8c6a188da864711143e5876b064608946d28d2d12fa17d42ff89770b6a3c1c2b3890b086621bc2198107025a24c446d8077013e0d840e5889692ef26443a0432385da088c6cd8d2d083e26444be85fb0bea089435a84391b7e0bcc4c988cb11b625dc4c488f50e820e441de92370b6a3c1c49087c90f96159c9c887550d760c8a4bbcd2d11b6107c1f3897d044a089c111907505c225dc45d80c1024634d41c882a09a870e444c44d3f92ee34d62d781c09a5b088c11282770f063c3a4c8c5f50bda0894111899104ee19a448f844904f1264648f897d0892236c4c4c5f50bda4d7ca0480a30ccd247e48f835692fb081443142e9a112111c1e84205840a0ba420e85bd0232005c90789538d2a399a102c953040a1d024afc3fb084a170c221811b24790ba6102895305d21d024acc41b23c10ba608c932f0a86089c111841b0d2a0ba24a9c95306ae10bc48f4953a526232c949890b02324e243e848d587f6317243dc023005d16062009178840b1cc44a988d5248625644be8437086621ec20f84450f8e1f2c736876b112e17fc2fa86fd1262232c0b991d1040a260c0768c7112be16044c0c4751f8d25f608c88d5248625f421a93890bf617d435a822505e6242a4bec8d512a6256482e887b08763a6a4acce5f11a9254e39a894a916722cc926491b8846242a48bc3b52355234e1cf88d291d30edc1d5887491ab25dc846873511d21cc448b84171176235427d8942922f002400d816f044e088c2a1841b05d21ca445d80c911aa34bc69f8d2d0652244246ac2270452235494c48e982324cba473c1d707a9238e1fd85af03e522463068988904f2244413840b11c921ee1db839f10f5230621a91ce8c1b3e0c30648b3818e032447348a58b123d62448c413104d21a61de921e904f) (ReplayFast.packedGroup 6 0xda22fac8bb129a17d445e868b0e6a266a345c5b31e0e162444c8f83130a16c43d788cd0e6e460445045f591b607b47eb90e520ba1cd4472899b0bea22644b089230ada0ec432786dd0b8a2244345871a91cb1cdc4ca48bb917625e2464c8c9241d232e2db90688e9305fc8e887490a9122ee2d98f071fae258445d84f510c922ee47288bd0af626142b385891132232c466905d12460edc45d89950e62414c4cd890d0b5a1b74211909c91cb15ec4c288bb132a3f5c4b085670b5e0fec27a88650b12226446583b7119a414c398890d1336108c4bf84412036070447b87c90cfa03044b28eed24d1237674e8f0091b73e0c4c248cb8b8a22443a48e6a919313247a448c3829e0c8a45dcfd709e6258245ac44f08a211d426488891c8a11a408f48b387b6264a456c6ff0c1511ae23a8479253e3cf428985150d864ee4119846b041d22ae23a914c915320dc3f8c7e709ad17d646685f511791e4622a84530b2a1e4410447af88aa114c2e285710f5e1fc444845df8b6e177a450c979132a13ec43241278142049a44fc0a103cd225e340915c9123115422881750a9122262e79076910b102c7944881876e072481f871690fb2d541144875a50e1bac90d48738626427c1a883bd2055218e15983e906320b8c75280410021217e2dd80330a7521469f98cc4909b0c4c8c34367a0ca4ba41b34847883a16f49cc4845873e0e941cc8a58904f37146e5848b1b8d1fb603687d28faf16d439747a38af23f6405f479f92ca4dda3c1c14f0af11d762e5835704291cb60c6912503c203dc07e80808e2310748d24701940e313a366c01102de035c7a746c980be1e7c40d469b82464bf2338c2911c0100260048f5e8cd3002489646538012361a306c0091b4518060048fa68bff00247ed45fd801219c222ec00908b917ee004912a8beb002485245ed80121b322bcc0090bf9002e004800a8a8b00242a2454380122a62284c009161512ce00484b2896b002476d448f801234221bac00916810d7e0048daa86b700246a7435780121c42191c0091a190bae00482ea85e3002469542e980123452162c0090f450a260048c6284f7002462a423380122f5a114c00917a9089e0048b8a844b0024954422380122b8a107c009147d04260048108840b00244d941d98012265a0b1c009131d047e004897a810300240b1405d801225b2029c00912c500ce004894e806300244a4401f801208ca00dc0090c01005e00485088023007c004c01b001200441aa803300ba006c13b85f50fba088c2f6866b090a1e0c36181191b3609ec6de8dbf096a38546da40118012020400b801b04ee0f52004c2250036088c13c85f504ee17b433486c5002e089c00483b5075e0ee443a803110f9002600b80090022006c13b8fdd014e0464112822304f217d42f6866b096a121433486c30d8a37ec7128e271c2a387a018ce6506ad005e00d8ff7003609dc02e85f50fba047c0298223044e3994004801703b203842f6866b04f612d46de8d330062123c45989d883b3088c00d85f50bda014c13b805d0cd6028408f82270fba399400480172015047e8c4805280bb006c11282231e1d014e04085ed0bfe014c3778229128e01746e040818892247a029c229003609dc112822300a61e0c682889712fa264447280a11286244411689350ca637f2029c20504521ccc426820f0446076400d82290e66244448188e5045a35cc1128df504ee081435b81b10bea17b400480171a0a33fc3ee866b00a600946ff848501021d743f6811f1cbe03a447c41d983b209ea114c22904f7006c11282231b36369413d8cf0845310ec00d8277079e0d54019820f803609dc2fa85ed044a088c050866b1e1d021608293cc8063088c48a401b91b6006c01880850e76083c9214085810a225c00d88db20ba00c42de8e5f05d20bc49af83d124860dd420e82271eb608a487882490a5a005c6dc920f01460d6c77c8578845310741138e5f20ba00c49af83d11eb6370c921843307220ba403b90f1028208141448ec3112e3e44398894b11121b0416282290e0e1dda178c8db0036397c018820505123b0c0048011053e199405481230d8a1cc4332905d1cbe43c40a088970062089412486d90a5a1b0c18182c5122221f449a893f076215d471042e9a0ba397c878814100620814144841d248616f444b8225044e088c15082a507a23d6c1ba866508661b1412486d90a5a14c429087310d86252c16284df0ac222b43eb883d12ad0b1611482c511ba24141fc83b7121d0b1611282f2845308941798872810b006c82e85ed0bfe1bbc4cc88451b81017636e891080630d5c6ac8357081a399c450891e8037236c112822300360d5c20688971cce247c22482a30d8a0c8a00dc8bb1296236c114805d058a0ba400d88e9082e0214178401b87f6110c3e4877d112e002400d803102de359c7fe93cf11090bc61078ea680630fec44b92870e5222d40188c5c810b08941118391010a0a8a174c05d0e7a0b164a58009002e183444b80e90c1a1cc444b80090036088c1078ea7082e34cc0b7872d1f0e3ff46b3405d8452236c02e82c50c1a0ba4881897c85d3183444b82f10012005c06080e124fe027c1c8812d117603b417481c1088216443e38e6d0416232a174c5b505d10b1602e88db0a8622a446d8223128e0b14060917b0f0a))) (q (q (ReplayFast.packedGroup 6 0x43da4aacf7103264a7a4a7c2e105ca18448234911922210644a6c111040924468d0891085e344841f6818f09560bc248fc3a304a2194448f494b846a3a641728729245d17de90780b707e60ce619c9031049217a42fb4455845a11521b5d0ff06d609224a4c5d1203a08924a3c3b7075629724a1c6852209250612486c1108d24fe1fd884e927b0fe477f40df81be004249dced516d524d6065868505a124ce2d585a715d924b603c83ad03950ca6194871a8d1f1a5c3478016925749d410548f5886e0acc20c874f125623d408482eb25de085a495c185029e3bf2494c40103e9249e2e588a48e9f1064535432381ae166419182eb027d178e3a785e292471df469c49218ca20ebc38d491f9b4e413c6e54919884232023a5c42516d5046e08d874a8fff046c3ff4001823600023a2c11b0e89178e08d85e28e9f046c3a7474782361d1a47cc8f9113d243643e82b506ad23e66608a170b921a8c27a8cb491ef2d5400848ef8c9e1c62476c42f081a0acc7d88fc890670abc4b540e5a0660394381883291b710543ae45b18b624192166c3fd084610f43e48683055e0b3452048cd884630d245ec6ff116b14146e148ab8b562be244fcccd142e13e4660489d87fa405a42dc95f10b5226601981fc91173ad440248878b52418c45c475d8b6e40e40fe803f086a1d7405a8f6090cb43c43008ec290ab07644314843885a0f0490843e1a79e1a1406891b307c2495c9254453882e19f43948452902f1f2413547c3882608d418988168b2b0edc485450f8f8e200c4178441115e1c3c9fb44d7848a41347b3445598fa366a229c35104564b32228c5390a1e4cd2227c0c10381046e4bc84510b72046c46d844f110e3d242ea84f1116a2582227c4510236135c46d85ab089e4a1c49191a9113223e42b48573130a258428688aa88a3135c228894d07f6236c2d5845508a6266c4bc87c308a2253446d84f7132a165443284d712fe23dc08d85ab110e4b2c9ea890d1132108c1db81c109a60c1a3e1c7c30f831dec41788428237046c466445b88b620322cac4f911b5114608d88cd11b64604476411b8236236c2e184d70b561154229899b081216543e08785107207d496089788237236c26b85ab02362272227c8db089e13dc4ca411b90aa109408d84510ace16e446d85c30aee15cc44c89611aa6248c1d591f70b9a05c423a907690ab2534399899511b613dc4bc44518b72236c26b84010aee22646a989228237135c46d85ab0236227446d85770ad2222a08dc8db0b86135c2d58451113e24f41fd8425117a11040e088f90f8e15cc73689550416046c42a80a111a122f61cf83ab12564a5c48c489f91b615a426b85ab113922262c5889e88a3236c2e189850ad2114449984111fdd221e46d85c11309113e26b88db0b56113c229867d0d2a23dc06891b30fe31fc43c0488387764bea43bc749042d21c61fd817f0b8a47da436c5af01a210940e045f588464a6226bc5f509ae263228fc5cf023e086226bc4d7117900262868479032606548a685cd039e002494d84c90a3d1f9e309861104911e4623f847889af1e4426b87e71cbe266a3f3c57711311e4626b844f08a616a43c885bb20ba15dc43b886d1d823db40fe8837018210643f3887111de221a436d05d0b52159c22a845310ee15cc2b48ec11106222c417888927de21b23c8c4d721ca253422383f502be16a42b3845508a6247c2e184250f221f0c0b887c72802079248fc44707ce247c89088cc923f15a44c248d391a6111a48dc15d0cf2436c2bc8193010e078a444c5cf0a1a055c0b489112276047c008847b111124462e7850d0b76084c7c48fa9023d23ee2dd850d11f5243e7a4910f099200ca463c5cf118d135e2fa84d7131923962be8f8491530d642de932704911f960b58d5106b1135e47284d7117a1f94454899a920b173c71584311d8643c4300821491f715f429b48a9915222f447c85bf0b86233446388ed90ca13e44bc48c78b7a04141098f89226e034c08f48a989ae26123f2c98511b61f9446685cf115217ec4a648a99152417449148b58afa22d2454c5a907564fc4760489d88aa114c2e187e890c34ea478048598a2a06640aa8f968fcb170c47d44d7917a227426b8e5f10c221643f2890e90b343940af88610fca17d442c89690bea25042dd88c711521a2476f88ec9153113c22988a92735231e2fa80c10196080420c88ec90c321844b885f509f2262a26bc89d0bea397c76f844721fa0fa41f380d901a6241426b87e512e2169c4c547e58bea16a42d6896889af03042fa844f08aa114c487898b12d2231c47685c50d121f0c3f284d6921f170447c4191830e06442bc490589561d2417582109207383c3a4c0fd01ee0042228c45508a21d2247ac4370212084244ec89d113123a645384350b76084410b81970b3e15e43d188ba914f03f488f489d91d205d447a889d02ee229c21a92c291eb23a40ba88db0b8223ec466817702e2266c49988f51f9923ee22a84530b521fa247ac41d21e223d410240358b5200d476048f988aa114c3f448f580da113c2288dd10a563762477c68909ad23a646d85c108a211542a487f3100e1764472c5a712f1236e2fa898c917700cc7b64229828205a40ab81c902e208a2450c41d112310d433447af881e10c433445fb881e10c42fd468b84a2) (ReplayFast.packedGroup 6 0x7aa277c33b05c10dfe2b084ef06fe19147a2469b96ca24c22a1c5b91e9111c628690f8834b0fc409f8630812306940488021081a34ac238854300c2192434d80a7277e3c2c1728d0d0d8a15662be8a648a87008423880911a56069420685d310f624bc6868d4e88e3024469581a50042174c2a1896100c211d42e6840d235e026c2c28f211e964bd47b882e1210245bc1e48ea90ac20fb4238855906992586695854300c20244010840d0ba61a6c05393bf1e1600e417282e11a1a0fc41a885598e521ce22a1c0911a56156401081a517520d142be892f2536150c4b086151f7115662e690e322521562695c1a508ea02440108d73240a479c3668fcf08e224c2676c47519d9344653c8b6313ce31ea676cda31b0d19262e6840d235e192436092f4834b00840d288518e6628120d2cced0042103404885d3034a1ce443d8d0d125e3d2c034806d00d63c2c27f84f90b9a3e745d283452682352468888510dba3132686c431235e44a41e9844c8ab340642ac806b1ee133b60488021081a479c0579205006e02ac006806300ce1f1479e927126b922661bc88151f39069667691af015d038e7a380de81234afc010840d01c6113421883ef0b9a11d40d2866501224ef468685ed0d823dc2048c02108ea1734206920523ce35cc27386cd0122132444c41a5a57e008420680e3089a10b42188d2b1a9e4ef44978061014a06944984d4f9e9601a44984d2ba57e266623a857d1331272e37c838a8a27144c37e49118b9a34ac6a7806b00d2343448889cb0705353e6958d4f1ee219044884531903a14c43974dc180c6019c83b4dab8b9a11e42af847d0dee12ca695ced31a5511ee23d80749b4717346b984e91032159437c86769b0f173427488191f3615926b9c4750f8935660cd8eca9a9f3b9c1c14d2b870618e415449998b9a13a42738fab098e43121c1c2a907060a82488c2a90542185c7ba40e39332038a366c5cd09ce13249ae40e38a1a0084366844907820f3495f89111a56479c04880e320e514d629a85369a7b173410a8199041d244620685cf1c5608540cc89110a8738ac49780b50a86010c94d4d398a2a18c436a4911813a0a644b2811f016a0b82366c021081a0f1c1e685bb23423d1c48881fd0d9a143401083c1079a1e4403492f923cd34ae5b290728eb73b143ad82e29a2b18c41f986d52762157a686c06b00c20aa238fce7d0e3e2bd43408b049a1338ac0104d058bca3f9267fc0b909cd330e11a922f1d3132c68f3920518c7485c9764c5d8b52169c53b4c559da6438c847826d21de4af233bc6770d6925867a5806912c11876173861d05c12f562e68bd507e51b5636a83f2989f0a041378f7e97af144c36a926f002d2f5636a855b0abe11fc7724ba98a0613e45d44b8b8b0a41ca5a0c40308022b7a393cebd0e4d2c2e186814719852b8e2bb8a6c953316e46a94a6b897200f42604a6588ea008c746846a91830efc46040e39f16069400a80e3240900860108de71fe126662be92be8e87174c3a149558aee29e2475c4211691206e72b8f4109691f7e28184f915e1117e2d485ab15bd0e0e30b86668043174c7f888130afa23ac010845f0a1a0e0c839445f8afa14348398475229a06841e88845147e11ac4cc800508d24a6c25c8dc526ba1b1492940219fe2204c2be850d20e623ac2e9802107071cf434a85b908361cbc37386e112a90086409857d0a1a173423a855b20e63fc424292cb229a06841c183d1108a369c23584f91b8e206c01084690fbe117c6e24955896611f411985cd04f625540348f7092ab106c34a86af12b23a94274875b80821d6a324c58512a911ae23a85cd08d6047c085864894bb00f440e44a180361cba24bc4d90aa1123624b84a109161232250cddb094233da24bcdd11baa125c67a424384860b8a52cc3cb2379295e212865e9483006c4544a3f87a221146e449a3883207f24cdc8190ac92116422899a92ab11d44aa4845908a268a503c1a3033600424ecc5850cca02949b349b3846a39924d1c3b70756295a4cdc84514ca0ec461f48eb91d6280c8f591a1142a10642e98969133615dc22389a893371f944fa83ab07ee169c4cd8f17138a1094485499b8fca27d41d586d90a1a16f42e785a3098e132400d811f08fa45dc2b289ed0de2108c38b90870cbd26662bb89a2863f0c7c2f88fac932f037c73148fba2663d9447d49958a1a11e24c8c6f90dee3caa4c7cc4b21da32aa4c6c39d075231122cdc4ff196102fe2cd80be930b0acc4c246d78a261b5a4c5c4df0ac9261620c92c689df13bc23c497b87ee4e024afc19312bd037e06b80de92d71a5475248eb92f6260c76f905d0b86174c47585a714f231641db83f70aee25ac28191c107a20f5c6648c310d5e4dea475c4250ba6170c20c88eb07ba176470c80ef101a05c43ac850d0b763d1c8d081fd0d9a197c5318c15076e279c15985cd08fe25ac6228f5b0ac923ae21285c30ace15cc2bb8a7314c611d41fb83ab0b9a23ac83b498389f2326a4bec319271925ee488897989f22d8a4b8d05d167d25b603b82a092d710642dd81fd1b921d0439e852d0d2a09224b4d1ef0491259e15982e092cb0fbc3ca863092c70e8c1b241d1911a435c7e4842f0e9e0acc8788ec3271a053c0e881dd219e035c008896188fe15824afc1890021255e2c280110bfe)) (q (ReplayFast.packedGroup 6 0x34047f8410da25204322a7d3c3282d14de21193248a6b293c8e38a2e899741d4010447187f220c2235c3fd10c10e06095812f020202b21b6c5cf10b20db406c80d30e92047c109436d8b9e21640b38903023e1d2405f4167882a059c0fc433d88ea04142358d1d14d50a16082918323460fbc0cc819f0af2437445d41d198121a0460541139992361466540bf842e0fbc05f8f888107132c041410d821a0a1434d81d1021a11d42e981131fe10a160e8810d08ea17342e98ff10e7a156436186c50cb2206a13fc35f06b1044e27487c50e7a1aac36086a709690116126804500820d62086c0090ba63fc408681d100461cf41428417022632c44d087991db9044e2de913703fe2a3c054410d9fe217342e9810d03a2008c39e841704fe0444054803b0072044c10a427f8b9a084a086cff10ba60664086820f03a2008c39e8867007a11c42a7916883a30f444228db2821b067c7f885cd0ba60434011873d0152219c01d8417042e044e1f69162821b174c7f8873d033e17340048113021a1b0c68e84eb1eba155426481d1147e32c44d041d1883a483a089ced31dce1aac274410d87a2024405789c881573d4c2fe409185460aa401d80a8811f0acc0e8400980420024048808f085e0acc20680ab078606540398ef70eb607641b686af1e8502ae010808f001202442e986af02263d0a048c0910042023c399941300121734965810d134223b476e408f80420024047888d011e002401085d31f92103487381130042002421782b31e8633e410d86b31d9e14342bf8790811f0084004842f0566174c04792fb0e723a4c19e8d50811f00840048ed51f2a023c2e688ec811f16e4286842f056610341f9854307021b4c24b84db1e85007e12180a50cca3b4c85a40098b9a008400f90e50afe023c29b8009079219e40118dc1039e02ac318801108ea192436690dc8013008400f808f04fe15fc399850d171611d40c980090c9235cc29a45378042007c358801f0afe1434010808f022e09fc121c0a50cca090a08bc5cd1da6045c23c427f8122513204eca2124d226ea00fc56104fe1434010808f081a1734011809d0afa24c423a8f851b823dc436086c30d561a9c8fc92f50972005c6b9801f0dee3b8c29b409d850a02bc11a83c7013a02a423f80651a3a0a8a2abce710aad158613f8021011e008c2b084498afa11222b0c431015e08d41e3809d10fa067c05444498a1a008c532846b08ea1b0c34c427f8122023c010873304fe26a44e28a21110e27d21bfc577135109fe0488021011e1ccc2e785fb135228844fa93331375073e01d809d807219bc8fa408f84fe027404880210ba615fc1bf87390b72354c4e78a0512621b540ca808f189e09e40e7900508e10dfe2068c55085a0dfa047c40d08920f0c1e48345011e026c0e98d3917150dfe0ca8c5520320dfc6d785608dab09fc2c284750b9a027478d86d51716156c0ca92788dab1684979465da03220541bc856086fb31542e69019102a0de42b2427f813a00842e9827f2032173462a842d1132408213fc09d012200842e987390a1a16e44e7827f08921b54498857d1f0a0df41e992870d2e2e8c8f1427f8a1a17343b2857d1f0a09fc6e0865c84ff0a0413f8637205d1d9633680af05011b5633680af06891a667a091508cbb45440534557a0fe248a08bced3285502f620690ac813b008420690ad013a008420686d50aae197403592f5022e3b9c3b280bd0bde150c34c465d813a155c32e8a05014a1a6a32ec6d50552212432e809d0aae11d42e693bd1e161b540108855001a255c04e869b0aad215620692f51ed63dc2424c09d0aae1b5448847e79dda469c17146d78fce199a33bc4750b9a4a046b988190ced1b5601083cd013a155c5b289311409155e4cc8a04813b44a40108431081a02742264275943e13dc50a409d9a1200842188d3d0042103468485cf086208540cc8795013a17b41e386d50ba608dc170803f0086459439c409d8b9e008421882150332259413a809d140909d601085cf08621e542ab8275140a190628688e48aaf00847ca8905235e0fc420685cf086208540cc8965046e0adc1e382a5140a11d4331865d17ae005c2ab82e5008615f442445578e521cac36b85571eed14f68cb82b3051e09744b391b501be4dcc0ec45138a26158218fc95f17150c6e2be898084870f3415441d184ce0c6c1f9409181220744010888d0485074601080910486174c3208113881a439c7e490d7056610bc36a85cd02261abc4b9853d242615940eb855a8227044c20690e70b9a3f2486b82b3085e1b5439c938d03a20db439585a309ba25cc909831f0312262a320c40d21ce3d0c67c864125aa479a22eccf904ce11723adc26913950db6159840d0eb5090e0488ed500423f2421782b3081a174c95f810d0e7221549c68ef706da118418c822312e61acc162868f048504363578961021a3d0a42ac5d30042024495f84751daa10bc1598739271a1434369c5cd10aa044c77285650da63acc43d897291db3f24159840d1eb623b41b684611f3a13844b9496188ea173421782b3081a1abc7a092f31e8625cc2d0811307e60c6c772887b0da6262a42ac5cd1e8633e435993a71f6a159218dc31b04d2215243dcee5260615921c0c5cd17aa1b5436983810dfa11f42ae45358a1a14d47c246458102) (q (ReplayFast.packedGroup 6 0x3c3a464d181055e169c4bf84071e0220bc41c8e6d0ff22324472898b152a243c5a49313061a25c2487c40f0582410c4218b3f18fa2c5c2be8d9e91cb170c215820b04121764076817112d523265ac88b914e509c627c8a3704e219fc010881ba30230f459a8a550b4e260445c8885100a39c487688c88bab44349f3427184e213dc33f802119b2460427b85d5278630222eac4f7150a2dd440d8b0484e319fc01084f10b4e09c48c084c11976302c5438b77209215dc215914f01da35ca260ccbb150e2c1c5bb85770b86248ca1291a902e2319c472890e84e3169c1388a4f0aee460459489e711722f8440290431ce243b45ec4271a3024f0c13885d50aee262c33d8a2f085624c4836817124b509c6278827114762d6454a933308ea41b459f8773104214342be89311f0a05c4378904316920e940e5871900ee192c260427189e2169c2e1842b284a453c2ec817101da2014738906d21da2bac4888acb25023c7401186ab00ca028c1384a37801227724e5ca211e0227724e4cb771e022ca24d0c577146d266e61e8f01179926662ab8ac0931715dc51d49818aee29524b5c56721c1259e5bb8b3f26c62dd24b2c69323e525865bb8ec1167d255e04a812e92472a1c4f38c8892232b544f38a2e921f10b41dd83131e2a22fc0328022920739c461e8ac11e0243b45e68557182923b63408685164d19fe01087330cfd1d969cb84c90b722c8c23e847f00361d9233fc67f11c123ae56a91b317c1238627884f71971233e7a98f749193410c60a467f80421ccc33f48c7965246cc54a467f8cfe230e27c82748cff00848c085a709ee2dd461d8a850aee10ac33f488780a648aa064c8870192032c5524887a2b226b2442cc1f13ce2cd242bcccb16c6170c43041b5836a215a374c5c31215008601091ea8d4f1a9c3744531808e14c2438c42910e121d60ad88c28ac7105c43a41b78b5606da055c5630155197632e92b881c71064071486988022c2a1b5c04106d5215620990aa8d9318cc3644815885a22123b4c3f7168119de21288ea8c4f106c4b54535801223e2277c2b32079132e2198868887f3f24159842f081a13ba1fac3f9087d0cf61fd88e0834310948fb410d83be233a010c535021a00843b481a1067a16f420e86d5272e0024313433d867a0fd2229c41b0d2a1cba13dc6e10dce1b32086c7690042043429a827b0b7a107426588c7119109ee53c8cb309fe09ec082944c84f72bd41db88590b560fec9238441186231643e48d01250e1df43d28bf90d821a4472e82af04f6050418b84528c7b0fec2ca45358042043427eccb309fa3322086c7690042043419e81a108ea17341fa85bd083a14d400487111d8633fc90745358ed200840d0810d067a3fc436a83f596c6170c42a8af4867b108c2128b2a821b3fc419e810c8343008453c40b1a50219dc31e8980804313c43b485350342221c40a8021118a2d642e18861197500862d388c516b2170c2ca83f917e200842bb85c30bb220343ac88070eaa1dac2ca83fb07ee0fd470c817107ba03b44f385d3239202c240ac81523d523960518022902b1da40d088c50a6a169c27c881500123c5c2ca83f913b9231621184251669205629a8769076e15dc23a88870b4e23142e1914f1c3216542ec80ed02e20fd44038d73250220543aa86c10de2492439748c58a6a0684443876911521b5454a48a9876e169c92391ab167e3404594488789ee13c465c876909ee06843e285350b4e15dc33f8b748f8b108c2128b308343174c39e87c50a6a13e427887690342221c506489987f2242a443c105118e463474183b70b4e2bac92391ab18a234045f841a18f8a14d427c8769067a0684440c42313d906863b483b7001213e44f689dd088a0fe415791c70f8e26ec3df87e513ea0c340d089fc8f8b13dc2788cb909f209d4082918d25023e6c18d453589e229cc3b488810a6a2a1c51d83fd0b8610942878e6d0f8a396a29ac4f909ee220454289a90ed228ec52a8347110e0e441da83ab148a298c33280a323761f9429a4887884a170c443434787f20fdc1fd8a4f14c60d1c51748878f8a47da440c5d30e7a13c4539887d09f21da452a89a9020a231c6b992810a6a1a9c355841b0d2a128243ec4f7150921862d4886090f70fe42ca486187fa16562bb859490b3108c618485587f616ac4aa8594909316ac1fd890a903722e420488c510091b562de8b230dd2107488782050da920562e6899a8ed3326c3b484f10b4e32446148b5115c610ac70c87c582e224c23b4c769193506860d089308ed31da427884f91406324419ec57d06791da664d868789ee32a233fce19229e05c40768cec8bc728bc8d98a4e868f174c01080dd12d21a541a340c5a2f6457406780c50cfe1a1c2f14765806622a2369c3fb1cba06d48a543898cde1b640a0888081631a541c48c45159625a406e86d906b204a417382e5028202c41f883ef11010e263698aa307122b523adc5bd083a3b0c90780b90a850d1e1a383588dd31aac00d86c104911b562de8b2309d2243c23e8a408da725a437486e30d9b08cc13d46b388ea368a34dc80d0eb214dc6808a4e87131a5418989b3046a0ef41f782b720be0e2437c80528d3331b47808bda80031da40004649882649a42ab823507a917f65f68ae112fe326a29ac53514f115868d98bec8ab3) (ReplayFast.packedGroup 6 0x1f6403a887389f226a23ecc02100ea1ccc2e1867b150e20147388f01149e103429e8eb5145d187635687d886ff2c943448b7280eb13e403a827500ea0dfc03a861d0da713e44e2461d80ea1b4c004875b0c391bde2198f288c3b01d430e86d30012169c82e880d0eb220147388bd5131d1b4e03a86d306ff0dfc27c8f1686ff169c2ec84f906fd1b4e03a8009100a1df4463880d0eb220143be88031cda01d400486f7084a396c369905115651bde03a861d100a1df400485608c3b01d439988051ce2002427c89ca86c30acc1b0407580ea13dc0108b7509e229aa2f9c43308320acc06e8ea50c3a3bdc0ec816324ed0d7e0b4815704ff03e407f8010837b170c2d38ae280eb06f403a8ff0837b22a403a8021037a2ea459585c30b4e09fc2fc84250b86200c4068e6d0eb23c1431687e5108a17cc5e7427f8b86169c2fc8433165610742de84250b86200c4068e6d0eb2396c105817101da2f541898fa104ce0c0c1c786ad0dee017425a4267883a10cc18983f305723e842de826904ce12d4029827f06be1a444394bd5884a18b42e1887b17b12ea60de84250b8622a40108ba90cf6200c7368f0510c232225d4c4250b86169c33d88031cda082c0768a090b2a21845c5c3f9181528262198419056603745048ef7133b18744ce4ae3900620145718e6d1ce20ccc78280dd0d3106f603a81bc96cb10cc181912f04ce00ca595c0dd0c4d2b8e40188051cda39c47828c6d1d8230fa0dec0210b4e2b8c4f381bc838700cc37386e101fe099c0b18302837b2cac63741b787f6070c0db914b0ef606f47f541c39cba0fec0db81c322952d5e3be8ae11956419475a841318952d0691b8aa69663169c2fc48a980ea174c3a08b3100ea2d0445491ea96832d5c5988b4100412d5e59885d300ea2d5c39e88a996922a545a8842111512d5e2e18b3100ea169c01091eb0c4e030433d8803100a39b43be8f0515aa51446374b418b86132c33d4b31965600822b0c56115c12cae08386af025a04ac4bb9111221e25ce01b80ac8d6710cc159841b0c4e194c06d80d501fe00447648d58875b041c9a6419b89c60eb47bc4075833625cc03a86b2930310bc90887e514e11ace7ca81ed09ee1aca03ac021033610bc908839100ea26048788ec30282034c595835f01fe15dc2e185a70bb2201c3b581cd00ee04b2595c42f242229c61e9914912e126062e989730e711dd683a873880eb00840cd85a70b8610bc90883910a1a16ec4b88fcf04ce068c07f81410f2211fc2b380750bb201dc3ba437185660dc24b9c021085e066c90881070d5e3d74940812d0606195c7e7453d8566248c1b8842f2422103c504853d0d8225ca4bbc107250125c62078b0d1e8e15e2491c0dd087d1be62078b0d1e8e15e413380ff25a51b5e08386af1d15132e40188051cda1df478288ea833725c40cd84f716e9066e4b8819b09ee2c120cdc5c312e2260401085a71246066c2bb89e70bb220143be88ea8337170c2d386d70aee176440288070efa1d548d98a65181220541dd831308220ae415d8a711eae132c0d1819b0df225dc0084a7187760c4c2bb842f17060ee432893dd0e361bc436c8ef50ec648bc7b9826703363c0a36bc5c30b4e15dc2ec88050efa1b5a491c5c3004210bc2d3840d056629c449185770bb2294c97d8b0ba4c647a434b8e9323fe00c407f899c9247008453885a70aee248a538c88314e22c0e083865294e3170c8d48c6694d729ac5ac467b8b4e176433d8a6b820e1abc94047c188121f02532d06523662f62529c803100a39b43be8f05148341946224a3fa66625fc5ec840912fe15dc2d388b913ce20143be8e7103e639f40a086d920522f8251bc91111062b2a4d0c0c1087d260638e85d30e7225c60108905085e041c357896ba25e243e095812d006e03a2482c42f11cb0acc87d48c98d0a2c0a413c68919b1206e27c89ba8daf46cc60546b3960a24145ba45a5880e1a248d980d10ef61e0460e87bf0f4e41521d0c09505490dc620780dd06c24e1c7f4427187421a2a010c27118620dc413880210b490df62818a1480430084138881b06f917ee2d58af486fb09c453c827106e20df42d2ca150893140c664437d86fa00841b882710b9a28544aa8f2d0bf62d8a1bec02106e209c41be8009142a2fe457a895522364ccc2e18c5916c611244094531878e0aa21b8c271186200848c088c904e21acc53c8b630b5216ac2c885a50b9a008457a8ccb081e43c476190750fca1d945918f4702823f7c62c89550af20ec47688c7b085a068c1f989311f3a0dc465985310df21b5c41346b3804246041388b6304e229e42bb82711192279c9f3942501da05c463d86b309f92326010918104e219fe33f881b8b520df233fc95516c6170c68885d9100a0df473890ed0983410c62c437d8e66332a138c37d09f227b41be8271058213e433f85a70042173451089cb102625fc4178839137639b43fc88e50bf627121bec27109ee19fc010837d098230e45298f01230220e459887f91171130633f827105820df434f84f70042336478088390ff220bc7368689230213dc27885a7098223944d0857d1bc913065ab88b914e10df633f80211036008413884f10cfe460416085a7119213045bb8cbb150e103c21584750aee248c8a7842d2086210c076921118fa2efc40c8d1d06fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169c50b8c5b15f620f461a90650e96040c3c28653107633449b192cb199d218e2d38423107a17042b585d9101a1d64316863d159520f662d924715f51f961f883eb0699072673883fd27ee1c9448586d90cfa0e4484b8e0b152d043e33e810e837b16ec06e8419039102760de809d09f2280a349c9d5236626c20ecc10f1dee1a4c0ec816325b5043e159843508323a9406b808f07e60bfc08788628d0f1064448409d837a0272100c5bd226e2524878409d89f2008404e88f9040209d2265c8f9096b22b44fe42018e66288401a905d13e9027627c85a7004226ec50b90b3100a1df48d989dd0042285c13a89bb216620143be906513ea200c3da8733081a26ec510809d1d6a155c11a89ed07220eec4e7820113f906f60de84b50d0e460401085a709ee02ec20785d3199e2dd42b584cb02ea3cc42ec8391100e4c0439c475b820623a2265cb750bf230ea25ac1bd096a460434344b5837a169c01080bb06ee15ac2ec84b5100620145708b510fca32a4736877d1ce241f44f388970ac203b46378653195512d605d84b509961ab64568b488997169c2b585d9100a1df48d885f91222132c52983d9110a26840fa44b58176169c2b585d9100a1df427b8b0520ca410c632437789ee333a145c21322ea0492133c10306ee466a100c1770dea1a2a0e4d1a10402055c0e480330c62428a0e4c101011604a20dec75b1daa169c010828b0eb6072489385770bb2201473888031cda32840de8b5117da46c44f3907d1e02107c63780ed195616f420e883d0626099c7d083030d5a12d241ec5a70bb220147388bed1e0232ac0ba88070ed6312c1d892fe837b17cc59581bd16a107260e481031082466c2cb8fcf1d8e04d42bc853d80c604b20e4c42f24220e44399840f0a7a169c05d883d0ad6176440288071ce21dac4e481751e6e072241ec0bb0e6614f441e88051ce22ffc7808cd08eb70a2c2d380210eb6449c2bb85d9100a201c738876b110632849e18bed1e0232ac878888f02822624637488f9d86034c87888a70065220e2d380210fca1d6e14580212302169c05d88830ad617644028e712786223c37f875b1109223e2d390430e6625842fc899a910702ec9e1883d100a39c45ff8f010e66334241ec5a70bb220f44b887d982021f62145c28b0042220c57091810b4e2bec54a856b0e6628dc01a8b0691070a2c2d38021110610dc081888f224e15dc2ec88050efa41942b08c4b05663b648db841323fe058a447d18111070a2c2d380210176220c2bb85d9100a1df48328561189634045ab4883804202ec44190b30e6620143be91b31ce2169c48289c914ca302c44784ca9107008439980bb0b4e24142bb85d9100a1df48d98b21147e2ff23f2cb51185217e465046bf87da41c2145c28b0d7e1ccc57046bf8516169c0108733224e15dc2ec88050efa41942b08d0118950a2e010828b0dfe1afc57d860b15a91afe010828b0dfe169c35f867f0c5220143be860b11d51afe2d386bf0eea18a44028e71230232ac324898e8eeb460465046bf8dfe169c2bb88850d7e1d6e2fc860b16911afe64089e716d50a2e010828b0d7e169c33f8629100a1df42b0904314c919fe668897f17fd0a2e010828b0cfe1afe57d8ae1160e00d4359d043159519fe21a85a7230232846558629006a201462592690626104c11f890d07e50a2e2d3802105162bec56085f915290a2e01080bb0b4e19fc5bb898b16a246a42ec840d167e0a2c402467f804202ec2d385770bb220148368cd1187a17e621591b085170eec2ab402180ea008453c41c38f8e4c920dbc42118f50086535867f004200240db80750eb61afa010c021052a0a2c0db807503860edc3ba90750bf20fe41fb87e517a117e62fc84410f8e39b463d919316c517e621084251685070e33f85d30e8200843ba81b721e23b0c06981c2851719fc03a8c9a836f06dc35980750bf226d401083b705161f7c76a86af151a4a042e180ed1bed17e603a81b7004206d476a8b62836f19fc359800900ea00844ff8be315ae16ac88b877d100a3b542fc8b4a836b0fec2d585c3084a06dc2ec890b036a3862374cec902dd1ace35986e890af0fe41fd8aac8dd319fc7f846b380420a5403a86b315ea2d8c4aa8c7b0b56279a359c775004201d433f86b319362bd45b1895517f210941fc83b70b561ba23bac67f00ea1afa2fcc5c30bf11afe64d8b63084a215a33fc07514f2008476a86bf0cfe01d4664850300ea285235fc5d3004219fc03a88830eea332435f85d3004219fc4c087388d7f103c08385d31086410c27e873917f231f45d68c5912ee35cc75f86bf1f75220e03a8b6300ea17ec01085770b86344457a91a9110631625d4cbf908aa2eb2571c1410dd640a233fc0210cfe0a54571467f80ea19fa5b2c685194d2b8e7e98812896b1b0425a423b84760aaa535ced5004101d60108ed500e9231e1ce91aa9153028c09443478062189a03ac34700ea28ea439c22d1bfd1f66045812c838700cc0e180ff04921b045b24347868e01d443e434780ea0d1c439467ba3b22a1a1a3c0210fb2170c03a88a914da19ec1a384251006203473687591cb6082c8a58fe102e203b41c883b514d24d3c52248a98fb2170c03a802114da19ec54384251006201440683fd1cda39c43ac914b1fc2082c78083b514d203b46c68a4e8fb3) (ReplayFast.packedGroup 6 0x10b466085ab216620143be9065028631620deccc1037a2bd40878cc1037a2bd4664837d18b2104483a8843175106f62d590b3236220141ec877d20ca07cc5718c58833b10b4010804d1982039466585a9048220143be8e7102262fe4206819d16c619a457a871f250a419436c8141205231620cec40d0b520904402856b02ea17e416a8c3101da3ad422e8af482870eec18991d7250e1bac33a834b05b23ba2072c04d050616a46658021198215ac2c985910e66326c0728c7b02ee1bd42a587f70eb21ef40de40e5809a067414185a919960a443998c9b076e0084660856b20ba10d40b38c5902861f243e587a50f621dac3aa88130ba21a1c1148bf906b2030419d86d90dce1b8438b871b066208cc378864b045a03941318bac8677092433e8d3f24964d246184291809a067414185a919960084660856b0b262d8c0ba8335052231ea19ac4290dea3bea148ccc1021e316441f833a84c71494263801b04c64942141c021009a3304120880d0eb20a0c8c78c9a85071ccc0ce804d00423304665803520ba31620cec04d0bf600840268283033a3302141c04d0bf60134148833b066a326c57a8241100e1d543b588051ce21df440187b50ad6332c9428e7d02821b648148c7b02ee1bd41d281cb06d21c6403b824f0506192c2988bac86af051c1d8931e86771ccc64d4335848220143be8af520ca3162148c021009a3302145c147263d059e45388e901ee081445d803307d203642bc83572011042620c80dd0212059c0fc904902aa165c3a4828a83b310d420c82b303b109062e0913484330ef484f41bd884222cc7f0410f862605ac1999323077a158a062c3b113dd013627c804c813b0ae437b404d809a027401080c5021e41740de81c9131a169c10c85c10ad6242c76a86768433246464084410f8e39b48c9893a837b07244c685a71dc206f42e0856b121507261fc83f717b106f67708c8117fe316c61a830d07f225ec15793e2821f169c08781bd232a23e44fe85c10ad60e742ec890b10060f6c3da8992821f06f44c6810e837b107c2108ee10cee27f4159810301ba099c17f836105220492087c5a7021e17042b5890b07fa0fdc633907513e9043e9e18a16818b013404e85a70042031408781c9033a285c5ff81bd0432040c42088a72336165c2cf81970f46142210cc3f90b4e1d2c2ca41c9818a169c10c85c10ad617644018805101a39b473887591cd6072412089dd0a6e27b2120c8a7048216f476180d30a1109064538313133614dc8e48c0b17064fdc1de92910db23bc407b88e88433169c50b8bff119a06f443d410f8042027402680c50b4e043c2e0856b0bb2200c4068e6d0eb239ac10c814313e9086610c875b02862cfa10cd3cb03932ca429b8b34821f031450b8bff021e4f2c3a5410f837a0fe42d38594818b4174062410981ba106419a81f9114e055431891d6818b03142d385c10ad617644018e6d1cd620343ac88051ce2072421982b3043227144fa83f7021e28849c683192392273c4c2810909dd043e9b18725021e287a10cc5f320ea28240818966839303142d385c10ad617644068759278627d4440862c818b285c06e81bd039203141998c5a839323343a58103141106f69e580ba818b0fdc1d485a7121615d40de8cb4809b13e404e85a70042013406281c915f62b5455985c10ad60e74210889883930fec0e490b3100a20343be8759256a23aa0e4c9191902231c5ff40c58042027402685a7018a06762e0856b0bb220343ac918e82870ea422240c5942e2bec5ff81b50cfe471c5b58c35086a040c062841723ae0ae40a185bf04320d5c27884f7196a333c04b8022828746cc3be88051661031657d85a7271e316a026c5a7009a03140a185c10ad61764401880d1cda1ed43ac8e6b033a07244dd8a9515822b54159843702060e74210817705fe472c12790ba83931764402877d08260fec0fa80c1039218f420f84211dc219dc4fe82b302064a1c8ff899c83930fec2ec8805082607242108ee11d6a32220e4c5d9101a1d64402844107660e740e48c88833b17042b585d910061ed4211819d07b60fec4c98ad4833b108c2ca41438b4e031457d8c8108ee33441ce83fb239641b43e440c5931a03142e0856b0bb220143be81430842290456a41438bb220343ac862d12160fec56540c5923220f2026c241033a013421d8558809b169c2e0856b0bb2200c7368e6b07120c4c0268a9525922b02026c5a70b8215ac2ec88031cda39ac1c488050626104c026888325920c4c61e8863171101362d385c10ad6176440288031cda39ac1c483130826221496484130b4e17042b585d9100a200c7368e6b071220343ac83b3110a0fec3be81f50882107c72e81430282201c3aa8e71187a242448193f70e4a49a436d84cd047e0cec3f482b50a160d5c0d2804d018a1bcc32693dc910b2ddc75a8b34871317644068759100e1d543b583130826108c8e4863d152a2a8c21a91d7046a0ef41c48e0491070c4c54a8b77162e218e1de9070833b285c57d819d19a211de27b8d01199d06760da8b6b086a13c48368cb50f92041410891c9032e06745d980311151090643185a7110617042b585d9100a1df44428477100639b47358897048213dc4484897952a419459f447793ea11dc4dd48918d5e319423b8b04910b305423b8ac09107)) (q (ReplayFast.packedGroup 6 0x71e0299393186e3214630860d055e0c341ff8ec3198e0304342902c80a7167c0e38455198e10b41dd92111602101418984110d0a46cc0688781102a3e8408387a7055a3d441698053251911562cf81c7150630dc22a85f3160111561dd8843102a3b0c5dc8cc71e220ee451a41c78b3e115431b8b01150631841d88cc7028e101434291b301a21e043bf81070f4e1dac1678bb907820d7412d934f055a05c416981c7045625b231bc4550c1b2c0461b85f3a28e331a22ac59f0822210c63084551771167e2cf8ca4874f051c11683a71ad1167e21d87408b2b15b4477454ba7aa14be37f88b519090f161348fc0874f41046ce4365876e228a19ec2af0a6e275c966429187f20a42168c82d071d011620e85bd21820112165c5af248d02163a0808d010a340463042b7a3760adc37188b0840717cc0498594810b0c841659351019e023483a874104060c849a8920107ee1a545b88c85186e0c342dc808506b22ee41568364840748041fb869504062c0469a833d01821f2417287b1045632149be85b90db2114a165c0cf0e82023412682d107ee0c8420d8695186e2dc421188a71cf206348928435075616742cb80ed01ee114c36c82cb1ff20ab41f888310f8e1f2c3d4875505ea093c1c7860d010212ac37882e51dde1e7438b42d1884a080c1fb841b0d2a0eac69a833d01821f2c1738755056e16e422986d900361aac363864b0c6e196438d933d10d632da126d0751601023660280cf011a0934168859f019e0e9c642839f10d90e9e1d390f316010e9e72f8ac485a330142a5832126a20e9c1e782d1190a2dc4939935485a3080c16843a78a960c849a8809f10da130c5b842d1a7920e9c5dc424d819e1d0404682d1049a4a5c630424d8052301406893c906420eac1d38bb9013e14bc1e2825b228a32dc15086611ede09340208d4b093a337a168cb010b7a10740fe8ec30f06021c07f812c811b30dc067808d0c9a0b42334c3cb1c510b466308c0521e62c0406882d119090d96128874d0f561edc17a836501da448c28242d1873e0abc1fc84710f921e9480982d08c9b301404680cf0a96108c190864c8ac702040f1408d811a471c602436b81ee027c0a881e08597027c1e2872c811b033c04680cf0ac643cc630408d980a2c0419085bd083a07f4761836b0f06023476180c1055e0fdc1d584710f921e94165822d177119369a891aa8c93315474041038566040a31ec101002118c606a803112be021c0f445fb820e3a522f9d18323460fbc0c2818b05d600c48514595a34604140c2818b06c1099e2d7893e8207466c0148437020606140c5826700621562277c25b05f213bc1e285948b7f021c008459f9daa2dc22cac0ff01f24884008457582024e722b1d2971589156604f81248a97397c5804161875620c20a8c15102c20042298c17125d5149615a90a28a130e7c8d544cd87de0fb41e582da898f1614870445d96e2321422e8c0488ef0d3c39491c488bb4f5c8d943b3873e21c219ed14b0882108c59742218002052a10fc21f04421efa19dc23f00210cc60189007025d0b762db85cb2306468c08293cb07ce3e240fe80d901a604d408f92e709850a4685f89d708e109061d790bc83ff040488540cf86622a0c39b8a83066207fc0678a6d14f24b2c51d82410e621abc54385ad084a26a41878a6305ba0a448e68311a0ba28ba16ec3fd05664dec4d98a690cfa21bc7f0424185661cc484290fb07ce10cc5438a2f14d23ad440b40cf94f2033c536416b8caa01f4670413388120b72067ca83066207fc0678a550e622a1c2d68423067616dc20c900d03fa05ac53140cf95060cc40ff82410e622a1c8428a2f14aa108c18884231d5e298c14884131d5e0ff480d833d1a6a110433e86db019e1f24173877d0c920ab4471835502650c4606082911a6904ce3a6813306221d440a54389846a3a6466190df0cdd0906842873114aa2a1c51784231d5e0ff45318413046a49a43e4826b088229a41c883130d9638120ffca830662090453c8a6d149e1cc40ff867b135107fe53c8a6d149e1cc454386890b5a414c51d84252105055620a91bf02aa15e40ff424194f20e2452a8a4f048229b21c4ca8306621cc4543410986da0422120c5ad04810cc61988a8286fb0c4c1a84369820a04aa198ca85066229e21b0c03102510cc67eb833086b3106c39792871ff10cde19b8ff886af106c34b86130e5d0cee5368a2f0bea26a216cc41b05b10cc62798a7285b31a5c7e342d5856610cc4be4291876a2912145d05709c50a0e527897f145d098e09887fe8483108c8af4033a34200cc845801084530e5c10cc28b20c906f61ab9064836f1084424419d8dea208a0a1c17702ea2d0a089c04d0042039466085c10ad6050c64d8113033a31ec0db8177073a212457a841d0b7a07f42228141244d067602681bd15ea00846608143193603946648113033a140c0b38a14837b013407280211982050c0898c9b0b5642cc1fd8805101a1df43ac81f320ca47240a08c59175a105c3758218833b2d8c41f81b518b2043c57a4113993615ac2e08ccb07fa22bc4018805101a39b473887591cd6044c95a8ef323922d8c5fc8c7b18624dac5d64143804201340a18c7b115a33020a1c42d00420134072819d037a2d8c0a1820115e9050e026802101ca06740de8b630822) (ReplayFast.packedGroup 6 0x2b222ccc36f0846319c7fa8c590d122f622a5c5c10ad218a445785a718ad148e0898a6288bb148c565436f86de11742a58599001243cc2118575001223e42e0844f1375166621190f313ba28549e789ba8aeb15a447c454b8a960dbe2ba845d06de43cc2118d010a6a17042b4844f0fbd0dbe2ba845d0012174c68085d1082e16e437592872226085410b87950d1a2e8c1b7835102da25222bac45d0aea43cc2118a9911f217042b4844f0b2f13e457a4595806e3da22bad05d0846008408988f90b8215a42278a27144a169c49e445da0ba11722adc7f90c51117622e8a21084615d429a85c107fa1e642ad457594420ff421184430f9239c44e58a148a97044c4d4445d8a96462422e85350aea108c2d485c107fa156a2bac5c1084615a42278b068a974174211854b0ba6008444f85c1160e2184517454b8a9614d42e083fb0b56108c2adc5691dfd152e1fd85ab0ba6108c2218e610f9e1fe4010889f208a4642291c5ab0bea39845e84505960e302c88e8a2089df155c40244cd87fa2e2a22ec42327fe1f8c3e4877d0f4a3c9c22e8ab325322fe222ed11d10662bd2227c5ab1ab910fe2bf8644887b0c3421393911fe50eb634480d1120e3c021a3c17f1456148a167c2cf24ae07d2197c007000606ba170c071034d0b6e6f6849b1bad0b4e04b808b002109968ba91a2842314940084085917e0e12029c08500a6106c108826505664bec2178b0a84cb014c10882d3010a099464288bd024231546d24265878e0b6c18a826485b70f1c16d83ef1cd1099694386eb12963814018831701121a3c13290a085a7021482182118e8202146808052810b31840428053042241d41a38b0105a60cbc21782b3198e32142d7830d05c222f21a3c32f1606014a197cc61010a0cbc1698053042241d461b8b01198e32142d79181061a2c042008b7120ca05cc1b1877a865f08443998211230231846638b71010a0844029907516020d1c20d8cd50b9a42b45dc86511b7616e4286866d06ae11d42be8fb90ab50cae001816e85c30214832877f0f66051c20081b100a6106c195832f04561b6417082e30b72036c3749326868f16bc61b87f5199908460298211010a06c43a08347087908461088ca485d718e4274421180a60bac900907504210c6634b86e704910846108808485d7329417580850362297c18c912916e10c6618c8b01010a31841d685af198d0eb6923841f08462cbc61985f30ae205c410c42eb884a021418c8211998e31841658b0081fb0b94173823f07de0ad417582150422167407e815103490ade34a89b3013e0f2c15b9096868f194c07f82d5068d0d6634a85b90746114c3738358874716e4370845286b312cc119865a849b19e412680870061093606a867912be31542ba8030824f16e41ac4085810a0934093833fa3021d02093c085024e09363998ca4824f093406780530e82335409390d707923aa461b84cd08b9049e0298b71024e036c06a8cd5190a106c63085b907461cbc642833f12be15fc28685cd08f23e6423e93528747014c63085b901b6035466a8729067e257c2bf850d264e1e44040433f87320c342828ccd1cfe424c3da80ed103e165474a8cb6824f014c66a833f024e400c76282e5079a09bc927433f887e0f2461b894b08b9049e64281270e561ca44c3857f0a1a0cfc2a1412798c20e641868cd50a0a333473f90930f6a03b4093881f0b2a32da126c053019e021420d8fef1949021602980850406033a109c2eb0b32165c10a821307da03f43a48375027d02161d192150876014c3a0824d198e32142d78085073e113c313424d849a014a1d1c43b0e82033c66383a3087602121d1c05308362564329862705ee10cc277934301f2048c5dc808f06890c6683a8052811b024c1754053980a02343998052811b023465241d784a20e8c0aad1a3256e385c0eb8e1a811b02342a58155076e0eb20aac15506310eb690583ac8a97023406793d30a9502360468ca48c6f07842cfc09f14a1023618c864d036243cc0468b5d0cde18dc1cf84250b3d19be94b83188c9b1934533866f242a167a337d05d0631196635788528c9b0c649e480cf021e331c58083b723550c66029873306311836050809310390e9e07c912e86330e9c0d8860c82a70c640a990088c6f31ac0468c768c1b32940468cc6874f014c39983a7087b299c74d43ad960246cc66343a780a61ccc21e83ad07ae2d146028bb9150631841d38b00887b0eb402283d7168a2ee46028eb918c10eb602983ad087917ce0828210887b32940298a83186e30140e48c61075210f45b88423111e167e2cf8b00887b108c21e87c71cda39ac666859f0daa2c022cfd1ab198d014e0298cd488ab3df47fd8124872f1044952844c838f19441d781c685a70e5c1694367820225c20aac5bd06da0554453852e80a7014c8c0859e80a7301422a805306ce435c2cf445d9772247c642445580a60d9c2cf841121ce31845dc8651274a40ec6dd436780a6397c30641c79c4640ec6fd4053980a2dc42cf8367038e014c66384551602117466685b9250e1434591869d227e15f42798cb688ab10bc908913928862ee481386510fba36ea1b3c1c7186e331c8a391d4838f014c2cf81c7198e31845418c8502e64e4c3dc8ccd13022c048d985af0efe0d9c11487b30e0e21a2169c3b11885))) (q (q (ReplayFast.packedGroup 6 0x2ec2268cd107da107c5b58afb20e21e244028209041617640b880ed0ace07a409581e5010e03541ba4211809201320bcc07500920324108873311f233445ff817915f625fc66042118192012403a873304ce09340898211148d099e024905d15f508464bf8a7c80eb032402485d3009a1ce41e48396809b013412640498192099c03a860106821d7c10880750792102c024844c86831ccc1a0800909f2277427c881b12fe2882108c6790046024c043809f04210d06872807480930fb40244267819200841e4867908160d0475483ed0afe05940248e7b03ca024c133434180420b1c2fa80c90012439457a8a150b860d043c4877d223a2fe2300c0210ba61802024c57f02ca01222dfc0930b7d180654c87388a9718040f4436f9b0a2c52064c36f11f23fc416386490c9a013421180c923122bec2a58cd0819334045ff90f3238e13c40648ae4809b013453f464d86de3282324c36f198109360898a74842309341084645996615cc7bd46318812170c8a78e190bb23b34131462391ae098a305d1990a6917d600e8b62845f21241c8822e86df0dbc8f545f382ca15fc8b545f18b5216ac549459f8b5222aa2ccc0930021155e27b84fc8a6320bc41c8e6d0eae0824298928489df027c0b89142897706c4089447b8a1a173423a80a1097611a418f84c901f6139a1b7ca9900410d362b98f18858f007c60a426792be18c4292422f882613bc45741799d520fb41e4840b04ce08ba064c0a10045007e1b780c90792102c2cc85a9003a2cd42e1801f02ca05e47f78ea907da107c1a4834d02aa08fc36c86790afe18c40f2900302e219f43c3820882f30f240b2840b0ebe3aa40aa83ed0afe01262cf8e7a803f0dbc2cc80c9003e439429a85a90c5220141e4840b1331007e00e836f0b3203240bc801f13a213e45e4401f966a0f24205847b12fe0b1c2b389e502ca0f2420592590db21f6c91c85390c4601247ff801f08d90b1e20385c30b52176488d88050efa39c483881f50e4a0c2c18982c713c210a43a6447ba1ca26b427c8aba82f30dbc2cc80c921ca05e42f88bca82f305e44bf8c2f0a0627920bccabf0a0626b2064c01d06de16642f98b350b86155c21283fd0a1e39b472d820b02e203b430585670ad215cc8c48165019217d40bc86451112028423d839111a22af2322c57307fa16a41b781b1157223fc60c82631d3e3f8223dcb5502ca22240508a590cba11ea2fac165077e2224615417986de170c1fe84250a1e39b472d820b0bea05e44bf8bc7178602841cf88d082f32ad4552839f27b103261b785c307fa10942878e6d1cb6082c0b281b10a6a23e48b5817901ce0324699460b8b320ff42e184250a1e39b472d820b0b520dbc0d885d9100a1df446b826323122b022abc01d06de16642f98b350b86182c2b385690ae6155c61081650cf2308c3228ab712fe1f045e28e6d0a6a29640508649077e06544444649982e4ae42148209041605c4076847b88f60d82322c91b09f2278a305c8fd003a0dbc2cc8b350b8616a40d885d9100a1df47389189156e102473e86d90c16104c3ed8c1708523864131914e8c172f144bf8c2284c7015c13181f28be717cc2cc45f5836205e602b83fd1576306c4808fe102f21f243be87fe8be71c743a145f18a0627422ccc36f187a2a6494b8154844300ac11045578ad2309215fc3b51091062e0bf8334821316a415f401d821200740c58c29235e4c140aa43db8be24ce2084c10923020f6a2a7c6ff0c163112084c54f021227d22a7c10909f231621edc109003a312a0ebc23d2831042600e818b07b6460408493d50dfe32842b48c6f27aa328437a8105279a075c5cf43db8316007496e85d30e82280c2cc854f0a6a16ac3148803100a1df42ab8b9f07b617cc63743db8dea0f6a2abc41303da0f2c11a855719561a546968f3487b71ed40f6896307b6426c0fa45998a9e2fb488e877d100a16ac31488f90c8a16642fa464589fe276464845f598de19245cf45f3886a44941df923a8b33063c21a9125077e3e3448e454fa5ba462457044438d3231a2188c11314d9084e37a8c888317061400e8113230229b20c2c11301cb26a427c8a78803b00740728c14811b15cc424401d81ca00740c2808d0b56084a0c2c0e50a4502368d18185031602342bc8aca84270fec211808d0182213a046d18307de468c8c290a30119039600e80e506de04249ea81558dfe370c60f86f518690396072801c81fb46cc52340e58876174c3a080e50212084c07e8ad527aa2bec37a85690dfe0e7c3348aa304a20552133c09f004503f621193d50dfe370c14191c70622104c1b5869501fa0304133436b887647aa188cbff0dea2f82141ccc10dea31ea084c435062644941df818d22fe229c1b540e58876174c3a081091a0203942cc8310821317cc14181090a9e0394517842307f6008422187cf0ff218a453f428381ca0c440f685f5050629e22faca77238e29322f9c11310fa29e22ccca79238e293a2a5c5ab04ce134c84142139d0a436c06c80d3042511760898a78803b117400e89ec88bb007427c8c3086df044c52a401d803a0dbc4fa401d803a0dbc22e841d088e0dbc08984f914b51176211845d0a6a17042b4844f159500761b785990a6a007420c84470a9620343ac8ef3088a0edc530401d8b82108c2b4844f003a) (ReplayFast.packedGroup 6 0x4a1c8cf86c10d8a1a4437f83ed074e08ea12ec5ab01fa009486b91890796027c14481d70316170c0b2857f1532079c0b884c704ba17641a9857312fe101429887230e1e1c2c71186651915097640188051cda39c412e8208898f170c636842904121e243be91b31931075e2e180fd02ca2f6c55581d7085215fc54c81e717d605c4104878920da2f8a185c0eb062d097e12f927c85f30c2c9ff84250b860c8407e81650362131c2ec8567247e1b64282872301d60be441745058c522ff2263c30b27fe200c402880d1cda1df43ac8e5b098e50b41da8b80898f10942e182630a1d116e3148c92882b2b341338ad88667082c10480570262052c3b38745124a05fc49c43178b5210942e181c305f3098c7f540eb81fa05943be87850f9220eca1693f7072203aa17ac20904c739b4105821f04c5062e07e85d303150a261e5831304b60be46af93b3002203e415c903c83af2f6c1338be48317435c3a041818a1e2ac41358bde804b088c07e80250302105418b88f9031618a42d485a70ad20a2463c418b831610940c0831711f203f4012841505ea0f2c11185c3100620144068e6d1ce21d648e8820b01da1bfc97b81d707da41e436c93f7246e2f7a0c5c181062e23e407e8025082a4394111833308b6164c2d48c6d0aea062a22dc62911f10cce0c0831711f203f4012841521ca200c73691d118dd0c5e0c0833301fa059401284150b760bd42bf850d22323e040218703170e18749a98f848303088ca0b818111f20c5c314418181fa0bd433c818100450c5e18b831486a710a46374317900a39c43be82230a0a3c0450a911d15e90c564ee84f917f10c161338bde85eb03f40128e59140908f617a8bec84471bac07e8165004a0f2c1a9919f24721f941f68317062a08f41628223060910561e5841506260be404e8d5f252200420e8c1eb03c2159ca14418383a22fe200cc5c30b5617644068759100a1df44018e6d01fa1ccc20b818317da396c72e8e8908b605c40a0839100322f820c1c5c30b561764402877d100639b407e8733036214fc5f683dd1cb63974a28845b00ae04c401580b303061dbc479874688cf1df48d98b62888719dc5a4850916c50f161f08b748777170c2ec880315f647ec56a43858b56170c2ec8803100a39b43be91b318f647446604019862610cc8f68019078a0e121b7cafb098e2baa07ac85b0b5610942e1932511aa1f1c3e48e6d0efa396c105811500ae04c406680c3029603d43b08766869f1c3c39141a1884a10242e185d907ba3864402877d0c45043e2e185d9100a102446b8630804b03f4012810f082e06840b292870dd63a841a7860506a2077c1f683150a724b5c01e822283430c4c1df81a0821f417401280fd021e23e433c81818302204a087c569021d0c2e2d485ab156106062ff80e708cd043e82e818106d63b5418582f50f32170c2ec88050efa043a185c9c3135626f44bf89c0830341741b58ed503020bd686b80fc857b3b54594418188be0af42e1818105ea13e488d8ad685eb170c2ec88050efa2aac9728be2857b2c745459115223506860ae8a5083032b7c88d8bea81d71b6491f402581fa009454c82f480a34ffc0d0402581d623e417a856901fa43cc1e488f90b820efc1c8802500a20a244fb40518b8210944248051135e4b8c6fb4051a3a21e2c3f982bc804b05941e488f9077e06c41908db91ace33c447380251af204c4028814b0ece1db4456818085eb03f407583c923d50a26214817f0316164c70c41af808642420aec3131abe02740a840eb81fa39ec76a80fd05ea03ac54c8165250e1bac0f0834f065e4362075c2f500463b5407e828902ba436c54780eb03c206bc2c28a0485130bd401185671daa03f40b2857f0b16078447c866d0512170450585d9100620147368e7106de47445cb8b9516f23a3c54b42f581fa4a5c0118f9485133dfc140806f035e3eb4003901084bb10a422141138ac2326a087c69313fd03f607e832102f20bdc089825c81fb03f40898569004229fa07ec02105ea02ec089832101fa043c62e85d9100a39c414483bb20ba044c185410f81fa043c28b40fd85ea417407e451780420bd405d81130aba1764402877d0bc629e2185c30b150e29b444a8a2f084a18c21ddcc5d07760c4c20585c30bb220147388a87149e403c83886d91e9a28ba154cacd06822f6a144ca3314723c04518425f8ab61f3a12ec021049b0a2453f40fd8226157401080bb0bb2044c40188051cda1df412e80fd14f2474447540fd8042093407e8a2884bb28cc51191b3146108ee154825d04760aa40088e6f1b62097c7d08a3d0a2e221a2cfd2d702590dbe589836f161115762d585a7144d144e99b880487cb00eca01423b812a08ea1cbc30305fe18d451e42898a7e1bfc79d8dc283af187420a81d705fe0c1435489130dda0a221bac065014d075e1f881d714790d0620285ab03e50cd6289855c86230acc209915285eb0c8476a817982f2410c17a430b8b5216ac51642f582260124163801d20ba28ec51785ab0ad210ac70c817f14d1099e8e8817f1cda200c31485930bae0cd2108c30b07c905e616380491fe2044c188801d147605e454385690422169c53c42118b821a6c2ec41798ad20422064cf9f05e901d62d58628809301d402480c9081600740bc85350e6608441e4860b0b3e)) (q (ReplayFast.packedGroup 6 0x17044a880290ba2063400c8a1513ea067421893051daa08544fe81710265067650191b3238e1df44f687c9248a25ec4fe418d8052062e2cb89ba830300d4510417b8a06230c664413393da2774084c3990dea10f2014d3d5021204cc76a801d006a00a20b2c2af0b4900a69ea8109005204ce9e58c8081ef0eac8d54029821200a407b8c8918f61ccc27b8c8681ef4494453818d078603dc0a985990e5900a60848029279631ba014c1330b8204240b291250052229c0c680f702a6020400880930e5a078c1c88567109246442118859100a501c5e641658b5631ec5f091fd0c5104ce08488d327962b52084c16527aa1dd42108165003204241c9813327aa2ffc8d58cc082cb0d5429f88ac8267234c9ea8afa8213007414a8c5a81e710dc87885bd05d210740a7920f05720fcc8128941067103ae2118ac0803f15a400f40c38dea2b5200fc3990339006607581090642006400e80f3018617c4024801f0c522014406877d0eb214dc09993eb169504ce1908019003a030c54a832101fa0f2420580190092007407980c30be218a44028ea90d7e2dda084c321003200740618b2881e70c8400c801d018603f494b80490a7e1ab2061c321003201242b480c281d7462407e40c381fa462407585ab0b52030c58340eb81fa46241908019009217042ec880d0eb220143be801f085638640bd8803229e03cc07880eb018603f40d881090a6e2b8425f82631d2e04544a28220821310ac19080fd03622acc25f826303e607d4478822081d70c8400c80490ad20c8407e90e501860064024853f021216a42d5875f01d5042619080fd0792102c00c801f0856059470c8171021218dc1f6844c82130c8400c8049003e10ac70c817101fa102c87280c30a7e06c408487db0ec63f8c78e4109885638640bf8f2d13f60424425863081870c8400c8049026615a40614133864203f48c48133250e19f494b86eb082e006400f842b02ca012429f85ab082a0604157853707f20cf43e387bf04564b3a0c0c2671551030e19080fd231204cc94b8019003e10ac02485c10a7e06c48a785d91c3203c44018805101a05fc736877d0eb2030c29b8acd055204540668332818703f48c4929701862aa2099c0fd0ba61ccc1e4919f07da4082084c42b1c323cb40bf89ae81870c8400c8049003e10ac2d58e1902fe2f82012c569021d006600c80fd1daa462454a80fd021204cc2f98289004a06042d580c300323b540c5897f16b6097c587418b96d2097c58a4133804a030c00c8ed502662d242d5842104d60e7c8d587cf0ff218a45ad41338a1a03f42bf8181018616ac08480191daa062c5a4826b0f922ddc85c813283170604061843b0e85060676a8019018603f494b8a9908862c849f28b1b0ad217040db410984460dac061c01901fa3b5486b8b5080a3439454a4025857a006607e802503ae006402880c3077e17cc0c083f9084a03f48c485c302ca143c7368e5b02e222249168108830303f414483bf252e462494a8aa08187075c212805101fa462400c80c3160e06048be8ace83030e7c183868915e903ae569826715f1030e0eb805107f20064012818b01fa46242e18165082e1bac9438a9904761b0406185670776169c4998267159d030e212923f0a720e447ff914b0c0a0d443e383ed1cda24aa028c0fd23122acc00cc1d7084a0c8407e8025231206c42d583fb0032030c94b828901d603f401280c305120c4c1df8d5f08664a5c00c818103ae10940c58165034248fc37686e502c60e9c0288bb1122e15a465f40518b56109407e8e1900a205c404988f68343075c21285c30ace113a061c0190302075c1fd85ab084a00940c5832101fa46240d881a103ce030c075c1c3062e087c07585670c61030e19080c301f9079e012818b03ae060400c81a107f6109407e81650dd64a1c17a838483430fec2d58425064203f40d8823b0342070c10f8e6d0c62396c2b384ee834303f404f80510ace08f40b88e5b0f121df48d98c79076632fa028c5ab0b8617641ee880501da1df49119450803306040eb80fd004a462400c9297077e0a2417c40198302075c1fd85ab084a0c8407e91890b8606c40f3801905f209741c881a1285a01442b387c701d6098a00cc1d707f61094012818b01fa0594375928700320bd62b3923f0a720e4430688d083cf06040eb83fb0b561094012818b0b860c8407e81b1013e08ec468825d0342079c1a7425d860a2ff20c0c1d707f6009419080fd231206c42bf8a990be6060412e830b018716ac21285c303624c943e387c91cda1df472d820b1cba51448d9805702620334061814b0ece25bc3a2425d81fa15fc212823d02e2510472d41818316009407e857f03ae170c8c484251532060472d81710dae08f604f914283030fec73687c70301075e07e918921ae075c94b85f308be08f45558adf15b218a41a98804847b03f48c490d703ae4a5c22f85f3031608f412e897f08b603f40128313077e10cc402910720e1097607e90d7252e32aa0ebc1d7004a1b5c0c541e7905e20e4736875705e9075e07e80252312435c2e181650796027c14481d704ba2b3420a84290afe2a640f38adf02e208243c483539ce23c0456b425d81fa009486b91890796027c14481d70316097411d835312fe31a41338c9286a7327c1338c6c84770a2404f83cb082e) (q (ReplayFast.packedGroup 6 0x6de26b857f006a32b20a5c13300d625fc0468019189901ae046800100d61ccc65d408d80a204cc2d5806b0b860064046814b069a0636202877d1ce2045430787248297014420285ab0002170c00c814b0ae604c42ec8805100e1df43aa81151f0e1ccc36281b70caa2efa0a5c73318cd04ce00090e515d60004872811389e22bd2086c0c101da04543bd877d1cda201410385d902e2497a046cf7d20823dbc12282471ff6135c0c680030bca455a035c5d30e72043404f8001079a014487280190ba610442dc9021215a3cc420f806b04563dbc099808d0b5610140a581d10ace0504098408d82262b1c6438af7011a2afa089c113159504ce2bf850d03d644c4299411387fe2bd45608ad50d0a0abc18690ca821b3e540008051003210442dc866d218604cc202810d02262e942d585c30ae604c42ec88070eaa06dc3278bbc836f36841928328822708b475f8da10caa32e2086c1330cda10446288b8f080a16ac2e185730caa17646d08de3100a1fe42bf877d022604541e1842d05863cc47bf8279058e04342158210826719b48728acb1546439475f8b0480a304cc0db81e70002439401485f100a2088476088390eae44744e24221836e00a45bb41e780024394014801903cd087e399800082670004014821f0142162c74a812f030e0f3458b8019043e162c05080011d2a04bc0c383cd026606dc8728029274a079a10fc02916b200a40ebc4f116c5070e59f8b77162e1b747608655075e412a0dbc0010e6606da028c02900a200020dbc02916ea00a40d0c4f716c504ce1228f7d208204ca035c09f05560a8431d8ee700d604964dc81248237046c79841878142152c8a0415381423a5409780b501d200fc02181e325360cba0a5c5ab0b8607440f4814102e220041a0411b87d6046a098c5c30a26176208dc10720b5044e62d82671889042630c86ee81ef1a245b240f18b4e03c2052c5c1014903d62118b3281e315a421281d68003000472f91ea814b15a46ad40278d06332a000c001004e260c5014027814a16ac0008026819b10ac61440a580022b82046c17f0211000600080ed011a029406685c3084a216c10587890efa37a404680cd0b8600040768425041639b43e3885b014a006432f89d2819b00a45948029014a023400c80f11389029600080a50b8603b4212820b1cda1f1c08380cd0cbe08f2066c4250a6e197c16340a5838600a40468001020e0294462865f08ce1f22052c01916322cdc8e382c68137061c0a9408d800203b400c814b0b8610941058e6d0f8e48dc32f8aa680030004066808d13aa13e45f1408d8002033404680e70032280c0638d290b3613e49f68c47014a026c5cd824524cd033604680cd10b600a400c8b2901e3216c2d58e7507562cfa066c00113ba0004066808d084a4f3c50a40cd805200044e2408d8b2e00044dd4057a1da15cc3a9400180022b842d58027805244540898c9b0efa20142ec84f10ace324423d80f4800306840008029118a009c2c5847b0176087c02b808d019a471c00c8bd902362ffa066cbcd058e00a446280f6811b12145608ab30b4e14dc3e387cf1cda1fe472d81710c520dba02bc21f0052162c23d80bb090a231435b811910ae2bd42d58c311ef6015c2b48bf280af16ac29b88d50f8e1f242838e6d0efa1fac72d820b28a2015c09880f1019a25d43a34027834200a446282210b8608ec0db808d238e08f40138bf0847b00645ec41b78b4e08f41fb81b71ef508f600c84f1158508ee42b8af50b561912111c573189908860d0821f8052087c54a8b35238e2ca210fc02916c5079e5448b19166e25fc59e41a180023a5432c86af121e13a400684c90c8e189208dc569034102362e18029118a0b1c615802787560232000c001004e170c08d8add17d2325c2d591b30efa20142ec856703cd02ae7f380ab1031079e2788c8f08f615a464e411b800213dc64d40f58ad23282058c59d06b5009e0148b5100030004604802700022c1461d91c71991000600085670236000401381e70ace0f842b4855701623302013c001004e15a42b38ccf0ae611ec65c4027804e00040f380f50ace046e2b48573023613dc5f7411b88f613dc5f940f58b560bb421285c3023206c407a83e1246e23543e387c902920514736877d1cb6082ca2889750235079e2b384f70ad22bb423d9446836f15cc5754027800200a401381b7164a2a443e293cf16bd009e014801903ce2cec5928a9116be25fc8d98b730efa16e43e4802712f62c4c5a3809f04b640f48a28f5106060fac15d8fbf0941079e00081b7805206dc59483e10ace00a42b48b5b08f615cc5a941b7805206da0e1c0291651052e0148a9480030004059c5ab0b4e2bd2000c0b30b8617644068759100a1df42128e1907ba06c4992865f000102ce01481c301662c941e28b5e816700a405984f7163d02ce0e1802907c22d8a015c57f08f5000602b80191682237c72e9451005604c40a580b30001075e2e18d5a838700a454881b789ee2a320d0c3ab109106763be926512510636025903b091904ce2348539209a012a014c029026606348d788f8831b04cc01488f90afe14340c787910032448c08580812252078c0f282f101320f3a099c1331cbe00a487e844707d212ac1f3815f0b76006411280431026162c2f08451206504ce0148315031a) (ReplayFast.packedGroup 6 0x14d406682c7186230a42d380a4805700ac84c8e6d0f8e13e40a58185000243946808c5914ae326a015c14b030a000487285351a02285450189f50b4e00aa0a7d39711f1052601a89f48227044c4cf409d88260efc04e815d06263fb46af833a828b27cc62b92891591045e76f800080430084004800081eb109407a40df81be267a012c0350b520092089c9bf13e616a42fc40df806a269a05fc63b07150036089814f10ea02fc00680de82271d3c11383ed083207e419181fc817f17440ad814f10ea083c05f410fa25223e2086c063034d017677b805c81e30fdc8e540eb8802034434282ce81ab1bd463740858d5e196408384ac809b008c026802301fa12ec5318085004612ec05dc035150d0136010804c810b0214011845c810b008c04284bb10f902163998023097629b401184bb010a008453f80fd14c60fdc0788a78814b0fdc0524085804612ec0428a3a80570fdc01540858046008425d93cb0499013e0f281e9010e0202016cc29084e31ba011c02d0bf6008a024c01502a100ae21180a4804700b40008023058e0214015804918b6015c05d81b6805710ac02785ab0ad2453c0768e9480470004011802d0056015c0db800703ce0ddc66040bb800e079a015c04f0802000401586b1005a02842d5853f0ad202140988155028210ac2c590951c3102160158023230206845ba402b80463fc2014c4010b560292011c02d0142013c2d580230b8600a4399812f025a0304076802b058e10ac105914f0f1215a43be804922f6319a015c9290ef61e14736883b04163a8c2158c3c8053008c02781b1019a0214014802b0176012462540bb8b5615a40878caa805700b4011808500520334050804f11b20ed4015804918b64da45c7402b8b5600040d88569021e319c52c8bbe8053021401180cd009e00b40508029195600ac01a8ca0810b00b400086950b720e8c22986e7096608cc758402987562362011c02d000202840278085005204bc06080230b5624a43be8785100a20ec3148ea319a246bc5bb40858e6600a6000802d01420214011c02900462cfa042c001005a080c5a880010406013c20085ab118a02940158b6a805b05ec0008207010a000402780bb081a1ac439980d516b230ac4ae8cbb18e6170c215840904ce012465a850d0afe314465986dd1d460e6418687c124c220d441c87bf1cda0d8c0a281490f661d5c15682b1041605f408b874526fa45ec3f382ef0faa00b46d440d5a30202ee042804f0b5606c406a80bb19222d6465d88c508ca043c0e88c5081ab02140278001017632445ac88c50b8603546288049056e15a415f8ba481ab170c1fd85ab075602949f48cb50b7203b413d84528177080c00040858002081c0008203010a1ccc05d82c7009e16ac0d8857303ae10ac08784f1199502ee02785ab0ae602ec2e185d9100a1df473889291d4603042ea8c3c810b03ac04280010406013c2d581b10ae603542e180cd229e043c2ec80ed195620141fd88490efa07d41da80c10ab22efa06acb3f01aa1704024408581d6000434a841b0406013c2d5857303ae170c0668e19229e17640b880ed100a20343be8759010a4a1c625408587f6452c93e945104d60e4406082e70ab204a41f883ef1732021c04240eb8002080c02785ab0ae6075c2e180cd0bb2453c40280ed033903565a88b77167e231411740bb80021ac4190820300ae013c2d5857316ee2d240e1801f013e07fc1e6843f16d5013e000804f126e4f82027caf502260434050804f00462b2a027c5a70002043408980a10176199402782431dae50fc85a404f8002043408980a11d2a169c05d86650ba6013c27090b48177043408980a100023a540768203040e04bc06d80d5036e079c05d8a9515c21ac45608afb15462b541288194817702ec54a83dd03a22b2a05dc0eb01760fdc1d593e9152905461e5815110a9044e0898aea832b0c341ca8194840f0acc357810721f64f342198e8a83d7015c31e41e78a2a0c7a0e8c569009104360008edf021906de4c387d9006105761df815c832b10a41a3418d880e0eb20c3c3f1066d05ee47084fc82c30fdc0b0417992460dc2066c4250199054e06d83108267103c79841158b864d62081c2c718210236190817880930c84024405781aa1492028c5bb11f500a6081801c8003014418a800121ca00a402b80a10b16045202bc051000200a48728133011a015c2788bf080af00645fb8bd1163e2fbc2e1805682670004028873317f213dc604408d8b56169c556406b8cda376a028c0510b8601ac046813302a6447488d84f90ef639b42b488f9126205c40ca8209085231ea0a9c15302660234510897f1429054e09980010e66052e0bd8274811b0004046813380d6162c00090e50052028408ace95025e061c1e18152821b2c1427b8af480d701442e1801900d6043408a8a0d223a446c3c284f9107604cc65d8ea3044504ce035885100010456028810d00d6006408a85c309fe16ac4fa85730ea63a8a08ac4ff00d6288410f806b09fe09d2086c00100d60236872818a80d701442e18001026616ac03583cd013e440c08693cc80d7014409984050b5600042e18019011a01ac4bf814b036e06343c488050bb2159c75186dd106a20e493087b30eae050408a80c1025603b4103820b02e20f7c21481e507220f0c196822d1721))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9a0bdc0011859058e0008c2682c3000457e415f800233520aec001198d056e0008cd6813743f40af809b0b12034c0c885bf03c5054619a86ab253d053639d90590e71052e05a812326b905260008ac524d2317a098c3e72001045e033848282270004642839918c1043e000852e81fb00045b840f58ff603ce26d855081cb000483580530e79004e2a080131b85037e0008b008127024c066c031025d0146028800911f23e0487e81af2231014672f800911f216140af850d00a23e1205dc001196d02ce0008be7275a312204ec0012745002682e88cb001102362d6830e8013000463090e5001100a639c802921e101d60008c8480130004015802100123b7c00683ab198e006634480cb07ea3c02006c001180900260008009001a23d40798cd6801b0004004800d194a335c5b88741180a0eac9e480450b8a1ee48ce8c850f8e39b48ee80ed0d5e44449d28bb8801b000400484190566335c5b8874112d21a544ac86270f723fe411c80d7011e3212004d0e50012003400c90f5181a277c72f8c131dbe2f048ec8c0e80334394006808d001a43d40048019013a02cc76f8074813b003487a800913e900660068009013a02cc76f800d21ea002400c8e5f167900660e48018816743d4625409d801a43d40048e5f13e501d61fe8019166e43ac58c400d8012003482e8102801b41740008075013a00244f8800d17a643ac629409d801201d404e84311d5200041008c5e813b00247e880011cbe317a03ad0e5001201d4000809d014b0004630409d813a00be000802e813b43cc50c4075a0ba0004624800107fa27c400c8b388013002403a808d8b6e1e5a03ac001001214fc982852e809b1a1414840299d8610742de85f68013232c0008b71000217140048029080600ac8e08c368057000450d402991964394010402380024c72010c00119490076341868117c500260048c3d003a002400fc001186d0026004801f00420fdc1d58b770846456c8ef40219442007e00f801d8e62007200fc0010012108c1fb8e5f1432007c5b7401d9cbe30f400e800907ee397c0108b7302c21f243d28edf164e0abc49a8b608043007400483f71cbe03d400fd1df1cda1f1c9a5401d8012397c87e83f702c21f243d280c11dbe276c50890be803317148e04009a1ca000472f88cb1945000600e8ed5000203f4010801d0032104c004801f1d6a20140149190803f000407e802300ea062a004c00101fa008c00486d316c500260048001003203f400e90d70046008415984130642029442d89828013000407e8021003201d400e8b07152a00241338ad480130b5404e4001809a000400f85228003007c0158021000200242068fef0a9d00ae00f802b011a15dc531408d805200ae00f85230056007c0109191100a1df44fa8c4b25123162015c0751596007e0158029003d00d63738162805315a4010401f809a02cc014801f006a02ec2d5801d150e322411489e702e245dc5bb4035811a007e00f8021232220143be8401000201d401a80e51e4e288201ac01f004246444068759006a32ac4bd8c88803f008403a8ad5003e2c1a014c0b30052037c06640e5803a14d4206888b2321037e06f80bb817614d499989a92676293a06fc01d080216ac5438d8f028e23e4098939f16ed0336014808d80ea0392014c0cd01660234089810f017614d447c80df2252216c01440bb9b1e02ea087c9a91406045c6c7810e822702cc089808d00424644402877d004201d43b480351e4d044e0c08020811b01d43b48b0715c216a40899129011902ce059802b897600aa08bc9a9036a2712059c0b3003a00042d58021232220143be89290182189c13a8581089102ce03a80b301cb12ec51740b380ea02cc40681170eb22b544bd8ae10e660392059c0210b8201d405985d8822f045c0008075137620343ac8075003a49f42818aa3160a0b649bd83a302c5045e00e800100ea223457041139ef62a5206fc07515c2280c5f680df223503963ef89ba81bf007476a9114819b0074446800080eb12ec03a40c988320322047c2b308663bdc0b1808e8193407c357808f8866023c75d40a5803a27d44e286f704ce27f2012c69508a60acc9bd8ff8804300040118534803b12ec03a802b009a000429a80b3004200940529305004a013400085350042007437f86291b862014061877d080245e414140a5a60a12d2046c03511f101d608b802b809a0392012c04d004900a625d8a3a804b00a4012897880532714012c1850052000429a8075004a000429a8029213239b440184f92462332a012c0010a6a00a401282c7006a27aa012c02b005210ac00085350362288401289ba805700a401580a500eb0b1c01a8c3c805702940158001003200a403a90991cda200c0008019011a298c45c8c66811b426427f878b0fe61dac3c687ad01de000421585c3017615ac2fc81750b2616a42a4892d1816099c15780c880eb00a40c08112805700ac872807509f2117203ac08d005212ec06f402b805201d4015818480eb13e4665889d193500ae20c8a21140605240a682670db21f6c4fe4029829600ac014873313da2b0442d8c28805300a40008184805300ac0a585350e66340421585c300524264736880300ea470442d83f7159501d603a8ae0805326ec501802913e9029601088f8805700ac0c2800121ca) (ReplayFast.packedGroup 6 0x89c58286dd04522a6c328823d0e36159c783423d904239c49b18aec845315c455186dd12422084738936315e9089e0b087370e3a053482989711f060d7c1089037025907a61228f7d02d700ec09741618e3a058435b873882c3046c38e83c10722410c0b5816118ca05e436e8403057607a41548cc90e4216b441b87270f4e2c341f190cc82d7046c0b5821112e2037a108c11b0786410c86880ff019505ae1bc8658823705ac08d420f82b61cdc66c41c7830a090400641af98162efc11681c6833b06bc0c081d12666079a0b5cf3107d21034219838705fa06740b541c98392083c5748baa841f1a0c3408b7a839333245bf868917750676219838704b648442e4812d0256243c01b80b909ce12bc7ac418b95462eb44bf8bbe82d710cc8108f3108221034821843307d20e1c17e825b08aa4844361816b050e366a0b5c1af039206044bf817c819710cc16840b38316046402880b3043e05ac0c840b3823201440c580b302d6060411682c101ce032c27a819d0b16135c6a0416b8b5e39d2059c2c10232014407380cb036a02cc26b8ffb2076162c0b5822681670464160805101ce02cc0658d408317046404940d1841e0934068818a841f032c0638194841318bc12a41e5878e0d220f1c5b31e910706727849b1c91067e0108423003d042e085819f0a861d9426481c103c605a428f91130d4e13a20f1c10b21e2067a0e0c10b033e10744a6419f82161ebc39e410ba252037c04080cf0382067c08585b10efe1ecc36e8868833f0204067810b03824ccc123410b82160572088c7c90efa067a085c111021604c627d815e8223044409880a483830444052418f80f20612098c13100420526399815a82630204067810b1daa44a413d80df07524732085c1110102047c0159181004204c4085820904220a1412f82cb04c5042e0158285021604c40159181004204440408221019e3a440ca4131805646040108105231a0a52085c02b230200841fe8105231a044408f80810b5a033c14a8285031e0644121839d256a042c0e0901b0f92088c060867d0292015c09481310076147a0c7c081019e00ac8c08021020a463414a82cb050a037a08fc05300550446027811f009e0db48c08021020a4634040829501be082c03a800d073a46ac0ae410b87f22372040c57f0102173c4524081a246042c088808122420fb489491230452078c0c791af03ca43a41e78099041d08a6088810b031e158a0f1c229031e448c24781e28453448c03b867927aa49cc085820f0bfe02648d78321012600bc15f82bd04ba09d493e86550f9a1e84146824f04a2230413c419f81be0666944815c82f708a40bd9233047903c674f80f0823f015c082918323460fbc0cc819f023e47d41b042f9a302014c35b873e85eb0ef45d042f180a6056a177c6eb08ee0f54174c41306f906ce6c18cfd036635c216ccbb30dea2e6216ace3f09a23532133c5871dd909660a1817316b5083637f820d1b8507160e28d7e8457187c3eb405b95ba016c57b417787f6490202dc11900b6033c835815e80b7287c02d817700a608ac6d6826682ef016c50f8b05210a05dc878814106ca2dd20bbcb75099a490202dca1f27960b546438b0502ee0e740d885710dea107450f91370a7e1bfc21d905d1e8e31941e8874904b236446b187b52632207c721805b0e310b5621d873a852f0a5c1cb42ad8d6e249c19f420d81aa3282103c0bb279631cc7c188ad196905567c1905327960552101c22d014906fe0a08c828307060c013c1bf0d0a009a0dfc8271991064e556868315e506264768b1f0d062d820bfc37f16bd045655788c915e1044e0ba8177168d02866e68cfd037e35c2049c021009e0eac052404f805e00aa024c81910563f9a011c0e500ae008c024819312be0624049404980ae008c050804e804710340508f310d62008c37f804904ee4adc03a9167003d012605086b100461bfc7148115025a040406681130092061208ac09f030902860508203040e039435883cd1c264adc0c2802300ea03f411c8115055a05fc00f839104a21a2c6c587bb03a61e3c106812c840f081c16342cf8566041c67c82ff08660f3a163c0530e710286050819303a6062406640a18142015c2bf81e3058e11fc04042c78afe2652161c1a507d20b8a050c5cd00ae0284043809f0b7e3f0c0ef851521d2356423c855f063a11f437e404f8afe013a090c3e925e10006000812080a7000402940cf8002033a15fc0010e010af600089cc80b7000402d42bb80022ed215bc00114f50ac6000839a855f00049e442ad80024e4a154c00118050a56000935a851300048f8427b8002480213cc00113f109d600089e884d7000459742678002334a131c0011989097e0008afe84bb0004500424d8002283a123c00115a1090e0008c42847b000463b423b800232f211cc001199908ce0008b38845f00045a6422b80022db2114c0011929089e0008c8c844700045e942218002314a10fc001189108460008c5e84170004541420980022a02100c00117b907e60008bf483eb00045f341e9800230020f3c0011485075e0008bae83a300045c641c980022df20e1c001162106de0008b92836b00045ce41af80022eda0d0c00115b506760008ae6832b0004577419180022b120c5c001136d06160008bb88303000454e417d8002)) (q (ReplayFast.packedGroup 6 0x32ca039c01915d632d40378a730ae202ec0398c51028e0ec404e8b5902ea480c39a8cba813b01bc539807318a20ec400c8aeb028e32d42b880bb0e6a3e8c04e8cba80e7410c059406f80de02ec00c8aeb01661cd465d86b117e225fc659406f81ca283405d801915d602cc8338b591922109494c8cb2803302cc00c8c9100e602ec2db8fcf02821ebc5ac840f06aa32d453981311086283465a8a7316b205d40a08ba5015e0ee403c93c719d610ac7aa807100de33dc3648cee826342b40138ba518560ee49e24019996a04c465d80bb029202ec1db8dad16b21d7420c8bf102ce283400c8cb2826332d405d841d0eba2d64098814314e504c605d8131196905260988a7282874b841b2413181360022093ca1d08d902ce37f8dc3196a1bd46394023a1ca008c35880b281e3008c01540b38166037a073c13102b902ce01580b30102034601584fb02b902ce01780b310721d5c972815c81673a8c052409d82e2480a04cc3550d6e0bb424282770cca096c69d8d310c56094c3cd88110c12181c6978f6f1a6d01862db81fb03fa4bb40308f628103050c105815b02be1ccc0a4815f02b6020401780991dbe0274059821f07f60642059c3f70802068204ec08102be05240ad802f01323b7c04e82b103a206dc0be8181036a03c48bc409d8102057c0a4815b005e0ac408c80991dbe1a5405982e50c4e0274802826f079e389470f84d502f502ce15886950836485c059895905c609b415a935d079e32ba059c69505ae049a04ec3cf1a8902660178119030a1ccc02882b10132027407380d10166499c7fd903b0c06351a059c1f5040207e49458ab2813b08840598222813302740d08401043d02060ad81490232057c0c68e5f01021abc79981530c4e4dc40f440818292056c08c8e5f02a606340a4815b021e057c20d8695038e052408c815b083602040c683cd0872397c08785cd242e4dc47a591e70796077c0e980991a2907a634a841b0d5e2564159828f0bda0c0a0e3c2e705ca0ad411b829912be350c671418d82b605240af87330315034608c80d0831704640498db28103052408c815b010223e4004818d01be062c14a8119035f024c8e6815c831b056c010818b88223aaa0a4c11f02b5050e0ad811f02860524010802f031600bc1d481b11d35062e0858232830701643cd82088217042c087415381ce34cc068d21901a207e20a4c143029201d4049810f004200ac01780a507ee05cc214844100561f1c3e5802f0f6a1dac052895318e21bc432080ba8293014c39e81438292057a08dc3b118c90286013842f01420acc7e48f3f0b12046c1e9926302a609fc2cf411b81423f24159842f0285028608d906b085e02841f5844d004e4174538411b81420ae408d40f9853e19b2050c5b320d203e482c80a1002a046e083890e81433e0c01380f9085e1cd439b811b2272050c82981a9019e1a7c0c180a10bd60ec445b4183a292028c04a827f00220bfc09580b90ff63c920bccdf10d7238f207fc2ab214e0a8207cc5530b6610bc013803f01fe25c4074801501f2086c89c906902dd03fe21780ff13720bfc82e840f2422111c8684143820e21fc7d2411b804e10bc083859e81d709640a18c74819717a442e4027885e009c22683eb06ba063401387371f9203ac08d87350196410c0f48f83030605e436e823c83070f6c7e04179977a0ebc701822d1811009e065904307820dec16783c3031a03ac013811b0e6a05e45598183038e301a0c1cea310721d5c39b85b1149505e608d81830dba0f0c0758027019e071c66481791609060e0c680eb0e6a071c66c40eb8306046c0c6842f0e6a410c0758fc9089a0fac1ae81ae81d7060c01383c10236063439a9043160e2efc66585af01d6302c20682108307009c08d80cb0de2100c36e818307820f0c067818b03ee20847388ea321aa2bd20c5d3331545060e08d86dd0d6e0634217873501961bc47e4844d03060fac39088350eaa07dc1ae818a83ef19441d78714831706347e48735004e062c5c14179828e07da013c11b085e063439a80cb0de21cdc0399211108605e406783910452009c12085c70dba060c39088350eaa1c54328864f0d462e92120c6dd03061c8441a87550e2a1c5c32885711765009e4218179031a103c8218c7d0e6e046c39a869f18162efc0138872845306342179211072201cc067884302f2103c8218c7d0e6e046c39a80cb0de23324114823d97764e94603422988061b742d68723106a1d5438b85670ae2177c2e38cce8237410c0e3818d0e6a046c42181790d3e22dc6de411b82361aca0e3c7370319046e0c687352086071c821811b05662f6208dc0cb04520dec08d4229a0863f245ec9043031a1cd40e3cc6712fe31620c6d043014a057417892c5058e10bc472800d047a08a417888350f66100c36e818501be071c11683e3031908f637c82c684530f04217844d07d60d72113c6c30e71046e21790ae8197046c02980cb02b5084616782b308c1067671986b91c69046e7eb811b07860f04083812b025a25cc07f853d042105862da80528197041c113843311ca046c38e8161044e067406581ed086625ac2258273025906760f683c10786410c1bc8cf9060611543618f0f0339089e38e8738837f0aa40df4161a086046c1e18227159628bc0b08f830b66046c1c883c10e6e) (ReplayFast.packedGroup 6 0x11ac5ad41fb986a250c66041e799ea077e1008cfa838335bc0ee8ce68327081c6ea4191877201fc0e5418d843a333a0b1cd1303e6390a08ac2d509a6063207bc11515661a140c9401d995600745f4868301ee33220b0c4a90a56049c2414103820637540f08dda820708040f88dd081af4f2c027408f828e0702014c1fb00f6072a00bc017003e00a438e86b7010210cc357884680531d0400f801703be0294014800d21ca077c022841d274a023c85681e6811f077c0228249005200349d2818507620f040c88a48805310bc0ef8028802f092420e81df0e3a3b7c00b86b70e66020476180d7019e023c081826b02c620fc019408f92b2188404740178e82007c124841d06860acc0ef842f02c2087c3678fc7058a46b400b4191a6ae10bc12d8457268e0a8430982972422064206ec0dd129d08ce8638388845b01b408d422b87ce118a114cdc703e633ca111c0a50dba056a004c00911f1087e20d87291ff1087637a8c8684374f0c01541258c7e13840928482837733cc6e481bb1af501f603e807b03cd07d63d780fc83cb00344bf815c83af075c44981c2803300646ed8de303ca37520f5c03d024d00660f581f5003237420f5cdd903d6374a0ccc7c90efa0662108c5791ed9006624f801880fb01f400c420f89ea0062104c5010031081e24e80188403126c00c41fd894a00620fdc56f003107de2b6801883eb125400c41f3892600620f8c491003107ae245801883cb122400c41e1890e00620eec4a70031074e2518018804b0bdc01241bd8d86233a02fc63300bd067620581e4833706c40cd41918246165202cc0590411014608c8050805b3b84016415582aa0be20c4c1d30da1017e02f84730439003e007832a82ff126400c416d80d244020b5c0df26660292009c0131d6d0586159840d085e0fca03dc07b003105660c4817e829348241e84121833a1aec35e8e3a823718e4079c0f3090503161db80c4812f02540448010809700f40fa404783c2033c42285ea806300c406d89570062036c04b804b00a642c40678735033608fc023409780960e44018805301b642c40678735039e066a025c03101b6012c01c812e809700c406d804b007a04ba025c053083600c406d87310e6a42c40a482e50242012c04b811b07ae1ca41f2414981b605aa08dc0190cda046a023c149008e0bba0a4c16d0095046e6e2849b1b9501ae2798018806300c4035812a8147332402d8c650b5e06f2035c1eb00a600c41b481f70b921cd402b90850e620584783812f0ace01dc0ee872900d605040058139026e076c2d180cf09ba046c0518391039a1dcc3be814902b207ec0f941599b761aec6df4149896e03e2051c12f1b663c1c0ed81010b92028c3518fc48147028c702801903e221146dd8de10715046e029803102c207ac035813909be04bc78381db03ba1ca40fb87311136161c0ac80190cae19c40a48191104a0c9c08d8c6483e7332402d85af11c607cc5a78c9d07b24f1a035c05303ba1ca434b816103ee1724398806a83bb014c018812f02c23c1c0fb873105ca07740fcc187053a19b20eec12f096e061e3cf8cc9009336f435e8dba8063014c2e486a300a605840248f070246106c01887d703ee015407fc51b09bd015602a8018809303fc029841b00621f5c02b81611e0e04b40ee858d20de021c2df809f03aa061c024813e83bb014c07f803103ee172439a90850e6207740fe86a3019e006433681f883fb0774067812d01fe014c01881f70e6a421439880a3003207f40fcc1f91b7507f6029873102c20d5c05841f98c960b6c35e81f9093635aa0fccc65028e3e0c02d41f1893636d20eec053083600c437587d681ff014c0b0841b006244243eb403180a6421434b803101fe052c02987311fae02c40298fd70032046e3278dba81ff014c07f81f702c23f5c08d41b789be04b208dc019025a07ac09c84df00ab01540db40ff82c2014c39885c903ee1a5c394806a81633dd4175866680d714ec05585a103d601aa043c0871e5d00c607f81eb0062014c398869703ee0584394853b0b4202c207fc03103ee058439480ab8a2214ea035c35b015500c602981610e6207dc34b82df0cfa03fc06781fd0282332406085c90e6a015c842841b1e0e08042b3872900b616bc0f8877f0ed6077403b814b206e07341dc82070032149c26281f90936121c08d80310112019c035411b96aa046a103c3911bd60b4c2718137069507760a085c9025a07ac09c85a309be13140fc80550d46006207fc58d1e0e07740ed80ff025a19b40f5940502f908069e58265098507f60fb805303f71ca440741f98b5e1fc40f840b1816202aa0fbc41b00a63f5c0fac81d045611b20f4c003000e1b7c0d341df80a6013a0e9c1610b6a013a0e3c6b703821ccc999820e838300bc05241b799ea124c6e841a1884a1dda0c8c1c1090e1244725407f80fe00620c6c2d5099e352a02ec26900b9060638e86b70d0e02020bec4bd091a00620bdc71d0d6e22840404033863246842dd88f9029e14343b28b230b9a13245038565132200ca0bbc53b10be45820a4cdc70922372a0a1d371270504c646982dc81771624067401981763e0c00c40b3877a1f0a04ec8a5019d01ce39a805280df0fa41f38e72803332d40378a7300322bac0398c9102ee2d641db8207141a11143e4877d2512))) (q (q (ReplayFast.packedGroup 6 0x3c00988430012103c08c85bb161a06b490691e6802700240078119021e2c3454785bb1f9e2c343d781190a8a3b8c8f3893127290026105905d002600cc08780a50a1a039c007810f0b9a2c348d080e308fe00240a88dc100d2479a004c00f0b763f3c0a080e7021e11fc2e686b7010200242b3852b0afa073408187790c9620a400a86f10dba1c4a00ac11902da159478691e68027004c00780e70192007c077884300121ebc08c8d551b3233c2009c1f5001d00160028003006e22ea007c013001e046402880e70e7a0d6400c401380a20464049801b0416003c2dd8013005e0f5c03e80fd02324cc400a805d11f1005608c853f0a1a15f48a880a7262a0dd403380631aae369c6e38d7b01de05cc02f40138232006c028802f0416024c00983d700fa33cc03c81d1036a070c08e83f7084a452c0eb87c70afa39b48aa81ba8027046400d802f0416024c8f3801300f633cc1e8873d001e046400d805101ce219400b4013a3ce003c08c801b005e039c35b8665125e005439e871d10ca01140098080802b0aac15283d106e6096c13083791f65003e00791e7001e006c017808301ce082c0288119011e062c1eb8d6702de00541e893bd0d5e4dec8b8400f803600bc04180e70416014408c808f03160f5c6b3816f002a003c1e880df1f7a02dc9de86af26f6038400680c7013102de00d820b0232023c0178d6702864812041c01b0416020c0478d66810700e401f892e80a3039c35b802524da020200dc02f0042014400d8119035e037a02ec10d02ea35ea00dc2af004a0a52004c05d1086020c08c801b0012063c067405d8f5e020c08c801b001206a415b8d7880670ec41d282428037006c872857d0235006e207801b016e00cc0a783c100ba068c102414f806601e404181848067006c03b81190066033a05bc07723cd006e872808300ee006c067807b26ce11d42e6840f0f5e3d1c83b8f09044e4a02041c08321ca033a041c07b0b0e434a02ec077037606e40e2403380120f0c7d7401b8e6a1ccc0734019883a3d1c76185bd241e2a3c05c871d0d6e0204015802f00a2005c9cb81a6802f004c76185bd083a1c449078019016e0bb43578433002e017418440198b7a1074049802b0e22483c264814f02ba00340678ec301821a9c00c867d1af2006c0ba826a80370a443e8822e80330924041801b1ac2083a009cec321e216f420e874108a63ce4373852d0dc214840718033096636ac24080131e3e12e400c411180d6055450f40bf81ca02fc33340e58cda021c6e740d7808604ba068c3c70465014e21491da809f01fc678403582fe366a012c0250f5e014c06f802b260a033c0e3805301a2057a012c05300560094006802101ae013c05283f7012611143e4877d006a037c04781ee806b1d040bd805300560094006802102b647640ae402580a6035c010804f014a00940cf862d0f9239c401a815b1d8216b40ae4035804a1d0401a818101bd00d606b80530056008402780a5033e0664316402580a6035c02780a50e82076406f933302b616e422983a3083600d401240d780a6024c01580cf0042035c088844481af417402840539daa46040cf805302ce037c072802102b63a4406b80a481cb4604072820a832b16cc2c3852b0a3214a45c2407d805602bc03e8cf282ff00341018184811f023c06f4179a42e4dc40d341558412083c664413180ce3ef208dc07b019d03761648cdc810f185430886130cc2198c2f2808702be33241078a1f01ba05fc267820703c23774098829f1a3e177409681ff023504c60af820f143e133c0f08ddd0262203c2584131840e05fc68f83830bba03d409640dd8c2a36d204ec20719f9023635c808c810f198c035815d013a198c03586150c26021c407815c810f05548c081310e3a198c03586170c2a184433081a102f2065411d8087081e210c06e81f7019e163c07581a90552365a0bcc1a102aa198c03586110bca17a437d817915ea210c14141a18262055438e866300d6185430886130cc2068404380cf0b1e4ccc1108539078e256c0df40878046027c04382a90fa6022a0d0c1550262185430886610cc617942f486fb0342027c1e68383025a1fec04d82fd0379068603580cf034205e60bc80a103790686141933309810556331806b04122852098c66300d608240aa813100561cd450941318cc601ac098866300d6055439a8cca82ab198c0358209013a00ac098c05304c50276331806b193618542e48663013a0edc6d98db5053e081c678409b81161ae471682071a1d023671681e11c61022e04581e103e6345a045ce47040e346a026c04d06ce16dc04686b7009a434c7e7812d013607fc04580670a5619b4081409b92e201366508cc10876023435b85b72092434c39d85671d8643c404d80c10282033c1db8bff009a0fe434281a1052201dc7d28c34813743c476180870f0502360468ccf0e6e3282046c08d199d013604685b72092333c5ff8b6b02aa3b5415680cf0136316c46d880b19023304060839d0099026e0468ccf0b6e41245ff83a908e20b343e48cd10f4a3b0c06081fa811b07b43988afb20ba026c6688c5b011a330204dc73120ba4f0c098821f0136059c4a38b21043a2da210fc21f026304c459685c90d46021210fd05d046e04c410f8b68846f0e7c1d58c40843f4f0c0988b21043b) (ReplayFast.packedGroup 6 0x18ec33680fb020e007c01f807509ca1684082802f00e2011c07b80830182048c074809b0122010466482a107220f1c00e87c51a69020e3cf808d1991011e005866d01f6007c01f807509ca1684034810500e2022c0919035012e011c09d866d005e14ec386819d0e75013e7b680710242040c053804f00ef37b40f88ddc809f020c664815901ee16bc48a8bfb1796301c3fa8dad116e00741e380b6807f00bc26f800b003e00bc051802f01ea08b4080854d020a03ec038801100d208440678459007e052c02081b30742013c0e4403f802601c40c3400b8a3a14ac00f810501f6040403a802f00e200fc01c812303b63f14008800b09be061c023c0cf01ca03e40438565017e2d54023879f01d602346ca81e11b25011e6648c650762045201fc0fb020204bc01f801102ae03a200fc0fb020200bc03880070022007c03b80470272137c03480710a5601d409c817d01ca1594004863b026e2d54042902323160e3c0be80e51b86026c0c64085819e05f400485e501ca01c405f809b18ca06341d88162808f01c40808077000e007c07d801100ea00bc0428083014613940be85a10cda202409f823505360fb475680468147144426f40858a220b0c804407782460b9404181f8800f001c198401f8202041407d802f00e2002c008813d09be01dc042866d14de024400f885481231c3429d408582e24f0c2b38071024205f404180a10a52418403481a918ca033c0e080a3009e051c05e8a9e80ef048c17290150106040a038c0d100af031c00a8028805b10d40cb887680531b140148103018e009c01480cf00a21b1401a80df00ea00bc2958083103a186c17d8a5d01b614a428c81ab125e168c33986a105d203140738379045100a601380df018e00bc2aa80710052207428c800709be1ff2014c0c7005e037c0388051134a1f8401385550122191c2768f8f0cfa1b0401a8029010a015c0f480cd1f26004409a813d0156137c08480d705ea0e44016807705e630d203bcdc30186035480d82128053031c01780df00e201444d287e1004e1554048864709da1b04362803500ea23e401480768123268c0ab899680ef3a1c0a4802301220a0416c4029934a191c3f0937908de033c33e81710ace038c21a8197042e089426f850b0a3a01dc03d8cf1019e02bc01d8f1305ea0e4401487710ee61fbc73885490b2203b4570939b160d03b63be821924d205146254077819e28540738077015e00ec78982f5072226ec0e585af04321dcc93489f281cf0d149b789ce81c715544d286470fc201c47c7845902f20b847aa8f0d125e04f49de853b068a0bcc0849207138d038671782011c710336096810109be038428880cd0fc1037e06886c501be36ec1008db481bf034402886c5006a031c03a802f0a56020c30d82fb14ba036c7b68069002a14a428c892f019e23e42d186730d42070426582e9018a26ec2f5814701be26fc4f78dad13e5034606880db0019037e791821481a3037c00680d10205037e06f80250019037e06f800c81c301b407940df818e00bc07080df0259038608080f281bf005408b40db8026207206bc413039e02b4958801081a31b140128008819312c43f6812c818f014c00b40bb85ca1e7c48a8bf8804f0174013400182c20002026c04d000102de0ca8000814f07ac00040a581760002025c04b00010286093800081333c94000409383c60002030c0610001023e05080008107099c00040819eb2000203ecf83000101e6351800080eb176c00040698b12000202fc583000101762e4800080a716cc00040518e620002022c5cb000100d639b800080671cd4000402f8bba0002015c5b50001009e4528000804b409c0188d048047008c10382011a45008e72681dd1a310086009817c803f0f1c39d401b8b0e000200bcf07000100562bd8000801b05540888a14801319b4043866680030004004811f0e71000600b801b0d6e0204004802b00ea000406f815d004220bc41b8e6d0f4e4394105800d003e04cc36b865905263e92006c01501fa0024015805301da4794095800d0182101c34490be804305742d6800900563b0401291950149000600a80fd002e01d4013878923a208e43db877300361adc0408035003e0004060917b0f0a20ec7518e7d014a1b640f280230042082c0c2817300a609c407686f10e0e0c6c0c840018d6e005c040801b004e1e2401a801f0f6e00bc0f2801f002a03f403a91d1047207b400d80090056008c105816b074a05cc029838901da061400092b7025200cc1388d890de20c6c7c94035801200ac21786af020e3b640f2402f802e01d401387890f6e07b400d86b7010200d4052816b019e008c0174035802a03f48e8823907920f1c105818502e6014c13880ed0de2079497b89650d99009e35b808120da0572010c3c7212e19f406840178036410c004801b0056009c00f80170042037c052802f802a0a24004811f02b600340b2815c8043006c00b840f108631f401a4017805e008482180168067073c06d8128802f005c004811f0066037c11180cf0012047c052814724c2056a019c009043500be21d801a804b0034780815c8037002408f873c80331f4c0018a6e802f00240784015804a042a009c03d01ad003e04a80d68013003c00981190012008c0a9401381ce003c004820b038e037a004c00f21ca)) (q (ReplayFast.packedGroup 6 0x1e403e86ff1b86001c1078282800f0174001800701020054265400780ba001c01380350012020400180cf140627146d6801511f1001e02e80030012009c005868713ba01e401c8a150d12001a005c05d000644a401380cf00c200d450183b7086a00244dd933300f227d400283bd0032371a004c00300a22882003c071002d000e02f80c700c2000c0048095011200bc00680970046028c03e80c9007e045c0058031000e243a006c009018e00bc001805d01f6132401184ea80130024001812d09c2031c0088071008d0026001807d0191001e761841d01a642da001c00700260024012801f00c2000c274800d053a048c05d40138006040a003c0030206018400186c5000e01b40974007800e00360018054800f048c68e4003818e000c006801d018e14ac00980a1000e11b2006c01b018e14ac041801301b6028423681210bca179c01086b51daa4524241800c803b3bb4041801d0556006c063852b00260044050873b0782063200ec01b018e14ac041805d004e00f40538001011200bc236818d0a3200b42d1800d0042023c01990c9017a0c04027401b803a00f406380830a56029c294800108da032c6e1801b1bbe1c146ed401d81060174063802f00ae04b4363851909ba168a007c027019d003600e800d0206000c0078069019e14ac40e804900b600a40158c65028e35bc0f88d6c805714ac29483bd109a1cea014c1a900b200da00ec00d0206000c0078069019e14ac9e1905d009a43c440e8077003a056441f88b6800f032c6e14005809623e402b846f0052001c030804b000a040c0138c6300d9001601480070096009c0028d0700dd00a623780071c12009c025803d08da032c6e185470152018c01b4007808a001c30a8fb71dda012c014892f00560b944ee400788de001a025c46f0096006c003404b8106006c022c1f303c233d2015c01703e603746cd401b80e63824063807303e201940158045003604aa022c0c7000614a414986c70d4a04ac7db80cb1b8601143848dca805707c401380c700e614ac2948003012a09dc237809914ba3bb426482a31b3600d4095804b07a20d5471b8e111aea00ac12b407388de01cc361810280e711bc03284e880df11bc68e810280cb031c001846f0246019408186c500db0a7405d4065818e01d402985190b46015c70484dd0d8d01166f986c31bdd00b6022802c80c3000c063404d809a23e201cc0610072219c6838e068037006c17d405f80ba01e2003c00703e607746ed403b8076079a02cc11318fe05cc5b3402d886a00b410a40379afa07c46c0401986261fec1538f148007000c034801b006e006201dc1dd03250066034801b000602bc00c8cf5007600d402f403b803601a400180af003233d402c905d0076017e33681de80b30f5c1458cf2807701a400d8003015e006467a81df003201a400d8003015e005402a87d30c721b1490b866b0c2e02ea01bc037019d006600d800300d2033c00c803780fe01ec4e74019800614642958075008600dc00d80030032285403480af00760054014801709a6336a00cc0030a3214ac03a801b008601a4057804103e233ec00c892e8087014c7b689a30b46010c98340418a32014c67b84df19c600de02180368077006c001800c806f14640298fcb0b45001e67d81f119ed000e00d807100ea01a400a80530076000c29485190a563bb40098a6f0b4602e4003804b008200dc09184dd0022002a020c0350081012e82e906101d1010606783d70336010201bc0690036000c0968013015a019423680070bce13a42f280210e761ad4115804a8043179c2f2808f0d69001e28c801b00a600040db40038076006c0348003000e048c0568067004234743364021815a019c0814007803601c400a812d000e03242708011008d001e00d8054800700ec00d801501b200dc00180c900a9000e00d80710006001c00a802100220494023c6c7001500ee00d80690702004c097803b00e202ea020c01314de11b40658dc31b9607c43828e40807f20ac03886c68047019c24b882a802f005c0f98cfc802f005c6ee4019808629ba00bc09d1bae017400b8023007e024c00c80530b4607f428c8e50807f3bb400b802309b6136403e87fb003209f40fe8e510a5214ac7068d651ca6387472a8d7700b200ae73b8230802f008c68b8d210c2a11b402980030fa6005400b402383ba345c01181d31a3d008e01185550a5606cc05240238c961fec6858eed0a56340c13e8ce900a614a428c805d09be349c2d18ce5046213643c981831a490006033803d0001007e31a8008802300c4015812f025a02d4008852b0a3a14b40be806d02ed004600a8069025e04b405a8031005643c407489b900260084020848309c21fec2f285ef0c860e8402880ff00e607a434e802303120484953806f0319002e005812d025613a40338037000200443368087016100067ea80008023002c274812d00ce01d4275812b017200dc0088fe700e2007c074803f019e017c0ed809f03aa120c09f93fd034a17941f4824a807f04b4095803709d2019c0d880ad02420e3439d80bd002a0634070401f801613a4096806700ea13ac09580b9006e00440ab814c8017040407d8107020a007c005803f00d2011c0818013009e0534074404f819e04bc02780ac808f011c041c01314dd011e005814d0012) (q (ReplayFast.packedGroup 3 0xc50f8a1500be01aa000c05d000e0004007807900f60012000c001006a009c5368001006a2b8401a8051000232ac0008035001201849998c4b016617f2004c05d01020054106400180ba001c03c800f00f60014000820f15e9001602e800300f2020400a800500a6009c004800b02d21474006810319ee1b0c68384e8801b000c01384df0262479c003400b8006009c4d18f6d151e4e5402a87d30075002602e80030a3214ac021400180ba01e403e80051b6e000c02e800907f623e401380cf2482001c03d8071018e00140f68001041e002c5b187d3086a1e52000c00300ba0004020400b8076019c43c400980ba) (ReplayFast.packedGroup 0 0x17c00081550002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31674 : (runProg 6 (evenMask 217) (s31674,get4 s31674 0) p31674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h102 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s31674 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z722 u77 77),Z4854,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1506 29),Z5499,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2521 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z163,Z4082,Z163,Z163⟩,⟨Z998,Z5049,Z998,Z998⟩,⟨(R u103 Z1810 103),(R (R Z5697 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z2748⟩,⟨⟨(R u103 Z333 103),(R Z4385 u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1196 u88 88),(R (R Z5186 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2049 40),Z6799,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R Z3049 u124 124)⟩,⟨⟨Z533,Z4686,Z533,Z533⟩,⟨Z1402,Z5325,Z1402,Z1402⟩,⟨Z2273,(R (R Z7301 u16 16) u80 80),Z2273,Z2273⟩,Z3455⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4903 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),Z5532,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z4130,Z185,Z185⟩,⟨(R Z1036 u88 88),Z5086,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1834,(R (R Z5742 u63 63) u127 127),Z1834,Z1834⟩,(R Z2785 u102 102)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4466 u63 63) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1307,Z5216,Z1307,Z1307⟩,⟨(R u106 Z2172 106),Z6869,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z557,Z4741,Z557,Z557⟩,⟨Z1421,(R Z5373 u102 102),Z1421,Z1421⟩,⟨(R u109 Z2322 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3980,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,Z4942,Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),Z5592,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),Z7702,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z4206,Z247,Z247⟩,⟨Z1095,(R (R Z5114 u63 63) u127 127),Z1095,Z1095⟩,⟨(R Z1869 u104 104),(R (R (R Z5806 u63 63) u102 102) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u128 Z2868 128)⟩,⟨⟨Z459,Z4535,Z459,Z459⟩,⟨Z1348,Z5248,Z1348,Z1348⟩,⟨Z2197,(R (R Z6947 u24 24) u88 88),Z2197,Z2197⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z580,(R Z4775 u102 102),Z580,Z580⟩,⟨Z1444,Z5418,Z1444,Z1444⟩,⟨(R u45 Z2383 45),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4043,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,Z4989,Z970,Z970⟩,⟨Z1735,(R (R Z5646 u63 63) u127 127),Z1735,Z1735⟩,Z2667⟩,⟨⟨Z294,Z4318,Z294,Z294⟩,⟨(R Z1142 u88 88),(R (R Z5147 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2022 103),Z6725,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u106 Z2978 106)⟩,⟨⟨Z499,(R (R Z4587 u63 63) u127 127),Z499,Z499⟩,⟨Z1380,(R Z5283 u102 102),Z1380,Z1380⟩,⟨Z2239,(R (R Z7116 u24 24) u88 88),Z2239,Z2239⟩,Z3382⟩,⟨⟨(R Z612 u80 80),Z4814,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2490 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4864,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2526 49),Z7533,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z173,Z4098,Z173,Z173⟩,⟨Z1005,Z5060,Z1005,Z1005⟩,⟨Z1820,(R (R Z5707 u63 63) u127 127),Z1820,Z1820⟩,Z2754⟩,⟨⟨Z340,(R (R Z4417 u63 63) u127 127),Z340,Z340⟩,⟨Z1200,Z5193,Z1200,Z1200⟩,⟨(R u40 (R Z2055 u39 39) 40),Z6811,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,(R u60 Z3056 60)⟩,⟨⟨Z542,Z4702,Z542,Z542⟩,⟨Z1409,(R (R Z5339 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u106 Z2281 106),Z7321,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4915,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5541 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),(R (R Z7641 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z189,Z4146,Z189,Z189⟩,⟨(R Z1040 u88 88),Z5090,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1846,(R (R Z5749 u63 63) u127 127),Z1846,Z1846⟩,Z2817⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4490,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1327,(R (R Z5221 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u106 Z2176 106),(R (R Z6886 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u128 Z3195 128)⟩,⟨⟨Z561,(R (R Z4750 u63 63) u127 127),Z561,Z561⟩,⟨Z1425,(R Z5386 u102 102),Z1425,Z1425⟩,⟨(R u45 Z2332 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z4961,Z932,Z932⟩,⟨(R u128 Z1639 128),Z5603,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨Z2626,Z7738,Z2626,Z2626⟩⟩,⟨⟨Z262,Z4246,Z262,Z262⟩,⟨Z1114,Z5125,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5813 u63 63) u102 102) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z476,Z4548,Z476,Z476⟩,⟨Z1354,(R (R Z5257 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2211,(R (R Z6979 u24 24) u88 88),Z2211,Z2211⟩,Z3320⟩,⟨⟨(R Z588 u16 16),Z4789,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1451,(R Z5422 u102 102),Z1451,Z1451⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7437 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4050,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z980,(R (R Z5001 u63 63) u127 127),Z980,Z980⟩,⟨(R u106 Z1753 106),(R Z5654 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z2676 u124 124)⟩,⟨⟨(R Z298 u102 102),Z4346,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1146,Z5155,Z1146,Z1146⟩,⟨(R (R u103 Z2026 103) u104 104),Z6759,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2990⟩,⟨⟨(R u106 Z503 106),(R Z4603 u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1384,Z5301,Z1384,Z1384⟩,⟨(R u60 Z2248 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3417⟩,⟨⟨(R Z616 u80 80),Z4821,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1485 93),Z5460,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R Z4872 u102 102),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1530 93),Z5516,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z177,Z4114,Z177,Z177⟩,⟨Z1018,Z5069,Z1018,Z1018⟩,⟨(R u40 Z1824 40),(R (R Z5716 u63 63) u127 127),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2771⟩,⟨⟨(R u103 Z344 103),Z4426,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1278,Z5203,Z1278,Z1278⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6826 u24 24) u88 88),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u60 Z3072 60)⟩,⟨⟨Z546,Z4714,Z546,Z546⟩,⟨Z1413,Z5353,Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z7351,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,Z4922,Z907,Z907⟩,⟨(R u93 Z1582 93),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2589 49),(R (R Z7656 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z193,(R Z4156 u102 102),Z193,Z193⟩,⟨(R u29 Z1056 29),Z5100,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1854,(R Z5759 u102 102),Z1854,Z1854⟩,(R u103 Z2829 103)⟩,⟨⟨(R u1 Z408 1),(R (R Z4510 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,Z5231,Z1335,Z1335⟩,⟨(R u106 Z2182 106),(R (R Z6933 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u128 Z3304 128)⟩,⟨⟨Z565,Z4757,Z565,Z565⟩,⟨(R u60 Z1429 60),Z5406,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2339 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4014 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z941,Z4974,Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5616 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2646 60),Z7818,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z267,Z4262,Z267,Z267⟩,⟨(R Z1119 u24 24),Z5133,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u40 Z1937 40),(R (R Z5862 u63 63) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u113 Z2933 113)⟩,⟨⟨Z488,(R Z4556 u102 102),Z488,Z488⟩,⟨Z1358,(R (R Z5267 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2220,(R (R Z7041 u24 24) u88 88),Z2220,Z2220⟩,Z3326⟩,⟨⟨Z594,Z4799,Z594,Z594⟩,⟨(R Z1462 u124 124),(R Z5434 u102 102),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7444 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z985,Z5017,Z985,Z985⟩,⟨(R Z1788 u39 39),Z5666,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2708 113)⟩,⟨⟨Z314,Z4361,Z314,Z314⟩,⟨Z1161,(R Z5161 u102 102),Z1161,Z1161⟩,⟨(R u40 Z2041 40),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2999⟩,⟨⟨Z512,(R Z4615 u102 102),Z512,Z512⟩,⟨Z1390,(R (R Z5306 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u60 Z2252 60),(R (R Z7197 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3432⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4833,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z776 u77 77),Z4896,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1534 93),Z5522,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z7612,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z181,(R (R Z4119 u63 63) u127 127),Z181,Z181⟩,⟨Z1029,(R Z5079 u102 102),Z1029,Z1029⟩,⟨(R u40 Z1829 40),(R Z5723 u102 102),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R Z2781 u102 102)⟩,⟨⟨Z353,Z4447,Z353,Z353⟩,⟨(R u93 Z1292 93),Z5209,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2164 106),Z6846,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z551,(R (R Z4730 u63 63) u127 127),Z551,Z551⟩,⟨(R u60 Z1417 60),(R (R Z5362 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,Z4935,Z922,Z922⟩,⟨(R Z1604 u127 127),Z5582,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2604 113),(R (R Z7676 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4182,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z5105,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u104 104),(R (R Z5785 u63 63) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u40 Z2843 40)⟩,⟨⟨(R u65 Z441 65),Z4529,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,Z5242,Z1343,Z1343⟩,⟨(R u106 Z2186 106),(R (R Z6939 u16 16) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨Z573,Z4766,Z573,Z573⟩,⟨(R u60 Z1433 60),(R (R Z5411 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4031,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z962,Z4980,Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2660⟩,⟨⟨Z284,Z4306,Z284,Z284⟩,⟨Z1128,Z5142,Z1128,Z1128⟩,⟨(R u103 Z2015 103),(R (R Z5871 u63 63) u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2946⟩,⟨⟨(R u106 Z495 106),Z4576,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1369,(R (R Z5276 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2235,(R (R Z7083 u24 24) u88 88),Z2235,Z2235⟩,Z3339⟩,⟨⟨Z605,(R Z4804 u102 102),Z605,Z605⟩,⟨(R u29 Z1468 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7454 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨Z158,Z4072,Z158,Z158⟩,⟨Z991,(R (R (R Z5028 u63 63) u102 102) u127 127),Z991,Z991⟩,⟨(R u103 Z1798 103),(R Z5678 u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2720 113)⟩,⟨⟨Z329,(R (R Z4368 u63 63) u127 127),Z329,Z329⟩,⟨Z1190,Z5181,Z1190,Z1190⟩,⟨(R u40 Z2045 40),(R (R Z6786 u16 16) u80 80),(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z3045⟩,⟨⟨Z524,(R (R (R Z4619 u63 63) u102 102) u127 127),Z524,Z524⟩,⟨Z1394,Z5315,Z1394,Z1394⟩,⟨(R u60 Z2262 60),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3439⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4844,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),Z7496,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,(R (R Z4858 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1507 29),Z5501,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),Z7519,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z164,Z4083,Z164,Z164⟩,⟨Z999,(R (R Z5050 u63 63) u127 127),Z999,Z999⟩,⟨Z1815,Z5700,Z1815,Z1815⟩,Z2749⟩,⟨⟨Z334,(R Z4386 u102 102),Z334,Z334⟩,⟨(R Z1197 u88 88),Z5188,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2050 40),Z6801,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z536,(R (R Z4690 u63 63) u127 127),Z536,Z536⟩,⟨Z1406,(R (R Z5326 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2275,(R (R Z7302 u16 16) u80 80),Z2275,Z2275⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4904,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5533 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,Z4138,Z186,Z186⟩,⟨(R Z1037 u88 88),(R (R Z5087 u63 63) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1835 40),Z5745,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R Z2786 u102 102)⟩,⟨⟨Z380,(R (R Z4467 u63 63) u127 127),Z380,Z380⟩,⟨Z1316,Z5217,Z1316,Z1316⟩,⟨(R u106 Z2173 106),Z6872,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z558,(R Z4742 u102 102),Z558,Z558⟩,⟨(R u60 Z1422 60),Z5377,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7409 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,Z4947,Z928,Z928⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5593,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2615 113),Z7703,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z255,Z4210,Z255,Z255⟩,⟨Z1101,Z5117,Z1101,Z1101⟩,⟨(R Z1870 u104 104),(R Z5807 u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u128 Z2871 128)⟩,⟨⟨Z460,Z4538,Z460,Z460⟩,⟨Z1349,(R Z5249 u102 102),Z1349,Z1349⟩,⟨Z2198,(R (R Z6959 u24 24) u88 88),Z2198,Z2198⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z581,Z4782,Z581,Z581⟩,⟨Z1445,Z5419,Z1445,Z1445⟩,⟨(R u45 Z2386 45),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4046 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z971,(R (R Z4990 u63 63) u127 127),Z971,Z971⟩,⟨(R Z1736 u42 42),Z5648,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2670⟩,⟨⟨(R Z295 u102 102),Z4322,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1143 u88 88),(R Z5148 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2023 103),(R (R Z6736 u24 24) u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2979⟩,⟨⟨(R u106 Z500 106),(R (R Z4588 u63 63) u127 127),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1381,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1381,Z1381⟩,⟨Z2240,Z7126,Z2240,Z2240⟩,Z3385⟩,⟨⟨(R Z613 u80 80),Z4815,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5455 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4866,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),Z7546,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z174,Z4099,Z174,Z174⟩,⟨Z1009,Z5062,Z1009,Z1009⟩,⟨Z1821,(R Z5708 u102 102),Z1821,Z1821⟩,Z2762⟩,⟨⟨(R u103 Z341 103),(R (R Z4418 u63 63) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1254,Z5194,Z1254,Z1254⟩,⟨Z2083,Z6813,Z2083,Z2083⟩,(R u60 Z3066 60)⟩,⟨⟨Z543,Z4703,Z543,Z543⟩,⟨Z1410,Z5341,Z1410,Z1410⟩,⟨(R u106 Z2283 106),Z7330,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,Z4916,Z883,Z883⟩,⟨(R u29 Z1567 29),(R (R Z5550 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2579 49),(R (R Z7645 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,Z4150,Z190,Z190⟩,⟨(R Z1041 u88 88),Z5091,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1847,(R (R Z5752 u63 63) u127 127),Z1847,Z1847⟩,(R u103 Z2819 103)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4491,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1328,(R Z5226 u102 102),Z1328,Z1328⟩,⟨(R u106 Z2177 106),(R (R Z6889 u24 24) u88 88),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u128 Z3198 128)⟩,⟨⟨Z562,Z4751,Z562,Z562⟩,⟨(R u60 Z1426 60),(R Z5388 u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2333 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3538⟩⟩,⟨⟨⟨Z87,Z4001,Z87,Z87⟩,⟨Z933,Z4962,Z933,Z933⟩,⟨(R u128 Z1645 128),(R (R Z5607 u63 63) u127 127),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2628,Z7756,Z2628,Z2628⟩⟩,⟨⟨Z263,(R (R Z4250 u63 63) u127 127),Z263,Z263⟩,⟨(R Z1116 u24 24),(R (R Z5126 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1917 109),(R (R (R Z5816 u63 63) u102 102) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z483 u42 42),(R (R Z4550 u63 63) u127 127),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1355,(R Z5259 u102 102),Z1355,Z1355⟩,⟨Z2212,Z6982,Z2212,Z2212⟩,Z3321⟩,⟨⟨(R Z590 u16 16),(R Z4790 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1453,Z5427,Z1453,Z1453⟩,⟨(R u109 Z2412 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4052,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z981,Z5007,Z981,Z981⟩,⟨Z1754,Z5658,Z1754,Z1754⟩,(R Z2678 u124 124)⟩,⟨⟨(R Z299 u102 102),Z4350,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1147 u88 88),(R (R Z5156 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6764 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u106 Z504 106),(R Z4604 u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1385,(R (R Z5302 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2249,(R (R Z7192 u16 16) u80 80),Z2249,Z2249⟩,Z3418⟩,⟨⟨(R Z617 u80 80),Z4824,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1486 93),Z5462,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R Z4874 u102 102),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1531 93),Z5519,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z178,Z4116,Z178,Z178⟩,⟨Z1023,Z5071,Z1023,Z1023⟩,⟨(R u40 Z1825 40),(R Z5719 u102 102),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2773⟩,⟨⟨(R u103 Z345 103),Z4428,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),Z5204,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6837,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z547,(R (R Z4718 u63 63) u127 127),Z547,Z547⟩,⟨Z1414,Z5358,Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z7357,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,(R Z4928 u102 102),Z908,Z908⟩,⟨(R u93 Z1590 93),Z5572,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),(R (R Z7673 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4166,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,(R (R (R Z5760 u63 63) u102 102) u127 127),Z1858,Z1858⟩,(R u103 Z2832 103)⟩,⟨⟨(R u1 Z414 1),(R (R Z4511 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1336,Z5233,Z1336,Z1336⟩,⟨(R u106 Z2183 106),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u128 Z3305 128)⟩,⟨⟨Z567,Z4758,Z567,Z567⟩,⟨Z1430,(R (R Z5407 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4016 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z958,Z4975,Z958,Z958⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5620 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z7833,Z2647,Z2647⟩⟩,⟨⟨Z275,Z4266,Z275,Z275⟩,⟨Z1120,Z5136,Z1120,Z1120⟩,⟨(R u40 Z1940 40),Z5864,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u106 Z489 106),Z4566,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1359,(R Z5268 u102 102),Z1359,Z1359⟩,⟨Z2223,(R (R Z7056 u24 24) u88 88),Z2223,Z2223⟩,Z3331⟩,⟨⟨Z599,Z4800,Z599,Z599⟩,⟨(R Z1463 u124 124),Z5438,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2435,(R (R Z7446 u16 16) u80 80),Z2435,Z2435⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4066,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z986,(R (R Z5020 u63 63) u127 127),Z986,Z986⟩,⟨(R Z1791 u39 39),(R (R Z5671 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2713 113)⟩,⟨⟨Z317,(R (R Z4365 u63 63) u127 127),Z317,Z317⟩,⟨Z1167,(R Z5163 u102 102),Z1167,Z1167⟩,⟨(R u40 Z2042 40),(R (R Z6782 u16 16) u80 80),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u60 Z3007 60)⟩,⟨⟨Z518,(R Z4616 u102 102),Z518,Z518⟩,⟨Z1391,Z5308,Z1391,Z1391⟩,⟨(R u60 Z2259 60),(R (R Z7203 u24 24) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3433⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4836,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5475 u102 102),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u113 Z2513 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4897 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5523 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),Z7616,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,(R (R Z4120 u63 63) u127 127),Z182,Z182⟩,⟨Z1030,Z5082,Z1030,Z1030⟩,⟨(R u40 Z1830 40),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2782⟩,⟨⟨(R u40 Z357 40),Z4450,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u93 Z1293 93),Z5210,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2165 106),Z6851,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z554,(R (R Z4731 u63 63) u127 127),Z554,Z554⟩,⟨Z1418,(R Z5364 u102 102),Z1418,Z1418⟩,⟨(R u109 Z2315 109),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z923,(R (R Z4936 u63 63) u127 127),Z923,Z923⟩,⟨Z1606,(R (R Z5583 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2605 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4186 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),(R Z5106 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u104 104),(R (R Z5788 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u40 Z2846 40)⟩,⟨⟨(R u65 Z446 65),Z4530,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,Z5243,Z1344,Z1344⟩,⟨(R u106 Z2187 106),(R (R Z6940 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨Z574,(R (R Z4767 u63 63) u127 127),Z574,Z574⟩,⟨Z1440,Z5413,Z1440,Z1440⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4032,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z967,(R Z4982 u102 102),Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5642 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2661⟩,⟨⟨Z285,(R (R Z4310 u63 63) u127 127),Z285,Z285⟩,⟨Z1131,Z5143,Z1131,Z1131⟩,⟨(R u103 Z2016 103),(R (R Z6716 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u60 Z2947 60)⟩,⟨⟨Z496,Z4584,Z496,Z496⟩,⟨Z1370,(R Z5279 u102 102),Z1370,Z1370⟩,⟨Z2236,(R (R Z7095 u24 24) u88 88),Z2236,Z2236⟩,Z3351⟩,⟨⟨Z606,Z4811,Z606,Z606⟩,⟨(R u29 Z1469 29),Z5443,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u128 Z2467 128),(R (R Z7455 u16 16) u80 80),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3639⟩⟩,⟨⟨⟨Z159,Z4074,Z159,Z159⟩,⟨Z992,Z5042,Z992,Z992⟩,⟨Z1800,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1800,Z1800⟩,(R Z2731 u125 125)⟩,⟨⟨(R u103 Z330 103),Z4374,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1192,(R (R Z5182 u63 63) u127 127),Z1192,Z1192⟩,⟨(R u40 Z2046 40),(R (R Z6787 u16 16) u80 80),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z525,(R (R (R Z4620 u63 63) u102 102) u127 127),Z525,Z525⟩,⟨Z1395,(R Z5318 u102 102),Z1395,Z1395⟩,⟨(R u106 Z2269 106),(R (R Z7296 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3451⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4847,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1503 29),Z5495,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2517 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z745 u13 13) u16 16),(R Z4859 u102 102),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),Z7522,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z166,(R Z4086 u102 102),Z166,Z166⟩,⟨Z1003,(R (R Z5053 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1818,(R (R Z5701 u63 63) u127 127),Z1818,Z1818⟩,Z2750⟩,⟨⟨(R u103 Z335 103),Z4402,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1198 u88 88),(R (R Z5189 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 (R Z2051 u39 39) 40),(R (R Z6806 u24 24) u88 88),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,(R u60 Z3054 60)⟩,⟨⟨Z539,(R (R Z4691 u63 63) u127 127),Z539,Z539⟩,⟨Z1407,Z5329,Z1407,Z1407⟩,⟨Z2277,(R (R Z7305 u16 16) u80 80),Z2277,Z2277⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4906,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),Z5536,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2574,(R (R Z7638 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z187,Z4142,Z187,Z187⟩,⟨(R Z1038 u88 88),Z5088,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1836 40),(R (R Z5746 u63 63) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2787⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4469,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1321,Z5218,Z1321,Z1321⟩,⟨(R u106 Z2174 106),Z6874,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z559,Z4745,Z559,Z559⟩,⟨(R u60 Z1423 60),(R (R Z5381 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2329,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2329,Z2329⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3986,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,(R (R Z4951 u63 63) u127 127),Z930,Z930⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5597 u63 63) u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2616 113),Z7734,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z256,(R Z4220 u102 102),Z256,Z256⟩,⟨Z1102,Z5122,Z1102,Z1102⟩,⟨Z1871,(R Z5809 u102 102),Z1871,Z1871⟩,(R u128 Z2877 128)⟩,⟨⟨Z465,Z4545,Z465,Z465⟩,⟨Z1352,Z5253,Z1352,Z1352⟩,⟨Z2199,(R (R Z6971 u24 24) u88 88),Z2199,Z2199⟩,Z3317⟩,⟨⟨Z585,(R (R Z4783 u63 63) u127 127),Z585,Z585⟩,⟨Z1447,Z5420,Z1447,Z1447⟩,⟨(R u45 Z2395 45),(R (R Z7434 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4047 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z972,Z4991,Z972,Z972⟩,⟨(R Z1737 u42 42),(R (R Z5649 u63 63) u127 127),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2673⟩,⟨⟨(R Z296 u102 102),Z4326,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1144 u88 88),Z5151,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6743,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u106 Z501 106),(R Z4600 u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1382,Z5298,Z1382,Z1382⟩,⟨Z2241,Z7158,Z2241,Z2241⟩,Z3392⟩,⟨⟨(R Z614 u80 80),(R Z4817 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5458,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2506 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z750 u13 13),(R (R Z4867 u63 63) u127 127),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1528 93),Z5510,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),Z7552,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z175,Z4100,Z175,Z175⟩,⟨(R Z1014 u24 24),(R Z5064 u102 102),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,Z2764⟩,⟨⟨(R u103 Z342 103),(R (R Z4419 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1255 29),Z5197,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6823 u24 24) u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u60 Z3067 60)⟩,⟨⟨Z544,(R (R Z4707 u63 63) u127 127),Z544,Z544⟩,⟨Z1411,Z5347,Z1411,Z1411⟩,⟨Z2286,(R (R Z7332 u24 24) u88 88),Z2286,Z2286⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z894,Z4919,Z894,Z894⟩,⟨(R u93 Z1580 93),(R Z5554 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2587 49),(R (R Z7648 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z191,Z4152,Z191,Z191⟩,⟨Z1042,(R Z5093 u102 102),Z1042,Z1042⟩,⟨Z1852,(R Z5755 u102 102),Z1852,Z1852⟩,Z2820⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4494,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1329,Z5229,Z1329,Z1329⟩,⟨(R u106 Z2178 106),(R (R Z6902 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u128 Z3199 128)⟩,⟨⟨Z563,Z4754,Z563,Z563⟩,⟨Z1427,(R (R (R Z5389 u63 63) u102 102) u127 127),Z1427,Z1427⟩,⟨(R u45 Z2337 45),(R (R Z7416 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3540⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,⟨Z934,Z4964,Z934,Z934⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5608 u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u60 Z2637 60),Z7757,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z264,(R (R Z4251 u63 63) u127 127),Z264,Z264⟩,⟨(R Z1117 u24 24),Z5127,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1934,(R (R Z5856 u63 63) u127 127),Z1934,Z1934⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z484 u42 42),(R (R Z4551 u63 63) u127 127),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1356,Z5263,Z1356,Z1356⟩,⟨Z2217,Z6987,Z2217,Z2217⟩,Z3323⟩,⟨⟨(R Z591 u16 16),Z4794,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1456,(R (R Z5430 u63 63) u127 127),Z1456,Z1456⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7439 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z983,(R (R Z5011 u63 63) u127 127),Z983,Z983⟩,⟨(R Z1761 u102 102),Z5661,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2679 u124 124)⟩,⟨⟨Z300,Z4351,Z300,Z300⟩,⟨Z1148,(R Z5159 u102 102),Z1148,Z1148⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6779 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u106 Z2992 106)⟩,⟨⟨(R u106 Z505 106),(R Z4608 u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1388,Z5303,Z1388,Z1388⟩,⟨(R u60 Z2250 60),(R (R Z7193 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3422⟩,⟨⟨Z671,(R (R Z4825 u63 63) u127 127),Z671,Z671⟩,⟨(R u93 Z1489 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2510 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z773 u77 77) u80 80),(R (R (R Z4875 u63 63) u102 102) u127 127),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z179,(R (R Z4117 u63 63) u127 127),Z179,Z179⟩,⟨Z1024,(R (R Z5072 u63 63) u127 127),Z1024,Z1024⟩,⟨Z1826,(R Z5720 u102 102),Z1826,Z1826⟩,Z2775⟩,⟨⟨(R u103 Z346 103),(R Z4434 u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),Z5206,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6839,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z548,(R (R Z4719 u63 63) u127 127),Z548,Z548⟩,⟨Z1415,Z5359,Z1415,Z1415⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7365,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,Z4932,Z920,Z920⟩,⟨(R u93 Z1591 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2602 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4170,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z5103,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,(R (R Z5778 u63 63) u127 127),Z1860,Z1860⟩,(R Z2835 u127 127)⟩,⟨⟨(R u65 Z434 65),Z4514,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1337,(R (R Z5234 u63 63) u127 127),Z1337,Z1337⟩,⟨(R u106 Z2184 106),(R (R Z6935 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u128 Z3306 128)⟩,⟨⟨Z568,(R Z4759 u102 102),Z568,Z568⟩,⟨(R u60 Z1431 60),Z5408,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2358 109),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z959,(R (R Z4978 u63 63) u127 127),Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5621 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2648 60),Z7834,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z276,Z4276,Z276,Z276⟩,⟨(R Z1121 u24 24),(R (R Z5137 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1943,(R (R Z5865 u63 63) u127 127),Z1943,Z1943⟩,(R u113 Z2939 113)⟩,⟨⟨Z491,Z4567,Z491,Z491⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨Z2224,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2224,Z2224⟩,Z3333⟩,⟨⟨Z600,Z4802,Z600,Z600⟩,⟨(R Z1464 u124 124),Z5439,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u40 Z2440 40),(R (R Z7447 u16 16) u80 80),(R u40 Z2440 40),(R u40 Z2440 40)⟩,Z3632⟩⟩,⟨⟨⟨Z139,Z4070,Z139,Z139⟩,⟨Z988,(R Z5023 u102 102),Z988,Z988⟩,⟨(R u103 Z1796 103),(R Z5674 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z323 u39 39),(R (R Z4366 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1169 u24 24),(R (R (R Z5164 u63 63) u102 102) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 Z2043 40),(R (R Z6783 u16 16) u80 80),(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u60 Z3009 60)⟩,⟨⟨Z519,(R (R (R Z4617 u63 63) u102 102) u127 127),Z519,Z519⟩,⟨Z1392,(R (R Z5309 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2260,(R (R Z7232 u24 24) u88 88),Z2260,Z2260⟩,Z3434⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4837 u63 63) u127 127),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1500,(R Z5476 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2514 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4899,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),Z5527,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),Z7618,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z183,Z4123,Z183,Z183⟩,⟨Z1031,Z5083,Z1031,Z1031⟩,⟨(R u40 Z1831 40),Z5739,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R Z2783 u102 102)⟩,⟨⟨(R u40 Z360 40),Z4452,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u93 Z1299 93),Z5211,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2166 106),Z6863,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3158⟩,⟨⟨Z555,(R (R Z4732 u63 63) u127 127),Z555,Z555⟩,⟨Z1419,Z5368,Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z924,Z4939,Z924,Z924⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5586 u63 63) u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2612 113),(R (R Z7683 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4187 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1088 93),Z5109,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1867 u104 104),(R Z5802 u102 102),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u40 Z2852 40)⟩,⟨⟨(R u65 Z447 65),Z4531,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,Z5245,Z1345,Z1345⟩,⟨(R u106 Z2188 106),(R (R Z6941 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z575,Z4769,Z575,Z575⟩,⟨Z1441,(R (R Z5414 u63 63) u127 127),Z1441,Z1441⟩,⟨(R u109 Z2365 109),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z968,Z4985,Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5643,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2664⟩,⟨⟨Z287,Z4314,Z287,Z287⟩,⟨Z1139,Z5144,Z1139,Z1139⟩,⟨(R u103 Z2019 103),(R (R Z6719 u24 24) u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u60 Z2959 60)⟩,⟨⟨Z497,(R (R Z4585 u63 63) u127 127),Z497,Z497⟩,⟨Z1374,(R Z5280 u102 102),Z1374,Z1374⟩,⟨Z2237,(R (R Z7107 u24 24) u88 88),Z2237,Z2237⟩,Z3353⟩,⟨⟨Z607,(R (R Z4812 u63 63) u127 127),Z607,Z607⟩,⟨(R u29 Z1470 29),Z5449,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u128 Z2473 128),(R (R Z7456 u16 16) u80 80),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3642⟩⟩,⟨⟨⟨Z160,Z4078,Z160,Z160⟩,⟨Z993,Z5045,Z993,Z993⟩,⟨(R u103 Z1808 103),Z5693,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2734⟩,⟨⟨Z331,Z4377,Z331,Z331⟩,⟨Z1193,Z5183,Z1193,Z1193⟩,⟨(R u40 Z2047 40),(R (R Z6788 u16 16) u80 80),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z529,Z4674,Z529,Z529⟩,⟨Z1396,Z5322,Z1396,Z1396⟩,⟨(R u106 Z2270 106),(R (R Z7298 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3452⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4848 u63 63) u127 127),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1504 29),Z5497,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2518 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4863,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5504,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2525 49),Z7525,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z172,(R Z4087 u102 102),Z172,Z172⟩,⟨Z1004,(R (R Z5056 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u40 Z1819 40),(R (R Z5704 u63 63) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2751⟩,⟨⟨(R u103 Z336 103),Z4404,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1199 u88 88),(R (R Z5192 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 (R Z2053 u39 39) 40),Z6807,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,(R u60 Z3055 60)⟩,⟨⟨Z541,(R (R Z4692 u63 63) u127 127),Z541,Z541⟩,⟨Z1408,Z5335,Z1408,Z1408⟩,⟨(R u106 Z2279 106),(R (R Z7320 u24 24) u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4912 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),Z5537,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2576 49),(R (R Z7639 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z188,Z4143,Z188,Z188⟩,⟨Z1039,Z5089,Z1039,Z1039⟩,⟨(R u40 Z1837 40),Z5748,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u103 Z2816 103)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4470,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1322,Z5220,Z1322,Z1322⟩,⟨(R u106 Z2175 106),Z6875,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R Z3183 u61 61)⟩,⟨⟨Z560,Z4749,Z560,Z560⟩,⟨Z1424,(R Z5385 u102 102),Z1424,Z1424⟩,⟨(R u45 Z2331 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z931,Z4960,Z931,Z931⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5599 u102 102),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2617 113),Z7736,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z261,Z4235,Z261,Z261⟩,⟨Z1105,Z5123,Z1105,Z1105⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z471,Z4546,Z471,Z471⟩,⟨Z1353,Z5254,Z1353,Z1353⟩,⟨Z2209,(R (R Z6976 u24 24) u88 88),Z2209,Z2209⟩,Z3319⟩,⟨⟨(R Z586 u16 16),Z4785,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1450,Z5421,Z1450,Z1450⟩,⟨(R u109 Z2409 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4048 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z979,Z4997,Z979,Z979⟩,⟨(R u106 Z1752 106),(R (R Z5652 u63 63) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z2675 u124 124)⟩,⟨⟨(R Z297 u102 102),(R Z4334 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1145 u88 88),Z5152,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6749 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u106 Z2989 106)⟩,⟨⟨Z502,(R Z4602 u102 102),Z502,Z502⟩,⟨Z1383,Z5299,Z1383,Z1383⟩,⟨Z2242,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2242,Z2242⟩,Z3412⟩,⟨⟨Z615,Z4820,Z615,Z615⟩,⟨(R u93 Z1484 93),Z5459,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z767,(R Z4871 u102 102),Z767,Z767⟩,⟨(R u93 Z1529 93),(R Z5512 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2532 49),(R (R Z7567 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z176,Z4104,Z176,Z176⟩,⟨Z1017,Z5068,Z1017,Z1017⟩,⟨(R u40 Z1823 40),Z5713,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2769⟩,⟨⟨Z343,(R (R Z4420 u63 63) u127 127),Z343,Z343⟩,⟨(R u29 Z1266 29),(R Z5199 u102 102),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6825 u24 24) u88 88),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u60 Z3068 60)⟩,⟨⟨Z545,(R (R Z4708 u63 63) u127 127),Z545,Z545⟩,⟨Z1412,(R (R Z5351 u63 63) u127 127),Z1412,Z1412⟩,⟨(R Z2293 u124 124),(R (R Z7341 u24 24) u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z904,(R (R Z4920 u63 63) u127 127),Z904,Z904⟩,⟨(R u93 Z1581 93),(R Z5555 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2588 49),(R (R Z7650 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z192,(R Z4154 u102 102),Z192,Z192⟩,⟨(R u29 Z1044 29),Z5098,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,(R Z5757 u102 102),Z1853,Z1853⟩,(R u103 Z2823 103)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4496,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1330,Z5230,Z1330,Z1330⟩,⟨(R u106 Z2180 106),(R (R Z6932 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z3209 u125 125)⟩,⟨⟨Z564,Z4756,Z564,Z564⟩,⟨(R u60 Z1428 60),Z5403,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2338 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4012,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R (R Z4965 u63 63) u127 127),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5612,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2645 60),Z7784,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z265,(R (R Z4252 u63 63) u127 127),Z265,Z265⟩,⟨(R Z1118 u24 24),(R Z5129 u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u40 Z1936 40),(R (R Z5859 u63 63) u127 127),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u113 Z2928 113)⟩,⟨⟨Z486,(R (R Z4552 u63 63) u127 127),Z486,Z486⟩,⟨Z1357,Z5264,Z1357,Z1357⟩,⟨Z2219,Z6998,Z2219,Z2219⟩,Z3325⟩,⟨⟨Z593,(R (R Z4798 u63 63) u127 127),Z593,Z593⟩,⟨(R Z1461 u124 124),Z5431,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2421 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z984,Z5015,Z984,Z984⟩,⟨Z1765,(R (R Z5662 u63 63) u127 127),Z1765,Z1765⟩,(R Z2680 u124 124)⟩,⟨⟨Z308,Z4352,Z308,Z308⟩,⟨Z1160,(R Z5160 u102 102),Z1160,Z1160⟩,⟨(R u103 Z2029 103),(R (R Z6780 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z2994 u124 124)⟩,⟨⟨Z506,(R Z4613 u102 102),Z506,Z506⟩,⟨Z1389,Z5305,Z1389,Z1389⟩,⟨Z2251,(R (R Z7196 u16 16) u80 80),Z2251,Z2251⟩,Z3424⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4827,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),(R Z5464 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z4893 u63 63) u127 127),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1533 93),Z5521,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),Z7586,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z180,(R (R Z4118 u63 63) u127 127),Z180,Z180⟩,⟨Z1025,Z5076,Z1025,Z1025⟩,⟨Z1828,(R Z5721 u102 102),Z1828,Z1828⟩,Z2778⟩,⟨⟨Z347,Z4446,Z347,Z347⟩,⟨(R u93 Z1287 93),(R (R Z5207 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z6843,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z550,(R (R Z4720 u63 63) u127 127),Z550,Z550⟩,⟨Z1416,Z5361,Z1416,Z1416⟩,⟨(R u109 Z2313 109),Z7378,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,Z4933,Z921,Z921⟩,⟨(R u93 Z1593 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2603 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4176,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),Z5104,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,(R (R Z5782 u63 63) u127 127),Z1864,Z1864⟩,Z2840⟩,⟨⟨(R u65 Z440 65),(R Z4520 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R Z5238 u102 102),Z1342,Z1342⟩,⟨(R u106 Z2185 106),(R (R Z6936 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u128 Z3310 128)⟩,⟨⟨Z569,Z4763,Z569,Z569⟩,⟨(R u60 Z1432 60),Z5410,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2359 109),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4028,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z960,Z4979,Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5623 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2651⟩,⟨⟨Z281,Z4296,Z281,Z281⟩,⟨Z1127,(R Z5139 u102 102),Z1127,Z1127⟩,⟨Z1949,(R (R Z5868 u63 63) u127 127),Z1949,Z1949⟩,(R Z2942 u125 125)⟩,⟨⟨(R u106 Z492 106),Z4570,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1368,Z5273,Z1368,Z1368⟩,⟨Z2225,(R (R Z7071 u16 16) u80 80),Z2225,Z2225⟩,Z3337⟩,⟨⟨Z601,Z4803,Z601,Z601⟩,⟨(R Z1465 u124 124),Z5441,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u40 Z2446 40),(R (R Z7448 u16 16) u80 80),(R u40 Z2446 40),(R u40 Z2446 40)⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z4071,Z141,Z141⟩,⟨Z989,(R Z5027 u102 102),Z989,Z989⟩,⟨(R u103 Z1797 103),(R Z5675 u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2719 113)⟩,⟨⟨Z328,(R (R Z4367 u63 63) u127 127),Z328,Z328⟩,⟨Z1187,Z5179,Z1187,Z1187⟩,⟨(R u40 Z2044 40),(R (R Z6784 u16 16) u80 80),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z3041⟩,⟨⟨Z522,(R (R (R Z4618 u63 63) u102 102) u127 127),Z522,Z522⟩,⟨Z1393,(R (R Z5312 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u60 Z2261 60),Z7278,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3437⟩,⟨⟨(R Z696 u13 13),Z4838,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1501 29),(R Z5479 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),Z7494,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4900 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,(R (R Z5531 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u113 Z2556 113),(R (R Z7633 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z184,Z4126,Z184,Z184⟩,⟨Z1035,Z5084,Z1035,Z1035⟩,⟨Z1832,Z5741,Z1832,Z1832⟩,(R Z2784 u102 102)⟩,⟨⟨(R u40 Z366 40),Z4454,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1304,(R Z5213 u102 102),Z1304,Z1304⟩,⟨(R u106 Z2171 106),Z6864,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z556,Z4738,Z556,Z556⟩,⟨(R u60 Z1420 60),(R (R Z5372 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2319 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z4941,Z926,Z926⟩,⟨(R (R Z1628 u24 24) u64 64),Z5587,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2613 113),Z7692,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4188 u63 63) u127 127),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1091,Z5111,Z1091,Z1091⟩,⟨Z1868,(R Z5805 u102 102),Z1868,Z1868⟩,Z2867⟩,⟨⟨(R Z455 u77 77),Z4534,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1347,(R (R Z5246 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2189,(R (R Z6943 u16 16) u80 80),Z2189,Z2189⟩,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨Z579,Z4771,Z579,Z579⟩,⟨Z1442,(R (R Z5417 u63 63) u127 127),Z1442,Z1442⟩,⟨Z2382,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z2382,Z2382⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,Z4986,Z969,Z969⟩,⟨(R Z1734 u42 42),Z5645,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2666⟩,⟨⟨Z290,Z4317,Z290,Z290⟩,⟨Z1140,Z5146,Z1140,Z1140⟩,⟨(R u103 Z2021 103),Z6720,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2971 u42 42)⟩,⟨⟨(R u106 Z498 106),(R (R Z4586 u63 63) u127 127),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1375,(R Z5281 u102 102),Z1375,Z1375⟩,⟨Z2238,(R (R Z7112 u24 24) u88 88),Z2238,Z2238⟩,Z3359⟩,⟨⟨Z611,Z4813,Z611,Z611⟩,⟨(R u29 Z1473 29),Z5452,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7458 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3644⟩⟩,⟨⟨⟨Z161,Z4080,Z161,Z161⟩,⟨Z997,(R (R Z5046 u63 63) u127 127),Z997,Z997⟩,⟨(R u103 Z1809 103),Z5694,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2742⟩,⟨⟨Z332,Z4381,Z332,Z332⟩,⟨(R Z1195 u88 88),Z5185,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2048 40),(R (R Z6794 u24 24) u88 88),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z531,Z4676,Z531,Z531⟩,⟨Z1401,Z5323,Z1401,Z1401⟩,⟨(R u106 Z2272 106),(R (R Z7300 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3454⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4850 u102 102),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31674 ok31674)
