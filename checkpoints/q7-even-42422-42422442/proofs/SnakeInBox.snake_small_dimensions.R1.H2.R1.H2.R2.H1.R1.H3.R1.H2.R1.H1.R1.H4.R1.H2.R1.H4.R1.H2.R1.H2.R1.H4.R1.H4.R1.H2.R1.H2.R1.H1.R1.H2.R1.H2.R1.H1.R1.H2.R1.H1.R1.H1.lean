import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s29921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 57349) (lf 57349)) (node (lf 1286173) (lf 9298113870836938735660) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 8707754992490189996044) (lf 12953559213) (lf 12953559213)) (lf 1990885)) (node (node (lf 110510650499207) (lf 94567664025616) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964965) (lf 738675560167014408) (lf 59926403964965) (lf 59926403964965)) (node (lf 126458200129735) (lf 127554355527716) (lf 126458200129735) (lf 126458200129735)) (lf 13429788191944845590572)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (node (lf 97318524526737) (lf 11007123492) (lf 97318524526737) (lf 97318524526737)) (node (lf 794705) (lf 17181884534) (lf 794705) (lf 794705)) (lf 14020088513050675347516)) (node (node (lf 6641530511650192507012) (lf 100066161770526) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 1099009161364930670) (lf 101717107859607) (lf 101717107859607)) (lf 6510256153) (lf 3195173))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 7084369478396991160372) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 135249460641806) (lf 4228243487) (lf 4228243487)) (lf 16443580645)) (node (node (lf 11476770955) (lf 7822320286348798918672) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884133) (lf 747682759690207244) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436416069) (lf 114361021104176) (lf 5436416069) (lf 5436416069)) (lf 111830139851395719213236274)) (node (node (lf 114908697059469) (lf 117658213859356) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308953267) (lf 747687708499165220) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 7674728341350577111096) (lf 16309199059) (lf 16309199059)) (lf 140753999085758)) (node (node (lf 118207768879251) (lf 98967723868206) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 127552476479496) (lf 3825655861) (lf 3825655861)) (lf 1826971) (lf 3178801))) (node (node (node (lf 1105927) (lf 5829855753602429288464) (lf 1105927) (lf 1105927)) (node (lf 10773348927599370608644) (lf 105565330604086) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1441187619047669808) (lf 129752305074196) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7449927719)) (node (node (lf 95117487743115) (lf 86871619387416) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 792718756098211854) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 114362363281476) (lf 128107132035269) (lf 128107132035269)) (lf 139104664461525)) (node (node (lf 5570207763) (lf 7822284264148849655836) (lf 5570207763) (lf 5570207763)) (node (lf 134702322573477) (lf 1098969578946330662) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330671253) (lf 9002902928456405270596) (lf 121510330671253) (lf 121510330671253)) (lf 3514795)) (node (node (lf 7896026205551489900690) (lf 109964048269376) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105565532897432) (lf 8707745983091911983112) (lf 105565532897432) (lf 105565532897432)) (lf 15101305045) (lf 3408193))) (node (node (node (lf 13355835527) (lf 6715326490739862650896) (lf 13355835527) (lf 13355835527)) (node (lf 100067236438150) (lf 138551887888456) (lf 100067236438150) (lf 100067236438150)) (node (lf 6778691653) (lf 114359276273686) (lf 6778691653) (lf 6778691653)) (lf 128108541542600)) (node (node (lf 3154239499) (lf 94568200896536) (lf 3154239499) (lf 3154239499)) (node (lf 131403384938639) (lf 891797948303196180) (lf 131403384938639) (lf 131403384938639)) (node (lf 1495254456089575492) (lf 130855843250256) (lf 1495254456089575492) (lf 1495254456089575492)) (lf 16577781943)) (node (node (lf 86321931657363) (lf 1294366) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 936856485035114564) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 1153056760107286632) (lf 135804116164759) (lf 135804116164759)) (lf 3277077)) (node (node (lf 101715094462601) (lf 9297942734051098345516) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 101164465455116) (lf 1466539) (lf 1466539)) (lf 1827031) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 85837127663780156267462668) (lf 98967723868206) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 81373390077966) (lf 12685058205) (lf 12685058205)) (lf 133056612319460)) (node (node (lf 110511187370117) (lf 95667175669776) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416781) (lf 891797947497889800) (lf 59926672416781) (lf 59926672416781)) (node (lf 126458200121478) (lf 17181212708) (lf 126458200121478) (lf 126458200121478)) (lf 1135037413930598572)) (node (node (lf 26939175854089) (lf 6346391615862070296604) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318457409680) (lf 13154607172) (lf 97318457409680) (lf 97318457409680)) (node (lf 5436416017) (lf 8560226090190170095654) (lf 5436416017) (lf 5436416017)) (lf 141304224719085)) (node (node (lf 7822230220957683957892) (lf 9298023791147809767454) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418967) (lf 140753864188020) (lf 135801968418967) (lf 135801968418967)) (lf 794649) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 105014031999119) (lf 105565196386356) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581247) (lf 7674674275065304383502) (lf 1581247) (lf 1581247)) (lf 15906676933)) (node (node (lf 13624500363) (lf 117657408552976) (lf 13624500363) (lf 13624500363)) (node (lf 8707655931444491223180) (lf 891797947766325260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899512329) (lf 134152230699056) (lf 4899512329) (lf 4899512329)) (lf 16577880275)) (node (node (lf 97316510998665) (lf 7895981168451274506268) (lf 97316510998665) (lf 97316510998665)) (node (lf 29140480991253) (lf 891802896575283236) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089988771796639890) (lf 8560181064089500958776) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 17249050849)) (node (node (lf 100615582834823) (lf 117659421818926) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542169) (lf 135249057988616) (lf 35737953542169) (lf 35737953542169)) (lf 999920077649821850) (lf 3391797))) (node (node (node (lf 4764803079) (lf 7822104113566684741648) (lf 4764803079) (lf 4764803079)) (node (lf 98967590576260) (lf 138550679928886) (lf 98967590576260) (lf 98967590576260)) (node (lf 106115557171377) (lf 1153018271562596372) (lf 106115557171377) (lf 106115557171377)) (lf 16040927463)) (node (node (lf 95118293082253) (lf 9297870665461944008728) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524510351) (lf 1044920335231418382) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044949476249747652) (lf 134153572876356) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1135041812513980628)) (node (node (lf 14161191059) (lf 109961632350236) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 891809493645049904) (lf 101716973625493) (lf 101716973625493)) (node (lf 990909030104334484) (lf 1153035866970128452) (lf 990909030104334484) (lf 990909030104334484)) (lf 3227913)) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (node (lf 1007677) (lf 8707754990291166740488) (lf 1007677) (lf 1007677)) (lf 14832803997) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 9297870661063897497616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981531652230) (lf 138552693194836) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907571875973) (lf 135249997512726) (lf 125907571875973) (lf 125907571875973)) (lf 15638233288)) (node (node (lf 96216999387275) (lf 9297942723055982067736) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 1107970730417373204) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449747527) (lf 129757942218856) (lf 7449747527) (lf 7449747527)) (lf 974965)) (node (node (lf 117108525670547) (lf 94568603549726) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 1107993270875504708) (lf 34638307581975) (lf 34638307581975)) (lf 999917328870719638) (lf 3375389)) (node (node (lf 101165338640532) (lf 98967589650476) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548349) (lf 127552744914956) (lf 1548349) (lf 1548349)) (lf 1585320401457348688) (lf 3490125)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 990878240020267148) (lf 7822284274044454305838) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091037) (lf 101164599672846) (lf 16980091037) (lf 16980091037)) (lf 7047258181)) (node (node (lf 900799099506311300) (lf 7822230214356251344912) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238057828838834188) (lf 1098963530357309448) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259987013) (lf 114360350015526) (lf 57729259987013) (lf 57729259987013)) (lf 138554371768492)) (node (node (lf 44531361882121) (lf 86871887822876) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 13959651408) (lf 1466419) (lf 1466419)) (node (lf 123159329702032) (lf 8560181059691454447664) (lf 123159329702032) (lf 123159329702032)) (lf 1153060609204125884)) (node (node (lf 47830836387863) (lf 117658348077086) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 78074452492296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761883) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 999903581552459926) (lf 8265096207105371308084) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 90169885884436) (lf 12819226783) (lf 12819226783)) (lf 15369543845)) (node (node (lf 24740957921293) (lf 5829873772398985314328) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 1098963530625744908) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 108863999754296) (lf 57729796874249) (lf 57729796874249)) (lf 2007157)) (node (node (lf 792713258540826760) (lf 95667980976156) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987297813) (lf 1107975678689460260) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 9076734934150581715000) (lf 46734814781461) (lf 46734814781461)) (lf 141304157438144)) (node (node (lf 118208171532435) (lf 109963242962996) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 7305703361494888349704) (lf 106115288719541) (lf 106115288719541)) (lf 8389402717) (lf 3424567))) (node (node (node (lf 4764917767) (lf 6346382602065745772560) (lf 4764917767) (lf 4764917767)) (node (lf 1026919682631049348) (lf 116561118134336) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 869299194305118384) (lf 8707800032884510294036) (lf 869299194305118384) (lf 869299194305118384)) (lf 16577847527)) (node (node (lf 774698310208405636) (lf 105563317338136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221927) (lf 140747891392526) (lf 131403519221927) (lf 131403519221927)) (node (lf 1044949476249747592) (lf 127556637229126) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 9298262528114529304756)) (node (node (lf 7748434236364146507923) (lf 123155772080156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1098975076504469552) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653250196) (lf 8560226107782356140102) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3457291)) (node (node (lf 1677910025) (lf 1736788) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558540946620442) (lf 8707908112678497615880) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 794719) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 105562780467216) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234443) (lf 85221681618958) (lf 11611234443) (lf 11611234443)) (node (lf 125357748953220) (lf 9076626829067826954262) (lf 125357748953220) (lf 125357748953220)) (lf 15906726059)) (node (node (lf 96217938911371) (lf 9297969744653746339864) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416622125) (lf 792718756635082774) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375923727) (lf 17181769832) (lf 6375923727) (lf 6375923727)) (lf 958569)) (node (node (lf 117108525703317) (lf 9297942726354516951070) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104703966975552176150) (lf 1071965573368102982) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 9076798001593970114710) (lf 3490077)) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 135249326424076) (lf 8389140541) (lf 8389140541)) (lf 123709958095056) (lf 3539279)))) (node (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 1302559) (lf 116559910174766) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 127552879132686) (lf 4362592303) (lf 4362592303)) (lf 7852564549)) (node (node (lf 1138699) (lf 7822239221555506102288) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 698139315498287116) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 135251071254566) (lf 44535120453641) (lf 44535120453641)) (lf 131407344877742)) (node (node (lf 10035389090457605750796) (lf 98966515908636) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12282405043) (lf 16509747227) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 9003074054247129382960) (lf 5839167571) (lf 5839167571)) (lf 17249001663)) (node (node (lf 47832447049751) (lf 95669054717996) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 101164197019656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810635) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 1315079681447600132) (lf 123157382692916) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 11806208975238779568176) (lf 107762072190996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7986815079)) (node (node (lf 1946263557) (lf 6715317487938654404632) (lf 1946263557) (lf 1946263557)) (node (lf 61026184060943) (lf 698140415144149006) (lf 61026184060943) (lf 61026184060943)) (node (lf 110514274869385) (lf 134152767569976) (lf 110514274869385) (lf 110514274869385)) (lf 7852433461)) (node (node (lf 936845489248256136) (lf 7084369465202851627036) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101716973740197) (lf 891803996086911014) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 9076897063737167347768) (lf 64327135043605) (lf 64327135043605)) (lf 3219847)) (node (node (lf 118209782210711) (lf 105565330604086) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992472) (lf 9076626821371245559816) (lf 864792845495992472) (lf 864792845495992472)) (lf 6241820701) (lf 3506491))) (node (node (node (lf 11208302727) (lf 9297861653864642740240) (lf 11208302727) (lf 11208302727)) (node (lf 1324114369164140550) (lf 138551351017536) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1153027620231119024) (lf 96767089967126) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16577781927)) (node (node (lf 1171471) (lf 6420241640352802766872) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 747682760227078164) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315529797) (lf 135253218738246) (lf 7315529797) (lf 7315529797)) (lf 13798700558169410289718)) (node (node (lf 46732801155093) (lf 100066161770526) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 1071957876786708536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7986667543) (lf 8707908146763358076998) (lf 7986667543) (lf 7986667543)) (lf 3408145)) (node (node (lf 3825410069) (lf 2064508) (lf 3825410069) (lf 3825410069)) (node (lf 1548443) (lf 7674512144379207122956) (lf 1548443) (lf 1548443)) (lf 778271) (lf 3162439))) (node (node (node (lf 9740205143286557491204) (lf 1179664) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15771984011) (lf 698134917183275016) (lf 15771984011) (lf 15771984011)) (node (lf 12027736550504451858438) (lf 9076734915458884042774) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1071986469458493610)) (node (node (lf 783705509597364358) (lf 7822284261949826400280) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1369129474381430828) (lf 1044920335768289302) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12322920488879407022094) (lf 17181802604) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 1024123)) (node (node (lf 99516339626117) (lf 7896017198347805163550) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669491) (lf 1044949473161969744) (lf 135802102669491) (lf 135802102669491)) (lf 712777) (lf 3440927)) (node (node (lf 1286299) (lf 109962706092076) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 8707655913298387664908) (lf 4094009373) (lf 4094009373)) (lf 843877) (lf 3277145))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 10478164980977407000588) (lf 117659287601196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 9003056020057410568204) (lf 12953559197) (lf 12953559197)) (lf 1925351)) (node (node (lf 110511187370119) (lf 9297933711458680799248) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538393350181) (lf 747682759421771784) (lf 33538393350181) (lf 33538393350181)) (node (lf 117661167575174) (lf 129753378816036) (lf 117661167575174) (lf 117661167575174)) (lf 139104127639725)) (node (node (lf 9346855575561) (lf 123155503644696) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751783057) (lf 11141341222) (lf 106114751783057) (lf 106114751783057)) (node (lf 663569) (lf 7305703376888051138596) (lf 663569) (lf 663569)) (lf 14020088513050675216444)) (node (node (lf 7822122132367603810436) (lf 7379562407478526738462) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 1108016360619688046) (lf 135802102669479) (lf 135802102669479)) (lf 696393) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3539315) (lf 2483134469) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 100067638165556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 17181032462) (lf 12953575607) (lf 12953575607)) (lf 15638241477)) (node (node (lf 13624254603) (lf 7896107262643771342864) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 792718755963994124) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874309) (lf 127555160834096) (lf 57729796874309) (lf 57729796874309)) (lf 16577896691)) (node (node (lf 97316511015049) (lf 1277980) (lf 97316511015049) (lf 97316511015049)) (node (lf 1089971177462849682) (lf 792723704772952100) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14295916691) (lf 9002893914660080746552) (lf 14295916691) (lf 14295916691)) (lf 140753998954686)) (node (node (lf 87421443301511) (lf 105564793733166) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 129751499767816) (lf 35737953558553) (lf 35737953558553)) (lf 1728715) (lf 3211569))) (node (node (node (lf 1006706695) (lf 83572547584016) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 8265042165009354391606) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187618913452080) (lf 134150351650836) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7986798663)) (node (node (lf 95118293049483) (lf 7084261376612771282968) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943850287122169894) (lf 882790748645785614) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455598217) (lf 127556503011396) (lf 114912455598217) (lf 114912455598217)) (lf 139104664461493)) (node (node (lf 82814444134824463330082835) (lf 7896071240443822080028) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573461) (lf 1107976778201088038) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206549) (lf 1153030369411907652) (lf 134705007206549) (lf 134705007206549)) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 116561118134336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532881048) (lf 1153029265873731592) (lf 105565532881048) (lf 105565532881048)) (lf 16980386013) (lf 3440961))) (node (node (node (lf 11208417415) (lf 7084261372214724771856) (lf 11208417415) (lf 11208417415)) (node (lf 126456052433063) (lf 117661971955796) (lf 126456052433063) (lf 126456052433063)) (node (lf 11953940565910847266820) (lf 127553416003606) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15638249700)) (node (node (lf 3154370575) (lf 9297933715856727310360) (lf 3154370575) (lf 3154370575)) (node (lf 7010555477762724118670) (lf 936833944576983060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1495245659191148556) (lf 134154378182736) (lf 1495245659191148556) (lf 1495245659191148556)) (lf 16577650871)) (node (node (lf 99516071190675) (lf 6641602572536254922782) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930791) (lf 1044942876092203076) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068487) (lf 1153056760912593012) (lf 135804653068487) (lf 135804653068487)) (lf 3326229)) (node (node (lf 101715094446217) (lf 7084360466799689891884) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 107761535320076) (lf 1466523) (lf 1466523)) (lf 14967038111) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 103914386137229) (lf 7896026214343152943150) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091061) (lf 82472901722126) (lf 16980091061) (lf 16980091061)) (lf 1876069)) (node (node (lf 110511187435657) (lf 9297942718657935556624) (lf 110511187435657) (lf 110511187435657)) (node (lf 59927477723173) (lf 936833943771676680) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 96768163708966) (lf 1646665) (lf 1646665)) (lf 130307833233580)) (node (node (lf 44531361898505) (lf 6641539521041959993372) (lf 44531361898505) (lf 44531361898505)) (node (lf 864788446912544912) (lf 13288824902) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223377) (lf 9076734924254977064998) (lf 6510223377) (lf 6510223377)) (lf 141304224653533)) (node (node (lf 7822230220957885309060) (lf 109961766567966) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802505322663) (lf 140753998405750) (lf 135802505322663) (lf 135802505322663)) (lf 598041) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 122606218043535) (lf 9298023803242437673012) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292335) (lf 8560172033800502018062) (lf 12819292335) (lf 12819292335)) (lf 15906676901)) (node (node (lf 7453250302387237781643) (lf 123154966773776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 936833944040112140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 135251742343216) (lf 57729259970569) (lf 57729259970569)) (lf 16577880243)) (node (node (lf 114908697043081) (lf 94568469331996) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538930286629) (lf 1044925283906158628) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 9076689898154307928120) (lf 1744981) (lf 1744981)) (lf 17249050817)) (node (node (lf 118207768879239) (lf 1425454) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543157) (lf 17180983304) (lf 4362543157) (lf 4362543157)) (lf 1810525) (lf 3424565))) (node (node (node (lf 1543626759) (lf 83572547584016) (lf 1543626759) (lf 1543626759)) (node (lf 125356406571173) (lf 7822320312737077985344) (lf 125356406571173) (lf 125356406571173)) (node (lf 141300197728441) (lf 7231952420594004721684) (lf 141300197728441) (lf 141300197728441)) (lf 16577798375)) (node (node (lf 95118293049477) (lf 95667712540696) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221931) (lf 1071941932995690510) (lf 131403519221931) (lf 131403519221931)) (node (lf 936859236700815496) (lf 135253084520516) (lf 936859236700815496) (lf 936859236700815496)) (lf 1135041812513980596)) (node (node (lf 12013723795) (lf 116558702215196) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 936845489918836784) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364884) (lf 8707908145663846449220) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260681)) (node (node (lf 13745439023113) (lf 117661166649416) (lf 13745439023113) (lf 13745439023113)) (node (lf 516147) (lf 1153030365385375752) (lf 516147) (lf 516147)) (lf 16980353181) (lf 3547567))) (node (node (node (lf 1122313) (lf 94567664025616) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 123159664394326) (lf 1400875) (lf 1400875)) (node (lf 125908377182341) (lf 17181098006) (lf 125908377182341) (lf 125908377182341)) (lf 7449976939)) (node (node (lf 87420906365063) (lf 6715425574329711493144) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715618958) (lf 10403102742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436399631) (lf 130857453863016) (lf 5436399631) (lf 5436399631)) (lf 974953)) (node (node (lf 117110136283283) (lf 9297933719155262193694) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 140750642962500) (lf 65424633159703) (lf 65424633159703)) (lf 1108007568553951382) (lf 3391773)) (node (node (lf 828746454143238280) (lf 9297969755648862617644) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 129751768203276) (lf 4362575925) (lf 4362575925)) (lf 141302345490641) (lf 3539277)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 990895282651873428) (lf 105564793733166) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808193998979228) (lf 107761669537806) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7047258149)) (node (node (lf 900803497552822404) (lf 98965710602256) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292645) (lf 1107970729612066824) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 127554489745446) (lf 40136939708425) (lf 40136939708425)) (lf 1957999)) (node (node (lf 44533509398541) (lf 9297870667660967264284) (lf 44533509398541) (lf 44533509398541)) (node (lf 3691421747) (lf 15570526312) (lf 3691421747) (lf 3691421747)) (node (lf 14027391120) (lf 8707755012281399296048) (lf 14027391120) (lf 14027391120)) (lf 1153060608667254972)) (node (node (lf 47832447000599) (lf 123155906297886) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 81372987424776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12765696389844770111514) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 999903581552459918) (lf 116560312827956) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564847) (lf 91269397528596) (lf 1564847) (lf 1564847)) (lf 9003074085041038983332)) (node (node (lf 1946296333) (lf 6346382606463792283672) (lf 1946296333) (lf 1946296333)) (node (lf 26941189349415) (lf 1107970729880502284) (lf 26941189349415) (lf 26941189349415)) (node (lf 7047028745) (lf 114361557975096) (lf 7047028745) (lf 7047028745)) (lf 8389566579)) (node (node (lf 936828446616682632) (lf 9297942725255005323292) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93089501971846011145191444) (lf 140748495478820) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7852433477) (lf 9003056044246666379320) (lf 7852433477) (lf 7852433477)) (lf 3162371)) (node (node (lf 118209782145171) (lf 116560312827956) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 8560081958509419560968) (lf 101717107974297) (lf 101717107974297)) (lf 6510321693) (lf 3359035))) (node (node (node (lf 4765048839) (lf 7084252365015470014480) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 9298113881832055013440) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 1153055654958497812) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16040911047)) (node (node (lf 774704907479523466) (lf 109961363914776) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 105015240155279) (lf 698140415546802196) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044949476249731208) (lf 129755660517446) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1135041811574325428)) (node (node (lf 1220629) (lf 138548935098396) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 882806692436803640) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 9002947965552190685254) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 3825410071) (lf 138552693194836) (lf 3825410071) (lf 3825410071)) (node (lf 1564861) (lf 1153049057083326472) (lf 1564861) (lf 1564861)) (lf 6510338079) (lf 3260741))) (node (node (node (lf 9739988966106397196292) (lf 109960827043856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15772000427) (lf 96767426125872) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276696404100) (lf 7674737329858134196246) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16040943819)) (node (node (lf 96217938911367) (lf 7084369463003828371480) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365777) (lf 882790749182656534) (lf 26941189365777) (lf 26941189365777)) (node (lf 7449665551) (lf 130857722298476) (lf 7449665551) (lf 7449665551)) (lf 7852597305)) (node (node (lf 99516071190661) (lf 6715425577628246376478) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 1098987171132375110) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 712789) (lf 3522845)) (node (node (lf 237595) (lf 9297978762848117375020) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 17181016076) (lf 4094074925) (lf 4094074925)) (lf 140752589668572) (lf 3195219)))) (node (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 34636696838159) (lf 117659421818926) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362592287) (lf 129751902421006) (lf 4362592287) (lf 4362592287)) (lf 7852564517)) (node (node (lf 1006739467) (lf 7822284257551779889168) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 698140415009931276) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028807) (lf 101166881374256) (lf 7047028807) (lf 7047028807)) (lf 1990771)) (node (node (lf 10035389090457605734408) (lf 105563585773596) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12148170899) (lf 16510050422) (lf 12148170899) (lf 12148170899)) (node (lf 5704933395) (lf 1153051258790969392) (lf 5704933395) (lf 5704933395)) (lf 17248936127)) (node (node (lf 84023517546404981246148614) (lf 98967589650476) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 107761266884616) (lf 1515577) (lf 1515577)) (lf 1810587) (lf 3506477))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 1315106070263595045) (lf 9298167918430513791028) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 11806208975238779568176) (lf 108861583835156) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7047274567)) (node (node (lf 3020136461) (lf 7084252369413516525592) (lf 3020136461) (lf 3020136461)) (node (lf 25841409253391) (lf 10403037198) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035271) (lf 135252279214136) (lf 128107132035271) (lf 128107132035271)) (lf 68727329169461)) (node (node (lf 936845489248239752) (lf 7822239228152575868956) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973740181) (lf 936839992360697894) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319301) (lf 7674737355146901635140) (lf 134704470319301) (lf 134704470319301)) (lf 3260675)) (node (node (lf 118209782145159) (lf 109963377180726) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897460) (lf 7305793433487435923464) (lf 105565532897460) (lf 105565532897460)) (lf 1024093) (lf 3522875))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (node (lf 10847144912193109417990) (lf 116561655005256) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1153027620096901296) (lf 101165136543766) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15503777959)) (node (node (lf 25840603766799) (lf 6641602569237720039448) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971431) (lf 792718756500865044) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436383245) (lf 17181491270) (lf 5436383245) (lf 5436383245)) (lf 16577880279)) (node (node (lf 46732801187861) (lf 105563719991326) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 1098979474550980664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 9076843033735778336848) (lf 65426780905495) (lf 65426780905495)) (lf 3457297)) (node (node (lf 3825410057) (lf 6715398563727063498796) (lf 3825410057) (lf 3825410057)) (node (lf 1564851) (lf 82472767504396) (lf 1564851) (lf 1564851)) (lf 15101321431) (lf 3211591))) (node (node (node (lf 9740205143287027277830) (lf 6641602564839673528336) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1053937981860438154) (lf 698136016694919176) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 127008023060679) (lf 96768029491236) (lf 127008023060679) (lf 127008023060679)) (lf 1941613)) (node (node (lf 783713206245908618) (lf 105563317338136) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1369121227842879504) (lf 1071941933532561430) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1504262754990080014) (lf 135255903092846) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 1007731)) (node (node (lf 117108525670533) (lf 98966650126366) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 1071971070926241872) (lf 105015777091751) (lf 105015777091751)) (lf 712729) (lf 3473695)) (node (node (lf 1302683) (lf 9298059827641410191404) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 8560117989505461846028) (lf 8389107757) (lf 8389107757)) (lf 1594336947366314084) (lf 3359067))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 10478164998020038606868) (lf 9298122878036193493036) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980123837) (lf 1153049057351761932) (lf 16980123837) (lf 16980123837)) (lf 1990887)) (node (node (lf 84122371432581) (lf 7379481334988652527632) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 828747552714588168) (lf 26941055082509) (lf 26941055082509)) (node (lf 126457260597382) (lf 130852890460196) (lf 126457260597382) (lf 126457260597382)) (lf 139104127590573)) (node (node (lf 26939175854093) (lf 138548666662936) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751766673) (lf 11812429872) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223377) (lf 8707755005684329529380) (lf 6510223377) (lf 6510223377)) (lf 14020088513050138345532)) (node (node (lf 7822230220957885309074) (lf 7822284265248361283614) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669463) (lf 140753461534830) (lf 135802102669463) (lf 135802102669463)) (lf 696345) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 10551960982613777399822) (lf 7822284277342989189172) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 8707655914397899292686) (lf 12953575599) (lf 12953575599)) (lf 15638241445)) (node (node (lf 11476787339) (lf 116557896908816) (lf 11476787339) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 828747552983023628) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120437257) (lf 129754184122416) (lf 44535120437257) (lf 44535120437257)) (lf 16443662547)) (node (node (lf 114908697059465) (lf 138548935098396) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 828752501791981604) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 9076680890955053170744) (lf 16309215443) (lf 16309215443)) (lf 140753462083774)) (node (node (lf 100615985504407) (lf 109962840309806) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543159) (lf 130851011411976) (lf 4362543159) (lf 4362543159)) (lf 1728667) (lf 3244337))) (node (node (node (lf 1543577607) (lf 6346364587667236257808) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 116560447045686) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691389105) (lf 135249863294996) (lf 106115691389105) (lf 106115691389105)) (lf 7986798631)) (node (node (lf 86321394720901) (lf 7895918115857467949080) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 891797947900542990) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595131529) (lf 129755526299716) (lf 128106595131529) (lf 128106595131529)) (lf 139104664330421)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 140748629696550) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 8560226106682844512324) (lf 134704470204565) (lf 134704470204565)) (lf 3178761)) (node (node (lf 7896026205551489900678) (lf 117660629778496) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516157) (lf 7674737322161552801800) (lf 516157) (lf 516157)) (lf 15101304989) (lf 3473729))) (node (node (node (lf 13355901063) (lf 7822131135164449013776) (lf 13355901063) (lf 13355901063)) (node (lf 126455515504774) (lf 123159530176596) (lf 126455515504774) (lf 126455515504774)) (node (lf 125908377215173) (lf 129752439291926) (lf 125908377215173) (lf 125908377215173)) (lf 128108541542600)) (node (node (lf 81604190059559036492267526) (lf 7895990173451506008088) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715651750) (lf 1044920335634071572) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1495254456089575436) (lf 135253889826896) (lf 1495254456089575436) (lf 1495254456089575436)) (lf 135805189939383)) (node (node (lf 117108257235091) (lf 7084324430306089467934) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 1071964473856475204) (lf 31339772698647) (lf 31339772698647)) (lf 135804116066455) (lf 3162391)) (node (node (lf 828746454143238280) (lf 7822230229749414133804) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 108861046964236) (lf 1400987) (lf 1400987)) (lf 1826975) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 121506572181645) (lf 100067235512366) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 91268994875406) (lf 12684992669) (lf 12684992669)) (lf 7315726437)) (node (node (lf 684626317392527492) (lf 6715425569931664982032) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403915789) (lf 1044920334828765192) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 101166210285606) (lf 44535120453701) (lf 44535120453701)) (lf 138554371817644)) (node (node (lf 44533509398543) (lf 7084261378811794538524) (lf 44533509398543) (lf 44533509398543)) (node (lf 105564995960976) (lf 13959299099) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085524113) (lf 9002839867066505691184) (lf 123709085524113) (lf 123709085524113)) (lf 1153060609204256988)) (node (node (lf 1237015) (lf 116558836432926) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 76974940848136) (lf 135801968320663) (lf 135801968320663)) (lf 12691792315561036808216) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 855771350710796430) (lf 7822320306140008218676) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 9002947934765865107470) (lf 12819292319) (lf 12819292319)) (lf 16443547845)) (node (node (lf 1155085) (lf 9298167898639304491024) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1044920335097200652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047094345) (lf 17181311024) (lf 7047094345) (lf 7047094345)) (lf 16309182643)) (node (node (lf 114910844559501) (lf 9297933718055750565916) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638464533) (lf 1071946881670430756) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933445) (lf 8560226100085774745656) (lf 5704933445) (lf 5704933445)) (lf 17248821441)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 6789140484234552836104) (lf 3825639449) (lf 3825639449)) (lf 6510321749) (lf 3359031))) (node (node (node (lf 2617368583) (lf 5829873768000938803216) (lf 2617368583) (lf 2617368583)) (node (lf 125355869642884) (lf 109964048269376) (lf 125355869642884) (lf 125355869642884)) (node (lf 141300197728433) (lf 7305739396888977145876) (lf 141300197728433) (lf 141300197728433)) (lf 15638257863)) (node (node (lf 6346382602072256233604) (lf 98966247473176) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015240155303) (lf 1098963530759962638) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560226109437932765320) (lf 17181474884) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1135041812513849524)) (node (node (lf 14161207443) (lf 9298113862040845713436) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 1044931880975925296) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098995421161226388) (lf 1153049061109858372) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449)) (node (node (lf 1677910037) (lf 1638472) (lf 1677910037) (lf 1677910037)) (node (lf 516139) (lf 8560226073697495678984) (lf 516139) (lf 516139)) (lf 1135030266232471708) (lf 3178821))) (node (node (node (lf 13745036271623) (lf 95667175669776) (lf 13745036271623) (lf 13745036271623)) (node (lf 3154485291) (lf 138552827412566) (lf 3154485291) (lf 3154485291)) (node (lf 125358554284229) (lf 7674638250666331865110) (lf 125358554284229) (lf 125358554284229)) (lf 16040960235)) (node (node (lf 96216999387271) (lf 7084360455804573614104) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 738675561106538518) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747471) (lf 134155988795496) (lf 7449747471) (lf 7449747471)) (lf 7986815033)) (node (node (lf 86321931657349) (lf 7822203200455068467230) (lf 86321931657349) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 936857584546742342) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1108003719927611542) (lf 3440925)) (node (node (lf 101165338640520) (lf 7084369473998944649260) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575917) (lf 130851279847436) (lf 4362575917) (lf 4362575917)) (lf 141302345474257) (lf 3359055)))) (node (node (node (node (lf 80273610948740) (lf 3211625) (lf 80273610948740) (lf 80273610948740)) (node (lf 990895282651873420) (lf 109962840309806) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 108861181181966) (lf 1564735) (lf 1564735)) (lf 7315693637)) (node (node (lf 900803498022609030) (lf 9297969740255699828752) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130304007577771) (lf 140747891343368) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436416071) (lf 129753513033766) (lf 5436416071) (lf 5436416071)) (lf 16040943791)) (node (node (lf 44533509398537) (lf 94568469331996) (lf 44533509398537) (lf 44533509398537)) (node (lf 3691405331) (lf 15838961772) (lf 3691405331) (lf 3691405331)) (node (lf 15034097808) (lf 8707800048277673082928) (lf 15034097808) (lf 15034097808)) (lf 1139544861982818492)) (node (node (lf 30238650327059) (lf 9298167906335885885470) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 82472499068936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827037) (lf 3375405))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 8191210140077751713934) (lf 9298113875234985246772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564831) (lf 96766955749396) (lf 1564831) (lf 1564831)) (lf 1892455)) (node (node (lf 3020038157) (lf 6420169582758764707864) (lf 3020038157) (lf 3020038157)) (node (lf 26941189316623) (lf 140747891376140) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 127555697705016) (lf 114912455614661) (lf 114912455614661)) (lf 8389566549)) (node (node (lf 7674638247921714299016) (lf 98966515908636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93091568025198314593337380) (lf 792724804284579878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704818709) (lf 9076843020541638803512) (lf 5704818709) (lf 5704818709)) (lf 3187075)) (node (node (lf 100615985488007) (lf 1474612) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 7231952413996934955016) (lf 106115288719513) (lf 106115288719513)) (lf 761941) (lf 3391803))) (node (node (node (lf 9597689991) (lf 7822122127965194256400) (lf 9597689991) (lf 9597689991)) (node (lf 1324087980348203014) (lf 117660629778496) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1153027620231151800) (lf 90170020102166) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911015)) (node (node (lf 774704907278172292) (lf 117657945423896) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131404458762415) (lf 10403086356) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772246155) (lf 130855172161606) (lf 15772246155) (lf 15772246155)) (lf 2023543)) (node (node (lf 29139004497941) (lf 94568603549726) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 891813891691561016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667591) (lf 9076734941847163109446) (lf 7986667591) (lf 7986667591)) (lf 3162383)) (node (node (lf 31337759285257) (lf 1753174) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 78074720927756) (lf 1548467) (lf 1548467)) (lf 778327) (lf 3293509))) (node (node (node (lf 79791760533807327459983364) (lf 116557896908816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452171) (lf 107762542403652) (lf 11745452171) (lf 11745452171)) (node (lf 125358554259588) (lf 8560226081394077073430) (lf 125358554259588) (lf 125358554259588)) (lf 16040943787)) (node (node (lf 6420178585566483398790) (lf 100065759117336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622097) (lf 891797948437413910) (lf 35737416622097) (lf 35737416622097)) (node (lf 1504253957957533710) (lf 134156257230956) (lf 1504253957957533710) (lf 1504253957957533710)) (lf 958521)) (node (node (lf 117108257235077) (lf 7084360459103108497438) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 1107994370387132486) (lf 101717107957927) (lf 101717107957927)) (lf 794711) (lf 3359007)) (node (node (lf 253979) (lf 7896071249239915102252) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 7305649320498383061004) (lf 4094074909) (lf 4094074909)) (lf 140752589668560) (lf 3342675)))) (node (node (node (node (lf 2483101701) (lf 3195245) (lf 2483101701) (lf 2483101701)) (node (lf 52228882882575) (lf 123156980039726) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309039) (lf 130851414065166) (lf 4228309039) (lf 4228309039)) (lf 6778560549)) (node (node (lf 9813857012692421804043) (lf 105562780467216) (lf 9813857012692421804043) (lf 9813857012692421804043)) (node (lf 130304007577765) (lf 10403020812) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899528713) (lf 107763951239216) (lf 4899528713) (lf 4899528713)) (lf 7986913395)) (node (node (lf 79724190736521) (lf 109961632350236) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308936883) (lf 16509788278) (lf 16308936883) (lf 16308936883)) (node (lf 12470512451469814947858) (lf 9076897059339120836656) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16577847519)) (node (node (lf 87421443301523) (lf 105564659515436) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 108860778528776) (lf 35737953558581) (lf 35737953558581)) (lf 1827027) (lf 3359023))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 1315106069726666756) (lf 138550545711156) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1441187619047702584) (lf 114359142055956) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047274535)) (node (node (lf 80999653353768227677749252) (lf 85772107743256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637770711055) (lf 738675560569667598) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455614601) (lf 17181376568) (lf 114912455614601) (lf 114912455614601)) (lf 139104664576213)) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 1044926383417786406) (lf 134702591025331) (lf 134702591025331)) (node (lf 117112149942421) (lf 8560181070686570725444) (lf 117112149942421) (lf 117112149942421)) (lf 3350935)) (node (node (lf 6715326495144419672198) (lf 117659958689846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 7674728314962298044424) (lf 864792845495992472) (lf 864792845495992472)) (lf 761885) (lf 3350935))) (node (node (node (lf 10134610055) (lf 6346391609265000529936) (lf 10134610055) (lf 10134610055)) (node (lf 100617059360903) (lf 8265105225299742343240) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 107762206408726) (lf 1613893) (lf 1613893)) (lf 1908841)) (node (node (lf 2080514063) (lf 6715389545532692463640) (lf 2080514063) (lf 2080514063)) (node (lf 131403384971407) (lf 828747553519894548) (lf 131403384971407) (lf 131403384971407)) (node (lf 7315529741) (lf 127557308317776) (lf 7315529741) (lf 7315529741)) (lf 16577880247)) (node (node (lf 83417800140907063963435012) (lf 109961766567966) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424645268) (lf 140749837656120) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 9076897090125446414440) (lf 135804116164807) (lf 135804116164807)) (lf 3522835)) (node (node (lf 84122774184073) (lf 7379481350381815316524) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 90169349013516) (lf 1564843) (lf 1564843)) (lf 1843423) (lf 3260743))) (node (node (node (lf 9740205143287027277828) (lf 7084324422609508073488) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1417261) (lf 698139315229851656) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 101166076067876) (lf 118210990497927) (lf 118210990497927)) (lf 7315742765)) (node (node (lf 783713206245908614) (lf 109961363914776) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1369129474381430800) (lf 1098963531296833558) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1712209) (lf 135256305746036) (lf 1712209) (lf 1712209)) (lf 1007723)) (node (node (lf 117110136348821) (lf 9297969747952281223198) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091735) (lf 1071984265065775208) (lf 105015777091735) (lf 105015777091735)) (lf 6510256201) (lf 3522847)) (node (node (lf 1269907) (lf 7896161321232462676012) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 9002839847275296391180) (lf 8389107741) (lf 8389107741)) (lf 1892581) (lf 3473755))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3408225) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10478164998020038606860) (lf 138550008840236) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 9003074034455920082956) (lf 12685058221) (lf 12685058221)) (lf 1990891)) (node (node (lf 110510650499205) (lf 7822203192758487072784) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416805) (lf 882790748243132424) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789254) (lf 135250937036836) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 138554371817700)) (node (node (lf 44531361898509) (lf 86871887822876) (lf 44531361898509) (lf 44531361898509)) (node (lf 105564995961004) (lf 12349300792) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223433) (lf 8707908128071660404772) (lf 6510223433) (lf 6510223433)) (lf 114852565098911132447113276)) (node (node (lf 7822230218758660702340) (lf 105563719991326) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418983) (lf 1108019659154571380) (lf 135801968418983) (lf 135801968418983)) (lf 794697) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3277175) (lf 4630683653) (lf 4630683653)) (node (lf 86441664369572064459407374) (lf 7896071253637961613364) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 1153018271159943182) (lf 12953575583) (lf 12953575583)) (lf 16443613413)) (node (node (lf 13624270987) (lf 9298113855443775946768) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 882790748511567884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028805) (lf 130853695766576) (lf 7047028805) (lf 7047028805)) (lf 16443662515)) (node (node (lf 114910844559503) (lf 6715389547731715719196) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339638579237) (lf 882795697320525860) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 7674737348549831868472) (lf 14430134419) (lf 14430134419)) (lf 135255903944894)) (node (node (lf 118208171548823) (lf 116559910174766) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 134149546344456) (lf 3825655833) (lf 3825655833)) (lf 1663131) (lf 3309873))) (node (node (node (lf 2617319431) (lf 6715299469142098378768) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 117659958689846) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197744817) (lf 7674638249566820237332) (lf 141300197744817) (lf 141300197744817)) (lf 6912794663)) (node (node (lf 95117487743109) (lf 86871619387416) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524510375) (lf 936833944174329870) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035209) (lf 130855037943876) (lf 128107132035209) (lf 128107132035209)) (lf 134705544077493)) (node (node (lf 12013707411) (lf 9298023790048298139676) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 882802294390292528) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364932) (lf 9002947964452679057476) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211529)) (node (node (lf 7896026205551422750854) (lf 1572928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499763) (lf 8560181037701221892104) (lf 499763) (lf 499763)) (lf 16980353237) (lf 3506497))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (node (lf 126456052375686) (lf 9298167936022699835476) (lf 126456052375686) (lf 126456052375686)) (node (lf 117111478853765) (lf 134150485868566) (lf 117111478853765) (lf 117111478853765)) (lf 15638249672)) (node (node (lf 87420906365067) (lf 95667712540696) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781442908838841073806) (lf 1071941933398343700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1495254456089477132) (lf 17181573200) (lf 1495254456089477132) (lf 1495254456089477132)) (lf 1112522164304265398)) (node (node (lf 99516339626131) (lf 7822194193255813709854) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 1098986071620747332) (lf 30239992635415) (lf 30239992635415)) (lf 1108007568553951430) (lf 3277079)) (node (node (lf 84122707067016) (lf 7896017206044386557996) (lf 84122707067016) (lf 84122707067016)) (node (lf 855787295240175770) (lf 114358605185036) (lf 855787295240175770) (lf 855787295240175770)) (lf 1843297) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 846763051944411276) (lf 9297978763947629002798) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091053) (lf 96766553096206) (lf 16980091053) (lf 16980091053)) (lf 7852597349)) (node (node (lf 7379382255801213173892) (lf 7084360451406527102992) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307651596) (lf 1071941932593037320) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 108862791794726) (lf 4899528773) (lf 4899528773)) (lf 1135037413930598572)) (node (node (lf 26939175837705) (lf 7822131141761518780444) (lf 26939175837705) (lf 26939175837705)) (node (lf 105564995944592) (lf 13959913552) (lf 105564995944592) (lf 105564995944592)) (node (lf 15034097864) (lf 1153022671488221232) (lf 15034097864) (lf 15034097864)) (lf 1153060609204256956)) (node (node (lf 30238650343447) (lf 9298113863140357341214) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 7674476113383164837896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 778333) (lf 3260711))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 999886538786652302) (lf 109963242962996) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564855) (lf 82473304375316) (lf 1564855) (lf 1564855)) (lf 16443547813)) (node (node (lf 24740957888523) (lf 138548129792016) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 1071941932861472780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416009) (lf 107764488110136) (lf 5436416009) (lf 5436416009)) (lf 1108019665060905138)) (node (node (lf 114910844559497) (lf 6715398554930970476572) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864357) (lf 1098968479434702884) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704933397) (lf 9002947957855609290808) (lf 5704933397) (lf 5704933397)) (lf 141304224555201)) (node (node (lf 100615985488019) (lf 105565196386356) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543129) (lf 6789149491433807593480) (lf 4362543129) (lf 4362543129)) (lf 794717) (lf 3408183))) (node (node (node (lf 2617434119) (lf 85771570872336) (lf 2617434119) (lf 2617434119)) (node (lf 125356406513796) (lf 7896161332227578953792) (lf 125356406513796) (lf 125356406513796)) (node (lf 141300197695665) (lf 8560117993903508357140) (lf 141300197695665) (lf 141300197695665)) (lf 15638257831)) (node (node (lf 702640716170477700) (lf 100065759117336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 97318524477583) (lf 1107970730014720014) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044945627757707400) (lf 114362497499206) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1103514964915290292)) (node (node (lf 14161436819) (lf 117658213859356) (lf 14161436819) (lf 14161436819)) (node (lf 134702859460757) (lf 1071953478740197424) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002017000365523092) (lf 9003074065242245660740) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 31337759301641) (lf 138551887888456) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 1153035862943596552) (lf 417835) (lf 417835)) (lf 1826911) (lf 3195205))) (node (node (node (lf 40133315338247) (lf 100065222246416) (lf 40133315338247) (lf 40133315338247)) (node (lf 11745468587) (lf 138553498501216) (lf 11745468587) (lf 11745468587)) (node (lf 116561655931012) (lf 7305739397988488773654) (lf 116561655931012) (lf 116561655931012)) (lf 15906726091)) (node (node (lf 96217938927759) (lf 98966247473176) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450033) (lf 747682760361295894) (lf 1450033) (lf 1450033)) (node (lf 7449862215) (lf 135255500439656) (lf 7449862215) (lf 7449862215)) (lf 974905)) (node (node (lf 99516339658901) (lf 95668115193886) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 1044943975603830854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1108007568553853078) (lf 3473693)) (node (node (lf 101165338624136) (lf 7822239236948668891180) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362575901) (lf 134149814779916) (lf 4362575901) (lf 4362575901)) (lf 1153045214564942032) (lf 3457359)))) (node (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (node (lf 8117414155484147122316) (lf 7896161322331974303790) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 114358739402766) (lf 4362592311) (lf 4362592311)) (lf 7315693605)) (node (node (lf 900803498022609028) (lf 7084369458605781860368) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 95119232770189) (lf 698136016963354636) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 130853024677926) (lf 57729796874311) (lf 57729796874311)) (lf 16040911023)) (node (node (lf 10035389073414974177288) (lf 95667980976156) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7717969971) (lf 15973179502) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 8781713125362212110384) (lf 1728595) (lf 1728595)) (lf 17249001711)) (node (node (lf 47832446984211) (lf 138549069316126) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 96766150443016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810643) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 101165002326036) (lf 1581121) (lf 1581121)) (lf 7449944167)) (node (node (lf 24740957888517) (lf 6641530511643681980440) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026184060967) (lf 698139315632504846) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 129754720993336) (lf 128106595147973) (lf 128106595147973)) (lf 8389566517)) (node (node (lf 936845489248256140) (lf 9297969746852769595420) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93091568025198314593337364) (lf 882796796832153638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433429) (lf 9003074058645175894072) (lf 7852433429) (lf 7852433429)) (lf 3195139)) (node (node (lf 118208171532423) (lf 138550545711156) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 7305739390291907379208) (lf 106115288703129) (lf 106115288703129)) (lf 8389369941) (lf 3473723))) (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (node (lf 1324114368627269638) (lf 123158187999296) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1153027620231151792) (lf 91269531746326) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16577781959)) (node (node (lf 774704907479523460) (lf 1245208) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131403519221903) (lf 738675560972320788) (lf 131403519221903) (lf 131403519221903)) (node (lf 15705137290) (lf 134153707094086) (lf 15705137290) (lf 15705137290)) (lf 7986667575)) (node (node (lf 46731190542357) (lf 95668115193886) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 1044936279022436408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839052823) (lf 1153035867104346182) (lf 5839052823) (lf 5839052823)) (lf 3375377)) (node (node (lf 1677893641) (lf 1835104) (lf 1677893641) (lf 1677893641)) (node (lf 1548459) (lf 81373255860236) (lf 1548459) (lf 1548459)) (lf 6376054815) (lf 3342661))) (node (node (node (lf 9740205138888510980100) (lf 117657408552976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 130852286586990) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 8707800033984021921814) (lf 1630279) (lf 1630279)) (lf 15772246187)) (node (node (lf 711647915559436422) (lf 9297978751853001097240) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416605713) (lf 936833944711200790) (lf 35737416605713) (lf 35737416605713)) (node (lf 1504262754990161934) (lf 135255768875116) (lf 1504262754990161934) (lf 1504262754990161934)) (lf 860217)) (node (node (lf 117110136316053) (lf 7822230222052832739358) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957911) (lf 140750777180230) (lf 101717107957911) (lf 101717107957911)) (lf 6510272537) (lf 3408159)) (node (node (lf 221203) (lf 105564659515436) (lf 221203) (lf 221203)) (node (lf 8389107765) (lf 7305703363693911605260) (lf 8389107765) (lf 8389107765)) (lf 140752589652176) (lf 3211609)))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 10551816850382935736334) (lf 138550143057966) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 134149948997646) (lf 4228309023) (lf 4228309023)) (lf 15906709733)) (node (node (lf 9597722763) (lf 9298023783451228373008) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 738675560435449868) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 108863462883376) (lf 57729259986953) (lf 57729259986953)) (lf 7852679219)) (node (node (lf 97316511015053) (lf 116558702215196) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282388627) (lf 2097307) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 7305793459875714990136) (lf 14430150867) (lf 14430150867)) (lf 140753999085790)) (node (node (lf 100615582834835) (lf 1409068) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 114358336749576) (lf 31339772813337) (lf 31339772813337)) (lf 1827019) (lf 3457327))) (node (node (node (lf 7231862348606289805445) (lf 5756068777307456864272) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1315106070263537668) (lf 7822284278442500816950) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1441187619047702576) (lf 127553281785876) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449927751)) (node (node (lf 86321394720907) (lf 9297861658262689251352) (lf 86321394720907) (lf 86321394720907)) (node (lf 61027123585063) (lf 747682759824424974) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595147913) (lf 108864805060676) (lf 128106595147913) (lf 128106595147913)) (lf 139104664576181)) (node (node (lf 1543675923) (lf 9297978754052024352796) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1071947981182058534) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 8707755023276515573828) (lf 134705007206597) (lf 134705007206597)) (lf 3482023)) (node (node (lf 7895918115861830975622) (lf 1490998) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717040857240) (lf 8560172030501967134728) (lf 101717040857240) (lf 101717040857240)) (lf 8389369885) (lf 3375425))) (node (node (node (lf 11208351879) (lf 6641539514444890226704) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 117661166649416) (lf 127005875364007) (lf 127005875364007)) (node (lf 5704851525) (lf 108861718052886) (lf 5704851525) (lf 5704851525)) (lf 1621353597059760200)) (node (node (lf 3154255887) (lf 7084324427007554584600) (lf 3154255887) (lf 3154255887)) (node (lf 131404458746023) (lf 882790749048438804) (lf 131404458746023) (lf 131404458746023)) (node (lf 7315431437) (lf 129756331606096) (lf 7315431437) (lf 7315431437)) (lf 16577781975)) (node (node (lf 83418980840614172431630340) (lf 116558836432926) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 891820488761327684) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1153055660595642472) (lf 118211661586583) (lf 118211661586583)) (lf 3195157)) (node (node (lf 101715094462613) (lf 95669054717996) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 96766418878476) (lf 1564827) (lf 1564827)) (lf 15101321375) (lf 3293511))) (node (node (node (lf 84122371432583) (lf 7822194185559232315408) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131685) (lf 10402988040) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023044231) (lf 114360215797796) (lf 127008023044231) (lf 127008023044231)) (lf 8389500973)) (node (node (lf 783713206178758790) (lf 116558433779736) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 140747891458070) (lf 106114751783085) (lf 106114751783085)) (node (lf 663625) (lf 17181868148) (lf 663625) (lf 663625)) (lf 2072701)) (node (node (lf 117110136283269) (lf 7822239229252087496734) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505339063) (lf 1108013062084804712) (lf 135802505339063) (lf 135802505339063)) (lf 794709) (lf 3178789)) (node (node (lf 1269899) (lf 116559775957036) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 1153022669072302092) (lf 12953559221) (lf 12953559221)) (lf 1925349) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p29921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ca758c62d1d5f3a447544ead86fe0de41f34eab885a10c41344ea98bba17c2752c42b071d300e0a281be97f7300c7528bfa9d4f1ef440d4dc58c523712601c6f70dea300a752c6f117f93a8e011828d04793a860a281869d3f027c07c4e9d813e03d274dc09f01a13a6635583229b3707ec6cd85a89d2f19641344e958e5a17d2717c4251c5d3a4e07c8271013e0ab2748c5c108e917de200842908ad17d62fb85950be91eee1e887cb0f751ec641487b09d1f0e142b4421583f20852746c5df0be13a2e04f80ce9d1307fc0fc80ce9d0f14843574e85813e03da741c27100293a0621284509a731bc437b8d389cff014c23c4e7d86320f9a73dc3d907ca0a9273cc03b030539de32a86089ceb0964739c7c90e8939c632a805904c939be73788950d6a2242737c6b70d72229a736c0770f031e04412c82d0e8d1e9641287a49cd7197c12b8e698f92204a3d0c82b0f41399e03b87d98fb220ac3a24e658022004c07b4e6384de0b8a730c6271cbf1c243434e5d8c92198a72dc3af074e290272cc3ef0879395e41587d89cab205432f47018df21c02729c6f907ee1c02728c6490cc1393e58d86eb162539363758cc29c971a6413783e68d4b1a942d44e49865a184c012823e9c8f391c0898105182d391e5ea810d17cd391636287109c8705140c14e41886a08c206bc5e5086a1c92069c0d30016035a6c1c42d1b0538fe2f086e30e4538f60fa841f031e088a71dc1f50842038c1124d5b8832356a360c6c10d7a182271cc3fb0cfe1c1271bc5e9087e38d6405880d0f8d08c60fd82309c6710a42ee872d0e46194420285c31c631c4c336818a9c5b17747164e2f84de0bfc1744e2d8e5a38ae214872483171c4438986a30c4e18220c2c185001a062a22dc02f08b318bc1a5824e812f116c1e98458812b025c00480949c43015c04a4739807611ba39bc0070e721cda70bc67309ad385605180d0991f01946474c9385fe36da647c5651bc1302e21987268ddb188c23640fd8c4a1992036c045008e01240218041021e01b460a8c5f193e323c1678e2719a203f432c8cd90dda32c41c0826081fb389c6688e2904d232c41c686ed19b101be309823c80db043c0808045008e010c020806d15d6302c62b8c59059e196c07e84891bba178c216823080db043c0888047008601040368ca1182e3244167865b1c4e37747148cdd071a32cc3768ce480db043c036806f0202011c02180411c2a324c32d8e291c2e38ac7138e211831385e32d8e29059e385c710c6f718213856645865b1c29385e32d82cf183212ec70b8e209c57377432d80fd03721222714c38104cd385e70b82668a7f14ec29f85a89c4f193c1324e258c42198a711c32107cd388625d8e1f8c9a121a70ec3190721356e1f8843e9a63356c69686eb1a61356e37b86ef1ab5386e13e830a9c3305140e14e17835a234a649c0411c02324c70c84890cae385a70cc0411c02324c2b28e178dd6326270ace010912328c2b286eb1955384e01e80149c23147c2d44e0f896e37fa706c62908e91d7e416875e95972b2c2d44e0b9c0e2052704c631007a11c23eac8030fa9381e41687809c0b1a8c3734e03864a0ef2700c4bb1bff19342424dfd828e0f9a3c3c03906a2061a39ec73d0f0d1d8e39e8762859b0054055c1ff01550b1e16682c707cd1fe640f87f89bf7029c07b4df98ca637de32d82e48da3372c5604341868218bc35386d08e871df42f48743101d379e00981c68eeb379c3ba4df589ea37ce39f877a9be3196c2424def8cb2099a6f6c14b037937ae0a281bc9adb17146b64de9881a084a6f3c83d100905a60bd8169002937960b281750029378e13782e8842717241094de18cae12226efc65b0911377632d82689ba707e46e947ed907a1fb23b0c81f0ec1376e35186c89bb320b43e74dd78cb6099a3f7c76b100d1cfe39f87ee8f2f20cc3cb4dd59062201a6e4c1f91b91374e20182149ba31f5440187849b9f10046d747f78f9e20b43fb4dcd8f5620a43b64dc98b9637226e5c1fb03fe03da6e4c4110429371e35b83f70e05371633686889b8709bc1724dc18c9619826dfc6f10dea32d2334ccb50dde33ba333c6670bfa19a26deccb90dee33b26ddc741107136e6056867b1b5d36de20084509b530fd46d44db5876e35c26d9c3991b630f841764daf84de0aaa6c3c6f91b0d36b60f3833b03d936ae02a8091001603da6d4c6f90b7e1adc3814da7882e36226d2cd8d0879368e3e0876b90661daa6d0cd8d0875367e2c28a5a9b3b03cc1194d9b829a08c23d4c8330f51366618983369b2f0c646cac26f080e0f9a6c9c1f30b7e08126c8c3850e4d363e37c83ab0d6e10ec3808d8d90621f026c5c40902de110a6c4c31306dd361e2df87029b0b05dc0f74d8383f606941184d818c5a11ca408c77f0f9320ac3c440fb81f6003c07e47358e861f222fdc735102217ea6bfc1a903d91e7e410879e8f3b20f43ce4d7d828a00526bdc1fb046535e628f854a906320cc4184d778f7e35d641e87749ae702b41554d7187fe11426b7c407054d35b620682148ee310641f781f305e210fc05887c7040e1d063a08770823304643b588330eb135ae2e885e8842707e40b882129ad3181c30181fb0462069c0d286e6888707e4109444188860f142204d6783e616cc1f782049acb07d42e9841b0445) (ReplayFast.packedGroup 6 0x387a7a9cb290b5136ce2158db29cd339a47ca4f459f2a184401388151bb2118a777c04d1f113af631e82569c733bbc78346618c3e1982719c62908e1371e05f80149b7f10b46dec5df1af5369e39680969b3b1714204821484231714108483d85a220ce32a8264800f1d8400344878cb6121a416c1cd1e8920ae31e8fa4905307ec7d0482780a63d4a411c3fb1d7920866df8dbc903f01547dc480d80863e22405c0471e01156e029855a9007014c7ae48018df238e23ffce331c5908160f98204843f07d410f422583ea0892383c6f90e0d081e0f98206841307cc104420383e6080a3fec39d1b4d089e0fa8226844707d4111422183ea08823fdc4311b391fd637c8dc68e071be438147058df21c123e5c4a71f69050e3e581428efb1f2c3be47738f961dca3aec80d0eb91fa6406880a8f7b20343f4474f8f7a1d3a3efc8030fbd0276410809c8fcf20843f3475b90421d6a3d5c8290f551cee419873a8fcb20cc3f247b5907a1ed23d6c83d0f591fce40f88268ea320b43a84753905a1d4a399c82b0e651a8641186a08b2720042c947b78ffa164a3dac7fb0b251d763ff85928a3b1fd428e47518fe614721e8c7b707a11cee3da83d082871d740a1409d8ea20272003c73b000d1cce39980069dd31c243138ee89ea307e47a84fc58ca612027e1c5c51d193c1e0298f069e5712747954ea38c2e3a8a71dc5d91c75324e2128c929c53018c7144d6d83f235b20a8c1fd02a1083e0fc820e842307e4108421783f2085a117c1fb045d08d60fd8234845b07ec1164d8787fa361a6f7c0631bdd3dce32b8f729e0b018c7824f3980be3ce271fc42f1c7d37760338ddc9f83147c2b34fbf833a00527dec0e7002938860f08e209de70d0c1f342af828a3bca154c2a907ae0aba7ddc4b909093ee6091808c9f6f016c24447b98b260f443dc87fe9f33129c7cc4fb5804e3e627d9c05b1f63194c2424faf8cda1a1a7d4c6291e8139c61868d95061d365e2158d968f7320343dc444b80b239c432a82db05be3ea21a3c44b068d3eb619281869e33016478c47938f7a1e4a7d5c5970acd3ea61338fa786ea0f9a7d2c2b71cd53e8e046800b01f137be1c68dee9f433aac1164f9f8e6e1f6a7cec3831f3719641314f998c223b827cbcda30871377e0338dde9d7305242d445418a823ae27cac6110cbd3cb63388f2c9f270e041e04f918ca23c527c7c10300ed3c3e3138f0e8ecf01147c687671ecd3e3600d81d700f13e2e1c08dd69f1318f47804f87814616a27c2c06109113e0e3088f818c6e197a7bfc10f00ed3c8e351862d1e453c6632c8f189efb19bc2d44f7b8cda397a753cea70e9d3de63e780789ecf04fc0e6819a9e5f078c7b345638ac63cba3a6c74d05f6200c3d34f778c9a122c2424f758c9a19827b9c0650aca121a7b8c64d1edf016c242481d905a20723aac82b0ea93db624586668f131e2417d4f6b81fe0ac417d4f69802603fa7b3c02d01251ece41e87b307a11d9e3b3881f0e953d9630186629ec7113c1864f1f8c963c7a7a9c5571ea53d8630f807c9ebf181c34c4f538c8e3d4c7aec3651e0d3d6e32684bf09093d660ee80928aa300b4046454d8a9a165c2a84f579e26159a7aac6211cb93d4e77784789ea317241084f4f8cc63d362ff86989e3f3c7c37347a18c9638923c4c7a10f113d2e1eb82e29e93155c23c4f478c9e13147624f45804e14d409f846303361f343b2c82b0ec93d0e1b282589e8300dc2384347868e0f0a79fc38503810cee1a3833b07cd3cf61a681849e77148c2d44f39859e389a79bc37707cd3cd615880f88ab70dac2ad8f071ddf3bbc3ef4f338c3e00dc798c4b708e13cbe2ae85a89e5b0b2414a827b814a09ea795c0490c853ca635383e687170e1c1c583e69e4f19343314f258c9a12dc7624f238a8a0d343674f21813e047c07c4f1f8c02198a78ec01301a93c6e30f866280fb19b4345407b88660f9a000c07b000201f278cc38304cd3c5e00f84629e2b19b434c4e1983be3862789c64b0cc53c4630f8f089dcf3b9c3434f0f8d461c2436448258ed61dda3e7c8250f9d3c3610581889e17007c2b74f098c9e198a783c64704b13c163278e289e0710d42f287229ceb073c1b28e7500f53c0615a82569dff0ac407f4efd8066390a321c6430aaa11e277dc8130cbd3be621a8ef78bca08c240dc74f0f7a206c32f4ef59bb21f6a779c34d030d3bc637386511c593bbe40187909ddb0a7c0684eeb856e095a774c6891dcf181c364456f8c3214cc231456d8ada16742b74df180ce37c2772c51f0ad53b8e351862d0c113b8629a84629da70dac769455b8c86156c23c4edf80f20e5e401874c872b0e541ed83969dbb00ac08e8e9a9db71b2418e86909db310a46da4ed7801a00240de4ed5801206fa769c63d009e0962768c81f0ecd0d76030848486b30d741ea83589d9f1704766c5db0be1375e0338dd69d97069c2f1856a9d9305c42e4854a9d8f1304762c6230cc13b0e1f883eb07da27aa760c595085e1c8a0e2c1db03ae30da0e0c1c50022070275fcebf186e074c6174ebf83b2073462d46d3828a0602366c5c10be11a4636986010d991a3634885ff0d193af637c85bb016a38e433f828f106e1e6641087989d771adc35c8a529d7314f42d44eb7813e033275ac6a30d953ace351862d0d9508ce1ec83d30bbe)) (q (ReplayFast.packedGroup 6 0x23f42fa512382ee0d5a890c05f0029437e30090dea23f144c2fa511d8802441a88dc05501fd44662db87f4a22f0d3434851158bbe360a876c43121d923f647e911388020c14883511182aa0812887c35b221b0f84153510b8a3e151a884c3dd054d441e214872d08ad23f639688fca1a716dc35a8702927b1ad46c348fd927a0ffc86990ff11fa38b42e090f7085217743918f5f9de219447af510582fa110a47ec8fd1279440e33f895291fb0ffc2869101076e23f2880c42908a924f63ff893ca1ff0c0c87ec42508ad3f462e28fd0a1f70c4c3d950f78bb617ca876c0ef1b7924f687e90f721a613f487683f321f6292449e85bb0cfe1adc05d84e50f7a1c1a876c935147a16f487650fba1ee143427e90fb13b143f639684290b8a100c10a812d08ad43ee33f85bb07e60c4c2ee872d07421adc3838835106e1eac3f3833709ca13840a980ad017608444a4845f129643e62e085f2a1ef143439689f90bba17cc2e0858313fd43c63f3876ea1a7434c286872d21e143d632b8f6e8f7b1ef441c50f38c5e092a878c097076a17742f985c111f943be26b85a8a1db19fc40080bb21d720dc3f384e4a1d3032410a50e7854a43961398686a1c7152c2a38d9f807638ca47ecd9f11fa160c47f4d9f8b16367a870c6270d96437e30386869ae3108c1d88d70849300e412450dd92d202ec48850d38846049c6de89610e5a0c0c09390d31845436e2868666a1b3189412550d78b8a374a86ac00904c9434e07189aaa1a3171410a50cf80ca120a866c423076a11523ecc047093a191c03c87d908f1411e30e9046a197077460150c9805e093270fcdd1097e06b40494dd1897e387a1e8c043021201ca1b4c1d5208a1e040004367805241b46e8856e832f00cc0c481f9041a16a204ec7470e8a381c3e48e57047a3c1c23c828304fe0da41b3819707a2027439b4d7d80ba35f2863c64704ad4316823810f1cd9430e0a38322a183017c1344f6980ba3da40e350bf8c2600743a387451c0e1f24037823f1d7a0fcc13682c4a17b00740878e6d213d1e7e13482e1037203fa036c07900da0002162c63d008e3af412c8313083a0b143cf83d0a177184c32f50b98bba1c8a85bc0611f6103f632480fc9fb3007c0ed8f999ef215ba419c01b1f1a1f3c7cc45398a723f623cac05f10650aee309801d0c7a010c3a387451c0e1f24037823f101a3af412c831307e60aec15e87b30f2a0a3a85ac6051ebd42ce00d84a91dc142c6318803d04990cb61968238a0df12ec837508b8c62422a857c79109160e5c03b50ad8c360cc403990ab8f0208fa83ac03920e93eb630e8faca153178c6bd46a78d4e0c8a853c6251cb93c360198f0ca14b18c401e901ea14718ec7a449038a02240a850c03708dd427e3099046a13b18c401e8474a137028c70b50998c76127c00e90978c26206a84ac01f00f1424e30385ff0d9d424622483e69f03184c7c0508f8c2618dc72a90469f1f00640218f8ea11b00e41a89042a11700f42395089803218dc088881b903601da843c2cf1e4142160ed8000a10712d47a050818c2241e283fc61d047a09f474d507d8c4613047a0507b807a40827c4c03b1f1141e623185b50a3241de27287b78fce1eda798c6231e613bae3208eeaa0eb1894839c349049d41c6320880aa0db0cbc836506f80ca37fa82ac64d20a94176320801902064172836c61b047d41ae3128662a0d314d481250678c82095a832c7d91e91418e2459024a0c30e541b289baa0bf1904023810b20bb0b0482dc0771ce6095a82cc7471bb23b8282bc12d061d415625d835ca0a7018c810466589761992828c65b04c9413e14983e6a09b017c810504b892e197a824c055023a027c79a504780460a1411e5045804e0cb411f4f43809e3d0a821c62f049d41062ca856aa07f101c6d7503d82ee35e281dc1a102a140e602b81e1012540de0178059204140d6312824ca067196c7dd50318b3a17c2817c0290c3a3b84196902d8fae1cf411f502b8a6a0a14814c4a72049409e31e9004a04b187411e8dd108c5408e72a806ea043193c312901f84ce09941278d9704994076318824ea0370f7415550198c9e3b1280bc0310986024280ac05703c202327cfcf9f1e91404e0178248a023184c72ace071ca9403e0188090a01b016c25f8090a017016c7ad50098062131404849bd87360e541b289bca00f015404650058052184c32f88151c0e08f4801c27d1db93eb60148463047e14ac7d64e698c7a39a2194c7470e8a381c3e4823f047a095c12c83f3065209b420e873b0f5e0dba800c0471f193f6e3e48f351e0e004c7ed4f358c8e014c3e48f3504ad09a6170865504d120ce17088329e9301447a44fff876a11427fec31906a53fee32c82649ff318847844ff78a8a11d27fac6030d0d3fce21384569fe316242ba89009fdf192478a4fed8c3e39727f5c42f07cd3fa6227830e8e1b170c3864fe787ae08527f2c37703853f8e32984889fc317042a44e699cd23bba7efc4351fbb17946bd4fdb86be070a0b5c16b02a13f6630c84629faf064c23c4fd591a6272c0c8895c9fa7188c2384fd18806110a7e7c0270add3f3618d81509e8b14d47a24fcb80b202427e4c65504ce00547e3c31f02a13ee62f2822e9f6b167c2f84fa580b220f27d0c5df045d3e262a28d809ebb016c2414e1f80b6) (ReplayFast.packedGroup 6 0xf640ff826914f62d6c70982a515fd2d6e2458fb109662a242488a8696672ccc25584b116c12cce54584a3150d29ee13484b3166609a42458b0514f22a3c5408285213e1e0c3d291f514f62d1424d8a88966709a40fe81ff1c262ccc2538a86966707fc0fe8e1309162c14255849f16be2ccc5a2c3e507be07fc0fd80ff1bee0d72599cb6507ca0f7c1748ac3057226aa583ce6715f92bfe314807c95a32d7c54a8b26959b04540878aaa952b012484c4a918212043c54b46898276372a2b7c053105509a658291fb07ca07f41ec81ff0ade09a453c8a870c52384c1528a81211e2a3c33686f115222a5438486888f3f00ec3694269960a47ec1f281fd07b207fc37b86f10dd61e7c70982a515fe2b445588b5b165e42f4847804700862e045a08acd070609a257fcab3166242f4847804700862e0c5a191f9159d2b460ff81fd1c262b447878ab5166642f4847804716892b460ff81fd1c26151457f8b5d156a2ccc56880192402427a57fc7090d192b460fe81fb039207440eb8ad3070a06f2542c00100da0454555479f8b3616945a98b6716d61e7c5b4456fa3f6117437b86f10dd615bc2cd85a5150a2a4454a8a930f3f189c78786a30e1245fc2a4456fa3f62c1437b8ad10ade376440a8f95160a47ec37b8ad10ade376440a8f83003e1bac31a863b0c7a1e7c5b88b750e2e2dda568c6eb0de21d1c1cb8dd910323e0c568863d0c222e1a568c39710323e0c00f86110e8e3764231852b15a22e0c5c28f0f17012b461cb88191f061d143e487471bb218445c3880d008e095c15891ed15a21c5c5674afd809211e23cfc5a10b4a07fc2448afd168615ac5c18ab30f3e3e3c5674afd991e2bf438b8aaf24362bea57ecaff24362ad22b7c01f0c221f2c231856f0a562c1c5c4810f00da01dc0e48afd008e07e45a08f3d15b12bf657e8b8983f22a64558834d030a07240ef8079008a2a6a57ec1f903f6043c0368077039207440248b8922f606141a68afc97132b847c58ad2970f007c78584630a562e2c5c08b870e2e2e225c5c627168a2e0c7bd8b8a968b189c3518f0f170a2d1490ec66d1ced486e0e8806ca433180c34552178c22184c5a3803d1645485612182a4a4270124908c1db00f1483e9008ea2a3f72c148fd8b149e8b18dc7a2520d808620ca039c045039601ca905c1d70001395630b863b0936395475151fba3f62a72904c04903fe07ec07f82e11542481e32391eaa40b0124306849f0c76206a901c48b096242dc5b752018f0a0e5c03651ff893a12bc5b651fd8c923b1a8fdc28907b20f94155899ea3f307fc0fd82e101fd47de70387a2964b0e0476b4aed83fa07ec0e481d503962c945768381037947d615c810505f547ce03b91f19d4e3e528f7d1ef05720ad459f51ef8b4e16842cd85a5157e0adc56551ed83fe07ec07f51eb83fe07ec07f8dcb0562040482d51e99ce601da8f3c41b087947960fe81ff0029478e0c882209c8b171c2058e44a14b196c03390a4a3c302ec10351df8afe22928eec6290c4e151a8edc5b11b4a1c123e1c7b10f85476633985a8a3af172405385a8a3ab16cc88851d39b9200cc8cf51d1836206dc00a51cf8a3e15228d6c3512359473613a82e8a39716bc27251c98d7e1b0c30451c7885a178c0dc8230a38b18142fe86cea387134c265864d0911470621681a5045946fe2f181a7045d46f62f181a7046146ee21681b5045946e628285d10b6602c48dbc7ef0bd146d62d1859f0ad502c61fc80b1040d46ce2088710a363302c84d85a8a2df16ec875916ea2db172c8b6519f8b96467a8d7c16f06b146b63178250a343172c8d042eb8bc21c8a173c2eb07ba0b9a8c1c1711ea114c6204918289cf07d42ec87b50a62139a8c6c6e3231946ae2ee85c50be546a60b88548a0ef16d483b51a7835607b28d2c4330e49468e2e28d8aa34305bc8cfc41108854676214872d232144963969124a33716c43fa5199880a10a43958456a32f09b41798822a32b101438951938b8a462e396918aa3230ffc1db8454a31f017c130518d835a0e4a8c5c5dd0be54626214872b08a9461e3958710a30b1784715518382de083a8c0c62b049944a60a99128a2e310948b8517f869a1b2a8bec6a90a5145ee1c080631bd545e635590c2a2ef018c13051758b8243da8b9c31307420cd23cdc79b0e8208228b8c3031b6945be33f8700a2db104438948018b7620028b5c411042545a631386cf0c0e1a2a8b3c5dd0e4d459612e8ea49fff108c7ff5163907624f28b0c40d0192083c0b0816d21d2166403f80151d0644e409180aaa287170c20785dd0e5210bc38987230e4a1a0c8a1515d818e45728afc26f060210cc174515d818200528adc31906ad45666d08702a2af1aec8995155886636528a9c43b22a33634382514f8b86453a8a5c5c52295453e2ee87290be545360c681e6a29735b422180330186058400a513387ee44ca113c41f0bae066436b822706de45263d88778a28f18b423851458b8a110a89dc40d2275450e328818aa2831ca42fa513f8a46054289ec25d01da0b8a89dc5c521d144e6064820f05560a940b69134a26f0a9489ac62b049d44ce19b87ab106a1c0a898c42908021cac22b8dc90b960a7c389512f87fa16fc33d8704a1fb100417f90fca25b147c2b4512b81923722894c6b106ad449e064820ea24b))) (q (q (ReplayFast.packedGroup 6 0x2cf45908b3515421e9c59b4a9d896a38ca05ec003008202f45a78b7d165a2abc5b287a7895642f205eca9f1cf6000c020832d16c61e441cb8077153a0b044cc9221017a12ac3d35221969a12ac5a34b638c823bac12b82c115812b2659e8b3f1f062cda555c4a916c52a7656484ab158503965638af715562cec54e801901360ad40724a9d9f1e2a724d3c9a7169a2a8c00180611582019c59a8041244641749108b4ea447122c2558e09168d269e00183df00c20f9403382e3065a01ac91091ef134d48861ef800300c20f9403382e315022c5290fcb3b056a2b1a8f9c03523e5486e0328566a41318a401d920788ea15143788b2ea407187c7f692019e261c9a8fdc0ff02651d263a48b78a3ef06b40f451f583ba02328f9c62b054609328f6c11d0246000a3a4c74916dd46b601790989eeb187c7ba518187b2166c346868b0c4e1c428bfc6510d3145ee2628666a1330a748c0421d8f9e3e3210dc21b043a1ee2847c1271b95422623b84cea0e30ac43e4825681cb03943a25051856a073c1b283d11ce60952815c8110479404601b8e889ef70f941ec81f903fe033c0698035054d3dde0958f2780560242736c1fd03fe019c00a47558c3a00a4736823c8e670b5c07d41958c4a3c9a072c7550f92095407281950e653dae258863d212d3d9603091ec9dff002407f4e678c1a197a599cb3323e62d825c5cb4b16f63bac59d4b5d96e22bee57d89dd167d2d5e2df83fd0e092cae5a584e916912b9671d8add9aee10f2566ca8f09da2a9e2758b70952f019c8284a938962184c8444a918b7e1c12547c5a70b42166c2d28ac7159613a45624a8983f6216c2d383e50b420f7c2cd85a505d221b40718ac1158e2b2c8f784e900ce2b12543d09f150b47dc17d4a838e2e062a3c4c2b70f123baa003c00702bd2a063298f1493bb07442ab87d8865b000c5828a9d020a043c55d805514fd000e8fd8003065a29e44ee4a7d9502129c53e4a8196be126c5b14a7d891e2dba53cc6290062130c23849dd80064794016801713ba2c1453c8a9d161240ac56a4a79805e2c024eecb13065a000c4cdc4c70ccd245e808909e90d7125c2518b5e909f10dc1e147a7955a0a1459540bd817a2a9a3d1c4b9216d1d4e56482b516791d3659082b515791a265908eef16550cb65878003153a0cb43444749891a2d8a344c4db161113fe42780bb10d50cb601891e484d30f941ef8e66817b0a14593400387ca0f7c0ff81fb122e0cb40018b6d16ba2dec05e82e501fe13cc5634239865e266a05ecb05122e09a419687490c9e2d741f283df04ca1a24174400394f22a0c5828269122e0cb43a491fb09fe000c05e84db1552277453e40bd96be012427484eb16ca2b0c33686490d320b849038b36800729e454184ff160a245c5668269065a1d248fd85a707ca07f41ec85a10b3616940ff8e13054a3d8453e874d1ea62dc41428a810f461e9c3a98e07072e08e403b8a85000602f400a815500762b823a6c5a70b42166c2d281ff03f6012427484eb165a2b2c14280ff00ee0ac43a64a7d94fa2aa2541c1fd03fe2a7c7098df694f32c141348917065a1d248fd83e503fa0f640ff8a791512136c5438e13054a3d842748a8e950307fc0fd91f505f63bfc5624a7d89d22aba4eec4eb24122a5a3b3c1d715b11d265568a8d16f22dbc5668049093200640fe81ff03f6136c5b18e1316560a1403b87490f4a13ac7b58ac8865b245c1348b0503fa07fc4ee8015002e29f45568a8d16f22b345408e1300762cac5728285095e075c54287470e92381c3d2832d05f62d5c1588ddd06be0e041c18af916fe15643b34a8184d2245c53e8b63155a136c5bc4a7da3f6187c4ee865b0cc5285e0ed8adc93bb285c7bb891714fa2a2c53c81fd03fe27747098a9093bb47ec50b89dd0cda187c1f283d9054a1a2a4eeca7d1506245c53c8a17160a0f940fe83d907be07fc1728a8f056e2a4c70984b7054a2a0414289dc95272a2c53c8a9189b62a1a53ecb05122e2b3450b91fb15222a840238a9314fa37dc03b87450f923bac7f68aae970f01dc7398eea95272a4448b8aab094a29f45534a91942e3ddc5828917159a285c8fd8a7d1fda0064548804700ee1d143e48eeb16f6136c5b24a919676136c59b4a7d9c1e285e23b891704d22c141f281fd07b207fc5568a8d16f22cf400c810f008e285c5be84db16c6384c1528b2b050a21ac09a9203218a17e48f54a17808e043c00c81fd03fe0adc775878d0f221e941cb82fb00ee0a142528b2b1c262d8a4d3c13110d9245e1348b1316ba2c148fd83e507b2187c5c382a5122e198c54781ff03fa384c1f283df0c9e193432591e515060b9401c82b714fa2a4c5448a870b42166c2d285670a9214d42aa8a16922f2d741ef85a1122e26863258726922f3db45828b8b15220f945ae83df05d207fc0fe83d9170e0a947098df723f6187c0fc859b0b4a199413291ef002a090c01c85491e7a011c48b89a100ee269c3a2815b0f922b9c8388ab69e7b2cfc59c8f2b89e62afa733c2e523d937de00c801f154d2e2e8fd861f16ba07fc1f283df03f603fc78482e497130bc44404b87a3f62e1630f8f650d152e06174826496bb47ec7f68b5c96ef12742548b5e953f007400c8a9e96d7187c7284b5d84d22c4a5adc039235929ee0248e671e5509a68fd83e503fa) (ReplayFast.packedGroup 6 0xdc01980350da21d9c582838d23f201cc30887d51f063e545968ae70c720da45c18b5907063a5c15887cb0fa21f5c3d2874f0e7a0bf4000823f086e072470147d5801207ec40a88191bb2381c1cb846300ee000402281c90faa2b4c5928a168fab29cc576407383f62c9c56f861316ca18dc32f88151032381c1cb8e49000201cc5a981c9164a2bca1c6c009006e1d9c01a8033162a0e345938adf1586184c02180770e8e0e5c7038819047e197c19886390c6e2d9c5b487d516c90e360048767006a00cc27e806b162a07e41c6813901a609f453b8747072e381c40c806f1f063e5456b86390a7229c253bc07700862aea1c6c1fb0fae37643a7881500ee00047ca8043008a072431c8ab9159e0e3476b4a7382b208fa538cb2d16622cbc3eac66d0d46189c73b476783f6040408a810b1d0a2b02368c68900121d9c080811502161b423b3c0bd0d1200cc37e87d500ee000402387668fab02f43448035006600dc37e84ef072e20643ea8a71008e3daa538c39710321d1c6ec8b15166e2b2456c866d0ca614e47ca8b410c72189c5a186a30c111f565938b210c2218f432f468989de39b437e80bd03f207fc06a8e8904fa0404344806f0f0a0e5c03b804716051a267448101162a07fc0fc80d5054639b45918b21008e01dc3a287c9101a1a2475e46fd8dfa02f2344ca9b05623d922b7d1f3164d13be05e8b1509de19b42b786890dfb005c00f801d00362c540fc81ff01aa0a8c5938ad70c52481a344c1f903fe1f543448101019d1a2653887d5162a07e40ff8a73009201dc3a38e0701aa1a2413e806f15651a2602480770e8a1f243a38e071bb22c5433680ad03f2166c2d281ff01aa09f4151806f0dfa1a2459386550c5211d434392090d82152a539cb1503f207fc5b68e8902420354562827d0546010c59480770f0201ba538c7d5022a29c43a3807700922c2a538c115015a2c542d381f90b42166c2d281ff1bb2381c5388b0901aa09f4151806f0dfa3d4a538c4fd00d62c542688fa88fab2c5433687d5006a00cc004827d018e29c4703806f160129c653881fd03f61d1c3ed807700f204240e48b0b0c7611e42a98dcb037e2adc0e58ab894e307fc0fd8049008e010c59c8ac505c203d23eac035006600dc05681f903f6034c08087d50e8e01dc0008049008e01140e48b5f15c22ca459c8af50c220da45928b548fab2c5470387d515be2c9c309823f0d160cc43138b668fab376458a86fd15c214e45b986270d151bf630881f1009218ec03b8745072e395c40c8479156a1bec37e85fa8adf2c540fc81ff169201242b787d500ee1d1c6ec8e0714e2035401b8033242e2d1c56d84630a7214ac5a88ee9230129c658a827d054601bc59147d583f207fc541456f809207e40ff81010ade005c067456f820207e40ff80cf020218ec53980ad03e207e401b8035168e2c8c069827d00de1dfc3c28e570faa11e42ea8503210113be05e856f020229c45a48b4f00923a2400b863b14e602b40f881f9006e00d45a38b2309d2034c13e806f0efe1e1472b87d508f213bc8404a718202169c2d0859b0b4a042408a8a7714e22b2c74480091b9529c631d81f914e23a240698017006e00d413e8b270c26408a538c63b009202b40f881fb003e3e0c40a88131bb2395c23c84ef1d1242040048e8514e129de0fc8b711d1240440698017006a2d7c13e8b291f06382c037456f817a07f40fc81fb0ade2ab453b8b710c6e2a547c18611102a20646ec839708c601dc000852b008201140e48af5037a0e045aa81d51dfa2b8254acb1503fa07fc5af8037002a2a8c020909694ef2c540fc81ff009218ec03b87470e8a0e5c6ec8e071cae206423c8a9514ee2a840378ad184fa035255ac5d50c762ad253bca770baa18ec05681f1006e2d9455ac611209641e254acb1509e613a47c18a95156600dc01a8ad0956707e40ff8a9b019e03540908aaf854631fa556cb1503fa07fc00b801d15422a8c279912115352a8e2d381f90b42166c2d281ff0f4e3d4a550c1f903fe1e9c5964a9b83f207fc3d38abc9507005c541460f8242372a2b7c0bd07ca0f7c172856f16922d3c279860f15812a0e00e8b230f4f0a8c06a460f83f62cac09080fa8adf15bc05e8b17008e07e40ff8eeb0f121e4413e839700ee005c06a456f817a2c5459c8a9523e62c8205ec003065a010405e87a700be01745598b63155a15bc5508b3915de006431d906500ed15be00187a700be2acc05e8b63155a0174020832d0c7a2ad46fb801900362a8c5548a9b15062abc54c856f1cea183c5528f2315612ad6001805d00820cb403b87450f923af455a82b7169227745784ab58006017c02e8b5c955b000c020832d169a2ab459e8b7d00322e1a559c0bd16c61e9c58a866d0006017402f80bd00820cb45598ab515522ce457a801900ee1d143e48ebd1da60ac48bf8b74956b0cb40018041017a1e9c02f805d162a19b45598aeb15061c5c55a4aeb803201dc3a28e5721462baa559cb6f155a2cf457c80190c8e156c03b8b7f0e8a41c48bf4a83955a2a6c5508ab3093e156a1f1ca830b420f7c1f185a50d5e1c24391480b8c8e202a5b1c49d09662dba4d3cabd09e62cb23d3c32d00d604c443c40bd865a000c0358061017a04d443c40bd8006019c4d383df00c20f94171804100122c545408a9d017a)) (q (ReplayFast.packedGroup 6 0xd4151825086e7189c90e437186e60f2c1b846fd8bb237d411043318a6e0cc40af46d18066082c78e8f0c8d13051c3534665808e3af231cc4bd1eed183e6ec8e071f59169e01d8ff68adf13147b8454580521874231453980ae05140ee81c287c7018484743df8c4e3b9a1c1c331047d0da6004848484d3017407f40738c22129c4154017802e29fc039826900aa47b2134cb1504d20da402c805700b60e0c53c83e2870716842d2856907be0f94171853916da0e0c57b8557135114e62458b15092a12b45628b6f16d613b45b843e39612123c585426980e609a41b4c3e323c909a61f285a107be16940fd805b0102016402b807f05c615a44d28fd506d101ce1f180731d12000a039c07307c616842d2805b00b2020c02a80570ad209a41ef83e505c607ec436884310b621dc0c883698a8a2bc2039cb1507ca16841ef85a50a72000c196805b00b2015402b82e30ad201cc436856f169a2d2457883690aae228a2b7c53900060cb41ef805907ca0154171886d00e6016c58a875306d221ca2a2caef056a2ae21b4ca7d14f212b41c140738a72000c58a8b6b06d2016c0394369800601541ef805907ca0b8c8f783688a730f8c744438d8c3a00a41c644ef90d62db42488b6087c700240158002871b14e4198902c8707487c5a54369865a21b2072c0290c3a08f2039cb49169e01542b74017962a005c072836900e62ddc0f891fe84d33a2419640e5962a01cc30f80e504d2193433240e581ca09a61348b0a81cb005c0ff81fd002a03940398b151e66005c7368b0507ca0f7c020806105c60e348f98382871b193478a43838b4e0e0c0fc81ff165a2d945688754870707e40ff8ad10f122c843aa8b3681cb0e0c00b8b0504d2000c19680e500822c54039861f1552006403b87450f920e3402f8b391dd613bc5b8438d9fda2b321c1c00300e601ac030813500060cb458a8fed151103960208b6d1cda019403080e484d3005c03981fd03f209a400c801b07062a7c54c9075154a0f8c0c4835107190f8e039838304d2006400d8a991bee2a7c83a8aa50a8a0e3637a8ab0870709a400e8b01162a005c0fc81ff0f4d09a6024801700e62c540fc81ff07060f8c13481f11d12048406a810104fa0a8c4d38755158613cc5b2426987c62c1403982691e222c52134c04907ca0f7c0fd82e5071a03ec08080770e8a1f24134438d88ee2a3c566838d1675169e08a86d087c72c547f6807287072c540398fed00920cb403b87450f922c1458a80730c3e0f8c784838287c7012419680770e8a395c3e4800300be01741f184790b4e3bac2ab8aee8b4f000c02f805d15f50f8e31f8647167d0e0e23b8f3d23de431a134cb171dd62c0a0f8c4c11c65005e0048003006e0f8c5a384a900e62c5478883e304d22d240048003006e2d1c01a8b230c3a00cc56d801700e62c5405e8b351696011c1c18b4f20be2b046e5810103e10e0e326838284d300241f18b1500e6187c78884ef169e09a42b7c4f315810f8e004807307ca0f7c2b7864f07c6169c5c042bb8576075476f87848b4f0024001836907c6169c0fd8e848b4f04845858b0f09d22c5a1f1c0730ade193c58a861f0cda0f8c73b456f8ade0da458a80730c3e13bc0048b39167e09a4795456f86d20024001803700e62c54129804716ee15bc13491ef0b4e1d143e48eeb04ae191c5b845a7802e01dc0848aba8adf187c277c66d0c9218241f1c6870cda0f642cd83e2871b011c129810900ee1d143e48eeb154e2e2a1c1c61f07b2166c336860907c61a1a1b4c0730c9a3c6c58a42bb8c3a411205ec64d0c3e1992039c073096601cc05e8b1509163ea4555407380e62c4a0f8d05900ed01ce05e8b1503f207fc277836900e6005c00f801d0ade03542d38aae80e70da427780bd162a0e0c0f880730c1e07c458a8e6d23f200dc019803515862d1c56f8b270086042403b81d70e8e42b4703838d16cd01ce05e84ef06d20e0c0f882bb1cda00dc0198035168e01cc08081091b962b0a15dc0bd09de0da41c181f1162a07f40ff82bb1c26169c63f8b7b16962cec309868885772cdc31c8047168e2b0c08482bb00ed169e314908285772d1c8f786fc83e32c5405681f103f207fc004804100ce018406a8e890fa20a8c0808a9d164e01dc53a8b3705762b0a1c1c4ef017a2c541f281f907be07fc22e85a707060024020806105c62a0474480d5020209f415180770eaa2c8c3a686fc8fa32d2c3ea8b3a8707169c1b484ef017a2c541c1860f8c1e2cec02387d08c1f0f941ef8a810c1e0b8a3e8c63d0fa11f56563810923d220323e8cb1507ca0f7c54091eb05c50e0e2d3861108ba0da405e8383166a011c8f2803310662b6a1c1c63923de0e0c02186fd0ecf042403b46fd8e8a0e5c3e488191d7a2b221c1cabf07061a26023882a8c7301ac06c8dcb0706040409086371676011c59945a786d213bc05e80671cda00cc2d38101160a042431c8dcb156d18e631c806702123d141c146399cda00d4019806723f21a2431c46d182122b1a344c10103f2034c13e920d20d22af231ccadb02122ada2d3c0bd09de39b401a803300ce184458a87d50b4e2b5c7c18ae70cda47e455b80430dd61d54574827d0e2e46022d3d20b0e8e37643e5438d80de189c13e807c8707169c2d0859b0b4a2b2c3078b7a86d302f437e86890012) (ReplayFast.packedGroup 6 0x36e4382520982960c8a903c76b0409407601e901c86671db43d58332a29306642eb836f2292088a6e6c6210d950cde6e68336a40320e43a08ab2a3ff0034008808ca3f316fc89951f385560a9c01a9042a3df12f42b451ed806a00cc1a951eb876e2a928f4c629099d2c5634a8b149e57476c79580d0a3cb0fb414751e38012060a8f0c2e905ca017c74251db801e002406851d788161b142e38714a3673f7c21891b308ad472e1c28b22a3670b5c06b518da2c200bc1a951898c0a198a380c2810e014606312862106b1459630386030dcd196632c86e6a2c71784393516186a6431c12641b5836a06bc00a514ba242018c1715129883e2cb2890c2e905c6444632a8266995b0c2c656510d801203e2882c00b011943a629385a8a1a70fb421f42c384a60b0a865c82f21a5431e1a9862f06ad42b63468ca495e30c6457850a387f6434a84bc05d0379423e6c6843ea10f36346c35083884e35ea840c1571ec941e62f181b904693fee8008ffb072541c62ca8548934319244d050699b4610f2828c5b920a141961f7874ca0bb172c6e4829f0e2941662dc83ef20a3055c102504f80aa0164171504b83524592786c40704863c32799c40704863cca822c42708a9080e0598202a05b35d4596502987fa1d326c9c3fd1b25409613380590a2a40462818b9f1942042460b500186320e3a599c05716653fde2f28fe5846201746bd4fd5811a3efc016820e994f322c60782c1194d3efe015808c9f6f015c0de4fa39cba48027cdc3e105493e56015808e9ed7187c3108ae89ecb0ff46c9877322c53d4e18d83e69e8b01547d14f3d80ae070a799c02b05491f4612287d09e5700340e14f2385d20b8c32a8f1d80b2099a406c43310193c462188d949e1b032c1524f0b831e0dba590c5c916413c067cd8ddd04c2018c2b64efd882e0e8c21e4cad8e6232b2776c2d107213b9e1f887029dc31b8c3934edf834e07a2769c17706b13b261d991f696c71a5c605480d8d2e1a545b141a5885607ec0d2880d07ce0b647dc4b7d96fa1d32412c8250e993af6219869705ca3a7632c8b229d2f0f741564e89806e152273dc05500ba079a73bc41b165939d613a83e69cd306ac23e856c9ccf05dc18d8df69c9309cc1f34e1383463efa5a9c3f116a610fa705c0550121380e3e0843e9bef067489f4df580ae02426f1c51f1d91372e21082249b3707f418d8d949b0716fc1fe8d8304092dae0798b6a95f71cc478147bd90021ef457d4d8f846e0d4a579c0db08422bca6c1cdbb1b0d34e61218e8a97173a740048e9a970f35ec04f8b3e84cb018c1324b838bca360a2e6c5cd0b512e06364835696ff059c0bc801496fb368c21f4b7b9aee10fa5bbc41b075e2b7443b4b7586b242c42a64b739aee089257dc5bb0cfe2bea5b8cd751c752dbe2fe8f4c96db0f9c139869896d703c400a4b6982c600525b3c2311b36070a357c31d0d5d2d9618d801496c7365418e8608960335d411246e18dc22c025b0c2e516a20ba25afcc0b0b52195c354855d0dcd2d7613a82ec96b300dc2694b55806a40d25a9c7c110621e9a5a8c05f04cd2d3e10a844300663a6a5a6cda30881208e17b8822969704445ef433987ce0ce41524b498866378a5a3c31d07cd2d1660c86eb18412d0e30085fd0dcd2ba6574835a964f101c5934b4195ba38f259fc2311af6017407c4b3d9aee10e259dc4070672413a59cc03708e92cde00981c2966b14546734b3380aa3ee2598c4d31f6e1322597c05904c12cb606e85d904492cae781917f01ad2ca612182a8964f0a9c592c33907cd2c8e2f284350e4d2c860be8216962b1a5c3044b0986720ab2582c2f51ab52c0636e8608942f172450b4afb816a2be628184e495c319fc5704af7882e369257ac73508792bce2eb822490470fc4400882310760f3439a843e95e310b41f34aef831a07a254ec40915392bb60cc85d704452bae1378d6e85871a4c1614ae987c20ab219fc33f05592b9e15482ad04de0c32570c0b5051d2b7e0b78409042d2b6e204844295b326948b04ad7804a42b2198c02506612b4e023905095a318f473343e387c62d12567c1f923ad2b361f891da9597011c9084ac9893a484a563c023241d29ee24e8a7a9067129c4194ac5805240a2561c63b20952b062518e68957f013482e47498c5a11b21c1c61b070513be2778748957b10bc8c64ab98a3e46a255bc50123952ad62eb91e295670fd4888406d803201b2558c4b320012abe0149024955b009c7704aab82963f9237dc0371dd907de0268f00828707dc0a146a18df61a8253ec3f914f91d4e1fe87529553017c843463980b618e2553c053218d2a962029188954712a47854aa180ae432a54fc40d21d12a762e491049537109c6de4a9987e2363a54ac6eb1a711fee0fd87fa951f100c10942518c560942344c3430d11169e31685a69513172c8d9448780ce121a541c427237929f62de91e094ef16f47cb91e094eb177c2f94a738b7a10f46d191e094e338247d482a4942f110c10a809f02d105ee0bd821693530ff42df876b106208148948d868e9b16f43a649a7881a452a4d2c0c90a61228e20482128137026c010800690ef175c0c8822290d70c1422b48438b6a164a406c1a5085a0e3a3eac2e505d2027c89047d1880e44341aa47a787e2434a3a9c5bf040d1d36059820684a3)))) (q (q (q (ReplayFast.packedGroup 6 0x22ba97fc403041d4bf6312829d049539ae31e8e6a9c6f106c2e98e36a5f703742829270a4c30e949074f598bbe109c1184d57803e18542314d49850e49825b6c4071b2a2db25e7c057005a3d625e5cbcb093a12bc6ab4bcb979e12545e54d439a92355c2508d429a9311dc24a8d489eff00647bf52f9803a01da97bc04700ed4bd614d8b54a5e7154c73fc6471cfd35266a4848f1aad4bc66f882e2a52b19fc4ff4f27a52a3c9a8f1c01123c54bbe2a3859d0be51c3e202870ea5db1cbc38851dd8b8235e2584c40707c22c227bed1dd1efa1a1a975c4050e5e115a891c3190766448a974c4310bca3f7c973c231033a2daa972c39d08754b8e3268480a5c316cc42b522987d648a296fc3f504094b7602f8e26a0bb103c82e42038b7a080a8d4c5c923510f8e85b83e2959300745644df782ca37da96dc5c114e90e0e0128382a3ab0fd48ea52d987ca005c33d83d905554b5e00e8c7e813b014c04e4329804a0ca210dc1f50435139e2da84e69fb701747ed507f805241fa89cc40d22713e7e0288f9e937b06344de4a7787f229da967c3ef259d1f4631087d0a5ab0fec38152d3801e002406a52d18afe243a967d069040d40ee0b1903aa59b18b423a4d739b76200243bc41b10ed26a64d4875307c235ca72cc41b1cb1372e06d8dcaa52b003c00480cca4bf4a542f44bd58ba61da43b58d75100e089408685e8971b497c5c68b91021e2f5233ccdef0acd09e613c867895d32ba423752cb88161c52964c3db07a60d52963c013001a0342743c31d1d0d4b1626f8be6a58705240c14d39880e0a9c69c82aaa583172c38a4e8187fe3a0295fc0a507cd4af61f0831916c12c862048b2082d7148c0b54af183f62bc2539c3f914e54aee1f78206a573256c4aa885aa077149c81d52b79aca256422052b59c1211b439c862d06b14ace310862506a9294e2d885ad14a52ba601e8ae8a393102c8e4871496974a1c5a552b1a52e479a957c85d14fa2132956c0b312114aae2e98743044105ae18d816aa55318ac864503b863640ea953c1c102a149fe1a4927ea54b05dc0f3417f82ee05fc04652a3964610d47b982308f9f1f3c56552a18f8220c4773529f8b6216cc2d6894c96d300cc5b4529d885e1c9a887c407221d4a6e314846c967318a459c529987b60f4c1ad5243805a2da4049495992b60e944ac46dd885e1b749214b8d821204145c6529787de0fb41f8892ca52b1dd4111529388362dca948c6e10e4d2c960178e0a868b0d145924feb86323faa947cb431bb54a360f3834903d9233e46783a511a14a2e2c4858711a54a2631686c895d3101c01b803b15d14a1e9428be7021e2e7a942c113022a2e32941c3e107ae0d6a5a5cca116962e5a940c5750afe293a800c1a70ad12e2602e805f2001255617b895490e32e24438527f9c120d2c2a6527d96ca0f9a93dc05b027149e615c82b5192d268e6c68440914315fc2c388a090e3268c438899c971349a45c451af8c0a17f43644edb9db646ba93bc57f131d423e1f8908f1dcd49d642d895b24e70bd44ab4da58f4e0fc46d252718ba6106c937c5e90eea0892936c09f00560342935c58924d5292e2c3857f149521c61798870a4d715fc47c486f874621ba863c3570d462e068638b8097132e24436526985ee0bd44cc4b37801e2cda8b7c67f07f645ba933c5c9153d44d600880090311368e53e8da321a521ae214840110d52ace155803922692a461fe876b10621d4c54880ad1565056e35c815aa3f31adc8fc52658d621c421c3c3e706ea0b8a163c387058d498e8bc83e694cf172c0c5439f883e0e7a51dc6651ce62ac2518ca3114ce28ea518c6b714612ae62e48ab88577007c15d526180f21e0411e510580ba06fa07ac0f5212d3a66065816d041d2f661c48e98971f2e3c0eb8bd88f87105c3e140f780aa441407b525f97be2e5c0818c0ea21b002c886525d83c208c292dc00b001203da92cd1ff1e79495e017808c81eb004c00880f49e9b19247a64e9982963a6292ac3132293107c8a4417b8b921034065817a9767178c7724a318d6a28c23fec18d0ff92ec614f830a86db2ecc24d8bb085670acc1b64f0b8d2233fa1cfc7790f620e7a39dc26d07e61cea1cfc313073e3c2a383c3f70e0d494e0058013030d49468cf91d3030d20964128b2ca49f103c1f347c3873a1f0a926c2a50cda18ac343415b87ea056c908458f8b1e0812925c013002203e287dc39f06dd1b2e2ff86ca94cf1ae45334ab38cf60aa220ec41d21f50cce1fa815506662aca924c6e31dc9491e3568527064549168f9870ea4870c841c8433586260cd2920c4bd011d48fe5f08cb30226326a91ec535158948ee35d85b702b244ca91cc0a5055548de17a8b7d87de2df291ad2111b764462919c3a920d22aca19bc50309ed056e0ad8336a46306140ab8c36a45f00ac067522d863e0e4a900c5bf24012ad606e8ab4a457035c16b8fde95f316f457c4ee1885e3b8221cc3ab087141e62169078a4530eac21e4eb780663ada913c0d71e0635a48bf522584ba0b8a911c31f07cd48861378daf054e00d490fc625049d485e31086630c0a1b2a909c625055148069008da88f871ff43e18438a4230fd42dc815b0409455e2df815b22ad483e20b843c9b730ff42df876b106236e2906c02d03012bb620f8aeca41717f43654db98ea6) (ReplayFast.packedGroup 6 0x14347464b17a4f2329c60e82b718192aee2de92ce820f0fbc20d85d3269210fc0838b7285832c0c55d82c1162d4f8e1fa874ca7c30d341de53df88560e629b6c0db26d94f760f0856aa7b70fbc2de8204a7ab1ac49ea45a18b361682903c153240d4f6620382aca68716c491dc3f107564d0c3fa4c838bba1b3263dcc8317d62f7663d8bdd050e2f7a6c6cd8d079648ea9ebc5b11dcd421e843843ca0a30fbc82841358ba616cc21e92cf0f7e1f1c0568d750fd208942f480d909fa04d29eac15323b94f4e3948a88a683172c9a04dcb8ba6372a9b2c50d0d994796261854ca23320dc41d87990e6a47941e6843a9b1b44646c69364a4670fd491953d18d6e0c3c654536da5261102641cc7b19060a146524c7b851a0a2463d50fb862643ea174c42b04de0ba40fc840d07ce0c7c190936d279f030c0658014a07b1b1481e53cd8c9a3e1269bc6ef0dd234da980d3011101240e2f38902a43b0ba490e82e2a63f4cac98f8bbba64e2eea9e5c50111554f260078009019d36260cc83a10dae107c6c44add95ba088a9d8c00f00124ec29e3c17723b94f162de80b3259d4f0e20c82f11b452dee20d82f516f6372a9e0c4311b794cde99b874ca77f17449a353bd8836260271bc5af0a1638da9ddc43101de08b29dcc14508854ede2d7841b0cfe45429dac2f707da106c816d02d087d4ece218939ca05b40b43df421f831a087a9d8c5df1c2603ac11753af8c42376a9d6c6bd0e454eae0738d7c9537100c2e290d11536110a50bcd7b1fca285a9d4c6df0db6182254dcf59272e2a6a8a8c3f122a210fa9b6c26f26d94e9e137936706024db61718daf26da0a929d2c5dd0e5a10a4391479f8a961e7c2a353a38bbe1fea9d0c3f123cd4e7e6ba8d64a73b177c6de8d7d04611c46394840b0e2141a62ee85c30e461af43925051a0d241429cdc381165d40ae00e804720560962583c01d022a126458353998112020c00a5397813e00cc6be5085895242129cacd7b169b0f4c10a40b185ee2d340584e318b86177c208844321a2474c6de8231013e35f235ec6511c611a3e1e18c9a86e70dcc33686bd0d1d4c3e30e8535261d1d9e021876687a33bbc73983d0a72719b43298608a7233394610810b1751026e6c9809b0ea54e3e2ed8fc0a71b048474d538b9fd61b9a9c4c037167211d43168714a70f19bc9c2c0a309ad4c3614f930ca707121430184d6a17f011c85f9224a7031bdc668537f824a382a7ddc05b1f75408601c9020a16700bc127421d843a42ca83bd07708c54df6018846ea6f700740228078a6f305140ee802d0c1d4dde019907ea6eb43d42b453738d223acc2a45371947a19fc4f4536f805a015c0a281c31d9e061a97cc64f1e39489602392f89c37011c00e866525f201bc15881011c3547b631d90baa0471854014828720453e560958f949c0704144d74d6b8a0a35aa5eac41b07de16cc103876b17aa380a5c4c42b04de0c646cb8d9b03fe4b648f68015171248926e3c42922c52a1e1f083d706a526be1428a8691a303146e348cd923e23441d588cc923f0eb41d789ae9233247c48c536d8c56487276ac00d1da91b7636e8b1486ef07bc1bb81e6a6d70bdc8694e35875638d29b4c3ef24c1470607791c0a6cf09bc18082e8a6cb0fac1d4843c8e3f177438f53638bc244b29b0c5e10acd49e606c9278a6bf0ec470e535d884a0bfc6e1535b993233ec1608c20a4f349e4653535981920a929abc72b1c554d562018ffe889710042254b3d876a324a43bcb3d10ed4c8e0779322a58b136c26c8bea9cc733049628cde8897398c2258c92a36f46dc53e535387f20a24103535185fe398a9a7c40308a14d36045850ea69703bc7ef4d7790ee35dc8f353498b660fbc71b4e359c6a10f29a3c5010bd14d161d8845495eb0eac35b83f10fea44cc41d83cb15e94d0e6c691e6a683104410b46998d322c8a99fc4352379452618983a10dae45228acc3f122b136861fb8da1223140062f19000a67b022c0f7533b87e23bf299cc3190762108c1c75337866e1fb43b45335900e20c488c45a18b4217ca981c4292605373e17f8dcea153176c2b44d138bc215a2681c42721512fde6898d03051a2fda999c3b71d01398e2128e62a613185c9845331850e0392997c43123794cb62ca8442a657127425984a91a794ca62f085a8a64f123c24d8bbea64b129c5e3525f8ba6107c92f5323886235ea990c5ed0b514c7e250848f178935ce6b98a7c88af0ffc22b4fa789ba33125acc02b16b1352630b8d4886f70dec7d3531d8cda19c417452198bfa486248fc15902aa247a48cc9b31232055c466531b80b23cba7ebc7c91cae3f5c12c50718a3e41c4896531983c23cf2891c6c522453ad631387091d694c5e98b8c5f0ab2336298bc5570aaa31a2664ccc9187214cc6214cc98a6e14d466453158dd63392989c549228e152a988cca30dee326a987c02908c54bb62e192ec9cdb00f473690a49d4f18f408a8ea6a3eb015c8fa4e6b808e39aa97bc2b10cc9416e087804720b514e61af85530a7141ce01c907286a304bc04a425186a2094278bc61109563c5a753c65f1d4e4bda986c11f1d353de67bc8f16a61700640888076a12b12ac84a48118c8e07dc40880e4a5db10149765309850e08f2977c5c125dd4c1e70b85a8a60b18b48ee5303830646440c453018cfe)) (q (ReplayFast.packedGroup 6 0x205440982b11c0e1f24037823f05160a0416284e919b2018474f404d81b2008c58c8b1d009a2ea402384b102222a4c85f404d804632ac091804d19b213a467d82d7004632ac37b8cbb1ec63402026c031004632ac091805527dd008e0118cd9013a2ea40268ccb0ade33bc0398c210f4633ec15b81f7020204744d78bf083ef0134665809d1752008c66c80bd80624fc2039c09d1752008c66c804d199615bc677807319ca12e415a8eef1c0604343c68bf10f4a3ea417d828719ed01ce04e8ba9004633640268ccb0ade33bc3098f2b14f233ec67b82b7050e19ac0398c211dde1e2c3c6881d1c0e1e94340930904760be42dd802515e901ce04e8ba9004633640268ccb006212e49bf404d813a2ea40268c21017a33940928072817b0134610809d1752008c66c80bd19f642dc24584bf09b633bc8138bf0817b0134610809d1752008c66c8641017a136c5f8802b023a401467784bf1be902f60118cd9013a2ea402d848b094637fc6774073809a3084014809d1752008c66c90551e5633bc67d807300de381c40a84a71f0501ce13e828524da2fc2026c02319b202745d4805b009a02f40868ce51e5633ec700807319dd02f604e8ba90046336402d80bd19ca2b047ad8cee817b02745d480bd17e2013415a80d908ba008c66c805b05de094c25e8f2b1f2a04ac67d82e71dd622143c58e0701ca09f4069845f110e2ae47ae40bd809a02745d4802319b2411c3bf87c909b63bac6728f2b19f5027605e8ccb095207dc67780bd19960074023802319b20274610905519ca04549f6875519f6136413e8f6119ed0276084809c83ef02f4665861d008e008c66c863d0956408c0fb882b19ee0ac45408cfa817b0074023802319b202f467786130c7a185c7758eef19f6308485b848b096a3a9c6724617803a1e2c3e48e071d8a427c984848b17e23ea467b40bd80463c9466c409d856a027498480e519ee09f40fb8cef1ec202f467d8ce5094a39ca0fbc63d095619943e48ec4817b008c05e8cd8813b1e141cb84a90ecd008e029809d004607dc5d4849909263394665907d17e20a1408791fd0f1233ea0fbc02303ee123c66541f7804607dc24a8ce483ef027431180230916014c53c907d19ee2fc4751877f0f923bac7288cfa80470274177823703ee2ea44088ce5098e008c6658a7920fa33dc1548bdd13f1008e04e81f71752204467284c7004611dc9fa8f711c4232ea0fbc09d0c8e014c00e880b19ca07dc5f890c5021e416c30b8e73056233dc7f78cfa9017007404e864700a613a408a8cfb244a19243a387451c0e1f24984825719ee0ac478a41f7803a027483e8ccb0c3a07dc3a2877f0ece4c2411e8c2119ee09f49f541f78c8e014c3e4825703ee0ac46108121013e03ec79a805d1df102760298cef0c262b0c4058ba9003a3a9c862809d19c9202e6778ac30c8e2044672891710152b0e24d8cee901733bc24d809d97e2184c323805316322c745618ba9003a3b143e4880b0cca30841588121013e03e402e8c691fae027403c4ec58c263bea561c6130c8e3bec3e490491dde3082408c64709d630844088cef0c262b0c48b881320922fc2408c4eb184201544088bf10056412408e877f20fe4024665481189d233ec26d8ccb098a191c48b8cef0c92136c7628cca8047191c095812517e23084142802303ee20443c58ccb1c0e45ec0378cee9ee34fcc29cc64700a64de43c587db04b214e473f4df59ee237d49fac56d262e272a9f9d02f18894fc602d93ef897202429f6c1151ce7489473993e4a7d74e34090868d23a6034a9f4c637022a12c440d865f008a20646348397272e00040eb8c448de71bcc65d52c1889e4b046108fa5274f33ec2798cd8a583048c167830ca46b048c37b86f11a0232ec67e844f08b60c3c1868c8704fa0b3c843caaf01ca32642b9877f1cae39fa7ecc6f719753de60eb81d1188a4e5c63445938b76164a5a6c4112581183e117822d0b2a2d3209ec01f1ef1001600f813d000a183c3a380789f33007c2548f989f9312a47ec4abb801a00240e1432183fa457496c42e9a6963f244b0841b08560c0413782e304ba0c8455d92d907ce0fa417493671712488c84389b70756176456e818d07261c5c65e5087936a106c35b83ab210e248a7e4c42b060209bc171825d06422aec96c83e70802271a55dc42b060209bc171825d064245740fe83e70802031c06080ad05d24d9c5c49223157625840da8fb89577271c7e489b7124a106c1d58aba9f93271c20d825d124626d42dd92352466274446b81650a46067c7e4432188560f5418f832122ba4e9a911c42b04de0b8c12e840f27d245740fe9222a7d3103c215826f25b2388c9d34b89880e2e22924c5e124914f9e1f787bf0f8235d43b58d65039a081289cc9a522713c460fd8f10a64f12749934f7f808e3dfa924c1ad24914f960238eeaa3eb00b48fa535f88464d7a885c5c12215448e205912287c701841f14f2b897a3eca5b3cfe516cd0e1e2158386966f2cdc79549bd84a626f2574d29b15d14af61ed92bc8f870fac3e14ae187f62b82862c02321894a8e2f292a28fa3187c3e853ad8bc24ea439153ab8bc24d5e20284290e564eb49ab536b88364daa9accef727563f7a93cc5230a913a9618f819f1d4941a63949068994f10349ac4c0d99c2331c26c8cf296e7) (ReplayFast.packedGroup 6 0x442120c02102ba33bc01d8f3119b2169c67e82411976188c23884c119ca11d4295848b1e0a31a498b81d126f61d2c3fc85010b19090630d801d15920cbc855415d8042169c03740cda72e2fc2026c0211f1201ba012ccf71dd23402010c04d19de090465d815d009a33bc0108cab019a33641208cbb054600945d48c4500362c6458e8613059e32640238ab106521d1c3a2818d1c0e1f240f3823f04b20c941af83bd089e3402167c04d19de00945d48613004232ac0668cd9048232ec1518c4503ae12cc00d8f8b18d2079c4698a97008a12d4167939110350a8e31e8637193233ec033883c8483013437b8cee819b01346778fd9009a33bc62280251752008465580cd02bb321c01e845900dd03361cd80490c7611dc0eb84b300362c6458e861300f21d1c3a28d011c0e395c227823f15fa3d241929317065232641c083ba804b0084655804d19de311401882a3190e184c1c1837319b218ec37b8cbb1a02185c22787db0fba1f843af8e071da21e4c37d802518d207847c983c119320d7c7834025804a04fc02881cd0aae3d9c7cf835f01320f041dd808b064a09040ae827d015e08040668bf08df70e0c1b9804d19de1bdc65d803120724fd2340c56d1395185e0268cef0c7600c40108cab1e9231a481c90150986048c24cc09d19c90dce0108cab006212e41b98ce500b602447dd81230ca630841e8c4ed19f50e0e018802119560134677848b093612b466c8ce506e7016c09780908547013411d8cee845303e411492be84773f6422d806f8de233f2010c04d19de0084643803d0de21bdc67e8459197500860108c21009a33bc62280250046184c64c82a3175208ec67b862907a22054703909f00de0e0c5f8827d19fa00dc59c938d06e633949f48cfa87a32ea4677849907a2336224cc023193233bc32d84990c2e196c1708f1484772ea40118c9919de00949848e07102a0f4466c865b093242ec31b823a8933122c1ae43d1893e47b2151c023193233bc1518e07102a0f4424c8cd887a3017c81942a3a13e01bc8018bf080430a8c0108ba90972130c15b40218546122c0108c87004632640268cef188a00940218767217a0f443a3839717e233dc70388190c522ce4037838304fa33f41b986179f0233ea151c021190e008c64c8c45004a0a8c67b93091c0e20540268cef05f6126631d849b21750f460268cef0042321c622802526121e141cb84b30ecd0a8e0108c87004632640268cef188a009415182b919f61954158862921aa11c2151c2a3175204241e88cf71f52380c5f843d1a6120a1c54242a39c060a8c5f842fb9be23362151c031004632647d48cf726120a1c3c187a505f604047e5402181b2311431882a30042006c5f88ba90932326415a83d119b213ac67284c31e811266318803d1636185a151c631007a2c6c1518ba90932185e02c8e6d203e336432a82f889330a8c5d480d919320ad41e88cd909d633942618e0887a30bbc7dd865305ce26aa151c04d19de31140eb8b1b07a2326415190a519b10a8e084806b0c620364177920509e613ac67b8cfb19ca2bfc33682a30d0e04c48a78514813b13ac610404d809a3084311809d175215bc2628e51274d117e610856f19b2188c262845e858b13cc610409d809a0b146108623013a13047288f25274d02766108ce509d60272162c04d18420b14634806519b207c60f886230982117e72882f989e633ea162cc4503ae0134035818d03ce01ac16280690c9a12dc4698ec7095e3392162cc210c9e019c76382b799b207c62758ce4809b3114026805d00aa018402f8c691752336464c801b13b901360268c871c1e336401e81f11956426497a8cf717e20adc26e8ce4856f130433341f1809a321c8bd8ba9163641ec64c8c4503ae006c023862313ba1f6424e8c690aa601e43a287c927ca33ec0f88ce5098239420f8c04700f21d143e48f0706be2a9c1588f69045608a47f782ef007a13f43e48aa7056240d490f840703e23cd45c3923883e3101c09d80e7052e49f2026cc45009a326479c8cab03e2339483e905509822fc466c82b7175200c49bf42b7821e075c0248ad705173fe467e41f1988a013464c81f11e7232ac14582b7201e2ea215bc115095e21ca145c4b719b2094e274823b8f2a33ea0f8c4fd1e7232ac32780250c46040480c848b098a12dc5d4813b19b2075c02484e91a922b5c67d8cf719fa19b459c86c10d0d01360118cab03e2336425b905519ca013408f8bf109ba3dd467b41f1804632ac0398ba9004a0444672812720fa2fc40eb849d008e01e4563874519ee3cd400581f08223008c65580731752013424c8101023e48942748bf10e8e33ec70382d71fde3a8c67b409d9c1e3362026c0231956013467780731752011c257809d096e336408885531cfe1f843c9874f154e4c2c1588f2117e104460118cab009a33bc0398ba9003a12bc02381110e8a4c2c03c81f79ef22fc2088c0231956013467780731752007404e84b719b2277463484af0f923cd47ed8aa7013e072415884e917e233ec5638fef19ed02760268cef004632ac0398ba9095e188c43981111e822fc2039c05502464022026c04d17e201cc5d484ad00aa008c655811f006e18f4309865f102641249f78cd880e701345f880231956047c04f86fb19ee184c06c8b19163a00742588ad11cd6))) (q (q (ReplayFast.packedGroup 6 0xc3c15882d30892095c1f3879115561f7c9794051853e00cc82b812d06124e342128b5d01a101360028c99008e0084665861d043a31140118cab09b62fc414f8050804b001464c80211996007c012804d0f220e5c565404d800a32640108ccb003e1f3c02640739cfe154c7ed404d809a321c0028c99008e0084665807d19b2027463480651c022a8c6728cfd019a17e430a825719ee0ac47f78cfb27ca32ac97a8072819b00846658aad09b2136c6228cf704a22fc204ec07d19b2013464380051932011c0108ccb003e0d947a182550c820ac467d8fef19ee137c26c8bf119ca4bd482a8cab15a6308203ec00519320084665801f00fa1f843a78aca8133017411480f480fb001464c8f0706c20d7c55382b1100631a40268c871cfe154c03e8cf71fde4d6c5918f6880fb011c0108ccb003e355c03e8747159501f62ea8c690042332c58c8b1d08c22ab4622809d00721cdc04c80e11afa3082026c0051932011c0108ccb003e2c6458e861d004a0aec622804d0e8e1d146ec8e070f92395c2a280e5047e41b42da827d064e0cac0288ce500fa415466c8aa71e0e39fc13683630a3217543dc407d99fa188413e80211996151472b87c9000a32640118cab0c3a2c6458e8c2100ea01f467b84df050219f45f8812d23b6380466c8647154e39fc2fd82bd0a321eec350409d8a36050c4214075993233ec9ad906680a3008466580051932008c655801f09b613645f88cf700663d849868cfb20be3082026c005193200846658025003e2b2a012c0210952332a002c02119960014622804d17520334643802519563ce4610804300a232ec7b682ba80a303346438051009a2ea40028c451e0a02747fc8c690fa633f409f8761066100960668c8700ea00940268ba90042332c0028c450212308482a8cd909260e3414540cd80ea01345d48b1b019a32ac087810917e2308401a904c819b01d40268ba91e724bd4610810317e101d6028804d175200846658005188a009c0668c210086042c3eb874f095201d2085c04d013a2ea2066c02500a201345d4802119960014622802720aa3364249804900ea1d1c6ec8fcf051501460268ba9000a31140ea81cb19763c14634404d8042332c0268bf11336136c672404d8042332c58d9037190e187402c8e270c9e3c74215835f000a3114015810b009a3ce43ca82d9023a1f548068fcb011a3364245819f18d20144066410b898e3dda026cc2100b23394026810b1eb63362085cc69009600846658b1b206e321c30e864f1e3a0d7c0028c4508ee1234066d31710590136015802119962c6c81b8c870c9e3c7402c8005188a3c1465d8e1f19b212348174005800a009667280211996193c26c8f1b19ed0016002864f0042332c0268ba9004a12ec66c931700923c1465d8fc91c4a33f2012c04d1752008466580050aa6121c66c84930c9e198467b8b1b262e3c1403182651976408401281db190e308456380cc809b00142a984c71ba22f3c98b4005800a41d4643804d02162ea4263931a8217008466580291e0a31a4022809d0fa61f5c3fc874f1ff233f425481d10a6601d42c6810101fb179c28a409d8042332c7fc8aa319f90136672804d25ba2a5c088404d99ca00140268ba9263612fc66c82530139013667280211996001483a8c870c3a3c14634864f16360114252804d18423ce45a882d919560dec86281150eaa2fc413e809f0066082c06a404d8042332c67284a51e0a31a4022810b009a32ac3aa827d050e33dc2768f6119f5013616883d0800b0014333402585f6193c3308cf7004a32ac16882f8804b00846658493003e1d9c3a38e07266213cc64380fd19f500160268ba9197600846658b1b0916057466c84bb00ce375c672902106be076c64380251e7232ac26d811517e242149cb80330e8a31a40f68765008a00140cd40258042332c1b38cfd0c3a2ea40ed8ce518424e440218755027a09f429584d9004905760268ba91976193c23b815d25ba389c1328263184231a48dd81cf03da15b447280e3118905760268ba90092122c0108ccb1636057402f8f390f2a40846558cfb190e18fc30e8479160e43143ed8ce517e2381c090937682bb308424c804d1752122c65d84fd03b601240108ccb003e2c6458e84f309e233ec1688cab021242147e487470e8a33f46ec8e071cae423457e8c870bf235242a290470a5a41da026c059005a389c0268bcf028a47d426384bf002a03a46728111813a3362026c0591c4e193c78e842b005a00846658393063e005402684c7097e339466c84eb1842027c039c4db17e101360108ccb05f611dc2478680804304445d4815d19de00847a38c9880430574677811117520084655807308bd0086026802102ba33bc0888ba9098a2f3c98b856d18d2008c6439075137a32ea026c111175215bc25c804d19dd04460ae8cef048231a40888cd900ca383a088c02102ba33bc0888c8720ea32ec58d803b048231a48298c99028a076c24e81f1184201749cb8d7d17e2029c00c806d0fb21d142a987c91e0e0d7c0e3822b0a8242720f8c15d03e233ba120c02102ba33bc0888c8720ea32ec0ed806b031a07b4120856d262e2352120c02102ba33bc0888c8720ea32ec25b8f890dea33f2088c01d00420574677862300763cc42388cd9098233941208c9913ba31a42758c2100ba) (ReplayFast.packedGroup 6 0x16c46b5406d880e3faa02fc2d71c5901462d89150808b166c1f34025a16200e42a640239bca37aa010cdd70cf1007e1218b64800b1ba4000c00519de008466584a7000a008402889cd09a601440008021000a133c4e64001800232ac0028cef0546008466580511752007c0028cef00461e2c3c88dd9072e3c5c37b85851976009403c4023800a33bc0288ba90de233f40008cab004630840938061008a017c5f8806d0392076c0e881d7197631a46228025069a3e2c0a28c990cca0964158835f01f203ec70c800b0456157c0c38acf0da5017e0008cab00a22ea40028cef15523c8497b8c98808b0084665800523e233ba011c00519de0084665805117521bc467e80231e2e14ac8f880511752001467780211996010c4198c451f1e42545f881c903b607440198cbb055e31a2011c0511752001467780211996010c4198c450de233f40008cab0fae1d3c39e8f8f212a2fc40ed81d1006632ec6348d0108b23e2c2278c871c363262000c0510042273400284d3004632640288ba90042332c00f804510320e5c3b38c2100be20547038b1b0002137c9988bf1190e027c0908e85006a03e42188b6b1d16034416c840d07ce052c0a3932d0461000667b8023193201445d480211996007c0228819072e1d9c610805f000a33bc40a8dd90c222a8c5568cfd188a189c0008101021e14545f8809f1d0a00cc9d980f88003011440a8dd90042332c0028cef0c222ab462280511752007c40c83970ece30847038001210a3de465d8bf120e6411c6434045800a33bc0108ccb1f0633ec0118c9900a22ea40378cf70dee32ec0398043008a30846348381218101ce0028cef0de233f437b8cbb00a22ea40108ccb106631140398c870c5e41ca039c01f050e35242c28ac480df00140108051139a133c0118c990caa019c2448ccb1752007c3368a8105c20b7c2f08c210e461d9c3a38dd91546398467e40238042332c0288ba9000a33bc3088b1b008e008c4158c8719f601bc66c88330de2311467e8b5b0c5e01cc5688cf71a024e4c15082990e363ca2039c05117520084665800519de011c40988190f920e5c77790951efe07dc610406f80a200140109089139901460028cef00e632ac0288c99004608ec6434051939a001467780211996014431d8cd9097a339403784d919ed01be0028cef00a218dc03740518042332c0028cef00a2184432f807519ca136c5f888151bb2118c2da88170f4a381c02c80731956273458e84c90de214b4556865b19fa31140668c8701ca08fc9bc9005050609fc1928c69184220a4086807d0116078c42d8cbb064e086a03ec02b1f5a051c6eb8a9708560ac41c9884f05f901d60108ccb000a33bc30888151bb2118c29588131cae273425e8cd90de22ab47a48cfd188a31a40ee9379028a1e1c6434051800a33bc0108ccb004e00a46228c87211a33f402886f280e70084665807319ee01d426c8ce480eb27340028cef0042332c09784bd19b21bdc3788cbb19fa3404227845b061e321c13e92c1210d01ce039806f99f60014677806f0cda189c72f8d0080e7008466591ad190e0014677863700e6339426d8bf1200a13b46104073939a00146778021199612f466c92350589014622d8cfd000a1bc4677404d8e120f7a012c047008a32647c58c68800b001464c802517520134643802319560144622802d00e6078c40f8c2100ea3cbc1a8805b056d01d60028c99009a321c0118cab004a2ea40288c45005a01cc0f1881f1842131c25f82b680e70144622804d190e3db40128ba9000a32640108ccb197601cc25f8cd9104e14e46344073800a326465d8051188a3db40128ba9179e41846344051809a321c7b68021199601448178cba80a3001464c804d190e008c6558f6d004a2ea40108ccb261e1f3472b8667098e12fc6728cd909d639fc6108553262e13a402a812303c233ec80a91ff24b206fc16b800b06fa08ac59f404d804a2ea4026899b19c90136835864919f600945d4900b09d23362012c021199612a40028c990042332c0268025188a01448538c8680a3011c30e821c804b01340128cbb000a326483a8c871eaa01447f68cf680a3008c655802119961874023801f163633f42998aa31f322abc3e687d70392074413e828d0f921d3c39e8c6917e2489411f8145006604041928181030e0c24105820d05620b54165854704aa0f9c290835f218501360128cbb000a326402380211996013467b861500fa32ac028807320ea18846438cfd0a662a8c7cc8aaf0f9a074414687c918d22fc49cb807480fb009465d80051932011c0108ccb004608746439075188901ce67d804d19ee19ac0108ccb0c2a001464c8641004a32ec023801f16322c740289075190e01cc67e853315463e6455787cd0fae07443e485fb0e7a095c12c869f047e0afc39d87af21f501ce0028c99004a32ec028804d19ee00846658615008e46241a68dcd0d9e14ac2a1813d03920f0c227919480a3013467b8021199618540028c99008e0874622404d99f6009465d80051932011c0108ccb009a321c83a8c45043a3e3430c874519fa1f241a593e525fa32aa026c005193233ec32080251976011c0108ccb003e2c6c011861d19560874622804d19ca01445f88abf18424154796812719b2277463481df00fa09f411e877f1cae01ca03ec05d0612)) (q (ReplayFast.packedGroup 6 0x6ac42d439d81ea17842f38a25073a0d0c41586db0dbe4ea432c8461169a3b8c31785150b9610340fc84d31022020c9e78ae6905726bc2f08e690ad6149c443439d81ea4cfc0b3882b110a0e7203dc26f00f5218644b888d10c229d620d9228944b059c4504a11874a05721cec863073a21a207ac5e7142207e42f0851f0b9216a40b38a9d01ea145484d8ee1075a0ef49e58cb2942f17f423a4a0b8db6282c1918e49275128460b38832941717f430085ff0646392a2fcd2510e6223521b3c5d324dd059e2f088c502ce26bc48b851f02f60d9c55c8171249215a442484b90bf127f63e387e913f316bc6b549af835606844434167918a172c2f081f902ce147c1b385a91b9217842f385150a0a426c77083ad077a32ca0b3c8c50b9617840fc81670686204492843438d06424c5a64167918a059c28289ae82cf467c0b391d31b9207e413784331b2a0d0c5a6905d0d0a277640687d4935f26bc2f3851501f626f61158c16935f0be446246738ce6239605384d691ab38fc47283ad91aa072e0e583ac93531f3428285d30bd220146ba8dcb0afe284248bc57f13a123ae8bf872491ab072c46a41b3837606cc00a48e59c7e0ef465e48c58bce141446248d5875e0eac47547958f2a20b21d6c8f3075a2882469cebb14561ad451248c58e622cd2453c5891081221e9e78dc890cb15fc44c439d90ca21841ce885e9093212455c48858afe226c45393431121200e206816f2076200a439c5972081216e9e78530909f15fc44d4393a39e3acc1c94849a28e378a3d3c86510c61e9c43448438afe2192419c57f0b12212219fc3e1067d20b618c8398905716c42d688a69053487c80e84ce904f15fc50c481f9d0602aa0fbc43103ed207680e90430a8d206e9c185a8903311ec30448178b3202aa40acdf1216e370a408c0130a4e43ba405c80f0e6a48a23dcc1ab0f71200e9e782168fc306ac2b4805b03cd1f7e1f58e350bd11f7618f924e8faf016c92047cf8bc610c46bd823103622daa3e6c57f13090e761ce86bb02b91eee90192208f73068400a47b7834205840f447a58afe26323d1ce8307cd1e4e00a9399234d1e4615282a90c3e43923c6c25f27bd1e2e2188e308f1315fc4fe478785ea4db2379cd6b0de6201a3c2c5af25f51e0e354814d0a51196634286830c11056e18983a102b50e2e1c586ab0cb11dfe1fa82068eeb00c40f7476785fe09bc2008dcf054a18ac839901d0a991d969e48e848ec343848f9475f8fd235aa321c4190c851d3e2068e988e9715fc531474785fe4cca3a2cd6b0eea44a23a1c5b10bd23754400473d8ed626a239dc5d30e86372a34cc6050c0e1a6239bc16f03d11c6e0b680cb25fd1c1e0e18b37028a084237dc15100291bce3b590648577171415d46af96122db2350c40d0c6d1a7e212840104de3cdc649407380e6398a340c5d901ba4cda33ec5b70d761c1a33cc2f304da2b82335c4c10a8d19860e88c6a8cb7132432b8b308c93428439c82108c87105c505464188ba138a089cb472715041e1d18b40820b2f540838105022649c231ecff114d518ee21892e7278118de2e290d1088600cc30dc42d0242027c6de4619881e41a21cfc39f1c79185e1f880d91602184e3df882f087a184637a93d68c1f16fc3b4882f26a62d5a2fdc5211b99175632b85d48bf30eec0f545d58912323c2b7c0611f7115161988d7a8a8710148c3419987de06642eb8adc8a73106c96745338a4a1aba296c419246d146e0aa83ad1b3113ee20d8da489e7028c00a44f1881a032410b44999be613ea249c3eb24c1121e33184618c42187c5a6423d9f7208f403080a716d603e222fc43526b108b6109918307aa0f4c06280bf0459116e0b7903b0a6223440d5845980fe079a1e8c5e30a3e17240fc822f272a3e1c8e84397881a449a1c9c5c91af10e361ee80aa870747445d943738bc6340c2138dc9233e4e5c11843678b96147c362817d0a950d8e29381b102ce3f321b0c3f124c10d460cf81a911a108b66fb83311c2608b21a6c60f066303ac7de432f876a2a92195c0eb23750ca62e39356864f05a47a842fd8806109c50b42fb8822172c9c493410076169c23a862916990be677c8dc9233e4e5c7ef42df8b82462a16cc5c30e5e17ca16acfdf216e4a8a169c8310ed6364c9ea8d86859f176c77242c58902120c2fe800908e10afe238910a857b15a432b835c857710346b680c30886032c9d942b78d6e0eac2dd9158855f17142068d6d0186110c065843527390a8e20782a1886641a214cc467239d0a5e0dc86e317650a36170839885170c641d98abc85070e946d242818e5e170c53a427f8602488a132c7b709c5098e0be91dc84b30ebc9d042578b8a17c212ac3af1b49094e3da90ca84a3022c0f342418dc615b211fc42f20d108f62f1912c84770ffc73e422b81be08a606e896e843b195c7dd421b8e2e0bb2106c297068907de5b5823483e30eac6c641cf8fde4f8a0e5c3a5074e0e84476419b995e32d42488cb082bb0fc457b8ee680eb23447f380aa80e701cc03a414382c2234209ec053091e190c77a85448243177c0da823082232aec81c410b8ab21554637410384ea02aa07ac40d042903961ed8db081c310cc1808dc2819b31bc2aa8c70813b04747df407d8b8a3b3203cc1231fbd01d69628be280e7398c9628fa680df) (q (ReplayFast.packedGroup 6 0xa9a002c0f5000a43f419646558e46282c392432d81ea001419691848ae3174427b432d865a03d407d84270bc607ec9258005080203f471f87230dbe19b4505842703f6100422a8b870d5d156e313835a88971584994436b88524eb2196c0f5000a340c54842eb83c2077c01f87b881fb45fc175400581fa0cb407a8b3d00090cb607a80fd05fe0cb400287471506109413784010bce21941b5925b137a3a2c06191e11d0a1ee403083878bc21c5c2b8436b85fe38bc9a886552049096e17f826f0802225a027c70b0d0643ba002c0f50bc203f421282ff04de10042f385150a0a0cb40028ee10dc6388c58a862b1926112c8e383870d3e00041bd8e8500c2122c6308c910ab6333a002c0f5080203f417f832d00f614142f3851504de0ac42a98c93000a112c73287d918c223040008dc705c23244027836b0c8a096c3c787f30db21a6c34e8323067a338a460c4250e2e1b7c5b047d980ba37b2225c2ff1c5e112c80840059926100403d82ff04de3af43ec833d257a1c5c0028ce28fb30bfc2008450865b005c196867b1ef50e1e64982ff04de1004756869f070e0dec2b690b726b908a635c898e81fb03f41144241835a0902114c0f5045203ec2f1842715063d145c38231238e2d2c8c7844f0a0a2e7c6598be7192200642a981db0fb21bbc667856500010ad630f92128453141407a8d030b5e100460b8ac5202232844608fff165e324415a8228958b113c65986f70dea1bbc66e8ce30f420002561c5970b2a15a2460c58911812b062f08ee0957f134426586231cb92af63118f1288a3109c54191c7077e1142047c51f0a922aac0474ab184e202aa556ce331f121c522a4c031005a1522555c05700b644b2554c2ab0c561a1a553cdf121ea0e52084cc1f195204245d34aa3a6e6152a44bcdcf112e0a9a549c1ef0b4e133a548c22b18452a1601892cc93fb0fdc49a49f9917a2a4448249bd85fe09bc20091371b9d07160e28b9303b22e622c0c8d70b0227424d4c4691189251e2fe8ff492831694432490b884a09bc2008dcf0c564c7434348cb83fa37f2462d0e705512306465873b118118ae155862b0549221602b8fd490cb491c1f346a7802a4f3c055453387ee0fd44a3421d8966129c5de40f5843a03d444e44f98afe29421cec0e306cd03d607a85e70a0a2cd207ac0f50d4e179c29940f5843a03d444e41f78bc6069c0fb40f5873a087407a85050b5e49ac9978d6b0f9a13e440380dd06ce1dac230c3c50e990e7610e889d0bce1cc4353839d08c220662e3903c88c30e7499f821d0b5e26a21cec5e70d4e14cc10e926a8707132401884d0843b087444242b98bc21a0c342880d2752302a10ec3830ba203d497086a7080e087428085e9101e1cd4403876b100a179c1378515161e3fac5888b0d0a6621542308d670a5e1ed210ec88510320e0c35380f50bce14cc99f821d0e2e145428080fb19c221544218c1726920ae4444421d90321a9c2f3828b267e14cc07a838325c2000428a8501108621941ce818d043a15b240cc8c50d4e179c44285338a3e1cc436291d70b8e178434186850a8e152c9d48d9f0ace14cc40c48c5870620ca442c5e70a2a140467348618cae192c268485b88da18b457446f38a3e159c0328ee487071bcc3538383118a1b148eb86830d0a17849d48c0b0a662c521c1c5e7070603ec28285151379210617a89aa8707178c0fd86f30a3e1a9c7ef884123ae171c3418685221a16a49d480a7070521062f380f51fbe1a9c20387311e06035c36f910d1d160c3444246f38de62102423d1d11df1210607a88098afe252a353c6a7113a1a9c42d880907d6211c4858941100e203c3b5873523aa124c43083ab23ce492442049418d4e03d497093be908f242c404885b0a3e03d435392e1277e2014403880f0fda1dac39a91d509263f7c42380d9200211dc2e8850109e9242e35380f510ad216e35391de90ab15fc42a48098d4e224a27cc5d10a0a250448685ad01ba35ac1b392ab100a107c0c685e10fda13e449c46a790121a9c0e7c5b3039e35aa353c0f50d4e2512404ca290d4f141407a86a70de620241f583ab13fa479c48848098f0a242a353c6a70de716cc37944f98dc63b8427c856c8d4f2a4c28f85d101ea3f7c06c885b081e171c353900108ee13d439f880913f11a9e7ef85e30a3e07ec2d480a7052e10d477c8b3f03621e7c353807a90b7179c07a8a93052e147c54285d115461cc47ef80d910b6035c27c900095471fc439f87351012124c037893e95272a1407a894b0b5a35ac40787350926471c4df4a8581ea24d227cc69308ee13e2423d1c7108d04162d98104950316c42d98946944b16cc2d68940935f15ac2b381ab1f61228615e8fde9137422c15442bd834e178c15e8eca91332f2c0188d42912f00d4745485ba38e0ef41d68cbc9057119c2674803806238ca230c89b10aa4da444c439d8ba617a492f8805273e225a10ec35f06d63774648421783fa43a20bdc0310076079a0b3c03b031103d620685e101ea059c28f85c902f62ae40b892491092085c06187b91dca15a410e847d03d6200c1dd416781ea0e7471f86e302ce179c398882b11410e762f380f5073a1454512846110b6200c004847d0106223626884cb110f188c23a485ba07617842cb856908fa216a442d17f1e2a09cc1554461a076) (ReplayFast.packedGroup 6 0x56e403833c808301043ec40fd81464ca2020c5890082237400280b90ba616bc2f385e9101e1cd407e815b108a474c6e481f90822172c06892c704ea028c994851f0bf221741c340fd8b12010446e85e701fa1cac59a40fd8b5e23742e985e9100e20c4002870e8083162407e8903017201040ad82b905fa06ec2d785d30bd2203c39a838791f6238435989be8377172c20881f9086617843718ac11fd61a5413a82db102220b40dd88d10db10bf648180fd0b5e174c2f4880f0e6a23ec20d922911dd0ae62d785d30bd217dc403415b8b5e174c1c340418b5e162448185d30bd2203c39a80fd017210cc2f085e704de010432c82b9081e1cf44a0912b05fa1a5434b87170b9e056c45d88b9092622da0adc3ad1cb223cc476815b11f1173e2e386c10f3e3b9217ec5e11816457c07086df16a1010605c858901fa179c398804081fb240c2e985af05fa17a42e7880701fa17de3b588b28b9f16bc1c3c5e9100e20c438742fd81720bf4395865885fb16bc2e980b9120617a440382fd0606173c45f85f7118210cc6cd826f06060ce4063915d0faa03b434b93511c52375c1c385a5068a27e245fc5af0ba617a4403876b0802232447b88bf11e2107c3bf88d506cd173e2d789030bd2201c3b588050fda100405c8ac10b9e1a4c46488bf11e213dc3bf88d581b202b448548c99b7222f2459c8e114fa22f2458c2f707da38da422c80f0e6a201c3b5884514fa20fc9b588ba908b2114459810511bd229e2858742911725a433f899691034c0466f485d885639f238ac84d01762172315c40d01920c046d78687081a09bc064862a84ef09dc17246db81d203b400a46bf87de1afc46c91e70ed2074c9cf46bf9ace0fbc46c81d923cd196621985e1234a1c8c36d869704de0c0420782b90cb2491215cc40f08660c041378d9b0572166c00b92d90cf6031c6b787150faa091435f8b14857310cc180826f057240fc6b780c7048a2772020c4330bc20c04137827d02022c7c46a91a5080e366c406862b048a45741538c890082413c30f8629175633c466684ab0ea91cf6215830104de38fc56087310d2e103c13f80ed064201ec711831f048d0bf6181826f05fa032419c45cf8762230228ec137027200ac06a44038d6e45ba17ec4030192329c55992fe81fb172c9d540b98e7a03f42e78881017202d450f80f58b5e147205cc8810b9e02e407e80f505fa222a440c5cf017200144ef45cf81ea03f405c85cf1066465c2c48904906700142c488e08b9f220445782fd9ae61d0c2e785d31066229c17e8589107d220600288808fdf22bc40088808b0302d495644518ba205e63f788c68173238c07e80f501720c1434681790fb2109c2f18d031fca039c11881271e424744039803b25fd05e607e80f5060a1a34471928b1162109c2f18d031fca039c11881271e42474403984670b0102e607a80b9080623240bc84509193238c3ec40b981fa154c2c48905017222f2458c5530b1222c405c88c891c71c2c435c58911cd215e1fe89fc8ceb19d426b470f91c220044824247a2ba196415582a904e63a0c12386088cef215c53e88808ceb19dc1f342998b8e0a6219ec5d1118d0ca6395886a81fb03d42f0872b08521c8c36d93ab0b3638ac3288329080a03f478a85ff0cea1c3c36783e7067a2a9246ec50b1095236e01d8aac8d4f3a0c3534199883e0662088c1e10221164e37c859291b316cc9f348c78b5e4d1a34dc69b1e01146e1fa851a8e6f0edc39b433f880e0cfa11dc4230475048621681208a670fac29948c3800a275204ec0550139230617f8e808673324c137842505fe4b642008338916b0fb488c489788362b72432c1dd26dd211e0e48918902f104453347f38832106c4b740f581ea1cf62c4890281eb1624473873d01ea16bc071927080a3106402840f581ea1f662c488c68ec709c413984d68e7b284c07a858911861c2e2d7857188420e7228ec8010cfe43aa07ac0f50fb215c428e870b0b5e17449a38805101e1fb439a81410e7a1d0c3b1473d93c2283c1f68efc8e17236439e88e88a3b03d43ec85710a3a1624385405185e219fc028470b8b5e17449a38805101e1fb439a81410e1623744718493160a236c0bc884481eb1f642b880f50a3919b6203866c8ec74cec4ed451d8b5e17449a388050fda050440787350aa614743b187f326d228323f9c933267624ba3b1c8b5017223a228ec5af0ba24d1c40787350a3a10641d7843d07e20fbc4a9470b88320bc486946b387da498228ec5af0ba24d1c40287ed0282203c39a851c8ae31f6417c85d10b5e4d1c4078735100a1fb40a085890a3b23d49b488bc81eb07ec2f380f486c72ff426f8d2282bf031c06088468283178c77090790d2615c207ac36301e902e637c81f30ba216bc2bf9347100a201c3da876b10621d4c6c987f51b0e02e40a0815f0d661d8c28e4655a3a208c21b1cef90362178c21a8179238e1034398865482f3178c1b18179018a02fc19891d1045d05e62f1836302f20d348e883310e1515c606c857082f310240bc820e8fb3162447d478f88ce00fa39ec5d10e851c2e6bd83dd102e4e5213cc4d504f11b665bf93408d5f043c5cc469f90ca4ca2336c8310cd91a7621193448d372a5c7ce83810ad91a0e0188474800b001443c408d95561524046466da25e1cf2196ce0914e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffc2bb83b723d6280c536826d0df235cc4a7816f0a6202b440083fb0cfe0a42002c4f30b5e244c48080df008210a444081e5000a36d4182892313b235cc4cf4005800a19de3f78dbb0ced079606f891309e616bc4408041076e243c0f2873a922727f44b04881a3d601020f2d03b02de14c405f80c511a21ee403f81e48e771a342f385010a2a1cec440427f810a09fa44fd39703d91e66434896b2372244a148c82f106e1ecc3cc83111b1e0a42429c00510a6227c6b9887c921f269446149018a161cea47dc1771d9122f62bf8a0090ff15fc43f48898b6216cc48947718afe259a35fc137223604ea2d6c5b30b5a243a308caef1ac917462809348873b4c0485640df81be13cc2e887710ba610841ce8a55129e16cc35f83ef1112184453648898d7e24041f785d30afe161c5318a5f02ee448c0458a47074a453444b439d89e61dc406f85d111120e7445e85b301c6140493848bd8842254c1f88b710c250e76279842114b216c4280839c91131dc427980df0ba222242c486bf0afe22f440c8040917b23fc71d8d7505161efc9b48a448b1316242bf88bd1032252a444c5890afe23ec40c8a508ee327f44c889fd09e6037c2e885e70ee21cc44c389111c7e2604435d369104f1f1c3cbc7e906791dc64fe8827008117463b885d1134a15da3b8c7710f2e2954536805114051e5e8d085778aee24023b8c45b008117464d2804081bf27f427985d113aa001443885e701be32b440c8771000a21c418580fb01c6303a3b8c00510ce261c4b4898d122216b43b840df89e6037c385c5010e1519e62688abd099514de2bf89fe81bf27f427985d102de275400288710616179c413868d0e62346c62493010a6e2c845c580df184d14de2d792770f9a356c20c908f0f8214dc3cb867912cd209e40c87a489e7282443584f31112209c1db8177267a161c50a48898e0221ac53884f3104e2a3c4ef8d73126113ce4fe886b14e225bc2e985b1039213cc509893108360fc4308c6130afe35d46b2822501361dac3b987c1107618449d0409b8096026c10244f389e61bfc2f38731114626943468cf90afe4a52279c96f09e6284c4988105111113ce2ba85870afe275450c8a150bc2147c81d81f908b6172459091a9000a476c2d4846709e529c65388575143529c650f886b1032209a533c8bb03dd26a601e89a8941f181490546ad8d5a0c8a2eac5d51fc62c8a505c5e5086a3c7c59189a11e9d0e5e2ba8a3683470e5c54f874f02c216640d142f185e227fa3cac43520f22b0437181b90f2923be477817311de069c04281e693fb0e1c2ba933f13a921de2ba89d48e0315d446143f3883621da19ac31307e61f0438087a906691c0637c87bf0f821ecc41887008df702140f186fa93f33d3472845b7833e48b2129c5b704a527860068009038d1c3e0938fde843b278410e870e93c3128425684af177d27765d181d71881276e61781d11725263e5e6849b178924ce01d8470925f01940df4919801600248fd490b80163bfa482c08701020052481c1451cf123e60638b2891ef4274039473da5361cf23b1c7630b5123d620c905091e706a40cf915c91e30c147ff48efa37e40ec19848ed9c26165c2ca8231045e0f6c075833116d20542474d2d311d10b9e173848491d303546f28e8891cf03a48e648e3863e059489f48e18dca0e6246fc3b106324acc3318f090c964d7a46ec7171d0e2c5246ccc851ca23202083c417020d23563338cb485b70f9c16d8398919316f491946a787b60f8418e921c869b0c041379138848f0ecc12340ef860209bc07741a381920cc41a681a30d4d231e060915d0f7201fc0f647d5881e09bc1538daf0866366c12287d50d2e1a54406859b23910b0e0d682c2917f471471240efa38210c4077425f8e62097a36cc57314c909fe03f801484bf179421a9226848f228c18c8d8b02de10248638ec081c310cc180826f081e09fc07683210db2388c123825f0d2e038210fc0d9043e079a45dc16302e6005245cc5cb1b1645ac8b69169151122de0c680d90ad61c5c8af48b3874a29ca42ec3a503311fee1df80968a33176c16c42538a32094a3e7c243002905a628f85c10bbe1fec9e080f10f9e05a47448326909719cc5914655881641a22f1c5e30ca921162e0854a907f457415448339c5e478492d89bc905b0c046d747dd86320d6a3ecc0010dd21bac676473da13a0ab2387cd4509522f32370c48506ba49ea36cc26f08561f72360d32b17750b9e3298df105cd1ace269864d0995156e46283e10ab5026e09f809a8c7b0e6c9d0460f83f2103403d45f9a79e35b22bbc0410bce15dc31e42c3885e1c9c16183988a9f010c3aa42f585ea22ba270c5c70cf61c242a784e08bef0ec47fe45d1808227522a7c45d0a9d173e94a8a688ae314042b8438780823fc21b9c3311f7106d62038af104e210bc18c81fb1c92091412186e1036a2c8c3ca8fb885fb194408942b984ea217213bc801140505066dc8a5881df03bc8a593ba81731efc30790d28083162405c88dd017216240208277057217444638805101e1fb439a814110960bdc869841711e90ae613b80b90bce1454002858900821744463880710620bf415c88fa85fb174446388070ed629f4069883f016a2f9a15cc3730e1d09de05c8832837719cc13b84d6817301042f193230171) (ReplayFast.packedGroup 6 0x1be4919369137d012e219854d0a9618a42ce8521162a1c9c8b2868a800f0e1c082806f114645c42e9800722462a049a38105070e01bc8b88007224627dc403883110022962003c45b070e041403788a322e2012c2d98006809715d44a14007870e01bc8b8810508b6091c45185d3268e20146ba800712722bb44a14007900e1dac4028d750ba614ac192838703920fe41038205016e02bc0b782250446012c09f800688b70c941c38105114614ac0e4881911f6116c94b899f13b210f449180b98b62106c2e980b90a63026c9cf443d870e05dc3b587730f8220ec95893d7073610f222dc325070e041403788a322e2206454085d30a5607244fb8a5907f6200441788391aea1d045208945083e088c04dcd7501360892123c57513e906966ba87bf252e184c496936913e505be20f8a40804b00944b04105870e06940b785e70866041421b85370e6201bc2988d8b08b6091c06285950e462d0c6ed84751992274229bc387234206960d28536869715d43c441a5804a06943d2431d8aea26420fbc76b100e4d1a0d2c809070e041420d857f0aea298c14588b3148904162bf838700de45c4528406f870e07dc037840b020a05dc72291d70d8a4aa41ac835b1fd2153431488dd24324af2082d1df070e01bc8d0838703ee01bc20581050d86044c2c4857f13fe16cc42741138aea1d2a082c31907660412037c06f153a0692037c113004a4b8418e834b0ba601bc42c85ad8a0246da037c387034a05dc03781130aea275442983b716ea1ac4012831d0696174c97092d50a0b20e43f49346869721a46b9884c863b0e1c0d2817702264b84037888310fa21441fe83b716ea1ac438182bd8f2e20e20d2d1df0227044c54e811300de069418e85d306960af445391b90b5e1d1449f434b870e05dc43b8ec915021d143c7431d834a0e1c089817700de009418e83b716ea1ac4444879925aa1d7c41c431da37224320d2c387022605dc03781a5063a0af41a584558b6216cc496434b86961d144f9434b869635ac20f86c1100d0c761c38a810aea2754764873a834b0094444890912d619dc4038d6a822701bc0fb8025070e179c3c2840902de16b43b88505063a0edc2128d8b25fe1cdc8c684550b2e165476e802b022600841f081a505da460438b85010a2a34c218eca53063914161c3816f0f9a49dc97f80ad0a091dc61c381f70f0a16b40128771117a1e542d887448f0b1b0c3c282bd10864a7c2bf884f869646e420f893a90874a7c3a287958afe27ba15ec387057a07da3c2c6c3253e01bc3c2831d8e8a0c723c2d28105160e1a361c0250f491b063b59029124d19de3b585810ea516b60b7840906320ecc8c642bd876e0ffc18c810585724632037c06f153a477c3c2806f153a10dc01286c080df19dc94b806f0836041415e902c8a231efc6ba8e7680df10dc0128387257221dc3d281771d92256422087c10f8e1dac3f4806e887b1ac45ba42bd85ee24520fbc38703ee0edc43b82bd103210f44278511070e07dc1db83b310ee0af440c843d063a107c8d08a25069510f628885d3070e21dc15e8819234207dc1cd841b0b5a21fc1f6843d112e1f040c6876b03ce054c6b388548b5b16bc97d8511870e21dc15e8819234207dc1db839b004a16b428842bd870e07dc1d983b70736009415e816f1b162a740f385ab031a1b04361879506391b0e2e9889707e20fb445e46c1a4ee1f343b8882310850af643b838703ee0ecc1db839b057a174c360817703ce06343618853070e05dc0f3818d15021cec3c787958a02497a3c7d1b912711cee3a289ec8d874a5c44b46c1857a0e1c0fb83b3076e0e6c94f86c1063a107c1a5884e8d834a7c2e992972562225c3e0818d0ed6079c0a98d6725f6215215ec38703ee0edc01282bd131225946b9890c857b0e1c01281f707360edc444851102ee079c0c692b90766110415e87c10ed601be3cc806f255d144696887cd0ee202c442145058a1603d21a5c50501ba0d9a18ec57f147d0af64078735100a35d495b42b98632412c0f588ba83ef0e1c6c2891683d707fc15c41a5a2c2093476d41138a624b1c8ed81c6804b4d2c1c38025022614c401592e882270e1c0128b330bca10c492e86c11fbe03c408988bb0816069420580f1166610c4148918d061e2d9418e802f0d860d62089c5e70d822bec1c3802516661794218925d01e222ec08981a70f2a07dc39d803121ea07ac83886b1253e144439888991201044e360802516660e1c07888bb0bce2bec2f2843124ba044c5a190c906b22a1c351888082272e0c1c340258d820e1c2f380252342102499f8fdf0e62044a012cfdf070e230c07880f31176245c7338b6b004a21dc28f80d30f1e0af2012c34b0049230e1c388c31fbd243e06980aa920326ec4e78a111381230e07880f314cd2206373830f1d79069618c81a4869f0d3c77947ef84ea22ea0fbd03b03ed07ae0b981eb0e762c941ac473b811207aa360c387150621da1b2c365137d1a5e34b86df1b8d064e0c9819113011a7673291048aef1b04995932726490b766fc8f84822710c40fd80d71e060b7434b8112863b0f8418e8b1505c90b862f2908285230b8474e8b5084db0c0413784072429079603285d481bf0ffc34e40418aea001606f80050082230c1828ed90aed010627989fd01be00144c8842103ea)) (q (ReplayFast.packedGroup 6 0x121c0458247034a25d413684331b3615fc36d820f130a452c95241a5848e001c00280ef0602068c15e831d034a101c107845126d21f046dc899688a315fc4bf431d8346091c003800501de038422a831c857b091c003800501de09bc18084870116068c21982bd063a09b40bb8d9b0db6452c0f3431d90d625ca15ec00701de4924107857512f1083e180820e848f091c003800501de261a123c005057a179c398831d000e03bc12342bd800e001407780e1048f091c4c040eba4920eea002c0eb09e61c2c07589fd0aea00144bd40eb81d60af422881a2857b068c003850f060a466415e8a1e8a1f121c07581a30116143c0758a1305de17440d1450f9426141e20d850681d7001c24380eb12c20c14200919905f6022c7ef8ef9267e039c5058e1303ca133c06389a881d715d407589870aea03ac4b78419104e48a2075c325090e3f7c99f8b8301ce03ac3a58de507764cf215ec2bd1b51142e0d381e68a0f0eac09a4505877607ba27cce1304d1138638b856a890f161c4e6445b8e2e26ba1a6ca2926d2288a194ca4114a245cc2e384e124c90c7600380ef1c7e0c72135c807106236a452c415b9b72056a107c3b31711068e00385e703460c142008329041e001c0d182fb137e0ca4200830512a61be42148db5126a215c18985750d6e466c4a7882f106a20dc54187ab0fce24448b981f5083e08dc3d9826b054a0a9c056867b156d083e56c80c9134a083c38d81310276058428791391d06018441488c50f2247a4154433d80d64532194c0070652068e00389231bd213e449180071bd244ac1a681a308b61c2c50f8a19266a0cf20d1c923000e0324206820f02a62a7c2d5912b134a068c4bd8af5132d116e38584f2887b0c042f0915f087a1c5c06380c10f7215aa22ac301086609b46cd87d50db619ec34286a7002e365221ec131269a04da15cc3b305710e4e850873c87170ffc46f4051801e01421a5c3eb0b110a46148918e84db031c13642fb880223c2002c3250009053e0a786ac853310cc3dd413587de04d20e7c5c9072505e61f0838a80eb07f44084051802601d2003c2fb0ba605e42d7800700a227a428287f480a301440bc8a0680a3245c2e38051151e05e400393ab053215d449489e7039e22a217dc53102f30bec1a585d302f229f214cc0510532245a1a5c91700a22a3c49142fb80a2245c54789fd05f624448dc886685f7014448b8a8f13fa24446b98997053310a420285c70e5643fc866854327561c4c90c8f151c0a1c82128d3991afe0052124cd3719ed089635981138cc6134a07ec249202607ba07ac89f03dd014602889f7044a094407a85d30b5e0a6405a850b0bd2201c3f28575087a275207ac22504a205c42e4811300a207e44fe8863016a142c2ba858701ea27544c189890a3e03f214cc11300a22272128c05109f1044e02882250bce044c8b5868d0e62084c67c411380a2001c2f381130d22234c3988cfe82270144112811305f6292a109c67f14b1014614c8051067a106c40540518b5e084c14c8051000e4bec43d421385320144112848704260d2c128934311790d2e10985af000e3b0c2e985710f8e1fa42f485070696115422d457194ea084e0038ec3083627ac2bf861313ca35d46b2818d042615d44f34455811605c499e81e70736115214cc0510a6103f69a0829901f901462b885af00a2001c2d888b1112515c60288877044a27f4003897b0b5e219c17b80b50a160eac22087c10fca1e9421ec641157101461128007090e15c402883ed0756209c8f340518ba628f49db857d00a21d0c177816102da13cc27e85070db610f409c4571844a21dc4fe857104261e922b8c1a1035623448c187a4842705c428f82131ea207a40f383d5017e01fc37d4487844a16bc43b800722d6121c17d85710b63140420d85d30fbd15c62bf85871459121e112887722d627f42b882fba33e37240a1807f22d60bec243425182e22ae47a88037017e21243dc8250890f39a423e84cf0dbe121a07ec0fd01a115f620d857c88b310644b84351892605c47a8835108b22342089c22522d6044a2d6c8a516f628622c4c41725c915f6400867f105e2b346ba839b0c2115c64c5857d131914de2ba8a268a6327f44b44493833e238a22dd34313f511560c6889688a316cc2b8422588a2174c11284550b6616b44fb4455844a2512228c9fd130e08962288917000e248c11289e90aea280c92489f1048f209c249422588360894123445193fa25a4488845114f910f604589b0848f001c4da4225875629ca0d2c57f12ed05be1d28a22827f06240fe8eb8820b119c2a690f3007d02e663c85571aa902de6288287188d02be27e813881372954037c57314a1012e4f092d31bce0352020c173011207ba012c4d70b99001e1928041004a04141c388a31246041419283871146116c003804b22460ecc03792970a56072404d843d0171026e2ba8a6c80df24ac22a92970836174c192838702ee14ac0e48b750d6201bc381843d0a6220ba037c5751409012e003845b064a0e1c08288a30a5607240259297013601bc3df87c11aea1dac05789bf15da253a057c0b914922174536409b800e0c941c381051146012c94b841b08b614ac0e48455140e06946b2843d013615d4494409b8836174c04d86128097116c1c3810502ee171c362804b23ad) (ReplayFast.packedGroup 6 0x94c8da82cc81a307b40f3816d00d2082c06880a106f60eea21cc6910d1a39bc9808d1886f707e400389d504d6091c2ed85c50be6079c10381710d2207b4034842f06f60c3c171887106ce33b43758d1c87ef2a5469986ef1ab90fd635886e9152a1bd469a43a18a263b32135c26b048d0e5e5d38ca9021e2fba1c3c51f0a922122103c7190dc6498a0d1c6eb000101a617d871b000e2754541840d00d209bc212820721fa25044de80c30f72068c1bcc5e109c101a617d871b000e275454182470b8a3b344d380690a250d9e1b389d30d6e26ca1b3c6b50d7226da034c00713aa06ac008800f1cd211f4041879301f601a21a6c1610342079a034cf9d00d10cf6861860e85f7091c2e2800713aa269c008800f0e9e3b34129851307761e4a129c6e31cd2144a128c5110881001e00381a5a346091a003c2472326001c12385c50a263aa2003c251048e0694135868d26e20cf400382532306476c7428893147a0d3406e8c1a800f091c003911525d205b4044850484a7091c13581a505f6094a1a6c7bd12c50bee135869126e21a3467a834d0ae61bd417d89e4869b15cc51a433d911e28ac3de89e284a3091c00385530b8a10342218d6d03f2177403d8251029e45e48d8425183f2103403d84330bba269c0088de91ada09bc2e282511c460de429491b084a7225442f889107e2094a19ac5df0c750c762bb89c084a3269c6b6874f0186004412841a5834a089e8c98246834b0cf412385c504d606946f48ea9066a0d3411383ab0d6e0e1c1b38955137e105c18e8968870f219c35b89bf1b121ebc41893011ca5089e0d282470b8a3aa419a833d130e22744df831307420374113434d848e09ac19e81a50b8a3aa419a8367132d0cd612391831bd205c413580070aa64f049d192e90a263b742ea8037105615342fd91a8834b091c135833d066a01bc00383ab0d6e15cc1a681a5137e27fc20b831c86cf45244df433d848e445443c833d138e0d9c6f483ab05f625a42dd923a86cf271c19e8879048e09ac3488007222a0eac1a6836705ee4f421b3c96909f627fa1a6c6b7075617140fc840d00f6110c18881530b7644ca129c5d703ea1be4129433d848e09ac4ec43358ae629a2194c0050db10c761fb843b22b2164419a42fb85ee19fc05a88b51001036e0028992800f001c12380db2346282206dc2472326091c2a980db048e468c00382fb063a0ca41f882bd12f50ca612391a3000e28a218ec247000e468c1358a3c85f7091c8d1800711250bd60028a3885733e84118811b87a62d3a003c553000e091c06dcef9033a10d47ef85c50bbe07e45c38b3f2306029c2d4917d0d3214a2003c0db000e046c15c896f24e6106415b42e98ae6263208dc2b901b6106c2eb82470b8a001c1fb82e902e237a48c18ea924d202b427e843f0f7e1f146ba875b04460cf408d42e981b6175c00383f70ae616b215cc86701b6001c15c8de9086e21c420d86ff26022a6215cc5731149036e12391931426091c8c98987048e464c15c80db000e1bfc0378de9230621c4185868d1716309433f89f68573091c8c9889c848f00144eb4007800e0ae450f40078572265c174824707d60ae417a800715e635d43df843885d30ae445742bd8bae2dea15cc325057209ac0028a1c85730ae4192826b8e5209aa15cc005048e264c00283eb0bae2dec455426b9b9245ac544916d0c4e172c0fc85dd238a424c36788170d4a426c38f4247864a0ae41358247000a2a3c07d9193132a145451886910a060374616426ba26209aa15cca59229e0a660028a5684d71cac45c4247800a464c456423787a608c2107c26f080e3c4400f82a4840f0bfc9aa41f7836615aa0f5c407076607ac15c83191ffa412c3e741a5914a0bdc4ff400788361162002c0050e02001c1c341a384de0bfc419417982f2039208cc1190efd05be02b81be82b719cc2d441418ae623fa09ac9e102f503be7ae848301c301840984025833e3f1a002c3870346001c002826f060208042f380e108020bec87f8c930e8e109409a876101de0e5c2f0869712820a645b0843d0d2a1c5c0748e4f0ad600943dc80c70ecd03be09a8007000a038420081a3060215fc077815b14d103be0d183f5000e00140708747080209bc18081350ec2324c07785d30b661d9c05681f7040d04d6003800501c20c048cc40e181de174c0d18007000a0c042d980e1026a05bc20385010bd20504403416f81c205bc09a80ef034629642e985b30a0217a4403880f10621cd46d4834c82df04d4002800701c203bc0d1820f145216cc2e9850104d617a209ac0ef0346001c0028301090e022c20d8135074a26fc0d18487011603bc00380050602106c09a839b0a0e03842e9820f05d2185c4db40e1834603bc003800504de16cc207843308aa03840b78501034a288429b841f24be178432c8941116e0d9a0d2c1a301de16cc2e98005000e0c04137816f0a0217a440387e50f521dac0708455081e0fd42bf877f25be02b40a992d9054a20b403d8237029e0ca20b7c007000a0384243830108aa03bc0d1808b0836141c0b7813481df001c00281a50e8e03bc4bd8007000a03bc3d28007000a06943a3848701161004137830123321d840778c9307360bec0d18767018e03044c08313132e15d48fc899102a61ee40f341a5800e0014077826f0602))) (q (q (ReplayFast.packedGroup 6 0xab47be8b1316062b5453f82c11475141e1f2876289f317041234199848e177498983530d9a199c093812d03ce073c27883050b4616940a685210a3e2ac486780151c2606a427c8407033113e61a981e7029a1b3409681270b462ac400a81a903de0c141dd419983de0e6c93f84f9055a4a0c29f8577139625744e089bb0332247227cc2951c66251c2bb938b0002272c36b89ba89ab16647da438d90e63b321a9c247025e3aa4045812f0252048c12385f50bba2b6404283050b322ac41c683530807097c4e3438d8b2e116c3dc93750b3221cc1c6872686a7021403f8b65025e0d4c2b583ab8b2e0e1e754824686a7021403f8b650116490c094812f080e0d4c8d68e0900e50ca618280da862709c406080ab09aa2aa2174c07f010a04ac092881f04fd036e4a280db129d0b564a586b512a506f614c872914b105a628f85db086a05a46de8fe5159e03e203ac5c10bba3ec42428ac10c061b7c03a8b23037a0b3a139c5dd07ba09bc13988eb21710a36146898a845b0b544c840db8af6235c0a083ab05d20c4c11680da85d30eac0a085c1124608b48b59267153a460c4cb8ea912d226d405684fd08050506194857905d215ec0a042e985d215cc52d42e985aa07242838387086e154c12f85d70a1a022c8a08ea90b3616ac42e82e905e206340f381ed02a60ecc7b28a4885e30fbc20d889704460e6c3bb920703dd0ba65228a69076635cc0f6804113fe06a40cf8e8300d90b562a982470b9a0ba49d885df0ae610d477c8fdf0baa0674073833104fe0b5452d850d238613442348fa285ab43b450c843709160b5427c82f08b9b15ec46b45078ae617344c685071f8614342bc8a5a8b9b08041d5c57b070f091c1c382470b9226d41d588d70b960d444df86d724a9172e2b989d08b93468c46b45c7a742254a0c3c51f0a4e061a204c5c30e210dee20490d106f63f7c9cb8ef88b6f039c7ef45b3824a3f7a1b6d1bf1142049c2cb8e8c85ab3f7c0738ef9033a09fc16a90ed0b6613e4333830706d916ce7ef80e71df2067413f82d50bbe1b34387866706db0db424e84b31a2113e677c819d1fbe039c13f90ed09f20b5488a86670aee00ec42d850482874ec42ef85c5028605b419893948b63115c3fd45afa536226a2d6ce2d1ebe4e922c8c5df26c90fe608e80f4858f07f475282c70b6d0a3e1fc879b051d16360fd82c91ea62daa2c4cc37173247fc9064587a20624aa2bfce2d048d017e12383d900be441a2beccb71746075462045719536091a00fc40707ce49f400f80c70ae115d62038f6a8ae30f547cd456b83c21bea2a1c3f122a511ce262803108e514de25387cb0fee0012298c1c9040248c228aca9b08b10016002858c8a230014521450f800a2972283c00514c914060bd846e82f305e460544fb878623344238c3689e719845d544e18c8a40aa24cc09f023a48ba243c26f249a36ba22cc5c51b1603420fbc6e303ed0e361c687b888a31b7c5b1422189320882225c61f1f5d10f61f78f9720b102d605980b5122910e61f78824883b10cc85c43f799361abc5f043f587a6406a1cbcb9918b607b40e888d686f7171456d434ba26a079a189c00512a10ace8a7841284bf0dec0e7825f14da001453586f907560fac4a781f31b5220bc41d87ad0e6a39644c8911521da3be4523864314360634189841d05660d2a12fc005039e097c537825f039e17742b98a690d9a14342bc8a6084bf0dec0e7839707ea0fdc9a5825e87ef00141d58da910761cd472c899287eb0e5c6d48573105e1eb41fa911507ee291477c86d70ff90fde2ef911527621b347ef80e7024a379428243f587560e5c6d4883b0e6a39642b9898d0b823aa4286857913150e5e0028951070f0e1c2b9894a870f320c286857912910dee51b8005147217741bd86cd0a1a15e4517437b8ae628ca135c50d1d51073e002914f13ad046e00389d5237e046c8de40d1800e275499f81cf01a2091c00389d504d617141c3426b800e275412385c51d9a0344135837b039e0eec333869110410dee5608f2b0481073e068826b048e001c4ea85db0b8a17cc76680690112131c25e84c3039e404c34686910c6609041dd87b70f26094c185c71704f24ea2114c22912ee1ad44be428d8b062632068c00713aa091c1bd824701a201a492d800713aa176c74d82110b8a09ac07d84331d9a073c348868d03f20a341fa81ab03be37ec99485610e4e1ccc124930106ce0e5a146c24701a201a492d800713aa176c74d821104d6171476681cf0d2207e414681ab03be37ec2258252851b091c0688069000e27542e28b4f07aa03ec0f6828d077508a635b8228859b1bc4651428d88662b04371828c840f160c52840d1848e001c4ea85c51d9a144c00389d501a20fd40d683bb000e275406883f5035a06ac12385db0b8a3b3413581cf00d217cc0f7816d0f72081c86883d307ae0c3c89088710599081e34881f90416385405082070d3e10cc438830b06ce34343778d1c87eb091c2e2800713aa3b3425d81ed0ada0e8637183ba81a3091c068800713aa0dee2e283a081a309ac123800713aa176c2e28ecd039e0342129c3f507ed073e0b8851f1572073c25a856681a309ac348800713aa03440d683bb10410346123800713aa17141a68ecd03ce07b40b680d121a20f5c12983ba859b2e3421c42538dc6) (ReplayFast.packedGroup 6 0x1e42654043807a0c04021804f045e01d2122cb6f1cb908be245822f198e27e4661422f89161294246822f16de09147288ba0848b39447d98cd0845f33ac5d2900b19a901d6021803d045e01d4663422f860213f48a089cd007a2dbc72e824480eb01d4021404f808613f42ee803d060209f4080865d045e128c14e804f174a27349b284cd152e325c0238755040e321214ec4a3139a0c045b7865d09fa450401e8245848a00f4269422f808613f48a0803d0602331c5b7822f048a2e6a117c4fd045e197401e806b09a508be01e822f139909160948244845f12c424b8b9b1f6632fa021c03d0602010c6638cc116de04bc2868e511736330c075c4b31399010e01e80eb0086450414e848b045d0a761808b6f053a394466e429d845e12ac2488b9f1f66333a117c30116de08bc122cfaf00e508be13e810102520a6c08f8b9f18fe153c60b404381d614341808b6f025e040409681270086044e25389cc808739445d08be9183212a47288ba1008609f426f8ce9053a1d5446c40eb82023384097812d024e14345d28bed183a03ac255866719d503ae021827d09be33cc14e8755190901d626c84db19e60a7c5f6404f825204bc67084db17d900f62ee804f0d9a427403a80e32276061420385a71cf2051c1aa839b007a0c0401d85f11d222dbc2e1815304c20c1417783c1158203ac52c84410f821dac2c2811280eb013c130913b01c60c1403a85dd0d9a087a116c597206101d603a8407045a04a402784d502462ac4117835906ae382418d8904845f00c47584075845a013c01880e3060a0f041178eb100e908be641909c845b0c1401e804f04c2071418080e3045e320c1e0909d045a01d4099890b259908be1e181c4845b031c14d92cd00e904861d789c680eb101c3ee404f8a1a3824096812f04c244ec071804f02ee00ec39c8d9f0a7a11c42e085ff09e617ac28382ad07b2101c2d481810026135a027c50d1c1204b4097803d04c244ec0718301060a013c719846f08e21704311862d00ea17cc8ba859d0382152c3cf833f080e0b041aa407588e218b45b7846f0b8238cc70485eb00ea04848ee81c0824307141168d9080eb14f4369850727b1013e004803b1daa3b5c0e28385009e216c1e1404f80ea4e3a01ec0e303f6177c01e812d024e14346de822f046638241ee822d085a0e4c71985c100162aec28f9175009e3df201ec2b7007a177c0fd80e3060a16dc1e083c3024210b42038319007639241ad84d70c5a45041228b6d0a7e46ba15bcfdf01c644ec13081230bbe1b340e289031df100f6318803d1d223a32138c3c100da0f0a085c10b1a55098607188d6848b10bc948422d87a63a5a10fc18509f5081610283ef043e255c47a895e843f0fcc4ea4205924224941028906840f0a6c14e88f6840b0fc41f9417793b6075c0e68b9482274f6c4a640eb81d616142bd8a4e81d703ac20c841b0b0a25b2075c3f108761f043b58d9301b5038e12380e306a60c04075850d267e4ec488a8a0b0baa1342075c24701c6143489d80eb06a60c0418282ef022624c44b78a1314320fbc3f985b90409044e0758305040e044c04d824701d60c0417787f3229e05da089c407048e038c28685f501d60d4c18085db1d9a40ec2cb859b0b86087c0d5915d0266242c741822d03de044c1f3833f128e383478a84cb0aca1c9a089c4070e32159c23d8113055a0f7c964422d83be08b42b3847b04c20f6c1388113a13a09140894271880e0ab41ef835a84c3101c59d8727055a2dbc7d7422d8e32159459d84d10aea3c4a10fcecd0b36165c81d85db080e17d40f38dad0ad20e340b9847d0e321e8a103c0e3048e143489d8305040e0eec10f825f035a1b8c1c6421f860a03ac07182472276081c1dd839b136a14341778a51128a261c21082611b52455c2b98ea9105e0f3c1888a550b2a1b8c3ce82c2840f091c071850d227603ac1a9830103de07b40a291350312457448c40e381d60c140718207149905960a08a6281c703ac0718353048e216c138821f2762120c333857702c9087e15b80eb06020d4c13882ef0fe6087c11642b784e2091c89d832884e3038c123913b01d60d4c18082ef13a209c42c1894884e323bc3f9828d043f0fbc21f87c10ed64f6c0a981ef03ce0e6c0c685d9112d038e07589d106020bbc182835301d6091c89d825f06da087c23b89b5139a1fcc33380e31d9a08742e1873903de0e6c6d089d881c716d43f989b507d613f4138839b08761efc3e087ed0ed6484448889310bb2038c27a427183da06344b089230bb20bc210fc25f0cce27342bb846f0e7205ec29081ee840b10fc3df87c11aea1dac0ccc41b257608140568153043e04ca0bbc9d916a627420b2c14114bd03ae0cc8177048e05c418280eb04be29542ee93650af22932075c19902ca05dc18280ea82cb06640bb82470b8205c40b2817506a60c0418282ef03da13c412f8ecf0a3e231c0d387b903561434138881d056e27342d3866702ee15dc242914f141d0ade87182ad081e26d44ec87f3056d13c618289c684c3453c52c419989f2066413582468333091c8a7824709f206643878e8c83330d4c12384f90332031c2788301060a09840f381ef080614860d683ba85830e143ec42618012002c07f81e703de003420382430766199c0e3826122ea176c28f845b0a0e)) (q (ReplayFast.packedGroup 6 0x1704136437f86fe0ecc0f0836d0116275478c8083022e091c0f184c90bda1c5c2d791e524f23ad49cc859d1d0a16d42ab8bdb18ba137c63245b5997e2f9426f8cd28b3b2d742ce45af8766275408b81e1039e08a611486910499167693a83070b6a303a1b6c117048e07840f18667097e1314263822d2152275498b8f1f0f420ecc88a854d229e09b6114824d86da319a08bc24d022e091c0f1826d045a16021aac5dd048d09b61368117049a00c49bf8a79042e0c1412381e3025604bc9be84711c120aa463d85770c5a168c291827f01564a0c12f899c84db045c289424d849a045c333424d842e045c7ae859e842f045c12381e306aa078412381170b3a15d433385db0b3e016c31c90f51f6237c47b791b50bfa085c1368085024a04bc17482e7162e486412685ae84db045c333859f1ede37c402d8fb10aa608641cd8dab04da11442da459f8b3e33442478cc28b7f044c2568cc08b730c3466e45b7999a044c67845b5860e2c5c115886c8b5f31ec4cc435580620d522cfc49b022632fa2cec59710e643d4854458d897a12e425f865a822f022c43c8305124601ac05980dd0a06045c3ab87591aea1dac230c4611659160e2e08583239d162e2e091ce8b07176c80b84b9045a15a22c0c0310aee11ba2bcc579092a123c6a345799a820c346a945778b824c4a2bac5db045a4dd41c642f58b320bd22b5c6db02050c16123845903c6171422183d5042204ac05f822d0609156e0f181e1048e05442ef8231086244347d0448b8d1a0a945fc41518bbe08c41ed8fa1010a0494198822d02a101de24580768a9f122c32f400589160012231c48b08c511e62458478895312a44e645098a122732251c4a3139912be25789cc8a7715e44e6449f893e273224ec49d1399126e24d89cc892b12544e6448f891e2732256c4ad13990a266fc828883ef17840fb449195be124229bd0a10b5d050e0b0814284bf10dc12f451582021452290c10108b1144625391c88a1f15843c144738c4611ca204c409048d11462f0845089f7195412344f5894e4b2a063c0c7118d0b6e21582da8377029c0dd43a387520e8c4d644a19eba4b8c14f430d89422732183c307007a0c32278c6750b51090e2ed824289df1a3415280b517d501c603889cc879f1a341e7888b17d5139670492b51da614ec36384710a92361226dce911d99134e9cb81c4837f015c79e8dbf037d13460f781c511ad13364e685671b8215da1c9c1e707250e662d285a30ac6157c1cc44b3a70e135c053813089634714242421d939a199c10e416582ca2942255c9d50282271a253c5c3048d0c4e017805b21ea3d7480585db094e101c0488093026e40ec00a82e91d060c4c2d182ab27ba1c2412944a79ede17f485942899bbe3e14171428597ee0a145fa828718010a1614282891a090e9e1d38938894b396c467404389a2010c4e64075899a01d224bc577139912466e980d083d7366c0f5448d8ffe091a243d175048d11560598af88877107c41244218a3e3df2207c3af08790fe68a0824687e718dc1dc8b9887d70c3415d830e87bf0f7c6af86eb1ac50f7e37886e91ac10f3e2c08714872705dc46b42f58b3e17ca14cc29907520bd21c0c58d05922bc455d436d8aae335a17dd13b23460bea1abc5db045a00821aac471260a11ba088c1110bc20e04031869b08a2099a190c6910fb104466ef838122ee37bc03191111e0a0c84268811100020d5428786d70a210d56219916686430e040f09319273607049a591fe82233c141c0848b0222010a16ac18903cd0b0e1ff85f6853b48446dd867c84db07246088c131832078c1038c08820f018445d910e815f1434161401f84da10cc22a8d9b0db64d9c34a862b015e254c22a843304da366c36d93670d2a18ac137803d05c6101c189801f053a091c89280af00c63ee403389450b761be42ee89bf122207d42ec81070eba145c2b480da820f0fc441c80db0e06041c16a86b1278e235a057c26d0866366c36d826f007a0b8c22a84070626007c031829d209e4d9c24380ad064217641aa87530ed235d4057867b054e4a3446b8e3d137d02be2df87530ede1f9c05784e486ab11544ec4321880e115401e843304da366c36d826f05c60c4c00f80631f72258200fc321003d0d4e77c805d1fbd02a605483e6865315ec4ea43118a06138a182c07f0ad50c0e1818247084a4bac396911d06031a341528cf885e30f5c88342c3809e022c1fc81388583189478942bfa74a091a15bc097055b1cb412342a5933e19fc4ec429d885644f2138c2bf221600ec8ee426183b232c2121cfab0be5081e29a85368337101c0cd82a8840b101c01e88f90486066e2ad82a481c700f46db404f8116143409d4043808612bc2568495178d010e4c784b3093a354201ec2470336199c2ee9365053a4504245804f060a0c04071913b04c200f4021869305de09f44e383af040e081456083c1195e31f42c28aae83370a7402783050602038c89d8261007a010c34982ef0bba0ab4094819b26ca271c8a083af00e608141ef8ac1078220820cdc2ad02520a748a0830501c6098401e89cd138e0ebc0398295128e3dbc277827103350ab601e829d053f134c10e89cc853b0984117c50d00f3162c4e6404f8e1e00f4021869300f23be45918c8f009e199c03ad31f1399013e77c8b23191e) (ReplayFast.packedGroup 6 0x4a4097827f09aa040a1a7d03b02160c1c12385db03da13440d5817311761b6c13a834f0a1a04b408183578b460bd4010845b08660bb21a7c10b060e091c26881ed035622ec13a81ff207605cc36d803d0bea0d5c219914105da0d3c38b82498d1a0a9412444698b4e094a0b3c1ed09a20a7c0a28166881f103c4ff443b82164d2c18343f780f2235a1f6c5ff09ad0e5e01d845e8427042c01e821313ed0bf61f783ed125505564a6815502af28d40ab89368547126c5ce42998b6a2e8211ad0a126fa04ea107c11d09a507962db85ed0b7e156a0ddc5950b2e3a3c2b34115a5263962086c113091e356207bc6072186392207ac1e50ade1752079c3d31e9503c62aa8c9e819f0a6434740718a7e4a22036c24700da01c4178914313b101b601f88d7048e0a440fd807105e209bc15d8923240201b44da4071848e0a44178826f05de01c406785df0469033e21c83c1087201c423484a5182101c621c83c105220bc421c88d702020bbc03880f5019e03cc078820f013a043474540f580e2091c14882f104de10e446b810105de0aec7868e65212e401c24c8439094901c621c8101075a01c492d8e65212e401c1cb40cf8546091a038c439075a01c407a824705e209f414882bb01e603c446b810105de033c08a806b098e130c92b8589196a03dc657411587ee043601981c4819f040480380cf07ed03de91e8c7c81eb03d412340b9817215642aa8c7281eb045417880f508661864137843902020bbc791904f200e15440188f3301ee0bf42c58439075a0ee4348810d1a5d03de07a82f104de0bbc21c8433020203dc8ff85dd1e7a390207ac439020204547a28fdf045610e41e084a501ea30a208ac439094a0f042e540f5887212941e0810d250a045427e80f50875045608a84a5173104360868439037613f4177923e83770274608407183760f040dd88d700e216bc2908b988b9732cc08a8b98846b10c48a582348b5f06ec25243a38746072a290c1010376025221dc2ef202110e601f824700ea1484151c29105e20a8c4df892312c2105c21c42a3854610ea0ddc5cb0b5e06ec01f81011b56391a2e5c1bb0b5e4a1a2dccbd302262f0a2dac113173516be08085128877246c4ad89c913720ff421d43358cce125a0ddc101066a091c03a8521007e3a1403081bb0a9b199c2cf4335848e01d42908101066a3c9c177829104de10cc7914335866a00fc234c0dd12c10cd612380750a422e4408082ef05e20a4419a84a901d6199c615433584de0cb49e483d32241043e8d7825280eb01d412382ef021e369a179c6e90dde32e216fce650311043e1778247223a091c16f82f303c20bbc123842525d636d43488335007e04041778ba70212043c73d8e8517dd0bce0f082f305de091c21292eb1b6a040423485150d222e9c084810f1d6e2fba28ac2df048d11a6123842505be0cd6177824725d636d41b342f385de091c21292eb1b6a04045478fd121ae05b49a780690d2207841b381011d360422003c00713a906ee01b8e8a807f00fc0dd82919082271a0ddc03f00eb01d44d582f3133d01d612382ef223900fe1238335001a4f040788431237a4e8c88a85df03f60bbc14885d5007e4e640dd807513423e8c712860108d22d0c265841d0bda16a42948de50a9901d621891bd007e4f040788335001a4e649d185d513aa20ac2e5403f807e01d4178c99f05ee271a03ac667274610c48de803f222a17549e080f1066a0404177826f05e2083c79980370a2601d2178c66707760b762cf803b0ee900fe1778431066a00349e080f10bbe08c48de8515020216bc9cc911d01a62d2c01f85b505e20b7201fcdb521b2130401f81df1b4d16d608080d325d61a3426790b118f6267a2d7c431237a167629d89d48b1b148412340058fa61fe400245839c7211e22a7c7c91026153a07cc0fb01f201747ac455b8b72330a272c0af09c90b4e169892a8aaf0ffc4da428f931a244444590dd051d143e96981328217449412340cd819a155c08544df8eee35d433687bf0c7912665cc81d118b503de07b8f2282b717940ad43fb8b8a001c87b89d483d710ac0f543e1932e254c20d8da284f7181c13d43cf87fa0fec495428f82ae0a3a1b6cfe1108a19447714321880243320adcef901ae3c0c7ef850f02b50c1639491aa849b15b425e838c83c3091c08b83b7076a078471687ff274a3a5439685dd04e6194479590f913aa38141b3824c85fb1ac48ee836684e738b474a918b1e56165c854416b848e045c8928117048e1cb40a8d11f048d045e12381e103c605ac08b8fa102a2156c7054117822e2582114c87321ed05ae041808b06da045c182824703c2078c0b585830736453c77c898704520ecc371832084532604488841726d21f0441893c50f4d05ae1b68117048e07844ea816b00024c5c25e914f1df21774366832107661b5c4c0416b83c23be42c68f1906fe020c045808906da045c182824703c208a45a191650776453c343826d04e61c5c38c82fd07c23a0c1378e7102d649d46ed82cd19510dfe0ff81fd27310bf620383e7164e2c24183849901c909ce20385dd229e27542d090f91bb6093413982fd086649d418382cc85fb0bf4392426d81a60f3a114c9d5022e091c0f083b304da0dfc1aa90f90be6170c114426d8766275408b824703c2130c8a78ea91d66)))) (q (q (q (ReplayFast.packedGroup 6 0x4be2ef8fa1046201541e98fd4824f0abc12341038a1a091a017cf6f0bfa3d74095805b004600bc864824f01260c4c81d82f505d101de00e807680e30f4c88440458e521c3201ed3cd0995008e0938103007a10ec022802300e20bbc4a78991083629da01ec03d004601145014071824e040c177812708821f0441880710046011401e827714d9049e011804502162952086c5fd07da003c2424023848e008c76781270219008e011812d845e091a093c2470bb6095c28681268253147c2ed82710bfa0fb400784850ad2159c3718dea823f20c440082d2821b042c01e8247024e143408689f7128a45046b98a58821b091c093850d004610ec086803d05de04a4488894b0836047c2e18ecc825316f409483cd083625a48a0828e825329dc207412780f2008a091c36319e9047e5a9843d12a5043601183af073601140e4810b060e129448f89c508560c643718eed1581040e1d7802280fb1b142044071860a091a022c57b004500961308c3a8047042c12388d700460094038804500fa14340978127060e040c2014105892e38cc1354103835a079c08180090076125c6f884851f621b946d94103835a079c21580ed092e37c49248189226a0c7c470848481db492439c407d808a01c4123803d00fa04a414f803701aa004c07681ad1d9e0b52076c07d00e200f40228129053e00dc06a80a100864b4c08f80ed08563f8c6ef82ec81db042c183407d82160c1c12384d500e2042c01e80ed02660784159807c81db0114038803d02460b5c14f804301da040c0bd84751582088a081c071021606b407ec25f013503b607680e90246091c01e8ecf0926379416281050db501f6215813302060b1c13f404580e202ac022803d25a604a408f810b048e17d4183842b0cce01f48e181ad15821c5c1c6407d8cce12dc3118037157e3c245ae80d4808b042c05583070cce022c09980e905ae03b456091c3008a188c00a849308e90116085824701560c1c0388667011604cc07682c90856470c01d8377229e042c01e8413008a01f2055d0db048d01c612385c500e201f612390db1d5101c6038824706a2050412385c503f2042c324829f092e04b40938df121a20c1c1ea83d307ae0bb47d88fc5001e176c1cc930680e3091c0918129025e021403f90d100fa135400a83d70155009601188d700e201fc09781290246091c01e822d09aa03f413f88bb004903f61d983190156040c1ee83d7231a07747fd407191ae008c1d982470b9207b42688d85031a06b40d480710356377c41e88bb02e6054c01e8043170a193c13c8511021a03f444391c2835706ac12340718766091c0f681ad1b0a01c40d5c50d256a433c19a40718766091c0f681a909a222ec0b9819f021617d4183842b0db609d410d8e1c8047008c12380710b92066608583ba822f0c1c1dd8433181619e405dc47d191e079c3f7833a80e30bbc01e843b00460e6c12381ab00e2143446b8ecd0b56170c0cc80bb022e150c20b93bc8177235c01181ab00e2091c2868ecd0b86066401e85ab0bb64d9421d810b14b21be41e78705105e20dc41c87e70e8225144fb80bb14a225144c384e70411045e1f08a0680e3091c8a781ab0046235c01e807103321a3412385db021608b47678117060e199c10e826b08a21ce43f084848333091c76685ab073610ec085803d05de084c445858705fa11043df87c11aea1dac10b819880e3042c123803d024e04b409781ab0046199c1dd83070bb6235c18085ed086601c4168831d004101c6219866711ae09242d185a50a4a040c18e82cb0e2e0cec1a281e705d601c43ec431d8a3e16942d1872716be1584280859e8493116c07282ed07ae0f9413a84f08043176c6eb8021215106ae01188d7007a06ac124812f039e1a3418e82c5054a199c135c26b1746127c669431d807a0924346812f0cce0586152816084d72f4424e8d588493042c21d816b04920894237821c844b320c12341ab8046091c46b803d0a1a022c11285fd04d606ac265426b844a17f4123850d011600f431181ab00850896085843b048e143404582491d5e0892124c00b001227840f388bb0775088e2fe81ab89123e1428741979d5e091a0b3c729048d05860b08bc102262f420b0c4a901d6352a07ec73901f9043621d803d05de084c445858705fa106c21f87bf0f8235d43b5858f044502a605485a881fb03f45e4848f178103f6254849d1a7d01f60b082108047235c011807d0116199c085830700fe04bc0948123048e08b426a810301fa120c2cf40fda6fa37942c0407d91ae091c0f68023087613440a281c700ca01744f0803d021a012c07e813316861434238807c821b091c46b84d1007a17240b881670cce1924021812d1b921a3434882a506ce04346a74167848e05062e2826a81fb091c0f6843b09a205140e3806500ba00f402581330a1a199c03e846909a101f6333810b063a097c6c2814113a9008e12388d70876042c01e85db060e0d3c03e850d025e04b409381ed0342008c005827506ae15aa011c4d10356008c39c866701fa176c8a784510d1a1a442428633099a1584124407d82160c1c12385db1d9e01f411684d50866134c0f684d102ce06840cb86671f46188c09984cb05ae159460544d3848e135409181290116021408187b90ae90d3e08588d7060e091c81d834f0246) (ReplayFast.packedGroup 6 0x43dc12342f18b5a091a176ce95048d0ba620e824685c7192412342d98c32091a16ad113048d0b4e16c8246847f08fc12342a18542091a167c2cf048d0b4687c824685974f4c12342c7a762091a15dd1ab048d0ae69c782468567442c12342afa23a091a14dd1dd048d0a3e7e88246850b3d64123427fa5da091a13ed2ef048d09de96d824684eb3b341234271a33a091a130d0d1048d09768838246849323f41234241a276091a108c211048d08e67e18246846f3b3c12342339de2091a117ce91048d08b6746824684471b34123421b8bb6091a10ac5df048d07963978246838317d412341878be6091a0bcc5f1048d05862f78246829f17b4123408b8bd6091a042c5c5048d01fe1868d1e805f07840458085005e01fc0a78cb080ff00bc045802300fe04ac0b0854d14f2382414282a9133d0586123812b010a022c0f08023093615349be8a7922f6382423885c1190231ec154862d09ca08e4676407f848e008c366823500fe333c2478cc080ff12541868cbe805f402c123808b010a01fc011802f0d9a17c411a81e4805f091c011937f02563cac6f88f6f05ce032c0178b1718f60aa44cc414f8936123c6578fd3196904f60f481e103cd039612381c91d7e13440b78ed50a4615da066c2470a1a008c06181052536367c7d4800d02ee13440988ed502c2425a065c1cf128d01ee33784b280df091c21a806f237a235c2c28a510b2201e2037c24714aa01ec12385c100dd02760a091c280f72dcc29d4069848e00cc9cb8145037e3b3c76685c51c85019e1238cdf19d233142518153045a13240e685350dd63f8463280010aca15ec53140639b9a19aa02ac2470b8a1034221824700c6103413780550856232c2fc405580c6015413386050679018e123913b00d20394113805504ba0eb41dc806300ce01ec20681f913aa04f4066407b848e10342e28443048e015489d8069019600240338063030e42a202ac247227601a446b8247227601a404e8227077a0eb402a840d057607e42ee807b0932053c0e08bd9243637b209ed17900f5032e123840d04de1714219821511964f3a02ac247013a44ec034840d019604f47ea805500b6091c89d8069044e02741dc8247044e44ec4ea8069081a07e48d585dd00f605e41d68717019906ce02d8fe2827b091c04e80cb227601a42e285db01ca00b40c385690fae3b32072c247081a4512065c247227601a420682bb0b8a4ee47db409d848e10342e2809d0885030e2678496805300a4831409d848e02740658d6c813b091c89d806911ae089c1e1840d0576171410a80c304460a6c04e8885028a3a840d99397125e03941c4860e81cb091c137842b05da14ac20685c5042a030c113913b00d2235c48f83c306be09f40fc8ea91c2e03942f586dd0a82182c09e8001191a138463e413d975a2ebc5db8bb9027a2ed2072d0b9048d02761238227227601a41e1842b0b8a0e541c7809d0436039204ec247081a171410a8227123e44ec03483c3013a1262111c247081a171410a80c304de10ac17282e31afa0e5410dc7170e3a17ca10bc65301c31214011805b01c1084e02b81308417251c78d420980123f4a0a0c023006205020edc1dd23dd05861c2938e827f01ac0ed8498824b18a434140ed8a1221e2068c2f110f101461238e3f01da06b42ed85ed00a203440f08aa723ee44b4854802d0516168c09f849121421532068c0511c7e03b42f681ad03da0ecc1da866701a2492409281e70bb642a424b85a302f604fa092c1ad03ce07b41d983b500a2034492491350411014692481ad00a2079c39c816080a338fc07685ed0bb606b40f0828b024a021455391f72152168c293813f00a209fa0b0c1ad0cce008c0f681e7092e0ecc1da8209226a018417d81310da208fc346816084133ec456041cb81d612a46a640ed848206b407681e1154d03b60d681e701da08720d5c73908e20fb42a041a983522de40758a8a835312bc2568a8c82873e449d28306828300dc09d4133886a13ea097c41907522b92091c26f102a0b8a08dc72f08b101a68d1806881931cb488040c586b22a1426840a9815213c205fc5710192091c17d85df0b8a046c0a182110886031405f8e13046d0326123837b0191033e9a589aa8193235c2b880c9020201b412380cf0772048c48f8c9a824715c41f540cf8192091c080857100da10b43508e310351032609188d70ae203240978023019e031401185710c360ee41d18c9a825f03240918571025e032c8e98208825f091c2e281230c36049c8ed81331d361c1c11983d11d42110a064c879025e01ac0918571018a091c2e2861b07720504062861b017e17142ef80c911ae0f4c208820b0bc62d9c9c382a50af9050622f8442825f048c46b812f048e03142b885c50c3605041dc83a3173104be46b8571048e04bc0d5840d0d420fcc43781ca8357091c097857110e21e2c34693011745048e0d582471ada048c6e488d70ae21a3498083c3123e32da104c30f073906ae1238d6d024637242b8806d03530c3c34682a51949048e123913b11ae15c40d491c70772048a0d4c023042217142ef939501ce43441e9939d005a04ec286803b01de0cd20a0c09d025608cc7d088650885048e7ef80e70ae2247c17c868d06a6084419383970d220d9c09141338b8a177c15c412f825e015c8fa8fbf0421)) (q (ReplayFast.packedGroup 6 0x5ee28988d702d6199c045867b0046032c03d80cd002e0db4240855d090a157c379839323c60904123416b9006032c7b7854c824b0a6407584a91985044e07582a2821b04341048dfe821b03b4162851f043613e40d485a9021a11c44998009024903b6376846d26fa11bc2fe83690085023e10d84f9011d02466c291ae805f2a0c10d802f01f6020e10d81e1011200bc18f82730192089c2cc87b907ae1004487405b898e0bb2013c667004e001423b859e804f05ac0188d8108e62082010c2270639001602d8091000a008403f81e10dee32cc26c8cb6804300140bd81e10dee32ba002c17b000a330c02d80910756086c010900b0582159a010d00b0436016c0488179094e0eac0bd81a703c2159c2b493af03ba35041ac8366800b086c02d809102f2129c0bd83ab034e07840418005097e159c9d78cb10dea335a002c0050992022410d8179094e166c0d381e1005e008476f81e90aca009c129862f20860d048aa90c8804f03ec43c822b18310086002908d03c22082002c005035a1b8c126400580fe13241d581e1004200142b280271a5a34241b28c74804f1364674400580fe03b410d81790aa6072443981dd187e14d4013800481db187430a8d068107016c048817b043600bc2a6900b01da337202dc17b00b6020c2a6409182f607840e48091011200b40f481e303b63134625900b0226313a0edc55311aa19740ed8565040e1bac69241e383c2024401681e9011205ec2a981c903c615948058205043a081c334421d8dee330a102cc3f022630e20f1c0890cce078404482dc83b7347c69482071899024610d802f012212f40f081db0dee32c20edc21b005e024425e84c719a1069e10d802f09f208dc28f8aab0a920cd40ed809082f7086c017817b046e2aac80b417b82f6086c01780bd03c232c20bdc473043600bc05e938082e705ec256817282f705ec24a830d1a7905ee0bd8d4483332ffc37b8c0482f7123c6a841738936044c69d4171854a02d45fc40a182e21934835828b0cce05c423e864d04ce0282002c00508c502863338171097e12dc326817b05de09d425381c100fe07243318e2502e60a943e880a1221d05ce5d18cc5192a05cc67a417ba67e070413a859b0cce05c425f84b70c9a08dc0bd80231c4a0c1c2198e711b5a159400082f307360284664898d1386094443a417b8392389464e8b97191632a40b9c0471f3105c610d83ab0ace2af40b88173230207840bac4cb043905ce10d83ab0ace070481d807f0616199c9cc84ca82e3086c0b983ab0ad207740b884cb0ccd05c6311830082c7476413c412589f20cf40d4800b1035045e22a87e30fd635d43b984608177086c05d40e3882e0a0a060c51f066902ee27c842080ff09d4253820b046e01fc05d81c1053e078c0ee830f1e1e208203fc07f038208dc026407f818207840f48275046e0494253820b01c6132403f86f50af1038e2b28252818309d4253823703ce07bc0d680c1213a18a407180430aca045c0e08237009a3ebc94c9162822f09d4253868d0c5208dc59c909d03820eec22784011189038e06082370c524a6c1d5821b096e3d5a060c275094e082c14f40bb80763832050c1df04360eac2b4847d04ea129c2cd830f02e6058c38c80a106763a0c34640a7809e027c09c40a183be086c1d5856908fa22ec1d9816302e60edc13a84a70b360c3c0f183790e32045c19d80bb1d0602940508139169621c49808d171a2a13b4612405183820bd425d8ac28073008c7384035806e086c01780391f6200d4242834d0cae234413083d322c500e601180c0806b00d401b821b005e014401184850c06032c07181a1034e157c0b8810509f2121c01c80a7026223a49c281ff06d9029e1f18269014e0db201cc02305ce03a41f1938306d900d601b821b005e008c6f884850bfa032c127824b006a00e409883f50a1605d20b8c0371ee601940b841758246242a0b8c4b1057e0eec1294105804620fa071c377033207b2063c487055a0eea060c237046a0a7a051c3550e4d00de0e7803680e3129c01187391f12236c01d853d06c60f6404581ab0b52029c0518130806f05c41bb80c31c1200dc26887391b3e361413582a506ee07b4268814500460aa403880c701c6100a01bc17106ee030c704804300460b8c29b84f906f6022c1c480c1002e0414135817b02ea11ac01b8f7d1f5e251c714868702622314102851f0ce20f4c12f82e500de242a060c0230a6e13e4704867b05523d04060862d07da0e3409e853d0a82141c1ec832c871b008c33d82a903be23cc88783ba87130ab41bdc02306ee030c171853706a30d5416842e386ee1a34152826a82e30ddc06181a505c605c454783510a0901fe1bd849500fd0dee690848f1a4d0dde1aa802e821f195c0874247839e1a320a1c143048d01160228246825304a4123411b8236091a064c0c9048d0db6990824686c71c3412343579b3a091a08fc11f048d00860108246869f0db4123434587f6091a126c24d048d08a61148246867b15dc12343359fc2091a139c273048d0c7e8c5824681f303e4123431d88b2091a0dfc1bf048d0c4e2d082468487090c12340af815e091a140c281048d098e1318246861f0e34123416982d2091a182c519048d095e12b82468603136c12342fb89aa091a17cc591048d013e027824685eb) (ReplayFast.packedGroup 6 0x34c2013c6012311002e15f802700160bb400180cb076a0cbc002800719260e2c048820b054a034c15680fb04fa0d9c6034027800a3c7a005c2ed0c963b1a002c0050cce0014182800b09f2005c11b851f0976130403193610d460aca005c10b000a00bc1db800b243e089c013844f08921114189805101a203340208bd91cea0c22013c00500b600bc1db83b50076002c05588bf060a2a0c10d8367004e15fc214825d1f4603cc5b7402780be3a2c15280268077193c782834b04cd002e002802f076e002c01d90d9055a01061a281c100a2034c26082ea8077001415680cc805f089c017800500b607b40f781a104e20622017c00500b60c14105809103de01040b6803302260a941b3802781f6301a002c03b060a00140f08027056d00160028477043613e400b851f1f824d8c0ee8aa2804f00ec013857f01060b5c0174027804e00ee01d80ef05d900ee063803b076e0c1403a80f7021232a45cb8ca30d223acc07582370a3e12d49b0410980ea0b3407bc03b076e0c14227848706ce0c1401d83b7089e121c78540c7818e0a7c077c00310f1031e09281e700760c141da83b7018e445c14f8003044e03bc2278449088a0c4c114917907ce042414a829301ee18cc1b5410981a613ba077c29f0006049401d83b5044e04a40f38305076e031c88b8a8301de0422094c03b076a0edc063830506cd00ee0f6803b024b030c2b282be807707b40f781450a2a00ec1568227260503460e0824320de08a200bc27109f2005c43c84f906aa05e40928129085e0c641d98d8506fe131c01c93110522365c068412b8dee328a094c439137e271c0d2841716fa248a092c00f0a260892057c023015e003a091c5851319047e2c28a62821b0a7c08680428227100406440ed80224d82042c003010a09d4076410586760612081c023009e0ddc05382c7013a23b207dc0b509fd03be92d82de81db285c7c240e98d8a054c14d40e58a0621e2070c193148e063c4c8404d885a013411840cf82ae0c940ac81548123485c71283b70121033687e80cb848a15fa055cf1b128e471413f405f80be0b5407d405f81561004085842500be0bfc13791e101963fb491040cb84de0bfc21288c11fda2c9a055c0ab0216496c19c89bc8157100407d802300061afc15a80a50556032c331409590963f7a03bc165017e14c406d40718b9a264200ec01d26121e0403b406f987a0754659404582a6277201ac623032d003e0078003044a03b200bc003070d004628f92c2801f199c0018173053d003600181c08013129c0c5400381de000c0898103001202ac04a88d7002200c49be85b308e218b41aa800d03f208442bd854102522752006c10301de00449be8003006211c42ff85fd0b660024055809511ae008c00681131c120aa463d800f12d10046055800300120034081826b0226008c0778e09055200443a48045054900460898023000602ac004800d020609ac07780951c120aa4124801109a20f0c8eb82a48023044c0118003020602ac004800d04d603bc70482a900e20a92006c0030206008c00b80cb1e2a10cc174800d1ec21a3457f84a70d7a0f5c07490b725e10036081800301963c542198023039e112c7d7862901d237c409140098226040c10b4003815603bc01a80e1012a235c0818e090226008c0018031002200244cf8c7b17ba0332004c0310012003404a88d702063824082867b0199004608980ef000600ec1088023020602ac01a80e1012a235c704824900de033c4918419278623244cf89b5039e066a001c113004602ac077803501c2002400181031c1211c42378e330bfe13e41548c7b002225a410a934b13be03944728f3b066103960958b168023008c08180ef1c12044c71982a918f609244fb84710bfe11bc055803501c2002404a88d7001e09841ab832707a60fa44da88e7025e277a007c24913ee106c49582fd119226d428883af16ee281c72c8a03023e1f02004c09511ae040c70482490226008c004846f1c660aa4007851f0a7a084400880e518f60e6c4fb8a0312d20bf46bb40118012004401183730662084a007c103001211bc27c800f08e218b4089854b1c663824092808b03562c4c24d8b0a824b336c6788bf31912395467c40ef806a038405580e881c3044c08180e081d3040c2cf40358156040c07482b1006a0fda01bc21b09f2384201ac5fd0226040c011803706ee03bc23f8131006a23bc4858471024903a6055812d1356180c089802306ee04c44728103006e03bc23f8003006a086c2fe80e911760e4c2af836d090e11b40b5417386ee0fda0b5c1cb0b7104b609688d6822702ac089412b9d563f72089c1130256040c09241138206008c0b5812b022604ac081907d004605ac5d0849d19a105ae7a085ff270a17f47d48e0921421214162821b090e147c1b681f907b20f9415392d2812b040c01b407f894e1c4a03dc1bf066205ba026c42d035e151200bc66700fe01ec0268017012a0a7a03fc07b009a144c0b9807f094101ee02680cb0cce005c01186e102e5013600b82252535005e045867b0cce05ac0bd85130046032c01b801700f612041b6851f0aba01343ec417b82d605ec0d3817b03f605ac045929b1b3e38cc2688393001a0024289802301964d2c03d8f1506da147c8e581c2834f199c06180cb06ba120424281b71f71))) (q (q (ReplayFast.packedGroup 6 0x31840e68c3d262a37840418237094e445c3788ce2804b000c0078019097e337401580070122068a00dc0070006074c0ec8c6100d230f2009c0230006003c00d84bf010200c400388d700ce04dc1d581c106aa0ab412b81210026009438b8379000201a401d84d91c99009600181c1055a003c040801b0062019c0038c0d158213b41e08c10802706cc009401b800e000c46b801b06aa088c2bd811e8037001c46b80710046000c03381370756344c00d806909d60092038c067182a000c0e084e9183a1c5c0008b450dd23d5460f406780060474007807309720064033807109d233cc26e8bec80e3334c26e8be480cf000c0e083ab06aa0ab438b822326c212aa027c003001e008c6508ca500ce328c02784c500e1013e0118003027204ec5cb8065009e075c9cb8c3480cf008c007800700061974033813902762e5c04f8b5911ae013c0eb8d7d1869019e0118ca500063284007808100ce327c018807189b23272033c023194a000c65084eb181e047426e8bde809b2e8c26c8b9a80970f6c21592a68077019c620402b80060bb477c804d000e235c038934b001e0be40018fdf01ce00ac04384a50782474472180f514161324025807680573f7c21a800f00ea129c9a582f90006008c015813b01ea15949cb81b102be458c01d8b6f216a1b2403a84a70d1a001c46b800f05f2277466485ce809b003c001832b009a471c043809c8127000c0118139041e04ea03ac003045901c600182388057000c0ba800f05f2050444640118022344a00dc0030382001c13a81bb00350066001807118c2019400c81d3005501c600c8065000601c404980751965024e0078087000e000c04982f90472390a049c145001e021c040800700063edc601821b04ae1b8c07640758006076461e402b800632ca00cc093001e000c015800d0706132400c806f000e0ab41e183c1063201d4217800307f2065c2fe862916da000c1528cde8127000c003810b07820d543718223095500ae050802b0136014c007800d000e024c1af801a814315ec032409b8136000c648409b801e01c4006808100ca006403780070006008c78c92f902220dd481b864f1c4e15b405c8c7f1e360c0c1e18aeb00ea0b6c1a3809b039a31b463b82871405026e0018023016e280a038c01900e1024e323858280e3000c5cf406f801e000c0ff81fd120a2a2a00cc07100063184001806f00d6010c0ba800d0056019400c800700370ab41e0401980060444035835f06fa0e1404992d70032006c83a8b8f15c6026c80e4093800604040498a7b1a15024e024800f0202024a04dc20d16a901be00388d700e2000c630806b0006008c09c813b272e01ba049d0af1e0d01c60e88065800e235a015c003199d004e009800711ae008c0018137015a042c06d8121070e16f47ef8b4909f2026c3f992ce8027000c00388d7004604e40068137015a00ac28e801300ca0ab4003800301b604841c385bd09f2026c29c807080c70fbc03140918aca3cfa045c00511ad02161aa85a88107158c6f0407b8d4608ca026c215009901d61aa929c80cb01ec1b9406387fa296202fd01d1b3642c2028c44f030d00c605e84b90062001c049404f83a23162025d09d018900f601e812b03c2326a01ec007007a32842638512807b001c072402f81e20002013c9b513b2248c14e89d0800f0ddc00180230272003c027800700860a7c5ac8027010a029c1d58005005e00f40fb80fc807b001401783bb015d00be0078023009e0ddc0018139000e010c14f8b59004e021405380d5259a427459c8106804f000c112400780060894013800306ee003c003813d0046013c0198139279a2232013c007000602bc002830f01420e82003c003015e001400381ad01420eea003c027039e001a013c3770006008c09c800f009e009c01784f5167200f2017c0af004e0ecc0d2800f0046013c1bb800302724e5c1c3810304162784025910f032a2232013c3770006008c09c805d015e003c05380050776067c00a81410079002e1aa8160800b00141764007804e485c31080170d910016017800500160ddc00381e1055a03244cd840106ee034c05a8198805f002c1bb8878801700bc005835505a6089c2bf82ed055e371400180d310f201d40b8403b80060504198400b855a001400580c3005e025c1da842904ba0bc41eb8288805f00ec011802f089e054201dc02f001600140f690cf0046144c021402f855a002c01780c30076005c1db9191213a2a4c964403b8626008c01d8b83050a0b842138277033a0104028922b22190146005802f01860014011800708ea062430081ef2412424201dc00b005e0014011800700760ed41908a9301a603ec5fd403b801600bc0618005057e2d0c18f8135045d00be0028023000e00bc0e084b50076014409e82bf076e00146f0835505a244d202dc6070d9501462228449076a0edc18980050016077c0328c8f0912181490483e700820b840e3814d066a47141ef40418046029416480f8807700bc0028ddf001607bc0f6814500ca323c244803b038e0a0413b810e8077108c1c883d5219900be002844f03da019424486030c0a323c0f78145089a111c0f28ddf001600bc14f808b029e00ec0e381fb05c223942d48529002e379486192be8077002c9af8a0f04a500be22781ed00460394647800b096a) (ReplayFast.packedGroup 6 0x494c04081490686135c042401583f6129c0b3815a801f000c0368960800f10d420381fb09f2147c14b80bb006e02c40548b470636003c014846708ca005400340298a3e0cd434482b2802b07ec01b846708ca024c18591d0801f07ec21a840709f202a406b8f032136013c19f834e800b00142c289d0800b01e400283af07de14ac1008091010e16f40238083082a0f2c20b80890ede1dac3f387c108820bbc0068fdd001e27c450680c9016609bc33d807700520ccc4da400f800a0ebc0438415001a3bdc0dc8328801b000c4b040058652000c002876d0f561dbc3f380470b7a261c01991c71482138c05b845d0cf6030415981530d62360c28d8a5923ae26d2002c06b011e01a452c80e91369000e006800f000600cc00a4003800a000c02485d9075e0452007c2ad001b000c1008219001a02740238bf2801b012461140058006001420d83ef01190016045800300660034002867b0d26003c00ac0030bb2005452880c70379005600180470b7a17640fa801500ba01a41e485350a5e099200ac0030ee620ec49e81bc801f003c04683e900fe018a007c4150085001600180490bb2026403783c50fe21df40334003802a000c46b8005128a02e4495809f1aea1efc53a89b5080e00c44df823f051607ac00789d48063005400188d7000a251405c892b013e35d43df8a75136a101c2ec83a506c202b44a982a11261000e00a80490bb2000c4988e3b0ef635d439f87bf039e254c03780650d2615fc4a240038866005400189450172027c1d7892b1aea0b643df85c68007000c00a82ad0b0a121c4a5400393aa00540538d750f7e000c1568167128a09644a94003832201240e4821918d6000c6114015802a008419488d6802b089c01080490bb207d42a988d7002a14ac01980311cb626fc20f8e3d031e1dec3bc8d750efa1bf439f87b10f7e11dc27b8079057218fc36a839f06e20dbc4da8053078e0c5c18a807d08f2483c3ed8a590ea2164a018c0490dc62b0416782b90d26063423b8030802b089c15d80c30dc6000401088d70b0a1ba452880150b760312061c02111ae089c2ec89bf1c7a35d43df858514a24cec06140c5875e4a849d040c382ce29a200ac0c514d1001e15c851f09f2001c23e860901860052064c05d21e202da063c5bd008e07cc37c806b0ed21dbc3b987b50fce20ec28b84e31b0e11743588022818b104411f401386aa004a028c35500a1030e1aa8162801b045c006406d80da003201fc03f0019000e001869c81530d5405440bd800609b205ac0b5001902e69da800c816f115400640b386220032058c3550a0d02be0018168815b1e1c00640ab82320032053cab500190296001825a8143000c7a2409f9cee003204ec0030ec9026e939800c81331a040064093800608f2048c52d0019023e9f1800c811b2094006408981620032043d3c50019020e832800c8103000c9634077800634e203ac00302fd01ce00191fe80e3000c92b406f866e0032035d029001901a6101800c80cf2cb40064065960a0032030c8230019017e1aa8b6680bb1d34006404f86aa4762026c0031d25012e17b800c80930374006404781660032021c3550e4900f600180d2801f00344a9800f126100ee006803f011200f497483068067000c0724027801a104421b80270596059c150823f075e00ca01ac3551fbe10d404a8d6911c900ae1aa800306a60a1417081fb055a38ac214800507fe115c01580c901320c2479081431611001e001847b0c9a023c0034033800645b46e4919f17624f8468740318bb20882012c02524a100ae15691b2804f00142c640258006046c1a2402180060082011c4f90a8d007e2188380803b00142d8401185360acc23384b50da6004200dc01d064a006c0678691000a061435c8c42803b29a400dd20112961aec0ac83250d2200140c282ad18a5006600191ff02dd004e00184f90a3e0232007c3f1057900360018878800f000c289810c8007003c0038003001a235c1aa82ad044616140b2400f800607041568013001e000c11b82750056129c346821b04ae19ec01189ab138e248c4b089d9004e137c71d4013801e000c13a84a70d1a001c46b821b04ae08dc085801f043d003e009804f001e000c0808065003605dc01281d1027e319400c804318be41d4024801d18a9006600d801300ca00940e8801918ca136462e81770046000c09d8139013e00ac0078061096e03fc63182b10c1a00c46ef8f8518ae18d42a78664806300cc00380030046086c11b825701aa061484e8aea804b008c00180130276019400d8177006604e404f802b000e2e540e98b99004a018407f8015028e00c410d823704ae03540c2834915d500c6030802b1f0a37843c680e0804b004c032801b0046000c09d8177006600c40ba401b8026000c00d8141004a00c601a80428037004c03280930046000c09d8139272e277400d81d7009a0062012c013000601940498023027604e49cb89dd0036075c003802b0122000400784b70dd62e8200dc0230006004c09c813b013e00ac134811100ba4e5c00c804f0756003c0038101172630cc26c8047187200740a08c31002a18c4180804b00bd00660118003002604ec09c8b9f00ca07440eb8c61272e30f2009c00305f6003c003802300d6020403381370026006403784bf19ba235c00d8cb3004a)) (q (ReplayFast.packedGroup 5 0x11c2de85730ee602ac41d84fd1b5208945344013800e002c008800f128a1f0c4df401180122e0c006400f801200fc006400b80420022002c1fb0019000e00182370b39000e001828d000a14ec4ea933f11ad002600288d6800f022c002c003000e001400884f90245001600282af00060014005828f000e123405e4007800a1234005828f0012006c2ab8005084e0b840fd848d000e002c0bb800f002601041f3814b002a437c0158322802b004c00284271fee0b840fd800700160714007828f0392005405283bf1676013200ac00700160014246828f007a02d4152804517ad004e12e80048023002c003800500a20712007c0090022003c002800b05020a3c00d89b48023001400791c7050a0b8414081fb001607241ff83b105860c646b8823b003e06d413d8b80801f000c091400b800a0ab400581c9001e0d440c2400f844e0012005c005044e0d4400283ff0392478c005800f208a037c6f5400f8392478c00283ff076237ac0fd82e1084e3fcc02081048017001c27940098a2a0012003c005001201e400381c900e6003c00980190016004401682270301004603c800f00124794112400b8016004499c805900e9002e27c82ad057e002c11984c30d52008a008d1e505d9003e0018005000e00244c68011051e09fc0074011839201cc002802d044e060a004c003000e07240048013024500260028515000a004403d842300120ffc00a933907620ab42bf8fa508a500560028011001201ec00381c900ae2a8403882c2801347140044011857e0012004c691212610140f28008801f000c00389112102265a003c005057e0ab4213828505c20724050922b012e0e1400e4005802a003c00280af065100160078015000a0a5c1944005802a003c27c81c9000a10d47ef805f11ca459404a4005804a005403c800f0392001411281fb006e059c0088fdf00b62392002c00f03f6005401281670176009c03c80050392001c2c38cb703920f02013c005075e0e9a012c3510029003e0018987039e000c4cb800512220ebc03085bb12d2003c4da80550d6e026c3f99158801f000c0028911132e16ec1d78015001e26fc0ae86b104c60ca2007c003002a00144888b2102fa265c0308969081a16ec0fc83af0632003c22087c110623b9c358835b22b610bc10640158006048c05f8025000a24ac00a8005128a252c4a983af0096268c8514025804a0054002812703f6252c4a9825503e2038c20c89b5137e365c4984025800a049c4a240158006009400a840b02660a84014809b004d00a60018986804b00540998003000a244200ac003000a005448881f9094e07246e4919f004a) (q (ReplayFast.packedGroup 2 0x10c781928f16864594595922b00060d9c6544003800a002c00781cf101a00f405a848a8003001400680091df206740008013136a005c8be8003029e00d40424003801200340078011000e001421a80030076218437386ab006600e46504013801a001c005800f1fbe036477c818d039e2754299801300ba) (ReplayFast.packedGroup 1 0x800d267e0022000c00d001e001c00086d51fbe10d405183531fc6275401782d7060d0006008800d001e073c21a800104ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29921 : (runProg 6 (evenMask 217) (s29921,get4 s29921 0) p29921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h56 h60 h64 h80 h84 h102 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4297 u20 20) u56 56) u84 84) u120 120)
  have u81 := (R (R (R (R Z4298 u20 20) u56 56) u84 84) u120 120)
  have u33 := (R (R (R (R Z4299 u20 20) u56 56) u84 84) u120 120)
  have u97 := (R (R (R (R Z4300 u20 20) u56 56) u84 84) u120 120)
  have u38 := (R (R (R (R (R Z5386 u20 20) u56 56) u84 84) u102 102) u120 120)
  have u39 := (R (R (R (R (R Z5393 u20 20) u56 56) u84 84) u103 103) u120 120)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have good : Claims4 f s29921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z671,Z5492,Z671,Z671⟩,⟨(R u93 Z1528 93),Z7004,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2508 113)⟩,⟨⟨Z174,(R (R Z4809 u56 56) u120 120),Z174,Z174⟩,⟨Z1102,Z5974,Z1102,Z1102⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7405 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R Z2756 u56 56)⟩,⟨⟨Z353,(R (R Z5043 u56 56) u120 120),Z353,Z353⟩,⟨Z1230,(R (R Z6294 u16 16) u80 80),Z1230,Z1230⟩,⟨(R u39 (R u38 Z2032 38) 39),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u39 (R u38 Z2032 38) 39),(R u39 (R u38 Z2032 38) 39)⟩,(R Z3180 u64 64)⟩,⟨⟨Z506,(R (R Z5254 u56 56) u120 120),Z506,Z506⟩,⟨Z1394,Z6690,Z1394,Z1394⟩,(R u44 Z2255 44),Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z746 u16 16),Z5587,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z7080 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z226 65),Z4861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1139,Z6050,Z1139,Z1139⟩,⟨(R u44 Z1829 44),(R (R Z7426 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2916⟩,⟨⟨Z383,(R (R Z5082 u20 20) u84 84),Z383,Z383⟩,⟨(R u93 Z1293 93),Z6350,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z7689,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z542,(R (R Z5327 u20 20) u84 84),Z542,Z542⟩,⟨(R u60 Z1417 60),(R (R Z6787 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2321 109),Z3545⟩⟩,⟨⟨⟨Z88,Z4734,Z88,Z88⟩,⟨(R Z908 u17 17),(R (R Z5659 u56 56) u120 120),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z7197 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u49 Z2588 49)⟩,⟨⟨Z276,(R (R Z4921 u20 20) u84 84),Z276,Z276⟩,⟨Z1167,Z6122,Z1167,Z1167⟩,⟨Z1856,(R (R Z7445 u16 16) u80 80),Z1856,Z1856⟩,Z2989⟩,⟨⟨(R u1 Z415 1),Z5141,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1342,Z6438,Z1342,Z1342⟩,⟨Z2180,Z7738,Z2180,Z2180⟩,Z3337⟩,⟨⟨Z561,(R (R Z5363 u20 20) u84 84),Z561,Z561⟩,⟨(R (R Z1464 u84 84) u124 124),Z6843,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u109 Z2356 109),Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4772,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5784 u56 56) u120 120),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u38 Z1729 38),(R (R Z7299 u16 16) u80 80),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u39 Z316 39),(R (R Z4962 u56 56) u120 120),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1193,Z6198,Z1193,Z1193⟩,⟨(R u38 (R Z1945 u37 37) 38),(R (R Z7464 u16 16) u80 80),(R u38 (R Z1945 u37 37) 38),(R u38 (R Z1945 u37 37) 38)⟩,(R u127 Z3043 127)⟩,⟨⟨Z486,(R (R (R (R Z5204 u20 20) u56 56) u84 84) u120 120),Z486,Z486⟩,⟨Z1362,Z6538,Z1362,Z1362⟩,⟨Z2231,(R Z7842 u64 64),Z2231,Z2231⟩,Z3417⟩,⟨⟨Z599,Z5429,Z599,Z599⟩,⟨(R u93 Z1493 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u127 (R u109 Z2420 109) 127),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z696,(R (R Z5517 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1532 93),(R (R Z7038 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z182,(R (R Z4822 u56 56) u120 120),Z182,Z182⟩,⟨Z1111,Z5994,Z1111,Z1111⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2782 u120 120)⟩,⟨⟨Z359,Z5058,Z359,Z359⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z6310 u16 16) u80 80),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u38 Z2043 38),Z7606,(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z3195⟩,⟨⟨Z510,Z5266,Z510,Z510⟩,⟨Z1402,(R Z6706 u64 64),Z1402,Z1402⟩,(R u60 (R u44 Z2261 44) 60),Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z767,(R (R Z5604 u56 56) u120 120),Z767,Z767⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7120,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z4890 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1144,Z6066,Z1144,Z1144⟩,⟨(R u44 Z1833 44),(R (R Z7431 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u113 Z2933 113)⟩,⟨⟨Z391,Z5096,Z391,Z391⟩,⟨Z1315,Z6366,Z1315,Z1315⟩,⟨(R Z2133 u97 97),Z7699,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u127 Z3293 127)⟩,⟨⟨Z546,(R (R Z5334 u20 20) u84 84),Z546,Z546⟩,⟨Z1425,(R (R Z6791 u16 16) u80 80),Z1425,Z1425⟩,(R (R u109 Z2328 109) u125 125),Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4744,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5703 u56 56) u120 120),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1643,(R Z7237 u64 64),Z1643,Z1643⟩,(R u113 Z2602 113)⟩,⟨⟨Z287,Z4935,Z287,Z287⟩,⟨Z1177,Z6146,Z1177,Z1177⟩,⟨(R Z1865 u108 108),(R (R Z7450 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z5153 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z6458,Z1347,Z1347⟩,⟨(R Z2184 u108 108),(R Z7747 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3353⟩,⟨⟨Z565,(R (R Z5371 u20 20) u84 84),Z565,Z565⟩,⟨(R u29 Z1472 29),Z6851,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u109 Z2362 109),Z3619⟩⟩,⟨⟨⟨Z139,Z4782,Z139,Z139⟩,⟨(R Z988 u81 81),(R (R Z5848 u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1754,(R (R Z7305 u16 16) u80 80),Z1754,Z1754⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z329,Z4977,Z329,Z329⟩,⟨Z1198,Z6226,Z1198,Z1198⟩,⟨(R u39 Z1983 39),(R (R Z7474 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z492,(R (R Z5218 u56 56) u120 120),Z492,Z492⟩,⟨Z1377,Z6562,Z1377,Z1377⟩,(R Z2237 u108 108),Z3451⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5439 u56 56) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1500,(R (R Z6940 u16 16) u80 80),Z1500,Z1500⟩,(R (R Z2459 u16 16) u64 64),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z719 u80 80),Z5535,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2525 49)⟩,⟨⟨(R Z190 u84 84),Z4831,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1120,Z6018,Z1120,Z1120⟩,⟨Z1821,(R (R Z7415 u16 16) u80 80),Z1821,Z1821⟩,(R (R Z2786 u102 102) u120 120)⟩,⟨⟨Z366,(R (R Z5069 u56 56) u120 120),Z366,Z366⟩,⟨Z1254,(R (R Z6319 u16 16) u80 80),Z1254,Z1254⟩,⟨(R (R Z2078 u102 102) u103 103),Z7654,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R Z3207 u125 125)⟩,⟨⟨Z519,(R (R Z5299 u56 56) u120 120),Z519,Z519⟩,⟨Z1408,(R (R Z6733 u16 16) u80 80),Z1408,Z1408⟩,(R u45 Z2301 45),Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z773 u80 80),Z5633,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z7188 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2558 113)⟩,⟨⟨Z261,Z4904,Z261,Z261⟩,⟨Z1148,Z6090,Z1148,Z1148⟩,⟨Z1837,(R (R Z7435 u16 16) u80 80),Z1837,Z1837⟩,Z2946⟩,⟨⟨(R Z400 u80 80),(R (R Z5111 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1327,Z6394,Z1327,Z1327⟩,⟨Z2145,Z7710,Z2145,Z2145⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z551,(R (R Z5342 u20 20) u84 84),Z551,Z551⟩,⟨Z1440,Z6820,Z1440,Z1440⟩,(R u45 Z2332 45),Z3575⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4753,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z934 u81 81),(R (R Z5734 u56 56) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1653 u80 80),Z7267,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z296 u102 102),(R (R Z4941 u20 20) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1181,(R Z6166 u64 64),Z1181,Z1181⟩,⟨(R Z1869 u108 108),(R (R Z7455 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2997⟩,⟨⟨Z455,(R (R Z5183 u56 56) u120 120),Z455,Z455⟩,⟨Z1353,Z6482,Z1353,Z1353⟩,⟨(R Z2188 u108 108),Z7770,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3366⟩,⟨⟨(R u44 Z574 44),(R (R (R (R Z5399 u20 20) u56 56) u84 84) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1483 29),Z6869,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3635⟩⟩,⟨⟨⟨Z159,(R (R Z4788 u20 20) u84 84),Z159,Z159⟩,⟨(R u93 Z1076 93),Z5883,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1761 u97 97) u102 102),Z7351,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R u113 Z2714 113)⟩,⟨⟨Z340,Z4989,Z340,Z340⟩,⟨Z1203,Z6246,Z1203,Z1203⟩,⟨(R u39 Z1995 39),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z498,Z5233,Z498,Z498⟩,⟨Z1384,Z6586,Z1384,Z1384⟩,Z2241,Z3456⟩,⟨⟨Z618,(R (R Z5450 u56 56) u120 120),Z618,Z618⟩,⟨(R u29 Z1504 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2483 u80 80) u108 108),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z724,(R (R Z5568 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 Z1555 29),(R (R Z7076 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2530 49)⟩,⟨⟨Z194,Z4842,Z194,Z194⟩,⟨Z1128,Z6034,Z1128,Z1128⟩,⟨Z1825,(R (R Z7421 u16 16) u80 80),Z1825,Z1825⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R Z377 u16 16),(R (R Z5075 u20 20) u84 84),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1281 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z7679,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 Z3244 127)⟩,⟨⟨Z531,(R (R Z5313 u20 20) u84 84),Z531,Z531⟩,⟨Z1412,(R (R Z6782 u16 16) u80 80),Z1412,Z1412⟩,(R u109 Z2315 109),Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z5643 u56 56) u120 120),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1627 u16 16),(R (R Z7192 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2577 49)⟩,⟨⟨(R u38 Z265 38),Z4909,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1158,Z6106,Z1158,Z1158⟩,⟨Z1848,(R (R Z7441 u16 16) u80 80),Z1848,Z1848⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z404 u80 80),Z5127,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1335,Z6414,Z1335,Z1335⟩,⟨Z2156,Z7730,Z2156,Z2156⟩,Z3320⟩,⟨⟨Z557,(R (R Z5352 u20 20) u84 84),Z557,Z557⟩,⟨(R Z1460 u84 84),Z6837,(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u45 Z2336 45),Z3595⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4766,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5748 u56 56) u120 120),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1657 u80 80),(R (R Z7295 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2616 113)⟩,⟨⟨Z300,Z4952,Z300,Z300⟩,⟨Z1186,Z6182,Z1186,Z1186⟩,⟨(R u38 Z1936 38),(R (R Z7459 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R Z3025 u63 63)⟩,⟨⟨Z475,(R (R Z5196 u20 20) u84 84),Z475,Z475⟩,⟨Z1357,Z6518,Z1357,Z1357⟩,⟨(R u44 Z2199 44),Z7782,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3393⟩,⟨⟨(R u44 Z581 44),(R (R (R (R Z5413 u20 20) u56 56) u84 84) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1487 93),Z6909,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3642⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R (R Z4795 u20 20) u56 56) u84 84) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1088 93),Z5954,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1789 u33 33),Z7375,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R Z2731 u125 125)⟩,⟨⟨(R Z349 u103 103),Z5005,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1223 u20 20) u56 56),Z6270,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u39 Z2002 39),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z502,Z5241,Z502,Z502⟩,⟨Z1390,Z6606,Z1390,Z1390⟩,(R u60 (R u44 Z2250 44) 60),Z3463⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5469 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z6977,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2490 49),Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z693 u16 16),(R (R Z5495 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),Z7024,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2511 113)⟩,⟨⟨Z176,Z4811,Z176,Z176⟩,⟨Z1106,Z5978,Z1106,Z1106⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7406 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2769⟩,⟨⟨Z354,(R (R Z5047 u56 56) u120 120),Z354,Z354⟩,⟨Z1235,(R (R Z6298 u16 16) u80 80),Z1235,Z1235⟩,⟨(R u39 (R u38 Z2034 38) 39),Z7503,(R u39 (R u38 Z2034 38) 39),(R u39 (R u38 Z2034 38) 39)⟩,(R Z3181 u64 64)⟩,⟨⟨Z507,Z5258,Z507,Z507⟩,⟨Z1395,Z6694,Z1395,Z1395⟩,(R u60 (R u44 Z2256 44) 60),Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3841,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z747 u16 16),(R (R Z5594 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z227 65),Z4862,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,Z6054,Z1140,Z1140⟩,⟨Z1830,(R (R Z7428 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2921 113)⟩,⟨⟨Z385,(R (R (R (R Z5084 u20 20) u56 56) u84 84) u120 120),Z385,Z385⟩,⟨(R Z1304 u81 81),Z6354,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2116 109),Z7694,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z543,(R (R Z5329 u20 20) u84 84),Z543,Z543⟩,⟨Z1419,(R (R Z6788 u16 16) u80 80),Z1419,Z1419⟩,(R u109 Z2322 109),Z3546⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4735 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,Z5667,Z926,Z926⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z7199 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u49 Z2589 49)⟩,⟨⟨Z281,Z4926,Z281,Z281⟩,⟨Z1170,Z6130,Z1170,Z1170⟩,⟨Z1857,(R (R Z7447 u16 16) u80 80),Z1857,Z1857⟩,Z2990⟩,⟨⟨Z429,Z5142,Z429,Z429⟩,⟨Z1343,Z6442,Z1343,Z1343⟩,⟨Z2181,(R Z7740 u64 64),Z2181,Z2181⟩,Z3339⟩,⟨⟨Z562,(R (R Z5366 u20 20) u84 84),Z562,Z562⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6847 u64 64),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u109 Z2358 109),Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5839 u56 56) u120 120),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1736 u33 33),(R (R Z7301 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨(R u39 Z320 39),Z4964,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1195,Z6202,Z1195,Z1195⟩,⟨(R u38 (R Z1946 u37 37) 38),(R (R Z7465 u16 16) u80 80),(R u38 (R Z1946 u37 37) 38),(R u38 (R Z1946 u37 37) 38)⟩,(R u127 Z3044 127)⟩,⟨⟨Z488,Z5209,Z488,Z488⟩,⟨Z1365,Z6546,Z1365,Z1365⟩,⟨Z2232,(R Z7852 u64 64),Z2232,Z2232⟩,Z3420⟩,⟨⟨Z605,Z5432,Z605,Z605⟩,⟨(R u93 Z1494 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2421 109),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z714,Z5526,Z714,Z714⟩,⟨(R u93 Z1533 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2522⟩,⟨⟨Z185,Z4824,Z185,Z185⟩,⟨Z1113,Z5998,Z1113,Z1113⟩,⟨Z1818,(R (R Z7411 u16 16) u80 80),Z1818,Z1818⟩,(R (R Z2783 u102 102) u120 120)⟩,⟨⟨Z360,Z5060,Z360,Z360⟩,⟨(R Z1251 u120 120),(R (R Z6314 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u38 Z2045 38),Z7610,(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z3198⟩,⟨⟨Z511,(R (R Z5273 u56 56) u120 120),Z511,Z511⟩,⟨Z1404,(R Z6710 u64 64),Z1404,Z1404⟩,(R u60 (R u44 Z2262 44) 60),Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z768,Z5606,Z768,Z768⟩,⟨(R u93 Z1590 93),Z7131,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2555 113)⟩,⟨⟨Z244,(R (R Z4894 u56 56) u120 120),Z244,Z244⟩,⟨Z1145,Z6070,Z1145,Z1145⟩,⟨Z1834,(R (R Z7432 u16 16) u80 80),Z1834,Z1834⟩,(R u113 Z2934 113)⟩,⟨⟨Z392,(R (R Z5098 u56 56) u120 120),Z392,Z392⟩,⟨Z1318,Z6378,Z1318,Z1318⟩,⟨Z2136,Z7703,Z2136,Z2136⟩,(R u127 Z3294 127)⟩,⟨⟨Z547,(R (R (R (R Z5336 u20 20) u56 56) u84 84) u120 120),Z547,Z547⟩,⟨(R u60 Z1426 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2329,Z3566⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4747 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z5710,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1645,Z7238,Z1645,Z1645⟩,(R u113 Z2603 113)⟩,⟨⟨Z290,(R (R Z4938 u20 20) u84 84),Z290,Z290⟩,⟨Z1178,Z6154,Z1178,Z1178⟩,⟨(R Z1866 u108 108),(R (R Z7451 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z5174 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,Z6462,Z1348,Z1348⟩,⟨(R Z2185 u108 108),Z7754,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3355⟩,⟨⟨Z567,(R (R Z5376 u20 20) u84 84),Z567,Z567⟩,⟨(R u29 Z1473 29),(R Z6855 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2365 109),Z3620⟩⟩,⟨⟨⟨Z141,(R (R Z4784 u20 20) u84 84),Z141,Z141⟩,⟨Z1042,(R (R Z5853 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1758,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1758,Z1758⟩,(R u49 Z2682 49)⟩,⟨⟨Z331,Z4979,Z331,Z331⟩,⟨Z1199,(R (R Z6234 u16 16) u80 80),Z1199,Z1199⟩,⟨(R u39 Z1984 39),(R (R Z7475 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z495,Z5220,Z495,Z495⟩,⟨Z1380,(R Z6566 u64 64),Z1380,Z1380⟩,(R Z2238 u108 108),Z3452⟩,⟨⟨(R Z615 u108 108),Z5441,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1501 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2469,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),(R (R Z5538 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1552,(R (R Z7072 u16 16) u80 80),Z1552,Z1552⟩,(R u49 Z2526 49)⟩,⟨⟨(R Z191 u84 84),(R (R Z4834 u56 56) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1122,Z6022,Z1122,Z1122⟩,⟨Z1822,(R (R Z7417 u16 16) u80 80),Z1822,Z1822⟩,Z2787⟩,⟨⟨Z369,Z5071,Z369,Z369⟩,⟨(R u29 Z1255 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z7655,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,(R Z3208 u125 125)⟩,⟨⟨Z522,(R (R Z5303 u56 56) u120 120),Z522,Z522⟩,⟨Z1409,(R (R Z6749 u16 16) u80 80),Z1409,Z1409⟩,(R u45 (R Z2312 u37 37) 45),Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z774 u80 80),(R (R Z5634 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7189 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,Z2574⟩,⟨⟨(R u38 Z262 38),Z4906,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1149,Z6094,Z1149,Z1149⟩,⟨(R u44 Z1838 44),(R (R Z7436 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u60 Z2947 60)⟩,⟨⟨(R Z401 u80 80),Z5113,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1328,(R Z6398 u64 64),Z1328,Z1328⟩,⟨(R u44 Z2150 44),Z7720,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3317⟩,⟨⟨Z554,(R (R Z5345 u20 20) u84 84),Z554,Z554⟩,⟨Z1442,Z6823,Z1442,Z1442⟩,(R u45 Z2333 45),Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4757,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,Z5736,Z936,Z936⟩,⟨Z1654,(R Z7291 u64 64),Z1654,Z1654⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z297 u102 102),(R (R Z4942 u20 20) u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1182,Z6170,Z1182,Z1182⟩,⟨(R Z1870 u108 108),(R (R Z7456 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2998 u124 124)⟩,⟨⟨Z459,(R (R Z5188 u56 56) u120 120),Z459,Z459⟩,⟨Z1354,Z6494,Z1354,Z1354⟩,⟨Z2189,Z7773,Z2189,Z2189⟩,Z3373⟩,⟨⟨(R u44 Z575 44),(R (R Z5401 u20 20) u84 84),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1484 93),(R Z6873 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2386 45),Z3637⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4789 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1077 93),Z5907,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1762 u97 97),Z7362,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2719 113)⟩,⟨⟨Z343,Z4991,Z343,Z343⟩,⟨Z1204,Z6254,Z1204,Z1204⟩,⟨(R u39 Z1996 39),(R (R Z7479 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u60 Z3067 60)⟩,⟨⟨Z499,Z5235,Z499,Z499⟩,⟨Z1385,Z6590,Z1385,Z1385⟩,(R u60 (R u44 Z2245 44) 60),Z3458⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5452,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2484 u80 80) u108 108),Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z741,(R (R Z5573 u56 56) u120 120),Z741,Z741⟩,⟨(R u29 Z1556 29),(R (R Z7077 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2531 49)⟩,⟨⟨(R u1 Z195 1),Z4852,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,Z6038,Z1133,Z1133⟩,⟨(R u44 Z1826 44),(R (R Z7423 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2893⟩,⟨⟨(R Z379 u16 16),(R (R Z5077 u20 20) u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1286 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2090 45),(R Z7681 u64 64),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u127 Z3246 127)⟩,⟨⟨Z536,(R (R Z5314 u20 20) u84 84),Z536,Z536⟩,⟨Z1413,(R (R Z6783 u16 16) u80 80),Z1413,Z1413⟩,(R u109 Z2317 109),Z3533⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z905 u17 17) u20 20),Z5645,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1628 u64 64),(R (R Z7193 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u38 Z267 38),Z4910,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1160,(R (R Z6110 u16 16) u80 80),Z1160,Z1160⟩,⟨Z1850,(R (R Z7442 u16 16) u80 80),Z1850,Z1850⟩,Z2965⟩,⟨⟨(R Z405 u80 80),Z5131,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1336,Z6418,Z1336,Z1336⟩,⟨Z2170,Z7733,Z2170,Z2170⟩,Z3323⟩,⟨⟨Z558,(R (R Z5353 u20 20) u84 84),Z558,Z558⟩,⟨(R (R Z1461 u84 84) u124 124),Z6839,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u45 (R u38 Z2337 38) 45),Z3596⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4768 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z962 u17 17),(R (R Z5770 u56 56) u120 120),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1658 u80 80),(R (R Z7296 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2617 113)⟩,⟨⟨Z308,Z4953,Z308,Z308⟩,⟨Z1187,Z6186,Z1187,Z1187⟩,⟨(R u38 Z1937 38),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u127 Z3037 127)⟩,⟨⟨Z478,(R (R Z5197 u20 20) u84 84),Z478,Z478⟩,⟨Z1358,Z6522,Z1358,Z1358⟩,⟨Z2209,Z7806,Z2209,Z2209⟩,Z3395⟩,⟨⟨(R u44 Z585 44),Z5419,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1489 93),(R (R Z6917 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2409 109),Z3644⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4800,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1091 u81 81),Z5958,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1799,(R (R Z7399 u16 16) u80 80),Z1799,Z1799⟩,Z2734⟩,⟨⟨(R Z350 u103 103),(R (R Z5008 u56 56) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1224 u20 20) u56 56),Z6278,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u39 (R Z2003 u37 37) 39),(R (R Z7484 u16 16) u80 80),(R u39 (R Z2003 u37 37) 39),(R u39 (R Z2003 u37 37) 39)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z503,(R (R Z5243 u56 56) u120 120),Z503,Z503⟩,⟨Z1391,Z6614,Z1391,Z1391⟩,(R u60 (R u44 Z2252 44) 60),Z3464⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5471,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),Z6986,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z694 u16 16),Z5497,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1530 93),(R Z7026 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2512 113)⟩,⟨⟨Z178,Z4816,Z178,Z178⟩,⟨Z1107,Z5986,Z1107,Z1107⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7407 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2778⟩,⟨⟨Z356,(R (R Z5052 u56 56) u120 120),Z356,Z356⟩,⟨Z1241,(R (R Z6302 u16 16) u80 80),Z1241,Z1241⟩,⟨(R u39 Z2039 39),Z7534,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R Z3182 u64 64)⟩,⟨⟨Z508,Z5261,Z508,Z508⟩,⟨Z1396,(R Z6698 u64 64),Z1396,Z1396⟩,(R u60 (R u44 Z2258 44) 60),Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z748 u16 16),Z5601,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),Z7113,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4885 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,Z6058,Z1142,Z1142⟩,⟨Z1831,(R (R Z7429 u16 16) u80 80),Z1831,Z1831⟩,(R u113 Z2927 113)⟩,⟨⟨Z386,(R (R Z5086 u20 20) u84 84),Z386,Z386⟩,⟨Z1307,Z6358,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z7695,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z544,(R (R Z5330 u20 20) u84 84),Z544,Z544⟩,⟨(R u60 Z1420 60),(R (R Z6789 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2324 109),Z3547⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4736,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,(R (R Z5689 u56 56) u120 120),Z927,Z927⟩,⟨Z1637,(R (R Z7200 u16 16) u80 80),Z1637,Z1637⟩,(R u49 Z2590 49)⟩,⟨⟨Z284,Z4931,Z284,Z284⟩,⟨Z1172,Z6134,Z1172,Z1172⟩,⟨Z1860,(R (R Z7448 u16 16) u80 80),Z1860,Z1860⟩,Z2991⟩,⟨⟨(R u65 Z434 65),(R (R Z5144 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,(R Z6446 u64 64),Z1344,Z1344⟩,⟨Z2182,Z7742,Z2182,Z2182⟩,Z3351⟩,⟨⟨Z563,(R (R Z5367 u20 20) u84 84),Z563,Z563⟩,⟨(R u29 Z1468 29),Z6848,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2359 109),Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4777,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5843 u56 56) u120 120),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1752,(R (R Z7302 u16 16) u80 80),Z1752,Z1752⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z321,Z4973,Z321,Z321⟩,⟨Z1196,Z6210,Z1196,Z1196⟩,⟨(R u38 (R Z1948 u37 37) 38),(R (R Z7466 u16 16) u80 80),(R u38 (R Z1948 u37 37) 38),(R u38 (R Z1948 u37 37) 38)⟩,Z3045⟩,⟨⟨Z489,Z5211,Z489,Z489⟩,⟨Z1368,Z6554,Z1368,Z1368⟩,Z2235,Z3422⟩,⟨⟨(R Z612 u80 80),Z5436,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u127 (R u109 Z2424 109) 127),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z715,(R (R Z5528 u56 56) u120 120),Z715,Z715⟩,⟨(R u93 Z1534 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2523 49)⟩,⟨⟨(R Z188 u84 84),Z4826,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1114,Z6006,Z1114,Z1114⟩,⟨Z1819,(R (R Z7412 u16 16) u80 80),Z1819,Z1819⟩,(R (R Z2784 u102 102) u120 120)⟩,⟨⟨Z363,Z5062,Z363,Z363⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z6317 u16 16) u80 80),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2074,Z7640,Z2074,Z2074⟩,(R Z3205 u125 125)⟩,⟨⟨Z512,(R (R Z5294 u56 56) u120 120),Z512,Z512⟩,⟨Z1406,(R (R Z6716 u16 16) u80 80),Z1406,Z1406⟩,(R u44 Z2264 44),Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z771 u80 80),Z5610,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),Z7149,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2556 113)⟩,⟨⟨Z247,Z4896,Z247,Z247⟩,⟨Z1146,Z6078,Z1146,Z1146⟩,⟨(R u44 Z1835 44),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u113 Z2939 113)⟩,⟨⟨Z395,Z5100,Z395,Z395⟩,⟨Z1321,Z6386,Z1321,Z1321⟩,⟨(R u44 Z2138 44),Z7706,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3300 127)⟩,⟨⟨Z548,(R (R Z5340 u20 20) u84 84),Z548,Z548⟩,⟨(R u60 Z1429 60),Z6795,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2330 45),Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4751,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5713 u56 56) u120 120),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1647,Z7239,Z1647,Z1647⟩,(R u113 Z2604 113)⟩,⟨⟨Z294,(R (R Z4939 u20 20) u84 84),Z294,Z294⟩,⟨Z1179,Z6158,Z1179,Z1179⟩,⟨Z1867,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1867,Z1867⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z447 65),Z5176,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z6470,Z1349,Z1349⟩,⟨(R Z2186 u108 108),(R Z7758 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3357⟩,⟨⟨(R u44 Z569 44),(R (R (R (R Z5378 u20 20) u56 56) u84 84) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1474 29),Z6857,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2381 u102 102),Z3632⟩⟩,⟨⟨⟨Z146,(R (R Z4785 u20 20) u84 84),Z146,Z146⟩,⟨(R u29 Z1044 29),(R (R Z5858 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1759 u97 97) u102 102),Z7335,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,(R u113 Z2708 113)⟩,⟨⟨Z332,Z4980,Z332,Z332⟩,⟨Z1200,Z6238,Z1200,Z1200⟩,⟨(R u39 Z1987 39),(R (R Z7476 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u60 Z3061 60)⟩,⟨⟨Z496,Z5228,Z496,Z496⟩,⟨Z1381,Z6570,Z1381,Z1381⟩,(R Z2239 u108 108),Z3454⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5443,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R (R Z6942 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2475,Z3680⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3794,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z721 u80 80),(R (R Z5547 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,(R (R Z7073 u16 16) u80 80),Z1553,Z1553⟩,(R u49 Z2528 49)⟩,⟨⟨(R Z192 u84 84),Z4836,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1125,(R Z6026 u64 64),Z1125,Z1125⟩,⟨(R u44 Z1823 44),(R (R Z7418 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u127 Z2828 127)⟩,⟨⟨Z372,(R (R Z5073 u20 20) u84 84),Z372,Z372⟩,⟨(R u29 Z1266 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z7662,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,(R Z3209 u125 125)⟩,⟨⟨Z524,Z5305,Z524,Z524⟩,⟨Z1410,(R (R Z6764 u16 16) u80 80),Z1410,Z1410⟩,(R u109 Z2313 109),Z3527⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z776,Z5636,Z776,Z776⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7190 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,Z2575⟩,⟨⟨(R u38 Z263 38),Z4907,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1154,(R Z6098 u64 64),Z1154,Z1154⟩,⟨Z1845,(R (R Z7438 u16 16) u80 80),Z1845,Z1845⟩,(R u60 Z2958 60)⟩,⟨⟨Z402,(R (R Z5123 u56 56) u120 120),Z402,Z402⟩,⟨Z1329,Z6402,Z1329,Z1329⟩,⟨(R u44 Z2151 44),Z7721,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3318⟩,⟨⟨Z555,(R (R (R (R Z5348 u20 20) u56 56) u84 84) u120 120),Z555,Z555⟩,⟨Z1445,Z6829,Z1445,Z1445⟩,(R u45 (R u38 Z2334 38) 45),Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5739 u56 56) u120 120),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z7293 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z298 u102 102),(R (R Z4946 u20 20) u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1183,(R (R Z6174 u16 16) u80 80),Z1183,Z1183⟩,⟨(R u109 Z1917 109),(R (R Z7457 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2999⟩,⟨⟨Z471,(R (R Z5193 u20 20) u84 84),Z471,Z471⟩,⟨Z1355,Z6498,Z1355,Z1355⟩,⟨(R u44 Z2197 44),Z7774,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3382⟩,⟨⟨Z579,(R (R (R (R Z5404 u20 20) u56 56) u84 84) u120 120),Z579,Z579⟩,⟨(R u93 Z1485 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3639⟩⟩,⟨⟨⟨Z163,(R (R Z4792 u20 20) u84 84),Z163,Z163⟩,⟨(R u93 Z1082 93),Z5915,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1763 u97 97) u102 102),Z7371,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u113 Z2720 113)⟩,⟨⟨Z347,(R (R Z4998 u56 56) u120 120),Z347,Z347⟩,⟨Z1209,Z6258,Z1209,Z1209⟩,⟨(R u39 (R Z1999 u37 37) 39),(R (R Z7480 u16 16) u80 80),(R u39 (R Z1999 u37 37) 39),(R u39 (R Z1999 u37 37) 39)⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z500,Z5236,Z500,Z500⟩,⟨Z1388,Z6594,Z1388,Z1388⟩,(R u60 (R u44 Z2248 44) 60),Z3460⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5458,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z6950,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2486 u80 80) u108 108),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z742,(R (R Z5577 u56 56) u120 120),Z742,Z742⟩,⟨(R u29 Z1564 29),(R (R Z7078 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2532 49)⟩,⟨⟨(R Z218 u37 37),(R (R Z4855 u56 56) u120 120),(R Z218 u37 37),(R Z218 u37 37)⟩,⟨Z1134,(R (R Z6042 u16 16) u80 80),Z1134,Z1134⟩,⟨(R u44 Z1827 44),(R (R Z7424 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u49 Z2895 49)⟩,⟨⟨Z380,(R (R Z5078 u20 20) u84 84),Z380,Z380⟩,⟨(R u93 Z1287 93),(R (R Z6343 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2107 u33 33),Z7685,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u127 Z3254 127)⟩,⟨⟨Z539,(R (R Z5316 u20 20) u84 84),Z539,Z539⟩,⟨Z1414,(R (R Z6784 u16 16) u80 80),Z1414,Z1414⟩,(R u109 Z2318 109),Z3536⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5648 u56 56) u120 120),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7194 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2579 49)⟩,⟨⟨Z268,(R (R Z4917 u56 56) u120 120),Z268,Z268⟩,⟨Z1165,Z6114,Z1165,Z1165⟩,⟨Z1851,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1851,Z1851⟩,Z2978⟩,⟨⟨Z406,(R (R Z5134 u56 56) u120 120),Z406,Z406⟩,⟨Z1337,Z6426,Z1337,Z1337⟩,⟨Z2171,Z7735,Z2171,Z2171⟩,Z3328⟩,⟨⟨Z559,(R (R Z5357 u20 20) u84 84),Z559,Z559⟩,⟨(R Z1462 u124 124),Z6840,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 (R u38 Z2338 38) 45),Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4769,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z979,Z5774,Z979,Z979⟩,⟨Z1712,(R (R Z7297 u16 16) u80 80),Z1712,Z1712⟩,Z2628⟩,⟨⟨(R u39 Z309 39),Z4954,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1190,Z6190,Z1190,Z1190⟩,⟨(R u38 Z1940 38),(R (R Z7462 u16 16) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u127 Z3038 127)⟩,⟨⟨Z480,(R (R Z5198 u20 20) u84 84),Z480,Z480⟩,⟨Z1359,(R Z6530 u64 64),Z1359,Z1359⟩,⟨Z2229,Z7840,Z2229,Z2229⟩,Z3410⟩,⟨⟨Z593,Z5421,Z593,Z593⟩,⟨(R u93 Z1490 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u127 (R u109 Z2411 109) 127),Z3647⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4802,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1095,Z5962,Z1095,Z1095⟩,⟨Z1800,(R (R Z7400 u16 16) u80 80),Z1800,Z1800⟩,(R u38 Z2744 38)⟩,⟨⟨(R Z351 u103 103),(R (R Z5017 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R Z1226 u20 20) u56 56),Z6282,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2030,(R (R Z7486 u16 16) u80 80),Z2030,Z2030⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z504,Z5245,Z504,Z504⟩,⟨Z1392,Z6658,Z1392,Z1392⟩,(R u44 Z2253 44),Z3467⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5488,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z6989,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2506 113),Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3759,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z695 u16 16),(R (R Z5504 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),Z7028,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2515 113)⟩,⟨⟨Z180,Z4819,Z180,Z180⟩,⟨Z1108,Z5990,Z1108,Z1108⟩,⟨(R Z1815 u97 97),(R (R Z7409 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2781 u102 102) u120 120)⟩,⟨⟨Z357,(R (R Z5057 u20 20) u84 84),Z357,Z357⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z6306 u16 16) u80 80),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u38 Z2041 38),Z7552,(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3183⟩,⟨⟨Z509,(R (R Z5264 u56 56) u120 120),Z509,Z509⟩,⟨Z1401,Z6702,Z1401,Z1401⟩,(R u60 (R u44 Z2259 44) 60),Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3855,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z750,Z5602,Z750,Z750⟩,⟨(R u93 Z1582 93),(R Z7117 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z233 65),Z4887,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1143,Z6062,Z1143,Z1143⟩,⟨(R u44 Z1832 44),(R (R Z7430 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2928 113)⟩,⟨⟨Z389,Z5090,Z389,Z389⟩,⟨Z1309,Z6362,Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z7697,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z545,(R (R Z5333 u20 20) u84 84),Z545,Z545⟩,⟨(R u60 Z1423 60),(R (R Z6790 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2326 109),Z3550⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,(R (R Z5694 u56 56) u120 120),Z928,Z928⟩,⟨Z1641,Z7230,Z1641,Z1641⟩,(R u49 Z2591 49)⟩,⟨⟨Z285,(R (R Z4933 u56 56) u120 120),Z285,Z285⟩,⟨Z1175,Z6138,Z1175,Z1175⟩,⟨Z1863,(R (R Z7449 u16 16) u80 80),Z1863,Z1863⟩,Z2992⟩,⟨⟨(R u65 Z440 65),Z5146,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,Z6454,Z1345,Z1345⟩,⟨(R Z2183 u108 108),Z7745,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3352⟩,⟨⟨Z564,(R (R (R (R Z5369 u20 20) u56 56) u84 84) u120 120),Z564,Z564⟩,⟨(R u29 Z1469 29),Z6850,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2361 109),Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4780 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5845,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1753,(R (R Z7304 u16 16) u80 80),Z1753,Z1753⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨Z328,(R (R Z4975 u56 56) u120 120),Z328,Z328⟩,⟨Z1197,Z6218,Z1197,Z1197⟩,⟨(R u38 (R Z1949 u37 37) 38),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u38 (R Z1949 u37 37) 38),(R u38 (R Z1949 u37 37) 38)⟩,(R Z3049 u124 124)⟩,⟨⟨Z491,Z5215,Z491,Z491⟩,⟨Z1374,Z6558,Z1374,Z1374⟩,(R Z2236 u108 108),Z3427⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5437,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6938 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2435,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z718 u80 80),Z5530,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z7070 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2524 49)⟩,⟨⟨Z189,Z4827,Z189,Z189⟩,⟨Z1119,Z6014,Z1119,Z1119⟩,⟨(R u44 Z1820 44),(R (R Z7414 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R Z2785 u102 102)⟩,⟨⟨Z365,Z5066,Z365,Z365⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z6318 u16 16) u80 80),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z7642 u64 64),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,(R Z3206 u125 125)⟩,⟨⟨Z518,Z5296,Z518,Z518⟩,⟨Z1407,Z6723,Z1407,Z1407⟩,(R u45 Z2297 45),Z3503⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z772 u80 80),(R (R Z5613 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7173 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2557 113)⟩,⟨⟨Z255,(R (R Z4899 u56 56) u120 120),Z255,Z255⟩,⟨Z1147,Z6086,Z1147,Z1147⟩,⟨(R u44 Z1836 44),(R (R Z7434 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2942 u125 125)⟩,⟨⟨Z398,Z5103,Z398,Z398⟩,⟨Z1322,Z6390,Z1322,Z1322⟩,⟨(R u44 Z2140 44),Z7709,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3306⟩,⟨⟨Z550,(R (R Z5341 u20 20) u84 84),Z550,Z550⟩,⟨(R u60 Z1432 60),Z6807,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 (R u38 Z2331 38) 45),Z3574⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4752 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z5732,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1650,Z7242,Z1650,Z1650⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z295 u102 102),(R (R Z4940 u20 20) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1180,Z6162,Z1180,Z1180⟩,⟨(R Z1868 u108 108),(R (R Z7453 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z452 65),(R (R Z5179 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1352,Z6478,Z1352,Z1352⟩,⟨Z2187,Z7760,Z2187,Z2187⟩,Z3359⟩,⟨⟨Z573,(R (R Z5380 u20 20) u84 84),Z573,Z573⟩,⟨(R u29 Z1477 29),(R Z6862 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2382,Z3633⟩⟩,⟨⟨⟨Z148,(R (R Z4787 u20 20) u84 84),Z148,Z148⟩,⟨(R u93 Z1070 93),(R (R Z5864 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1760 u97 97) u102 102),Z7344,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R u113 Z2713 113)⟩,⟨⟨Z334,(R (R Z4987 u56 56) u120 120),Z334,Z334⟩,⟨Z1201,Z6242,Z1201,Z1201⟩,⟨(R u39 Z1994 39),(R (R Z7477 u16 16) u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z497,(R (R Z5231 u56 56) u120 120),Z497,Z497⟩,⟨Z1383,Z6578,Z1383,Z1383⟩,(R Z2240 u108 108),Z3455⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5447,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),(R (R Z6943 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R Z2482 u108 108),Z3684⟩⟩⟩,⟨⟨⟨⟨Z35,Z3795,Z35,Z35⟩,⟨Z722,Z5566,Z722,Z722⟩,⟨(R u29 Z1554 29),(R (R Z7074 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2529 49)⟩,⟨⟨(R Z193 u84 84),Z4838,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1127,Z6030,Z1127,Z1127⟩,⟨Z1824,(R (R Z7419 u16 16) u80 80),Z1824,Z1824⟩,(R u127 Z2831 127)⟩,⟨⟨(R Z375 u16 16),(R (R Z5074 u20 20) u84 84),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1267 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2083,Z7678,Z2083,Z2083⟩,(R u127 Z3242 127)⟩,⟨⟨Z528,(R (R Z5308 u56 56) u120 120),Z528,Z528⟩,⟨Z1411,(R (R Z6781 u16 16) u80 80),Z1411,Z1411⟩,(R u109 Z2314 109),Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,(R (R Z5639 u56 56) u120 120),Z883,Z883⟩,⟨Z1606,(R (R Z7191 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2576 49)⟩,⟨⟨Z264,Z4908,Z264,Z264⟩,⟨Z1155,Z6102,Z1155,Z1155⟩,⟨Z1847,(R (R Z7439 u16 16) u80 80),Z1847,Z1847⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z403 u80 80),Z5125,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1330,Z6410,Z1330,Z1330⟩,⟨(R u44 Z2152 44),Z7724,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3319⟩,⟨⟨Z556,(R (R Z5350 u20 20) u84 84),Z556,Z556⟩,⟨Z1451,Z6830,Z1451,Z1451⟩,(R u45 Z2335 45),Z3594⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4764 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5743 u56 56) u120 120),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1656 u80 80),(R (R Z7294 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2615 113)⟩,⟨⟨(R Z299 u102 102),(R (R (R (R Z4948 u20 20) u56 56) u84 84) u120 120),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1184,Z6178,Z1184,Z1184⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R Z7458 u16 16) u80 80),(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,(R u60 Z3009 60)⟩,⟨⟨Z472,(R (R Z5194 u20 20) u84 84),Z472,Z472⟩,⟨Z1356,Z6510,Z1356,Z1356⟩,⟨(R u44 Z2198 44),(R Z7775 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3392⟩,⟨⟨(R u44 Z580 44),(R (R (R (R Z5408 u20 20) u56 56) u84 84) u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1486 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2395 45),Z3641⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4793 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1083 93),Z5939,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z7372,Z1765,Z1765⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z348 u103 103),Z5000,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1215,Z6262,Z1215,Z1215⟩,⟨(R u39 (R Z2001 u37 37) 39),(R (R Z7481 u16 16) u80 80),(R u39 (R Z2001 u37 37) 39),(R u39 (R Z2001 u37 37) 39)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z501,Z5240,Z501,Z501⟩,⟨Z1389,(R Z6598 u64 64),Z1389,Z1389⟩,(R u44 Z2249 44),Z3462⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5460 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1507 29),Z6973,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2487 u80 80) u108 108),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z745 u16 16),(R (R Z5582 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z7079 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z221 65),Z4857,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1137,Z6046,Z1137,Z1137⟩,⟨Z1828,(R (R Z7425 u16 16) u80 80),Z1828,Z1828⟩,(R u49 Z2902 49)⟩,⟨⟨Z382,(R (R Z5081 u20 20) u84 84),Z382,Z382⟩,⟨(R u93 Z1292 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z7688,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z541,(R (R (R (R Z5323 u20 20) u56 56) u84 84) u120 120),Z541,Z541⟩,⟨Z1416,(R (R Z6785 u16 16) u80 80),Z1416,Z1416⟩,(R u109 Z2319 109),Z3540⟩⟩,⟨⟨⟨Z87,Z4733,Z87,Z87⟩,⟨(R (R Z907 u17 17) u20 20),Z5656,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7196 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u49 Z2587 49)⟩,⟨⟨Z275,Z4919,Z275,Z275⟩,⟨Z1166,Z6118,Z1166,Z1166⟩,⟨Z1854,(R (R Z7444 u16 16) u80 80),Z1854,Z1854⟩,Z2979⟩,⟨⟨(R u1 Z408 1),Z5136,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,Z6434,Z1341,Z1341⟩,⟨Z2179,Z7736,Z2179,Z2179⟩,Z3335⟩,⟨⟨Z560,(R (R (R (R Z5359 u20 20) u56 56) u84 84) u120 120),Z560,Z560⟩,⟨(R (R Z1463 u84 84) u124 124),Z6842,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u45 Z2339 45),Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4771,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,(R (R Z5775 u56 56) u120 120),Z980,Z980⟩,⟨(R u38 Z1723 38),(R (R Z7298 u16 16) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨(R u39 Z310 39),Z4955,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1192,Z6194,Z1192,Z1192⟩,⟨(R u38 Z1943 38),(R (R Z7463 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z3042 127)⟩,⟨⟨Z483,(R (R Z5201 u20 20) u84 84),Z483,Z483⟩,⟨Z1360,Z6534,Z1360,Z1360⟩,⟨Z2230,(R Z7841 u64 64),Z2230,Z2230⟩,Z3413⟩,⟨⟨Z594,(R (R Z5427 u56 56) u120 120),Z594,Z594⟩,⟨(R u93 Z1491 93),(R (R Z6934 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2412 109),Z3649⟩⟩,⟨⟨⟨Z172,Z4806,Z172,Z172⟩,⟨Z1096,(R (R Z5970 u16 16) u80 80),Z1096,Z1096⟩,⟨Z1811,(R (R Z7403 u16 16) u80 80),Z1811,Z1811⟩,(R u38 Z2754 38)⟩,⟨⟨(R Z352 u103 103),(R (R Z5038 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1229,(R Z6290 u64 64),Z1229,Z1229⟩,⟨(R u39 (R u38 Z2031 38) 39),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u39 (R u38 Z2031 38) 39),(R u39 (R u38 Z2031 38) 39)⟩,Z3158⟩,⟨⟨Z505,Z5251,Z505,Z505⟩,⟨Z1393,Z6666,Z1393,Z1393⟩,(R u60 (R u44 Z2254 44) 60),Z3488⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5490 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R Z6991 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2507 113),Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29921 ok29921)
