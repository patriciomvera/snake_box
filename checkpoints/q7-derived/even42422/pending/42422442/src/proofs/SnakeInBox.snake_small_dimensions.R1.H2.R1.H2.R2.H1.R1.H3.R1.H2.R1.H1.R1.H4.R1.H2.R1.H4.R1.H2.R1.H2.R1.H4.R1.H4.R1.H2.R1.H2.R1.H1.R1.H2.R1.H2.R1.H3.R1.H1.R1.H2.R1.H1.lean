import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s38718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577880279) (lf 8707601874500905631764) (lf 57349)) (node (lf 1269899) (lf 11275624488) (lf 8707908146763358076998) (lf 1269899)) (node (lf 3825639465) (lf 7379508364282998194206) (lf 3825639465) (lf 3825639465)) (node (lf 48934106488855) (lf 1044920335231418382) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 13356032135) (lf 3326223) (lf 17181212708) (lf 13356032135)) (node (lf 100616656707719) (lf 13423108168) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 109962437656616) (lf 4228243487) (lf 4228243487)) (node (lf 1007709) (lf 91267719888934) (lf 1007709) (lf 1007709))) (node (node (lf 9961593105863866925062) (lf 3522881) (lf 17181868148) (lf 9961593105863866925062)) (node (lf 103915460010125) (lf 95667712540696) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035937878814244998) (lf 7379517383576880857140) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 876647) (lf 8707493781512778776584) (lf 876647) (lf 876647))) (node (node (lf 47832447000599) (lf 3285391) (lf 1071957873766367280) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 7527055294175667142684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1062970472097415308) (lf 954875276826361932) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 128108608430249) (lf 1098953083654373384) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 1204363) (lf 7047159865) (lf 9002902902068126203924) (lf 1204363)) (node (lf 8117414155484147122316) (lf 11544059948) (lf 9076897090125446414440) (lf 8117414155484147122316)) (node (lf 7084382990303170461848) (lf 105563719991326) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135804116164759) (lf 738675561106538518) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 11342520453) (lf 3522845) (lf 15972810800) (lf 11342520453)) (node (lf 57727649128487) (lf 117653516173379) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047669808) (lf 7527082324569524437036) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728667) (lf 129752774836272) (lf 1728667) (lf 1728667))) (node (node (lf 1204243) (lf 3457357) (lf 140748494602276) (lf 1204243)) (node (lf 25841409253391) (lf 105563317338136) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120437257) (lf 8265042163909842763828) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 107761266884616) (lf 1990819) (lf 1990819))) (node (node (lf 100615985488007) (lf 783715955561054232) (lf 140753998102576) (lf 100615985488007)) (node (lf 9002857884217955877012) (lf 7379562406379015110684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750412361) (lf 85221278965768) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429720636300764741676) (lf 91268860657676) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 4630814725) (lf 140753462083774) (lf 129752439291926) (lf 4630814725)) (node (lf 319523) (lf 11677491246) (lf 319523) (lf 319523)) (node (lf 94905178124558540946620442) (lf 6715389554328785485864) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401673) (lf 12349038648) (lf 5973401673) (lf 5973401673))) (node (node (lf 13624270987) (lf 3260711) (lf 127556503011396) (lf 13624270987)) (node (lf 128104447402149) (lf 15033983072) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 7822338316140471222316) (lf 1663171) (lf 1663171)) (node (lf 1008927826794610844) (lf 1071964473856475204) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 29139004497941) (lf 3473751) (lf 9076689887159191650340) (lf 29139004497941)) (node (lf 855780147877691534) (lf 117657945423896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119310502109321) (lf 105565330604086) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 7969741112153366380552) (lf 16443613413) (lf 16443613413))) (node (node (lf 31337759285257) (lf 13087473688) (lf 9003056044246666379320) (lf 31337759285257)) (node (lf 105015777091751) (lf 963856087936253980) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 1062934733338279944) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 101164599672846) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 140747555340310) (lf 4764803079)) (node (lf 99517413499013) (lf 107214598160438) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094074925) (lf 7822230227550390878248) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 2097275) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 13758472325) (lf 3359031) (lf 16509747280) (lf 13758472325)) (node (lf 11611234443) (lf 6715371531134182948888) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 819750794927980590) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 134148673929296) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 99516071190661) (lf 3514795) (lf 8707691956389057855526) (lf 99516071190661)) (node (lf 12282405043) (lf 6715371533333206204444) (lf 12282405043) (lf 12282405043)) (node (lf 44535388872717) (lf 954868679756595264) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 882780299124572168) (lf 6912794663) (lf 6912794663))) (node (node (lf 119309428007061) (lf 918841536971112478) (lf 8781623064364780814404) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 6641602572536254922782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771141) (lf 972862741059141644) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 675621313334919188) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 548871) (lf 16577781943) (lf 81369229557780) (lf 548871)) (node (lf 10478020865789331144716) (lf 878297596391964716) (lf 1071975465952673872) (lf 10478020865789331144716)) (node (lf 4362543129) (lf 7896017198347805163550) (lf 4362543129) (lf 4362543129)) (node (lf 103366625961301253300994070) (lf 10403086356) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 9740061028098481635332) (lf 3195157) (lf 11140726822) (lf 9740061028098481635332)) (node (lf 6715398561535624495238) (lf 112161125417036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581247) (lf 11274928168) (lf 1581247) (lf 1581247)) (node (lf 680011) (lf 972868789379727398) (lf 680011) (lf 680011))) (node (node (lf 10671480967) (lf 3227973) (lf 7305658340891777351716) (lf 10671480967)) (node (lf 846771849111306380) (lf 810731501045317656) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535120453701) (lf 7896026217641687826484) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925349) (lf 6051198663690790535176) (lf 1925349) (lf 1925349))) (node (node (lf 84023517546404981246148614) (lf 3252619) (lf 1098986069003108400) (lf 84023517546404981246148614)) (node (lf 134702322573477) (lf 6715425576528734748700) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523106831) (lf 116561923440716) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638012073) (lf 1153040260990173192) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 1597587) (lf 1693418338057388088) (lf 1098959680724140052) (lf 1597587)) (node (lf 10551960965571011592206) (lf 878300895061114926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495894168) (lf 7822338308443889827870) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9076798002144061571222) (lf 891797948437413910) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 13490135177) (lf 3473695) (lf 108863999754296) (lf 13490135177)) (node (lf 31339370061861) (lf 639043) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115624304824) (lf 98967589650476) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321749) (lf 135250333057072) (lf 6510321749) (lf 6510321749))) (node (node (lf 82814444134824463330082835) (lf 3178833) (lf 8707691955289546227748) (lf 82814444134824463330082835)) (node (lf 91277957943850287122169894) (lf 109961363914776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57730333810761) (lf 7896125296833490157620) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852597349) (lf 127552476479496) (lf 7852597349) (lf 7852597349))) (node (node (lf 7895918115861830975622) (lf 864780748853870616) (lf 8560172056890246201400) (lf 7895918115861830975622)) (node (lf 34638441930791) (lf 7896071240443822080028) (lf 34638441930791) (lf 34638441930791)) (node (lf 1513262256791076936) (lf 698134917183275016) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 15906676941) (lf 135249326424076) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 13221568645) (lf 17248821441) (lf 738672805482364950) (lf 13221568645)) (node (lf 1466531) (lf 900827139937992756) (lf 1466531) (lf 1466531)) (node (lf 1548443) (lf 94569274638376) (lf 1548443) (lf 1548443)) (node (lf 6510288981) (lf 13288562758) (lf 6510288981) (lf 6510288981))) (node (node (lf 24740957888517) (lf 3440941) (lf 17181474884) (lf 24740957888517)) (node (lf 101716168319113) (lf 7526974227183351070744) (lf 101716168319113) (lf 101716168319113)) (node (lf 55531042086981) (lf 963864884029276204) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338079) (lf 108859906195526) (lf 6510338079) (lf 6510338079))) (node (node (lf 29139004465157) (lf 3359067) (lf 1153055656032239652) (lf 29139004465157)) (node (lf 1071961176664227982) (lf 6420178592157042720796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 972888033719779464) (lf 112162400469046) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443547813) (lf 882780298319101960) (lf 16443547813) (lf 16443547813))) (node (node (lf 10330428896601853558792) (lf 900805692213452828) (lf 891820483728162884) (lf 10330428896601853558792)) (node (lf 135802102669479) (lf 117658213859356) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 698136016963354636) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040960233) (lf 738668407435853838) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 2617434119) (lf 3227913) (lf 91270471270436) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 13087719478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559213) (lf 7379517376979811090472) (lf 12953559213) (lf 12953559213)) (node (lf 123709622493337) (lf 882795697320525860) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 95118293049477) (lf 3506487) (lf 134154915053656) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 8264898033328603856920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 7896071250339426730030) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 1071975468972752984) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 117108525670533) (lf 3211625) (lf 1153029267886997542) (lf 117108525670533)) (node (lf 16308953267) (lf 7822176177757792567324) (lf 16308953267) (lf 16308953267)) (node (lf 100344237589254090412032012) (lf 116561118134336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 9002893888271801679880) (lf 15638257831) (lf 15638257831))) (node (node (lf 972878684850667668) (lf 1008895937332641822) (lf 1153049061109858372) (lf 972878684850667668)) (node (lf 31339772813337) (lf 7527046288075924013086) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510330671253) (lf 1098963530625744908) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 101165002326036) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1138821) (lf 7986913369) (lf 9002839851673342902292) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 900827139401121836) (lf 1099005860212703312) (lf 85837127663780156267462668)) (node (lf 101717107974297) (lf 7527091324072197799966) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748167) (lf 828747553519894548) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 9740205152083657170950) (lf 3375385) (lf 17181229094) (lf 9740205152083657170950)) (node (lf 8486322024707295297670) (lf 963882476215304259) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819226783) (lf 6641611587432091074604) (lf 12819226783) (lf 12819226783)) (node (lf 1827037) (lf 1098969578946330662) (lf 1827037) (lf 1827037))) (node (node (lf 783713206178758790) (lf 3162439) (lf 1153012775078117412) (lf 783713206178758790)) (node (lf 8707709974640019669132) (lf 7084369463003828371480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852103) (lf 864790089736650804) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925351) (lf 8707529810309797806088) (lf 1925351) (lf 1925351))) (node (node (lf 87421443301511) (lf 3449251) (lf 118753162035248) (lf 87421443301511)) (node (lf 134702591025317) (lf 810733700068573212) (lf 134702591025317) (lf 134702591025317)) (node (lf 43435743043599) (lf 963886874261880910) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 9003074032256896827400) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1409359877) (lf 17249001711) (lf 8707908119275567382548) (lf 1409359877)) (node (lf 105014031999119) (lf 900827139535339566) (lf 105014031999119) (lf 105014031999119)) (node (lf 499755) (lf 954849988058923038) (lf 499755) (lf 499755)) (node (lf 1777753) (lf 1098963531296833558) (lf 1777753) (lf 1777753))) (node (node (lf 1138699) (lf 3195173) (lf 129754720993336) (lf 1138699)) (node (lf 57728185999397) (lf 14228414548) (lf 57728185999397) (lf 57728185999397)) (node (lf 140750441922744) (lf 100067101294636) (lf 140750441922744) (lf 140750441922744)) (node (lf 6241820701) (lf 1044936279022436408) (lf 6241820701) (lf 6241820701))) (node (node (lf 12013723795) (lf 3375445) (lf 7969876235535350530084) (lf 12013723795)) (node (lf 91277957943849737030778894) (lf 112160387203096) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 99135754527523827993837576) (lf 12080234548) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315693605) (lf 17180983304) (lf 7315693605) (lf 7315693605))) (node (node (lf 7896026205551422750854) (lf 954852741401444376) (lf 8560181064089500958776) (lf 7896026205551422750854)) (node (lf 93694038668630720082395158) (lf 900805692616146972) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839151123) (lf 738675560167014408) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 8707691942095406694412) (lf 1957999) (lf 1957999)))) (node (node (node (lf 11074183301) (lf 3195139) (lf 7969732112650693017622) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 954862087988478004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1466539) (lf 7895990182247599030312) (lf 1466539) (lf 1466539)) (node (lf 6510288969) (lf 15570526312) (lf 6510288969) (lf 6510288969))) (node (node (lf 9887797121271134789636) (lf 3506479) (lf 129755660517446) (lf 9887797121271134789636)) (node (lf 828755251310133384) (lf 85772107743256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 97926681115943859833552900) (lf 117659287601196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321431) (lf 1071965573368102982) (lf 15101321431) (lf 15101321431))) (node (node (lf 99516071190675) (lf 3490139) (lf 91264834207782) (lf 99516071190675)) (node (lf 35737416622121) (lf 7379409283991684235292) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302231115) (lf 123157516910646) (lf 5302231115) (lf 5302231115)) (node (lf 7986815079) (lf 140746615554056) (lf 7986815079) (lf 7986815079))) (node (node (lf 84122774184073) (lf 963856087936163868) (lf 1153030369411907652) (lf 84122774184073)) (node (lf 135801968418967) (lf 6641584558137745408030) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762089264516544363790356) (lf 9396248588) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 15973843176) (lf 8560027918612425900046) (lf 15973843176) (lf 15973843176)))) (node (node (node (lf 10134560903) (lf 3457291) (lf 108862657576996) (lf 10134560903)) (node (lf 30239724216359) (lf 12885426211) (lf 30239724216359) (lf 30239724216359)) (node (lf 12684992669) (lf 100066832859176) (lf 12684992669) (lf 12684992669)) (node (lf 8265118743802991411352) (lf 972867689868099620) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 7527046286980775231620) (lf 3440955) (lf 135255500439656) (lf 7527046286980775231620)) (node (lf 59926672416805) (lf 7527046284777389129752) (lf 59926672416805) (lf 59926672416805)) (node (lf 98530627489893313900199942) (lf 112161863598126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564942040) (lf 1099005860682563688) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7822122132367603810436) (lf 3539307) (lf 1153049059096592422) (lf 7822122132367603810436)) (node (lf 31339638579221) (lf 7527046286976412385308) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960629957) (lf 112163608428616) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781959) (lf 8560181037701221892104) (lf 16577781959) (lf 16577781959))) (node (node (lf 1269787) (lf 774711505823563816) (lf 1044943972181082182) (lf 1269787)) (node (lf 4362543159) (lf 94568603549726) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406036) (lf 738675560569667598) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706416615636) (lf 129752305074196) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 1138823) (lf 7986683961) (lf 9002893894868871446548) (lf 1138823)) (node (lf 846763051944411276) (lf 94568939372588) (lf 140753998102608) (lf 846763051944411276)) (node (lf 106115288703145) (lf 7527136360068471586846) (lf 106115288703145) (lf 106115288703145)) (node (lf 122610110881943) (lf 972862741596012564) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 13490004103) (lf 3375389) (lf 655408) (lf 13490004103)) (node (lf 22542605918217) (lf 13691543628) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779568176) (lf 8264925065921484406828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827027) (lf 108862053597232) (lf 1827027) (lf 1827027))) (node (node (lf 9530605704) (lf 3293511) (lf 972867685371478052) (lf 9530605704)) (node (lf 26941189349391) (lf 7527136356769936703512) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933166964745) (lf 7527172400960118521908) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891))) (node (node (lf 118207768879239) (lf 3219847) (lf 1062977062656868400) (lf 118207768879239)) (node (lf 6936804533563976614036) (lf 7084369465202851627036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100949364644900102929465358) (lf 8265105231896812109908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 6051171644292049518604) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 2483134469) (lf 16040845503) (lf 90170020102166) (lf 2483134469)) (node (lf 999903581552459926) (lf 107214061289518) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516139) (lf 116558836432926) (lf 516139) (lf 516139)) (node (lf 48934106603545) (lf 393243) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 9597722763) (lf 3326245) (lf 17181376568) (lf 9597722763)) (node (lf 57727649128457) (lf 14362001475) (lf 57727649128457) (lf 57727649128457)) (node (lf 614467) (lf 7896107278036934131756) (lf 614467) (lf 614467)) (node (lf 15101304989) (lf 107762542051396) (lf 15101304989) (lf 15101304989))) (node (node (lf 1220629) (lf 3539285) (lf 1153029267752779812) (lf 1220629)) (node (lf 105015105872015) (lf 7896161310237346398232) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906183) (lf 123157382692916) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 1153011673687425032) (lf 15906709733) (lf 15906709733))) (node (node (lf 48929945346069) (lf 963877532842246168) (lf 140749837041720) (lf 48929945346069)) (node (lf 93696104730989123407757334) (lf 918820091125661724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 882790748243132424) (lf 16309215443) (lf 16309215443)) (node (lf 1648378493358686254) (lf 6051198666989325418510) (lf 1648378493358686254) (lf 1648378493358686254)))) (node (node (node (lf 1105927) (lf 3326211) (lf 1098960780235505686) (lf 1105927)) (node (lf 125905692598437) (lf 13087703092) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548349) (lf 7084360464600666636328) (lf 1548349) (lf 1548349)) (node (lf 103971162662587912732344344) (lf 16509747227) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 95118293049483) (lf 3309873) (lf 14496235600) (lf 95118293049483)) (node (lf 1044936279962452104) (lf 711652309242986520) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 125908377247941) (lf 7527082325669036064814) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038111) (lf 127553751547984) (lf 14967038111) (lf 14967038111))) (node (node (lf 117110136283283) (lf 3408225) (lf 140748628820006) (lf 117110136283283)) (node (lf 1369129474381430824) (lf 7895918118056491204636) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1053954476615417994) (lf 109964048269376) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927751) (lf 8560117987306438590472) (lf 7449927751) (lf 7449927751))) (node (node (lf 119307280507017) (lf 878296495940796446) (lf 1107993268392165444) (lf 119307280507017)) (node (lf 9076653869361651925158) (lf 7527028273677414498334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530389) (lf 828747552983023628) (lf 119311307530389) (lf 119311307530389)) (node (lf 1990771) (lf 828740400520232974) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11208351879) (lf 3293453) (lf 129753378816036) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 918844288233209928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 900812289685913640) (lf 4362592303) (lf 4362592303)) (node (lf 1008925627771322520) (lf 1071946881670430756) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 43433863536651) (lf 3408193) (lf 135255768875116) (lf 43433863536651)) (node (lf 90673421238059478307651596) (lf 94568200896536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 116559910174766) (lf 127008023060679) (lf 127008023060679)) (node (lf 140752589668568) (lf 1108015261108060268) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 7822230220957885309060) (lf 3309933) (lf 101160438923312) (lf 7822230220957885309060)) (node (lf 64325255864341) (lf 94568469331996) (lf 64325255864341) (lf 64325255864341)) (node (lf 990904631520952460) (lf 8265096218100487585864) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7047028777) (lf 972852292208951304) (lf 7047028777) (lf 7047028777))) (node (node (lf 221195) (lf 878301994170105896) (lf 140750776565830) (lf 221195)) (node (lf 35737953542185) (lf 8264925058224903012382) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 882790748645785614) (lf 1761367) (lf 1761367)) (node (lf 1103514964915290292) (lf 17181081620) (lf 1103514964915290292) (lf 1103514964915290292)))))) (node (node (node (node (node (lf 90117) (lf 16577880247) (lf 7231871355800711905300) (lf 90117)) (node (lf 1286173) (lf 11274838056) (lf 9003056051943247773766) (lf 1286173)) (node (lf 3825639449) (lf 7527082316872943042590) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254295) (lf 1062934733740933134) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 7305658333200028598407) (lf 3490067) (lf 11140464678) (lf 7305658333200028598407)) (node (lf 127005875314855) (lf 13422362691) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575607) (lf 7896125290236420390952) (lf 12953575607) (lf 12953575607)) (node (lf 761883) (lf 882796796832153638) (lf 761883) (lf 761883))) (node (node (lf 9961593105864873598982) (lf 3547567) (lf 17181884534) (lf 9961593105864873598982)) (node (lf 130304812884133) (lf 6715425574329711493144) (lf 130304812884133) (lf 130304812884133)) (node (lf 8486466154191170060422) (lf 7527091336166825705524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843811) (lf 6789041405042750504968) (lf 843811) (lf 843811))) (node (node (lf 47830836371475) (lf 3309935) (lf 1098979471933243440) (lf 47830836371475)) (node (lf 101716973740197) (lf 783712102304301084) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523139655) (lf 963882476215320652) (lf 44535523139655) (lf 44535523139655)) (node (lf 15638241481) (lf 140746615816200) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 1335435) (lf 1693418338862825528) (lf 1153030366190682132) (lf 1335435)) (node (lf 1302559) (lf 11543273516) (lf 1153056760107286632) (lf 1302559)) (node (lf 864792845495992488) (lf 900806792127774750) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804116066455) (lf 747682760361295894) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 13490004101) (lf 3359007) (lf 16509747248) (lf 13490004101)) (node (lf 31338833174537) (lf 117660831105102) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187618913452080) (lf 810742496161595436) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1663131) (lf 130852286480432) (lf 1663131) (lf 1663131))) (node (node (lf 1543675923) (lf 3359055) (lf 7231952429390097743908) (lf 1543675923)) (node (lf 34637770711055) (lf 900803493592891416) (lf 34637770711055) (lf 34637770711055)) (node (lf 57730333745221) (lf 109963242962996) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 108860778528776) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 118208171532423) (lf 878297595049787416) (lf 7305793459875714990136) (lf 118208171532423)) (node (lf 9002857885867424645268) (lf 7527136358968959959068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 90170356359204) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726093) (lf 9395634188) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 9463472261) (lf 135255903944894) (lf 135249997512726) (lf 9463472261)) (node (lf 1351843) (lf 13087653934) (lf 1351843) (lf 1351843)) (node (lf 1564861) (lf 7527046293573482151976) (lf 1564861) (lf 1564861)) (node (lf 48934106505241) (lf 13154607172) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 7453250302387237781643) (lf 3309863) (lf 129755526299716) (lf 7453250302387237781643)) (node (lf 101716168335497) (lf 6346382606463792283672) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728707) (lf 7896125292435443646508) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 1071964471708991556) (lf 1826911) (lf 1826911))) (node (node (lf 46731190542357) (lf 3490135) (lf 1153040262869221412) (lf 46731190542357)) (node (lf 1071961176664260774) (lf 123155503644696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 128106595131529) (lf 900819986267308086) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 8707610875103090622472) (lf 15906676933) (lf 15906676933))) (node (node (lf 48929945329673) (lf 783715955829489692) (lf 1153049060304551992) (lf 48929945329673)) (node (lf 105015777091735) (lf 10469621788) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135158341) (lf 1071941932593037320) (lf 64327135158341) (lf 64327135158341)) (node (lf 1958063) (lf 129751902421006) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1543626759) (lf 3383707) (lf 8707908120375079010326) (lf 1543626759)) (node (lf 125906229502117) (lf 954863182198366262) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074909) (lf 8264952085320225423400) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509721) (lf 747687708499165220) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 11611119757) (lf 3408183) (lf 2097232) (lf 11611119757)) (node (lf 15772000427) (lf 7084306412609045069848) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 7822239238048180518958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 17181139024) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 117108257235077) (lf 3539297) (lf 9002839861568947552294) (lf 117108257235077)) (node (lf 12148170899) (lf 7084306414808068325404) (lf 12148170899) (lf 12148170899)) (node (lf 59928820162573) (lf 963875879145553984) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 7969876220142187741192) (lf 16040927463) (lf 16040927463))) (node (node (lf 119309428007049) (lf 86866653634590) (lf 9002983993249698086980) (lf 119309428007049)) (node (lf 1515577) (lf 6715389548831227346974) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 1044920335097200652) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 90169885884436) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 155659) (lf 16577650871) (lf 1044916484390125588) (lf 155659)) (node (lf 10478164980977407000588) (lf 810742501865848876) (lf 1098997064119550032) (lf 10478164980977407000588)) (node (lf 3825541145) (lf 98966650126366) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151126) (lf 738675560972320788) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 9740205143286557491204) (lf 3277077) (lf 127554489745446) (lf 9740205143286557491204)) (node (lf 8486322024707362447522) (lf 112163272900684) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819292335) (lf 116559507521576) (lf 12819292335) (lf 12819292335)) (node (lf 1007699) (lf 1044926383417786406) (lf 1007699) (lf 1007699))) (node (node (lf 11745222791) (lf 3260741) (lf 7969741127546529169444) (lf 11745222791)) (node (lf 1062952877763674276) (lf 7896017195049270280216) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933166964805) (lf 100067638165556) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990885) (lf 666607514862911496) (lf 1990885) (lf 1990885))) (node (node (lf 87421443301523) (lf 3375481) (lf 140750642249776) (lf 87421443301523)) (node (lf 103916265447589) (lf 7084360458003596869660) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232238784527) (lf 8265105227498765598796) (lf 52232238784527) (lf 52232238784527)) (node (lf 1049465172316979368) (lf 8707908112678497615880) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 7158066364012550996100) (lf 1693417238545760312) (lf 140747421122580) (lf 7158066364012550996100)) (node (lf 10551960982613777399830) (lf 819750800632234030) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864792845361676440) (lf 7896125284738862252062) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9076770979996205891734) (lf 85222218137622) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 13490266249) (lf 3490079) (lf 12348686392) (lf 13490266249)) (node (lf 26940786647049) (lf 1597518) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620231151800) (lf 7084369473998944649260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510321741) (lf 17181138992) (lf 6510321741) (lf 6510321741))) (node (node (lf 10134659219) (lf 3211601) (lf 9002839860469435924516) (lf 10134659219)) (node (lf 91277957880799342247591950) (lf 918817892102406168) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933703852041) (lf 112162266251316) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258181) (lf 129751499767816) (lf 7047258181) (lf 7047258181))) (node (node (lf 7896026205551489900690) (lf 918841536568459288) (lf 9002893914660080746552) (lf 7896026205551489900690)) (node (lf 31339772698647) (lf 8265006121918684200988) (lf 31339772698647) (lf 31339772698647)) (node (lf 1513262256791060552) (lf 698139315229851656) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15906676909) (lf 6789140486433576091660) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 10000375941) (lf 17248821441) (lf 6789140491931134230550) (lf 10000375941)) (node (lf 1351717) (lf 918841538447507508) (lf 1351717) (lf 1351717)) (node (lf 1564851) (lf 7379481348182792060968) (lf 1564851) (lf 1564851)) (node (lf 53332287332377) (lf 1269840) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 42334217805837) (lf 3457325) (lf 13288210502) (lf 42334217805837)) (node (lf 128105521160357) (lf 702645109988229144) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926090784102505085681668) (lf 11543363628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054863) (lf 972886381565771846) (lf 6376054863) (lf 6376054863))) (node (node (lf 46732801187861) (lf 3391835) (lf 828753594659766310) (lf 46732801187861)) (node (lf 8781505959233624260750) (lf 6641539521041959993372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044945627757707400) (lf 12214452278) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15369543845) (lf 74772159791112) (lf 15369543845) (lf 15369543845))) (node (node (lf 10330573028832560988180) (lf 918841536836894748) (lf 7969885260326791331908) (lf 10330573028832560988180)) (node (lf 135802102669463) (lf 123155772080156) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610133) (lf 698139315498287116) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248936173) (lf 6789140487533087719438) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 4764917767) (lf 3260681) (lf 11006246948) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 918841539252813888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559197) (lf 819747496393097256) (lf 12953559197) (lf 12953559197)) (node (lf 119311307448473) (lf 891802890870751259) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 112710479093893) (lf 3522871) (lf 135254426697816) (lf 112710479093893)) (node (lf 1417261) (lf 92369177608216) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 105564793733166) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401323098192) (lf 1062977065811017832) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 117110136348821) (lf 3228009) (lf 140748629082150) (lf 117110136348821)) (node (lf 16308920467) (lf 92369446043676) (lf 16308920467) (lf 16308920467)) (node (lf 100344827939109294114947084) (lf 117660629778496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 1153029265873731592) (lf 16577847527) (lf 16577847527))) (node (node (lf 7969822186296669536392) (lf 10940039198) (lf 1153052359644790852) (lf 7969822186296669536392)) (node (lf 3825655861) (lf 774706002561171486) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 1107970729880502284) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 107762072190996) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1204357) (lf 7986913337) (lf 7305793440084505690132) (lf 1204357)) (node (lf 103914386137229) (lf 918828887084204067) (lf 1108013059601662032) (lf 103914386137229)) (node (lf 106115288719529) (lf 819741998834958366) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804250415315) (lf 882790749048438804) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 9740205152083657170948) (lf 3408153) (lf 12348489776) (lf 9740205152083657170948)) (node (lf 1384489) (lf 1008918477656555596) (lf 1384489) (lf 1384489)) (node (lf 1564847) (lf 7379481350381815316524) (lf 1564847) (lf 1564847)) (node (lf 1810643) (lf 1107976778201088038) (lf 1810643) (lf 1810643))) (node (node (lf 9597722761) (lf 3211591) (lf 828752495148138532) (lf 9597722761)) (node (lf 1062952877763625100) (lf 819738700300075032) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57729796874311) (lf 7896071253637961613364) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990887) (lf 7231799291609604079624) (lf 1990887) (lf 1990887))) (node (node (lf 100615985504407) (lf 3506553) (lf 134148203872304) (lf 100615985504407)) (node (lf 134702591025301) (lf 7822230220953321111580) (lf 134702591025301) (lf 134702591025301)) (node (lf 61028197523471) (lf 14227767374) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 1153051256106614792) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 2483101701) (lf 17248936159) (lf 9003056024455457079316) (lf 2483101701)) (node (lf 122606218043535) (lf 918829992434565166) (lf 122606218043535) (lf 122606218043535)) (node (lf 499739) (lf 963857187447881758) (lf 499739) (lf 499739)) (node (lf 53332287348821) (lf 11007123492) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1006739467) (lf 3227941) (lf 130854232637496) (lf 1006739467)) (node (lf 57727112224777) (lf 14227767363) (lf 57727112224777) (lf 57727112224777)) (node (lf 140750441906360) (lf 105564659515436) (lf 140750441906360) (lf 140750441906360)) (node (lf 6241755165) (lf 1062950677531951160) (lf 6241755165) (lf 6241755165))) (node (node (lf 14161207443) (lf 3391829) (lf 8560172045895129923620) (lf 14161207443)) (node (lf 96218744414351) (lf 954846689524039704) (lf 96218744414351) (lf 96218744414351)) (node (lf 119310502125765) (lf 8265096207105371308084) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564549) (lf 6789140484234552836104) (lf 7852564549) (lf 7852564549))) (node (node (lf 1253401) (lf 954846689523949592) (lf 9002902921859335503928) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 7822320292945868685340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 747682759421771784) (lf 14430150867) (lf 14430150867)) (node (lf 1648378493627318350) (lf 972854491232206860) (lf 1648378493627318350) (lf 1648378493627318350)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 8560027923010472411158) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 954870335466537012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466523) (lf 8264925063722461151272) (lf 1466523) (lf 1466523)) (node (lf 53332287234073) (lf 15838961772) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 10537246859) (lf 3178801) (lf 134153707094086) (lf 10537246859)) (node (lf 1044936279962468516) (lf 6198817661073102192664) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 117111747322053) (lf 123156845821996) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 1098987171132375110) (lf 1843423) (lf 1843423))) (node (node (lf 117108257235091) (lf 3539291) (lf 972868784883105830) (lf 117108257235091)) (node (lf 35737416605737) (lf 7526983236581629083676) (lf 35737416605737) (lf 35737416605737)) (node (lf 7181262859) (lf 7822320312737077985344) (lf 7181262859) (lf 7181262859)) (node (lf 7047274567) (lf 7231952413996934955016) (lf 7047274567) (lf 7047274567))) (node (node (lf 101715094462613) (lf 10940022812) (lf 972885277557784644) (lf 101715094462613)) (node (lf 135802505322663) (lf 6715371534432717832222) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 738675560435449868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17181819116) (lf 8781388847497343172622) (lf 17181819116) (lf 17181819116)))) (node (node (node (lf 11208302727) (lf 3522827) (lf 11006509092) (lf 11208302727)) (node (lf 88858040197222780681601030) (lf 12886237248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 864795044384964764) (lf 8265006128515753967656) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1008925627905638552) (lf 972867687720615972) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 1171471) (lf 3506491) (lf 17181769832) (lf 1171471)) (node (lf 59926672416781) (lf 774702704026288152) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217785703672605851654) (lf 954858784151945262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709958095064) (lf 1108013062084804712) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7822230220957885309074) (lf 3178861) (lf 1153055656166457382) (lf 7822230220957885309074)) (node (lf 29140480991253) (lf 774704903049543708) (lf 29140480991253) (lf 29140480991253)) (node (lf 121509793800333) (lf 963880277192065096) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781927) (lf 8707754990291166740488) (lf 16577781927) (lf 16577781927))) (node (node (lf 237595) (lf 878296496611885096) (lf 1062958370958999622) (lf 237595)) (node (lf 31339772715033) (lf 7527055295275178770462) (lf 31339772715033) (lf 31339772715033)) (node (lf 9002984002601856041108) (lf 747682759824424974) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706416615604) (lf 130851816718356) (lf 134706416615604) (lf 134706416615604))))) (node (node (node (node (lf 1204359) (lf 7852597337) (lf 1153029266679037972) (lf 1204359)) (node (lf 990878240020267148) (lf 107213927071788) (lf 1153049062452035672) (lf 990878240020267148)) (node (lf 106115288703129) (lf 864777995108745246) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415303) (lf 1044920335634071572) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 92919001325703) (lf 3391773) (lf 14496235568) (lf 92919001325703)) (node (lf 57727112241189) (lf 13690830915) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806208975238779568176) (lf 95669054717996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827019) (lf 10402529328) (lf 1827019) (lf 1827019))) (node (node (lf 1163404) (lf 3342663) (lf 1044925280483147812) (lf 1163404)) (node (lf 26941189316623) (lf 864774696573861912) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259986953) (lf 900818886755680308) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 91268592222216) (lf 1925315) (lf 1925315))) (node (node (lf 118209782161559) (lf 3416479) (lf 1099005860212703280) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 7527091322972686172188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100949364644899552838074382) (lf 117661971955796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1071986469458493610) (lf 9002677717688710758412) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 4630618117) (lf 140753999085790) (lf 10066722838) (lf 4630618117)) (node (lf 999903581552459918) (lf 1008901984982138926) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516123) (lf 117658348077086) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 1269808) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 11476770955) (lf 3162407) (lf 108864805060676) (lf 11476770955)) (node (lf 57728185999369) (lf 14362894422) (lf 57728185999369) (lf 57728185999369)) (node (lf 680003) (lf 8265042159511796252716) (lf 680003) (lf 680003)) (node (lf 14832804045) (lf 972885282054144068) (lf 14832804045) (lf 14832804045))) (node (node (lf 29139004465171) (lf 3359063) (lf 7969885242734605287460) (lf 29139004465171)) (node (lf 131404458746023) (lf 8265096191712208519192) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502125705) (lf 7379562420672666271798) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 6789149491433807593480) (lf 16443580645) (lf 16443580645))) (node (node (lf 31337759301641) (lf 1008913529116033048) (lf 9002983986652628320312) (lf 31337759301641)) (node (lf 101717107957927) (lf 7822338307344378200092) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 891797947497889800) (lf 14430134419) (lf 14430134419)) (node (lf 1958123) (lf 9002677718788222386190) (lf 1958123) (lf 1958123)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 140747555078166) (lf 1006706695)) (node (lf 99517145063557) (lf 864791194952532022) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575925) (lf 7379508369780556333096) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509781) (lf 16510050422) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 112710479093899) (lf 3326257) (lf 15570108496) (lf 112710479093899)) (node (lf 1400875) (lf 7822131139562495524888) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 810743595673223214) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826975) (lf 129752774836304) (lf 1826975) (lf 1826975))) (node (node (lf 86321931657349) (lf 3440993) (lf 7231952430489609371686) (lf 86321931657349)) (node (lf 1369129474381414440) (lf 86871887822876) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1679437) (lf 7822338327135587500096) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 8707691939896383438856) (lf 7449927719) (lf 7449927719))) (node (node (lf 119309428007063) (lf 783715955963707422) (lf 140750642348100) (lf 119309428007063)) (node (lf 9076653869361651925142) (lf 7822176178857304195102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319301) (lf 882790748511567884) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 7231952417295469838350) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13355835527) (lf 3162383) (lf 130852890460196) (lf 13355835527)) (node (lf 100617059377319) (lf 109962102161480) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592287) (lf 7822320299542938452008) (lf 4362592287) (lf 4362592287)) (node (lf 778333) (lf 1098968479434702884) (lf 778333) (lf 778333))) (node (node (lf 25840603750407) (lf 3440961) (lf 135255903092846) (lf 25840603750407)) (node (lf 95119232770189) (lf 6715398552731947221016) (lf 95119232770189) (lf 95119232770189)) (node (lf 118210990497927) (lf 117659421818926) (lf 118210990497927) (lf 118210990497927)) (node (lf 140752589652184) (lf 140753327317100) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1237015) (lf 3342701) (lf 972878680487821360) (lf 1237015)) (node (lf 64324987297813) (lf 6715398554930970476572) (lf 64324987297813) (lf 64324987297813)) (node (lf 1062962225558880396) (lf 116561655005256) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13282128667113555558440) (lf 1044909887320621064) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1286299) (lf 918841537642201128) (lf 8560262136579375169606) (lf 1286299)) (node (lf 35737953542169) (lf 95668115193886) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106587207) (lf 891797947900542990) (lf 48934106587207) (lf 48934106587207)) (node (lf 134705476960436) (lf 738671705970737172) (lf 134705476960436) (lf 134705476960436)))))) (node (node (node (node (node (lf 155653) (lf 135805995245751) (lf 882786895388868628) (lf 155653)) (node (lf 33537050976269) (lf 13087604776) (lf 1153049061244076102) (lf 33537050976269)) (node (lf 35737953443865) (lf 810734799580200990) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426780905495) (lf 1071941932995690510) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 1122313) (lf 3522835) (lf 101166210285606) (lf 1122313)) (node (lf 100617059360903) (lf 13423370312) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 112161460944936) (lf 12953575599) (lf 12953575599)) (node (lf 778323) (lf 891803996086911014) (lf 778323) (lf 778323))) (node (node (lf 10671480971) (lf 3178821) (lf 747687701318516772) (lf 10671480971)) (node (lf 130303739076749) (lf 7084360455804573614104) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575395639430) (lf 819754093462863924) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 106994141370981130044981282) (lf 8707502788712033533960) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 47830836371463) (lf 3342703) (lf 140749836845104) (lf 47830836371463)) (node (lf 101716973740181) (lf 7895990175650529263644) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523139599) (lf 1008918473160114252) (lf 44535523139599) (lf 44535523139599)) (node (lf 15638241449) (lf 8560262102494514708488) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 1597579) (lf 1693418338862694456) (lf 972858889278717972) (lf 1597579)) (node (lf 34636696838159) (lf 13087637548) (lf 34636696838159) (lf 34636696838159)) (node (lf 864792845495992472) (lf 109961766567966) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061571270) (lf 85222217875478) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 92919001325701) (lf 3408159) (lf 2097200) (lf 92919001325701)) (node (lf 57728185999399) (lf 123156241842254) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197744825) (lf 7822230229749414133804) (lf 141300197744825) (lf 141300197744825)) (node (lf 999920077649821850) (lf 134148203610139) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 3422724115) (lf 3408207) (lf 7305739405685070168100) (lf 3422724115)) (node (lf 61026049777679) (lf 7822320290746845429784) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 918833285265195060) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 9127460872) (lf 1876069) (lf 1876069))) (node (node (lf 118209782210711) (lf 810737553325326360) (lf 882806687403638840) (lf 118209782210711)) (node (lf 1499191) (lf 864776895597117468) (lf 1499191) (lf 1499191)) (node (lf 1513254010252525640) (lf 108862054031430) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 15906726061) (lf 101164465455116) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 10000343173) (lf 2105569) (lf 17181098006) (lf 10000343173)) (node (lf 1368227) (lf 819754099167117364) (lf 1368227) (lf 1368227)) (node (lf 1548467) (lf 774711500119310376) (lf 1548467) (lf 1548467)) (node (lf 5973401625) (lf 13154345028) (lf 5973401625) (lf 5973401625))) (node (node (lf 1155085) (lf 3326247) (lf 134153572876356) (lf 1155085)) (node (lf 128105521160359) (lf 6420169582758764707864) (lf 128105521160359) (lf 128105521160359)) (node (lf 1613893) (lf 112161729380396) (lf 1613893) (lf 1613893)) (node (lf 6510338135) (lf 140750642962500) (lf 6510338135) (lf 6510338135))) (node (node (lf 29138736029701) (lf 3539287) (lf 8707908128071660404772) (lf 29138736029701)) (node (lf 1071952929991475342) (lf 6198817663272125448220) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128107668906121) (lf 109963377180726) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 1153012773199069192) (lf 15906676901) (lf 15906676901))) (node (node (lf 48932092846101) (lf 878297595318222876) (lf 9076897063737167347768) (lf 48932092846101)) (node (lf 135802505339063) (lf 8265096193911231774748) (lf 135802505339063) (lf 135802505339063)) (node (lf 46734814781461) (lf 1107970729612066824) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040943791) (lf 135249460641806) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 1153049058022850582) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 12215148598) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094009373) (lf 98967321215016) (lf 4094009373) (lf 4094009373)) (node (lf 119311441666201) (lf 90170355744804) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 13758603405) (lf 3424567) (lf 127557845188696) (lf 13758603405)) (node (lf 11745452171) (lf 7379454317788934766616) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 100067235512366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348696) (lf 17180876880) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 117110136316053) (lf 3162467) (lf 1153022670817132582) (lf 117110136316053)) (node (lf 16308936883) (lf 7379454319987958022172) (lf 16308936883) (lf 16308936883)) (node (lf 59928551661581) (lf 12885540928) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 8560172030501967134728) (lf 16577798375) (lf 16577798375))) (node (node (lf 828746454143238280) (lf 107212987547678) (lf 1153040265016705092) (lf 828746454143238280)) (node (lf 35737953558581) (lf 7084324430306089467934) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771093) (lf 1062934733606715404) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 91269397528596) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1112522164304265398) (lf 140747420860436) (lf 77978150488493595035746308)) (node (lf 10478164998020038606868) (lf 810742495423397932) (lf 140751984590928) (lf 10478164998020038606868)) (node (lf 106115288719541) (lf 7084369466302363254814) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511405016791359471638) (lf 747682760227078164) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 9740205152082650513412) (lf 3162391) (lf 129753513033766) (lf 9740205152082650513412)) (node (lf 8486285992611741450374) (lf 954875276826345539) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292319) (lf 117659019165736) (lf 12819292319) (lf 12819292319)) (node (lf 1007691) (lf 1062940781927301158) (lf 1007691) (lf 1007691))) (node (node (lf 11745353871) (lf 3293509) (lf 8560036937906308562980) (lf 11745353871)) (node (lf 1062944631225090188) (lf 8264952076524132401176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729259987013) (lf 7379562419573154644020) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 7231790284410349322248) (lf 1876163) (lf 1876163))) (node (node (lf 100615582834835) (lf 3408249) (lf 972886377069330480) (lf 100615582834835)) (node (lf 103916265447573) (lf 7379508363183486566428) (lf 103916265447573) (lf 103916265447573)) (node (lf 61028331806735) (lf 117661435084876) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 1153049057083326472) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1089541) (lf 1007731) (lf 9002983966861419020308) (lf 1089541)) (node (lf 10551960982613777399822) (lf 864786796906020910) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516157) (lf 8265060166213724373022) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 1044920335768289302) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 110512261243017) (lf 3522847) (lf 118759604551736) (lf 110512261243017)) (node (lf 57727649128485) (lf 963886874261880899) (lf 57727649128485) (lf 57727649128485)) (node (lf 1153027620231151800) (lf 7527091331768779194412) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510321693) (lf 882806692436803640) (lf 6510321693) (lf 6510321693))) (node (node (lf 12013707411) (lf 3244369) (lf 1153022670682914852) (lf 12013707411)) (node (lf 91277957943850287122169870) (lf 7822338305145354944536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874249) (lf 954862082686828596) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 134149546344456) (lf 7047258149) (lf 7047258149))) (node (node (lf 7896026202252887867526) (lf 83568118751256) (lf 1153029269094957112) (lf 7896026202252887867526)) (node (lf 30239992635415) (lf 105563585773596) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 698140414741495816) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 7305649320498383061004) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 7231862349700968775702) (lf 11074117765)) (node (lf 29140078370853) (lf 98961281540148) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564843) (lf 7527055300772736909352) (lf 1564843) (lf 1564843)) (node (lf 5973385289) (lf 14496784472) (lf 5973385289) (lf 5973385289))) (node (node (lf 9887797112474035109892) (lf 3359023) (lf 118760544075846) (lf 9887797112474035109892)) (node (lf 128104447385737) (lf 7895909108658213191704) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681079912863791333380) (lf 7896161321232462676012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376054815) (lf 1044943975603830854) (lf 6376054815) (lf 6376054815))) (node (node (lf 83418980840614172431630340) (lf 3440987) (lf 882796790993518630) (lf 83418980840614172431630340)) (node (lf 26941189365801) (lf 6715326497336932417564) (lf 26941189365801) (lf 26941189365801)) (node (lf 1044953874296258696) (lf 116560447045686) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1892455) (lf 972852292208689160) (lf 1892455) (lf 1892455))) (node (node (lf 10330573028832560988168) (lf 85767142006812) (lf 8560181070686570725444) (lf 10330573028832560988168)) (node (lf 100617327796375) (lf 6346436652957855711262) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 698140415009931276) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248936169) (lf 7231862345302922264590) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 4765048839) (lf 3293449) (lf 101166076067876) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 107215269249088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 7896026211044618059816) (lf 12685058221) (lf 12685058221)) (node (lf 123709622395033) (lf 891802896575283236) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 112711552835717) (lf 3359035) (lf 17181638744) (lf 112711552835717)) (node (lf 26941055131661) (lf 6420241640352802766872) (lf 26941055131661) (lf 26941055131661)) (node (lf 56630687948871) (lf 109962840309806) (lf 56630687948871) (lf 56630687948871)) (node (lf 141302345490649) (lf 1071984265065775208) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 117110136283269) (lf 3309929) (lf 1153040263003439142) (lf 117110136283269)) (node (lf 8929043885775664726162) (lf 6641602571436743295004) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871749) (lf 123158187999296) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911047) (lf 891787498379329544) (lf 16040911047) (lf 16040911047))) (node (node (lf 972878684850667656) (lf 10603749406) (lf 1153056757691367492) (lf 972878684850667656)) (node (lf 35737953558569) (lf 7822194193255813709854) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406084) (lf 698140415144149006) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706483601589) (lf 108861583835156) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1335429) (lf 7986815065) (lf 882786896194338836) (lf 1335429)) (node (lf 121506572181645) (lf 918828892922937388) (lf 140753058463824) (lf 121506572181645)) (node (lf 106115288719513) (lf 7822239229252087496734) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441748119) (lf 891797948303196180) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 10268778631) (lf 3424537) (lf 13153894448) (lf 10268778631)) (node (lf 26940786663461) (lf 1008918479804039244) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564831) (lf 7527055302971760164908) (lf 1564831) (lf 1564831)) (node (lf 1810635) (lf 101165472088112) (lf 1810635) (lf 1810635))) (node (node (lf 9530605704) (lf 3227975) (lf 882795691481890852) (lf 9530605704)) (node (lf 1433647) (lf 8264961083723387158552) (lf 1433647) (lf 1433647)) (node (lf 44535120453641) (lf 8265006135112823734324) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892547) (lf 675614716265152520) (lf 1892547) (lf 1892547))) (node (node (lf 118208171548823) (lf 3539321) (lf 1098997064119550000) (lf 118208171548823)) (node (lf 134702859460757) (lf 8264952078723155656732) (lf 134702859460757) (lf 134702859460757)) (node (lf 100949364644900102929465414) (lf 14362001486) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 1153055654153191432) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 4630585349) (lf 17248936127) (lf 1153049057888632852) (lf 4630585349)) (node (lf 855771350710796430) (lf 918841538044854318) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007677) (lf 10603839518) (lf 1007677) (lf 1007677)) (node (lf 48934106603593) (lf 11006861348) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 5033271307) (lf 3260709) (lf 134152767569976) (lf 5033271307)) (node (lf 31339370061833) (lf 14228676692) (lf 31339370061833) (lf 31339370061833)) (node (lf 565315) (lf 7527172396562072010796) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 1071957876786708536) (lf 15101305045) (lf 15101305045))) (node (node (lf 14161436819) (lf 3424597) (lf 9002893903664964468772) (lf 14161436819)) (node (lf 131403384971431) (lf 963853888912998424) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147973) (lf 116560312827956) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564517) (lf 7969732104954111623176) (lf 7852564517) (lf 7852564517))) (node (node (lf 13745439023113) (lf 954870333587488792) (lf 1044936275599687736) (lf 13745439023113)) (node (lf 93696104730989123407855638) (lf 7896107269240841109532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 85221278351368) (lf 16309199059) (lf 16309199059)) (node (lf 13503516619794991923246) (lf 8707908114877520871436) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 13221798021) (lf 3260675) (lf 8781388851895389683734) (lf 13221798021)) (node (lf 99517413531813) (lf 12080930868) (lf 99517413531813) (lf 99517413531813)) (node (lf 1400987) (lf 95668786282536) (lf 1400987) (lf 1400987)) (node (lf 6510288921) (lf 15838699628) (lf 6510288921) (lf 6510288921))) (node (node (lf 11610988683) (lf 3211569) (lf 135253218738246) (lf 11610988683)) (node (lf 1044928033423917192) (lf 6641539518842936737816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 125907840344261) (lf 6715425586424339398702) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321375) (lf 1107994370387132486) (lf 15101321375) (lf 15101321375))) (node (node (lf 99516339626131) (lf 3318163) (lf 1044926379994775590) (lf 99516339626131)) (node (lf 1369121227842879528) (lf 711654508266242076) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15772262603) (lf 7896107289032050409536) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 7305739390291907379208) (lf 7047274535) (lf 7047274535))) (node (node (lf 119307280507029) (lf 10469531676) (lf 1044942872669454404) (lf 119307280507029)) (node (lf 135801968320663) (lf 7084306415907579953182) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974708232082422267924) (lf 747682759690207244) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17181819112) (lf 9002749776382260445198) (lf 17181819112) (lf 17181819112)))) (node (node (node (lf 13355786375) (lf 3195149) (lf 118758262374436) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 12885450816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 105564391079976) (lf 1564735) (lf 1564735)) (node (lf 977398781112287384) (lf 1044925283906158628) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 25840603750411) (lf 3350935) (lf 130857722298476) (lf 25840603750411)) (node (lf 59926403915789) (lf 7822194189957278826520) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 963865983540903982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564942040) (lf 140753058881640) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7822230218758660702340) (lf 3195245) (lf 882806686598234160) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 7822194192156302082076) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 13422411848) (lf 130305886822541) (lf 130305886822541)) (node (lf 15503777959) (lf 9002902895471056437256) (lf 15503777959) (lf 15503777959))) (node (node (lf 253979) (lf 783718705078321192) (lf 1098987168514834502) (lf 253979)) (node (lf 3825655849) (lf 783713201815928862) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 85221681004558) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416484532) (lf 134150351650836) (lf 134706416484532) (lf 134706416484532))))) (node (node (node (node (lf 1335431) (lf 7852597305) (lf 891794095449096212) (lf 1335431)) (node (lf 990895282651873428) (lf 1008900885470511148) (lf 9076897081329353392216) (lf 990895282651873428)) (node (lf 101716973658265) (lf 7822284265248361283614) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311441649815) (lf 1071941933398343700) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 110511187370119) (lf 3440925) (lf 15570108464) (lf 110511187370119)) (node (lf 31339370061863) (lf 13691805772) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047702584) (lf 6715425585324827770924) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826971) (lf 118757658394672) (lf 1826971) (lf 1826971))) (node (node (lf 1163400) (lf 3457353) (lf 1098968476816900132) (lf 1163400)) (node (lf 61026184060967) (lf 7822284261949826400280) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933703852101) (lf 7822320306140008218676) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925283) (lf 9127198728) (lf 1925283) (lf 1925283))) (node (node (lf 100615985488019) (lf 3383707) (lf 140753058463792) (lf 100615985488019)) (node (lf 9002857885867424759956) (lf 7896026204447548293148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535523156041) (lf 123159530176596) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 6051207673089068548108) (lf 1941613) (lf 1941613)))) (node (node (node (lf 2483200005) (lf 140753999085758) (lf 101165136543766) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 11677319203) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1007679) (lf 123155906297886) (lf 1007679) (lf 1007679)) (node (lf 6510288983) (lf 1007664) (lf 6510288983) (lf 6510288983))) (node (node (lf 13624254603) (lf 3211559) (lf 13153992772) (lf 13624254603)) (node (lf 101716168335525) (lf 15033720928) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 109962706092076) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 1044942876092203076) (lf 14832803997) (lf 14832803997))) (node (node (lf 46731190509587) (lf 3408215) (lf 8560181053094384680996) (lf 46731190509587)) (node (lf 131403384938639) (lf 116558433779736) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147913) (lf 7527136373262611120182) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 7231871349203642138632) (lf 15638241477) (lf 15638241477))) (node (node (lf 48929945346057) (lf 10939990040) (lf 9076770962947600744504) (lf 48929945346057)) (node (lf 101717107957911) (lf 7896125283639350624284) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309182611) (lf 85221278613512) (lf 16309182611) (lf 16309182611)) (node (lf 16040943791) (lf 6051207674188580175886) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 9002839852772854530070) (lf 1543577607)) (node (lf 125906229469349) (lf 900827140072210486) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575917) (lf 7527082322370501181480) (lf 4362575917) (lf 4362575917)) (node (lf 119311441764553) (lf 16509788278) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 10537246853) (lf 3391797) (lf 15838576720) (lf 10537246853)) (node (lf 3154485291) (lf 86871619387416) (lf 3154485291) (lf 3154485291)) (node (lf 125907840311429) (lf 7896017207143898185774) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843297) (lf 130852286480464) (lf 1843297) (lf 1843297))) (node (node (lf 99516339658901) (lf 3473761) (lf 828753596270444582) (lf 99516339658901)) (node (lf 1466419) (lf 6346436651858344083484) (lf 1466419) (lf 1466419)) (node (lf 42336231399437) (lf 7896125303430559924288) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798663) (lf 1153022668803866632) (lf 7986798663) (lf 7986798663))) (node (node (lf 101715094446217) (lf 900806791725080606) (lf 8560262135479863541828) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 92369580261406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 891797947766325260) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 7305739393590442262542) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11208417415) (lf 3211535) (lf 134151425392676) (lf 11208417415)) (node (lf 96218610196615) (lf 109964249645128) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228309039) (lf 7896107275837910876200) (lf 4228309039) (lf 4228309039)) (node (lf 761939) (lf 1107975678689460260) (lf 761939) (lf 761939))) (node (node (lf 43433863667727) (lf 3473729) (lf 17181818990) (lf 43433863667727)) (node (lf 130303739125925) (lf 7379481339386699038744) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575462789314) (lf 123156980039726) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 843877) (lf 1099009161364930670) (lf 843877) (lf 843877))) (node (node (lf 30238650343447) (lf 3162479) (lf 1044936275599491120) (lf 30238650343447)) (node (lf 93089501971846011145191444) (lf 7084333436405832597532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1062970472097464460) (lf 117661166649416) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15638257865) (lf 1062924286098538504) (lf 15638257865) (lf 15638257865))) (node (node (lf 1302683) (lf 92369916117032) (lf 9002983994349209714758) (lf 1302683)) (node (lf 4362543157) (lf 6715425577628246376478) (lf 4362543157) (lf 4362543157)) (node (lf 52232775721031) (lf 85221681266702) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 7305649324896429572116) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 90119) (lf 16577781975) (lf 891794094777827348) (lf 90119)) (node (lf 51129237020685) (lf 783720904101576748) (lf 1044953867785797712) (lf 51129237020685)) (node (lf 4362543145) (lf 7822230222052832739358) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151174) (lf 698140415546802196) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 40134926082057) (lf 3178773) (lf 107763280150566) (lf 40134926082057)) (node (lf 127005875364007) (lf 112155421147171) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575583) (lf 963862685006020648) (lf 12953575583) (lf 12953575583)) (node (lf 1007711) (lf 91269867634726) (lf 1007711) (lf 1007711))) (node (node (lf 11745222795) (lf 3195205) (lf 6789149506826970382372) (lf 11745222795)) (node (lf 130304812884109) (lf 7379508360984463310872) (lf 130304812884109) (lf 130304812884109)) (node (lf 1646665) (lf 7822239241346715402292) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 81372987424776) (lf 1892581) (lf 1892581))) (node (node (lf 47832447049751) (lf 3482023) (lf 972885277557686320) (lf 47832447049751)) (node (lf 99517816152213) (lf 95667980976156) (lf 99517816152213) (lf 99517816152213)) (node (lf 61028331806791) (lf 13690847308) (lf 61028331806791) (lf 61028331806791)) (node (lf 128108474212521) (lf 9002983960264349253640) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 1335443) (lf 13872483031964266987576) (lf 1044916484390387732) (lf 1335443)) (node (lf 10551816850382935736334) (lf 810743601377476654) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 833265998702641304) (lf 918821190637289502) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8191327264458147414166) (lf 882790749182656534) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 11342651529) (lf 3440927) (lf 107764488110136) (lf 11342651529)) (node (lf 57727112241161) (lf 1335374) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728441) (lf 7896017206044386557996) (lf 141300197728441) (lf 141300197728441)) (node (lf 1810525) (lf 134148673929264) (lf 1810525) (lf 1810525))) (node (node (lf 5570207763) (lf 3457359) (lf 8560118002699601379364) (lf 5570207763)) (node (lf 91276186993368266130636814) (lf 8265042148516679974936) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259970569) (lf 7822338320538517733428) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 118756383326216) (lf 7315726437) (lf 7315726437))) (node (node (lf 6715326495144419672198) (lf 819744752580083736) (lf 7969876246530466807864) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 7822284264148849655836) (lf 31339772796967) (lf 31339772796967)) (node (lf 1513262256791076940) (lf 129752774959212) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 130307900154029) (lf 129751768203276) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 11074084997) (lf 2105537) (lf 6125057705276382412822) (lf 11074084997)) (node (lf 1400995) (lf 864790095440904244) (lf 1400995) (lf 1400995)) (node (lf 1548459) (lf 8264916056523206393896) (lf 1548459) (lf 1548459)) (node (lf 53332287332425) (lf 13288824902) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 24740957888523) (lf 3391789) (lf 135253084520516) (lf 24740957888523)) (node (lf 128104447402121) (lf 7379400274593406222360) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412161093) (lf 954857684640317484) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338127) (lf 108862053679174) (lf 6510338127) (lf 6510338127))) (node (node (lf 46732801155093) (lf 3277145) (lf 1153049058962374692) (lf 46732801155093)) (node (lf 1071961176664260750) (lf 6346391615862070296604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1044953874296258756) (lf 7896125297933001785398) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16443547845) (lf 828737101985349640) (lf 16443547845) (lf 16443547845))) (node (node (lf 48932092846089) (lf 810737553593761820) (lf 1153055657374416952) (lf 48932092846089)) (node (lf 101717107859607) (lf 116558702215196) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610181) (lf 140747891343368) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040911023) (lf 6125057700878335901710) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4764852231) (lf 3211529) (lf 1153052356557783062) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 12214362166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559221) (lf 7084369471799921393704) (lf 12953559221) (lf 12953559221)) (node (lf 123709622493385) (lf 828752501791981604) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 13758734477) (lf 3473719) (lf 129756868477016) (lf 13758734477)) (node (lf 15772016811) (lf 7895963151853741735960) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 7822284274044454305838) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457348688) (lf 1044953871208480856) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 99516339626117) (lf 3178857) (lf 7969876236634862157862) (lf 99516339626117)) (node (lf 12282388627) (lf 756690504540028956) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114947140) (lf 7896161332227578953792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 8707745983091911983112) (lf 15638257863) (lf 15638257863))) (node (node (lf 972861642219094152) (lf 954849988058832926) (lf 9003056050843736145988) (lf 972861642219094152)) (node (lf 31339772813353) (lf 7379472335485979164702) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705007206597) (lf 1071941932861472780) (lf 134705007206597) (lf 134705007206597)) (node (lf 1108019665060905138) (lf 9932505108) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1106053) (lf 7986913385) (lf 7969822183543728963604) (lf 1106053)) (node (lf 10478164998020038606860) (lf 900814494413422636) (lf 1062977062656868432) (lf 10478164998020038606860)) (node (lf 101717107974313) (lf 7379517371482252951582) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215052822) (lf 85222083657748) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 79791760605869319544422404) (lf 3277079) (lf 135251071254566) (lf 79791760605869319544422404)) (node (lf 8486322021408760414342) (lf 954875284275494988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564855) (lf 123156577386536) (lf 1564855) (lf 1564855)) (node (lf 104576584825608356753915930) (lf 1071947981182058534) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 96217938911371) (lf 3342661) (lf 8707610890496253411364) (lf 96217938911371)) (node (lf 1062952877763674252) (lf 98966247473176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 40136939708425) (lf 7527136372163099492404) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876131) (lf 666607517010395144) (lf 1876131) (lf 1876131))) (node (node (lf 118207768879251) (lf 3424633) (lf 140750776483888) (lf 118207768879251)) (node (lf 101716973625493) (lf 7527082315773431414812) (lf 101716973625493) (lf 101716973625493)) (node (lf 61028197556295) (lf 123158993305676) (lf 61028197556295) (lf 61028197556295)) (node (lf 109412288176133265261412394) (lf 8781713103371979554824) (lf 109412288176133265261412394) (lf 109412288176133265261412394)))) (node (node (node (lf 872488965) (lf 1007723) (lf 1153040261795479572) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 900815593925050414) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499763) (lf 112160789856286) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 1071941933532561430) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7379454317793297612932) (lf 3178789) (lf 127555697705016) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 963886881576763476) (lf 31338833158153) (lf 31338833158153)) (node (lf 140750441922748) (lf 7896026213243641315372) (lf 140750441922748) (lf 140750441922748)) (node (lf 6241820749) (lf 891813891691561016) (lf 6241820749) (lf 6241820749))) (node (node (lf 14161191059) (lf 3342673) (lf 7305793448880598712356) (lf 14161191059)) (node (lf 91277957943850287122137102) (lf 7896125281440327368728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57730333745161) (lf 963869282075787316) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693637) (lf 135249057988616) (lf 7315693637) (lf 7315693637))) (node (node (lf 7896026205551489900678) (lf 107212584894488) (lf 891813886658396216) (lf 7896026205551489900678)) (node (lf 65424633159703) (lf 7527172387765978988572) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933395) (lf 10402988040) (lf 5704933395) (lf 5704933395)) (node (lf 1067481769849749676) (lf 828739301008605196) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 7305649325995941199894) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 107214463942708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564827) (lf 783718699374067752) (lf 1564827) (lf 1564827)) (node (lf 5973385241) (lf 14496522328) (lf 5973385241) (lf 5973385241))) (node (node (lf 9887797121270128132100) (lf 3457327) (lf 127556637229126) (lf 9887797121270128132100)) (node (lf 128105521160329) (lf 8264843990133075312664) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115941660810297348) (lf 116559775957036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6375989279) (lf 1062958374113345606) (lf 6375989279) (lf 6375989279))) (node (node (lf 86321931657363) (lf 3473755) (lf 891803990382477350) (lf 86321931657363)) (node (lf 35737416622125) (lf 7084261378811794538524) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044953874296242312) (lf 117659958689846) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449944167) (lf 1098953083654111240) (lf 7449944167) (lf 7449944167))) (node (node (lf 10330573028832560971784) (lf 954852741669879836) (lf 9002902928456405270596) (lf 10330573028832560971784)) (node (lf 135801968418983) (lf 6420223629252828135454) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 10403020812) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248919785) (lf 7305649321597894688782) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 9597689991) (lf 3326217) (lf 107763145932836) (lf 9597689991)) (node (lf 1368103) (lf 1008913531800387648) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 8264961092519480180776) (lf 12685058205) (lf 12685058205)) (node (lf 1008925627905638600) (lf 891802894427799588) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 112711552966797) (lf 3391803) (lf 134155988795496) (lf 112711552966797)) (node (lf 26941055082509) (lf 6715389545532692463640) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834057990151) (lf 7822338317239982850094) (lf 47834057990151) (lf 47834057990151)) (node (lf 141302345474265) (lf 1099005862830047336) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 6641530511650192507012) (lf 3342697) (lf 8707908129171172032550) (lf 6641530511650192507012)) (node (lf 1482805) (lf 6715389547731715719196) (lf 1482805) (lf 1482805)) (node (lf 112713566560397) (lf 918844280381472840) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911015) (lf 7969885227341442498568) (lf 16040911015) (lf 16040911015))) (node (node (lf 972878684850651272) (lf 13087522846) (lf 972886377069412422) (lf 972878684850651272)) (node (lf 35737953558553) (lf 7895981169550786134046) (lf 35737953558553) (lf 35737953558553)) (node (lf 8117540287063797563540) (lf 10403037198) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705544077493) (lf 118757188632596) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1597573) (lf 7986815033) (lf 8560172037099036901396) (lf 1597573)) (node (lf 121508719730829) (lf 918841537910636588) (lf 140753863868496) (lf 121508719730829)) (node (lf 101717107875993) (lf 100066161770526) (lf 101717107875993) (lf 101717107875993)) (node (lf 122610110881991) (lf 85222083919892) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 11342520455) (lf 3522841) (lf 13288128560) (lf 11342520455)) (node (lf 31338833174565) (lf 13690830883) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 783720898397323308) (lf 1581121) (lf 1581121)) (node (lf 1810587) (lf 107762541953072) (lf 1810587) (lf 1810587))) (node (node (lf 9530605704) (lf 3260743) (lf 891802890870849572) (lf 9530605704)) (node (lf 26941189349415) (lf 100065759117336) (lf 26941189349415) (lf 26941189349415)) (node (lf 57730333745223) (lf 105565196386356) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892515) (lf 8707538817509052563464) (lf 1892515) (lf 1892515))) (node (node (lf 100615582834823) (lf 3187075) (lf 140751984590896) (lf 100615582834823)) (node (lf 134702322458773) (lf 98966515908636) (lf 134702322458773) (lf 134702322458773)) (node (lf 100948774286038799349235726) (lf 15033172046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 1153056753664835592) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1409392645) (lf 16577847487) (lf 9003074038853966594068) (lf 1409392645)) (node (lf 999886538786652302) (lf 95668451000366) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516147) (lf 7896161313535881281566) (lf 516147) (lf 516147)) (node (lf 5973401685) (lf 11141341222) (lf 5973401685) (lf 5973401685))) (node (node (lf 80396297311661228071944203) (lf 3309861) (lf 135252279214136) (lf 80396297311661228071944203)) (node (lf 57728186064937) (lf 14362632278) (lf 57728186064937) (lf 57728186064937)) (node (lf 581699) (lf 900814488709169196) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 891820488761327684) (lf 15101305037) (lf 15101305037))) (node (node (lf 7748434236364146507923) (lf 3490133) (lf 9076680879959936892964) (lf 7748434236364146507923)) (node (lf 131403384971407) (lf 10201186328) (lf 131403384971407) (lf 131403384971407)) (node (lf 110514274869385) (lf 117659824472116) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 8707601867903835865096) (lf 6778560549) (lf 6778560549))) (node (node (lf 31337759301653) (lf 963853888912908312) (lf 1098979471933440056) (lf 31337759301653)) (node (lf 93696104703966975552176150) (lf 109961632350236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 828747552714588168) (lf 14295916691) (lf 14295916691)) (node (lf 1648378493627121710) (lf 1153049057351761932) (lf 1648378493627121710) (lf 1648378493627121710)))) (node (node (node (lf 7231862348606289805445) (lf 3293443) (lf 1153012774138593302) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 12080144436) (lf 95119098552453) (lf 95119098552453)) (node (lf 855787295240175770) (lf 6715425583125804515368) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 5973286937) (lf 15973179502) (lf 5973286937) (lf 5973286937))) (node (node (lf 13758472331) (lf 3244337) (lf 17181491270) (lf 13758472331)) (node (lf 1044936279962468488) (lf 7379409281792660979736) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 117111478853765) (lf 7379508373079091216430) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827031) (lf 118757658394704) (lf 1827031) (lf 1827031))) (node (node (lf 117108525670547) (lf 3375457) (lf 1098969576328527910) (lf 117108525670547)) (node (lf 1369129474381430828) (lf 7822131141761518780444) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 13758980235) (lf 8265042170506912530496) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 828737103596027912) (lf 7986864231) (lf 7986864231))) (node (node (lf 101715094462601) (lf 13087506460) (lf 1098986069003206724) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 7379454321087469649950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400518164) (lf 85221546786828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17181802728) (lf 9076536752677232869390) (lf 17181802728) (lf 17181802728)))) (node (node (node (lf 10134610055) (lf 3244301) (lf 127554355527716) (lf 10134610055)) (node (lf 88859811120682653817520134) (lf 13087801408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592311) (lf 7527172394363048755240) (lf 4362592311) (lf 4362592311)) (node (lf 1008925627905540248) (lf 1062939682415673380) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 43432789794827) (lf 3375425) (lf 134156257230956) (lf 43432789794827)) (node (lf 90671650296583557193433100) (lf 7895981166252251250712) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821735768159698950) (lf 11677581358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140752589668572) (lf 1071986464089030764) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7822230220957683957892) (lf 3244397) (lf 891813885987192880) (lf 7822230220957683957892)) (node (lf 64325255864357) (lf 7895981168451274506268) (lf 64325255864357) (lf 64325255864357)) (node (lf 1062970472097464516) (lf 7896161336625625464904) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1908841) (lf 1153030365385375752) (lf 1908841) (lf 1908841))) (node (node (lf 221203) (lf 878297596123529256) (lf 1107994367903793222) (lf 221203)) (node (lf 3825655833) (lf 7822203200455068467230) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 78073580355598) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1103514964915290292) (lf 135249863294996) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1597575) (lf 7852466233) (lf 8560181044298291658772) (lf 1597575)) (node (lf 990895282651873420) (lf 11543085091) (lf 1153055659521900632) (lf 990895282651873420)) (node (lf 106115288604825) (lf 7896071241543333707806) (lf 106115288604825) (lf 106115288604825)) (node (lf 135804250415255) (lf 10403102742) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 10268778629) (lf 3473693) (lf 15838576688) (lf 10268778629)) (node (lf 26940786663433) (lf 116553870327843) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187619047702576) (lf 7084360466799689891884) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1728715) (lf 127553751547952) (lf 1728715) (lf 1728715))) (node (node (lf 1147016) (lf 3391821) (lf 1107975676205858852) (lf 1147016)) (node (lf 61026184060943) (lf 7896071238244798824472) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874309) (lf 7896107282434980642868) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 101164197019656) (lf 1990851) (lf 1990851))) (node (node (lf 118208171532435) (lf 734172511369134104) (lf 140753863868464) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 100066027552796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750412365) (lf 123159664394326) (lf 53331750412365) (lf 53331750412365)) (node (lf 1639370194860933196) (lf 90169349013516) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 4630683653) (lf 140753998954686) (lf 108861718052886) (lf 4630683653)) (node (lf 303139) (lf 11678277678) (lf 303139) (lf 303139)) (node (lf 417835) (lf 6420241649148895789096) (lf 417835) (lf 417835)) (node (lf 53332287348761) (lf 12349300792) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 11476787339) (lf 3227943) (lf 118760409858116) (lf 11476787339)) (node (lf 92919941079177) (lf 15033172035) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 918828887218683948) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 1062957274601717828) (lf 14832738461) (lf 14832738461))) (node (node (lf 15944596496389) (lf 3424599) (lf 8707755005684329529380) (lf 15944596496389)) (node (lf 131404458745999) (lf 8265105198911463276568) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107668906181) (lf 7896071254737473241142) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 747672310303211528) (lf 15638241445) (lf 15638241445))) (node (node (lf 48932092846103) (lf 10201096216) (lf 1153040264211398712) (lf 48932092846103)) (node (lf 135802102669491) (lf 112160655638556) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929188018558074372242) (lf 1044920334828765192) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1958119) (lf 90169483231246) (lf 1958119) (lf 1958119)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 972859988790345750) (lf 2617319431)) (node (lf 125905424130181) (lf 918841538581725238) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575901) (lf 810740297138339880) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764505) (lf 2097179) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 11610988677) (lf 3424565) (lf 15972810832) (lf 11610988677)) (node (lf 11745468587) (lf 6641584554839210524696) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 98967723868206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332555800657) (lf 130850138996816) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 117108525703317) (lf 3490145) (lf 8560118003799113007142) (lf 117108525703317)) (node (lf 3691421747) (lf 6641584557038233780252) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162629) (lf 112163071557696) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 7305793433487435923464) (lf 7986798631) (lf 7986798631))) (node (node (lf 119307280490633) (lf 900827138461597726) (lf 8707836088069808390212) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 6420241643651337650206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510599237781) (lf 85221547048972) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662515) (lf 1153029266276384782) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355901063) (lf 3244303) (lf 135250937036836) (lf 13355901063)) (node (lf 127005338443943) (lf 963880277192015939) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 8265042157312772997160) (lf 4228309023) (lf 4228309023)) (node (lf 761931) (lf 91269867372582) (lf 761931) (lf 761931))) (node (node (lf 9961448981879698046982) (lf 3506497) (lf 135256305746036) (lf 9961448981879698046982)) (node (lf 130303739125901) (lf 7822203197156533583896) (lf 130303739125901) (lf 130303739125901)) (node (lf 963880284776317062) (lf 7084369478396991160372) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827427) (lf 1108016360619688046) (lf 827427) (lf 827427))) (node (node (lf 47830836387863) (lf 3244399) (lf 1062950674377408560) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 7379481341585722294300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854107422429315212) (lf 123158724870216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257833) (lf 1071931485487497224) (lf 15638257833) (lf 15638257833))) (node (node (lf 1269907) (lf 107213658636328) (lf 1153040265150922822) (lf 1269907)) (node (lf 31339638497305) (lf 7084360459103108497438) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426915254343) (lf 972862741193359374) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 7969732111551181389844) (lf 7986667575) (lf 7986667575)))))))
set_option maxRecDepth 524288 in
private def p38718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e7e32f939d8b6618a29cdc5c9099d4e663a385e12641490625e9240a72f023c436c95510d94e560ec8071015d0f7e3b880750a050f761ee844b07bd4e4e39d878aa60308fc980538784824e1a9c8c8bf10ff262443f538f8c3a140a9c6c013001e069a9c5c00f03514e2612082a304ea4cd404753878eaa01a413b44fd897e13f29c2c241024606dc1d58277031223049c1c981111d0e8e03d8500873f0e8c222839ea7031ad49bfc6d10de549de0409276a6fb065436c8628a6f7057c35e85f0a6f3186c27e53779a2e42b622d845d19513fbe247883e835f06bc7f481c3215906be0e081c71fdd06ae0d7801b03554dd61fc9366a6e74dcc9ba9077055e42ba9bac2b3057641b29b9cf291e3e0ac478c5371a20242041bd8ff8a6df3c1c796837b1e314db6121804d04c94dae23d86c925dd4da61ff83e707f22c429b3c40b080e2c129b2c12b02dd1fee35a86670de51fd63fd870b0fe9491e01080db248d232e4c388caa6c71fac6b4536185ba0cb29afc74b04d94d762ee86a4a6b71f6c3f953598fb61d1c3f9423b8892110c36a823aa6874d0c9ab43c5878a0efe1df8456852312342488290a6af1b4c379535589160f5a9a9c12b03514d4642286f8a69f23d44b7424f847e00e417a824ea69b04ac0ba534b8f221eba9a4c847095d495e0fe92570d494d1e12293458ee60a429a1c4bd0d6a1adc27346fb88d2122425746f98df61a4437c48e59322239210fc1fb043d4d062da87e6a67f091c170802aa64f0184993521da46a107c0b751c58ec213ce25b84f2a37b471440e881b237947168e2882124394cf625b806d09e94cee1b08456a67309143b78722a66f09dc99ac90110c94c6e28a931aa6670b0c3b7807305194cc604688b191624cbe4cc886691af262446b532d8ef609d4995c90112cd4c8e4cb88d2a6374c6c991808ca6534c444945327896e13cc992c08d12232444991c99710c924d64c88934a64312f42a0931f8092139298ec7230fc21a9298dc4b7048222ec48882770ffe13d298cc3f7216d4c5e23c849aa62b2564372531388f212724c7c45f0939217642e898e899b12d42665311932e2442987d30f2622422c14a9076a6230ab41509068a61f41ac84e829b21054c3634b86a30af14c2e11f824ea613050459453079cb6393440a8e50a60b12d4395851f09990346068930390ee22ca980c3750e5a00f412852ff825605c297ec6db092a2102921c48d24854bbe97786e4a5f71aec2698578a5f31b5c405883ea5ef20f41e48348a5eb07d423f817d04554bce0fa848101fa08b2978c6e725df127c976c95f12c223fa11cc1fd04714bae369884925d3122442052e78c1605e693a88a682e705cc0098178800b002c0028561019912ce12180470e920e44164826a896312cc22184b0a5cb014c270485390ce2146006885310a14b8e3cb85588a0b01fc282489593222252282c4bf0c461dc428252e18926210a96fc73d09bd4b7612283c7058a0a3a96dc72d049d179e247883c8bb7176c2f386a4a5b31dc496bc7db0796203296ac36908ad4b4e35d857ca5a30d841ec52cf80a605d2966c02103514b2e09581aca59312f4121805500554b1e2d986a4a58b14d495b52c38e8615c42734889933222224bec99712f9381670286a4a5831d2c02a84e2921b255448652bf933222c295ec7db10194aee1b78424a5730f9456f52b78ece4aca95ac12d08ad22e6028839702e9216e42d88b88187080406149479302251a27fc4bf09fd4ace25f8500a5631db43ba8342a54f12fc9534861915a1b9c4308962a53b1ab466948a3a53a228a957c597255b217c45452ab85221dbc954c77310854a9e3ba8500a54b1dcc14752a3848a0a42950c12b034d4a7e238821c92471b1c35685970dce248c94ec99d12ad4a6e0b4815700554a660a9816300554a5e16f8346843b1af410e52958d7617ba949c4bf0a094a4625f87750a0949c60fd9270a51f09143ba8290a51b11ac257528b908e35b2944c5b30be94a1e4848877931221da942c8451b1d4a0e4ce8922a503242c445c981111525de4c48976a4ff1ae45df527d8fb61fc293dc6b70af149e64cc8906a4ef1dd414740098012000439787a1099a25dc4c489089277267449d49279136256242fc85f124d231e4cd88c6928725844a1527590ba24fa939c94312c223a2938c6bf08d6087a937c90d12aa22da917c6bf245d49b646f8991113949ae483899912d149a616f8342a4cf107c2545265883648ca931c2470492115a930c2df061d497e23b9244a4bb23e444dc99b1135496e12a846d0611496622e8cbca4af04cc11c48dd9336237292ac4c109861a92929c35f0701494631b85ad0ba5493e2d6860aa49b0d84925c2df08da115a924c46f02ba128a431c8631276182a923c21f043611bc0ba524586be0ed2921c1fd032608e2920c74709c925964578901932e22ea427c86112011c1642789650e09233e4c388ce919b2674466523f825600aa91ec1fd047548ee2d985f0a47323dc91bc99d114522ae4b088aaa46b1064919c467095148c6236830aa45f07ec0778471043d08760fd815f043948b638c871103fa08e40ca81931019128e0fd821c8943128c21684a0a45707cc356845f041948a60fa86c908f608aa375c5550aed1ba6375867b0dd1489e1f78477094148963cd84550d49) (ReplayFast.packedGroup 6 0x220603288809333017c9c4499785464cda4c8c48f25ed26263aa932c930f1c9ca1d49718eb2505230cc06d0c31258612292aa92bf016ca0f495580be4ed237fc0690dfd254e03693fc929f125c9ba494d847e4b6a4a5c845251508360f9820c844f07d4113422d83ea08b2129c23f04a5094611f8250841f07cc107421183e60842104c1f30411082e0f9820a899712d426544d1896a13424a4c3e524bd08be0fa822e845707d4115422983ea08a213cc24104f109ce120827289eb12dc27a4275848209d2278c4b709e113de25b84f69207148c9cd4129920604a205bc903016d23ae48188ea915b240c45648a19206228244bc903112d21c64b08870926f25844af48f592c224da42cc8f510b1236e47a88da90df23d4437485792aa215a48cc955123121e64aa887890ab261c42a4921930e248248ec9871239237e4c888de910b266c4424873933621ca48fc99b123d23be4ce88ee91c32674470492d931224b243ac99910e921364cb884c8f1f25c43c7468f92a61a3a479c94d0d1d23c64a7868e91df2524347488592961a3a220c8f30881220e478844090e723bc2204129910a04a2438c883025102de43980b690ab21c405b400d90aa0032426c84d0019215e42b800c90b3216400654578ec201b42c484f2a7df07ec9f754558eda13f29ffc06727fd4e0632d9380a77b01b49de43df897e0f7a1e9c51907a50e8e25f83a285230914148535f84864d7a999c2452665093e398824ea38b01b48e252e389824b8a979c6cf25e54c061589300a5cb12f497252c3897a4b0a96fc4bd25bd49fe35b927e826f07fc09b42e9848e0ba2146c24505190a2e122828a8ab313042ac421983f6086210dc1fb043508860fd822084db090c136426b848609aa133c24304cd09a612182688513091414444e1897a1382273c4bd09cd140e25f850286db09241b645bf898616fa132c24304c908de0fe8236847b07f411e423583fa08d2271c4bd09c5137e25e84dea54b01f495252dd80fa4b7297cc48f25f14a3e040928ea58312f4960545380ce01b47e3545188a211341ec544f884e119c214544d80561c54146544b8b661892a24c18b00550c4e082802a861b0c342238312a88f14dc959495180ea4a4a19dc68f08820cec4a8539b807e4e6a996c2a1265951163b692b2a8874e9c27953d58e864f52a20c6d50ced4936245924c86772584479428f858601cc12293330ede0cd419d828ea7c3129c9f0543f86de05d2a1ec07305864f1a462c8f5118950ee15b877a851f0a3c1ddc3bb08ad4cb6120831d265950e6995877aa86f01242a09394a54b09141ea92a4a86b4e943bd5433848a0f243b9828aa48f1afc92353c7848a4f1a9bcc77126f150c64ac8933933624caa17c36f02994e6e25a872b273550b692e8498a84312dca10542b8ee60f2495e542980fe4a429aec081252117a62f4935c899f12d426754178e56505a13bc24104ed509e395877aa68b01f412283d5268950963a0927ca4ef091493b54238062070c04754218c0213d29d1c241274524fe347893f1322253293bc3c724ed507e3aa93b4a83b02f4352541b80f64a4aa0cc72b270f1d3c3bd48bb932e22ec9c353c78ee64f1aa0bc7510ef54d3e9a7886e8313048c0dc8188a8130774a04538fa66a02229c2c07f271d17662ec86a4930b01a49c2497f8d7617c2280c767097e01d4280488186361d8412084b70b2650544bf8985131223d448a88bf110213dc13c8187020550562c994138f1a1ed24bac99912e921ee4cb887aa82326244bf53db85e61cbc2b293daa81f4c8c1aa53df83b64f7aa06c02102214fae12093eaa817077ca04c045015d501e3da88c511ea26124c0c73d1301501642293b78da61bda4c0c5e3276d23b64ce88ed0881223e447898110d54d262449348a807172401f814ca76b090414f93b48c33180430c540186f217340a653ff8eb2164c2794619896e0a8c3b0861927fb0eac9de53fb891248d29fcc4bf0ece14f428053f7848a49da2fbc1d1015d17ce2f986930bed4fd63b292bc89cb12f427246198c3213d29f9c4f327e3040443f8914a7df1af410d53ed8e460b9c3de8346a7d709d41ac9323a64622ea9f4c84709614f9e3b482c72797150c9e553e5807e172409184cf03122414446c99711194f8e1e581ac8dff1bfc37e83ab04ed4f5625e804f27a94f861c6842aa7bf187c1e581aaa7bb0f2c2144385871a0e1422b53db8f1a1e829ecc12303114e3e3b384bf0a724e3a9ebc7150e2e00aa30cc61912314f562ba84e2a7a715cc2b786a4a7a3187c0d643d380c24ec21e7c3cf07a6115a9e7c245051d4f363b3853527971cf43c553c9804203c2049c49308ad0246048800101254f1e1e4828ea78b12d401a84cea597074c96553b7897a4eda997c89b1149241e9978906a787084c0bb53c1806a4c7a9dfc2410ebe0ebc13b53b780a64eda9dec2410ec209da96ec76925b94eee3e693b9892a1b6c41f53b78a7e139299bc24103760eac99b8090a76b0c6c13a53b3862a04429d8c4b70eba17fc27a53af92ce1dea9d6c49527571b6c11c53a9801e007c3a385e109c925be43788f512de1dea9d3d279122518664aa88c28c2b186430a86a4a74b4c444b353a3863a09d29d0c7190fe14c7e25a87330b8e133a316c4bf0a6e4c7a315c62b0d3218b2953c081254d)) (q (ReplayFast.packedGroup 6 0x1d0c27343bd877a06b27e8c909125a16927e7c3930bd93f363b692929f9701949c448bb8eaa445488f911d284e1dc495e8967074a22ea7e3d31b28c93ef63aa8065102a206c7de872b0ef625a44b392791202240ca3282771ff651a48244fbda09a44dc96c91349a8750d42794857892a0f7e36d923c81ff1adc2bb40059f7e0f7c0398fcd208e41cc0028fcd01fe0f7c6a180732556215c8384fb982b204da7cec03b28b1350e03992ab1a8602bc02480431f39350e82980732556413c3a980670b1213cc48a892d05864bdc82543df9f7e0f7c7e6800501fe40e442bd0730b12215c59148818e66133a1efc3df1cd641c242bcd73030205fc6a1885718450f7e1ef8fbe8b17178c27243dfa0e6001407f8e6f0b163f34440930f07be215c2c248819cde03fc839946f052650522c5d04f0b124e6a2c2cae518fa05fc5eb43df95ca31f40c08c6886f30c6c13a40ff9f9a41cc2c283791f8e01cc95580ff28c2012416380ae86f300142c28fbd0b163f34839806907be39ac7e780ff0ec21cf489e855b06f2442433b93cb1fae1b743b186051fa613dc99485a686f300142c28fbd20e63f342c583df1cd603fc4c08fb927323f547e7876105260b3c7e5839f036e0de44c284eb16110f7ea308fd128be0f7c9cc8fd7101e3f522c2cfcd0b0a22040399047858e02bc021811a91031614039907325564ed22c2cfcd27ca1614737858b000a41cc33b86dd27fa411c834811b20e6450483593cb27aa1d8c83c888120f544f602490558e7a138a823c589227a411c024873d27961d8427187630ab641542d38325125225f43dc53fd9cde41c29f2ce6f27ca1612893c69b0ded44263b2878a9f9b3efc7e681e303be39bc893907327fa029c838858928761da49c9839f221150ee839858920da41a4a1d9414a7fb078c83990710b12029c8368c7927fa41daa0fc46b094541462438234a0974144825882120a54ff615b906a9f9b3efc7379127000a3f329cdd04700ca413c829904905424ff27e6cfcd20e549061b18136a24f41cc9208fbf20e639bc89381df2735449e737800520e6162c0f19399073e16149f3903920e23f8c836906920fa16241d583791a0a0f743b280a72795162e737858aa20b441489391070542444a995c6bf043549067379141a0e21424837513da09e14248265133a74e13d2898c5ef225f1a7c2bc51258db608da7cecf9d20a6413c82687530b12019c01d944328b1448e4968908a213346c8368fe306f241f27fec6d5046d3f3683885891f5a35ca7e4c123006e02cc4284fada0e241d430090389f3317ac9204e6f80ea13fa735c075251521ee3b193ca90af123411a458ba73641ca2c2d073283e01d49da43238aae030a103ce6d0d49081642b88c2824f15842664125899a1bf42794005800a51d40389123002606b40d4848d024a010c02490731f7e1624a3b4005800a01c49459070824b01c4002928b224601240099073226207640d481ad091a510491e40ff9f9e14247e64005a246010c024802d002601c4839945b22664caca3a81a9035a51e400292a5078e03fc7e88fcf1f323f347e5875328b249e47e48969056e509a07fc589227a450440b9124800b088c0228043009200b48398fbf0b1216142c5913d1cd639bc7d6912f1ffa442405984b528b2090403289051212213443d8877024e049400280ff040e08141908323067551e6a3a80712246004c0d681a9091a41cc0248043226651de839923d0d221a6c2bc8d6f20de15847cf5475813e448aa37c58920e144ce0389132a8db25a4a13545b8142448a995c07109fd49ae9359426a6374caca13513389fe44cc89e851f225d448e038931b2246516c167906ca24701c498d912328b751bc057513f8ea61624a2d512380e241cc98d84ff28da046c891913f05863f2c2c49124a27f0a4c27f9073227e16247df5473817a15bc9715471a84e1cac01f896924f2133a89fd13d1f9e442488b875528ca24044b3877b284e1c9c89793d5227d448e03884ff052651c41618fcb224e4494033875309e62454988892d12ce16943bd94270ab61c942719122a8e30a4c27f9414a8df075c836546d80e2507ea0f9072a8d7111c2515469874a4b2aa33c75309e55196032831b0eaa09d2a31c76d0a0551867e885131f9d517e7e8851f1f9951763a9945b89e64ca42d4531b80e241cc27f931b28b64e549f2c2c7052641cc7df907120d6046c83480670b120c6c3b093e504ea142445f906f28224f5483c897120f61f34840545ba0e64c6c03884ff20ea3efc9cd90710b1235cc2ff907f27ca31e4952906928770a7483553e585260b1ca0a531b80e213fca1d93e503b24c6aa2cc56126094c6e7df90710b124c6aa1dc071283f13fc9da51338a2614248994395872a17b2a0acfbf20e241a4835806727fb1d8418d910da21a471298dcfbf20ee41c4033875326354f9683a882120ed4ed683b851320e14e6e83a851120e14e46069802aa713515c3b0831b22194dd636a923ca66f2124258532d8d72086a7e9c5890b0e3f4a88dc101272209d2886c91b118a09d2882d10522360a748865105854a0adc882513b8ede0a32898d32d22761424898532d8a3a1444897531b89e6245449692f78b521b7433b52db874a06aa955c7750a054a2e3b38502a4bf06e49f2499d8ebe4c6a4cdc06f2565) (q (ReplayFast.packedGroup 6 0x138aaaac76f0515554e3e184930686554603c8346aa9f124c1a0554188e25502aa6c5b7026d552e142954982160d02aa3c8a11271551624d9543909e2652aa0c6b929ed54fe0718219061e0c240ad953aaa7b1b3c07e822eaa771d141355539908e54de23484aeaa6b05741ce553384aa0e6aa98c5b30c4d54be3f58824aa5b09c41d9552b81c60862a94c0950221549e2a88598aa4b01e4015552380de0442a90c8cf11cd547e2349348a9f7046c08f830900de0b24a7d551d8f5a039c18752ada55a1662a8dc6d5248554162489504aa3318f437455178ee213f2a8ac4692a21544e0a0820caa23122442484aeaa1f05ac251550d890a12baa85c4eb0c1d542635c941eaa0f06041da54ff8da253faa82c10d26e9540e33486b50de9540620f84b0a9ff196c37a54fd8ed20a2aa7dc047015d53e63a48266a9ef038c10f48939136224a919c483081a48caa7ac05104c953ce13d8340a9e3217c2cb54ef8e7e099aa76c26704ca1c1c007828ca9d71ae410f54e980fe13faa73c05f0a321d84047891109e9539639b9442a6a707449a954e38e7e53860238268a9bf39ac29e819b015d39ae29e8e6aa9bb016c04454db838251044588090a47f01dc91f54d98ec209d2a6bd331288553564368090a9a709b40778172a0e301e483845e58bca22e2a06c077281a06c2a68c033266252baa67c755299b1cb43bd54cb8da620faa64c07b2889531e026811e9103173444054c590da25b4a2c504b80f2412a2b9c04f0ae6138aa61c0310a4a4c6aa4dc74b29355306939860aa97f22c4128548b80a2522a83dc73720f552f636c923ca977003c13554b98fbe0db29e1c04b278552de3a5805525b152d603e83c7279d52ce0288749072e09aaa58c04f09c1162e299858aa95f1cb4a2154ad8e96015427354ab89064992971c0bd25c552a63a9851b0066529e396896ea94b0ba422b54a3806a023a9c3c72d270d528602d808ca93f0af493b549d8c3a14cc955549b80aa1392a4cc02f0e9e25be4b7808ca92f185c30886a4916b22d412854958ab61332a49c1c7012152462f192e49a871d3c2c38d42a91f015496d4f9980a63e62490c4cf099a1abc2d6856b124223c296dc2c125b5518639e9460a7471d6c9d1548d85de033aa45c2cb0e7e52261c7826a8f73020496247b78f6e1c043dc548780fe4adaa42c7370999049e39b8126a9071d640178587264d1e6e2aa879aa9030d841ed48b5916a0532a3fc88b118151f639e853f0f1551ee3b38535272551e60469477a66a09d2a3ac7670a721e2aa37c7690f1551a603e92daa8c314d4271545f8eea0a32a2ec75900c200bc2c3945d09e54ffe02d93ff28bb2444045430187160c02a2dc073015d5166289877a98ef158463b544380720bbc9855441807e50fe1ba8250a72b151402382cd272950f603483ab04ed50ee49a88f2a86b1d24135542186c2122c1ed54158d2218a29fec46d24c14fd6073857aa7db063c09b53e580e2075c05753e1859a011c03992daa76b1cfc13453a78eea511a9cdc0410e6e4c6c1ba9389921e216c128531b8b92133a97bc2ad0a464bda180c30104c94bde39b930b24de133a89dd13b12994b6e3b4873f25b34f3c146826b249a09a2967c74b04d54a1e3a58268a4d7011c13251418e5a44ee95f89690ef544de95f83eb04a1447e03a93f8916b222c45a4c6d87c60f741d58c6ca23b057488ac46f20fb1afc251507b8082133c12885c1287d3f1e3aa8fc6a0ef1d5415382748b03238c1da457b8af61a542c050758ec201b418e8587221941c619e876f25450c4e095831326a5412e19e913a8bbf49ac7ce45d98bbe17627dfc06b284100160028fbe8f2b105425442ff85fe1e5405d5039890612aa092c03b0ac204927d6c6e5110a2562092c5a5125624a493c9311024925c603393ff063e4fc248bc12b259d231632a863d166922ee1b0839883130da49a0410385ce1c8a002c10300e600142839073118a13a42c4806720960b0ca1e8e3320fe1d742798915122e50449c188bb0a8a1da496e9075051a4f3c7d69039062a0e940c490811fc607749f0828f0f9e41ec4b89078917716240338507287a41fc3ae84f3122649e483b88bb101e41d483e854103c641bc395945d0dba19cc2e085e5099e00fc7f1504b918a019c839858909d2040c0398245000a41b48258545058e1da483a828d279e207c40c848b20fa41fc39d87db254a4fb47d68aa2a09741b4039850720ee412c3a9881720ea13cc83f90810a8224549888773106241bca08896720f61cac3bd87b905260c541465053a74e4ffa826c5eb09cd02ee05d82e8917722ec83b48c5820641c403992909177412c40a943d20fd09e624384ae82073efc8349073117644540028507209a15142a1906b20de41d40339457123623143b0831b04f20e942c4891510fe040c0808003122649e498f9039075e414a826c0050a0e22ec839906b1f960a8483b4103a23a040a824d1231f393ef639780b300760bcc0679287099922ee8348005117614f483848bb800a413400285070c62412c824854700ea4c3c83b8755102a206c7de88bb28ca24044b3942720dd447611192db04f144560548004a0a741fc9fa907ca09f157c982504da0ea14ec838504ba0ee20848365049800a14dc8385047891e115a7fdc89b24553f5e223821e9fab) (ReplayFast.packedGroup 6 0x1a8c34b89251d42375c6da857d2c63399417a8a150ac63a6a6dacdd71d42112422a830f0d4607fc34b820104864b2477d802b0afe3a5c14984bf0aca1cbc01d8e992c7629e426680ab121e36d44379630ac7714342878e9f059a36d2b1cce83063637e2b1bcdd51b92374c18d82f12c4d3bee0ff82011df5369e1498dd5052a0a846e993b51bc52496492844908aa0c3c35181ff0d2e08046d382f105e6374c12192c9005615fc6ed84bf0e1a37741348a191bbe142453c962d8156585e3c4854aa8f308040fe8111062a51e29d9d3350119369e492844908aa0c3c35186971b4e15fc50c8a149df709a4121870d0055286e23d849c942b07fc1008a15142e00aa50cca190ac6157c6ed4a199bbe159475c4a1183fe08047598a190056286c50b8efb1421286650c8a15141e3bee2ce8e4a93b307f450d8a1713b203f46fc85651b913ace0ff82011d6600ac05589f29d6702ac4f84da7889211541878eb303fe080425e92c90056369c77c89f1015627c438e87170e4207fc10096169df33b6c2a18db39df20a541558db29df3398c14f8db09db73b6c15682a11cc53b6e73a82951d15369e10081ff097a00ac38786a30d2e3be2492c44908aa0c3c75986a303fe1a5c1008de51d1a249401582430e1e39dc177829513e2369c75f8edb1df315f42714edb8e3a1c5c39081ff040202acb0b4e038a6e14d416a4da78892115418782431cee379417786a30d2e13142bf96351429282605582d4924b112422a830f1d663a346f287b1040207f425e84bf1d7e3b3c01d876100da249473b82ef0e6e0a549858a09115d249674684bf1d9e01b43b084bd1d7e00ec386820103fa09a414989251dd60b346e0850f011a2194504c90106f209d49d98e02924b0a4c74684bf1d9e01b43b084bd1d7e00ec6d3845503e207ec227850d0e563b6c4868919099e13347ce84f309ea1abc2ae85ad0d962214492859901e60c6c1a089c50196282276dc76112da516476d4eb38d4607fc34b8201048a00ac25e870d0afe58b46f296371cee09a415e82c11d663bac40b8efb10623be2b1bc4bd1d7e0bbc50b96358ac23b6ab17c4bd1d7e1cdc177803b097e3b3c4f982c71b82143cb175633897e3b3c25e8ebf0a1a0ab44a68a1113e622dc055886d1b8258c6030808cac5b1a5c35184bd0afe58b4b15513b855a44eab16c6970d4612f42bf82f1142e58b46ed855f1bbd58b625e962cac5f0184a6b562b8e1a12fc25e962b05e6285cb16c5650ac63ae2b15c1ff03f6376c6ee8dd30e5e09a414982bd057e0b046ec8da91bc600d429380610ea61dec4b4896d24f221b4267808f0b8206cc0e081711b9558a66f38de50e4e112422a830f1bae07fc22782011baa0d0c18e962705e2374c12192c90056376c25f8ddd00da14344c4562783fe08045048a07005558961788dd2ac4708040ff92c91bb6011c0288da91b96149ca38877b0b9a25b46f4886d0e9202440e08dd9057a587ab10c17f045152de3ba8081296d587e1c88266ac3b032c107561b84f6105c16b561982ca10740f556178f120b54121802b04be1c8ab0ac7c12565584e3d187a90e4558463a187410bd9583e23b83b1093a583647288faac171e5c3525609848e09141a056078d5a544ab02c19f034600aab01c62b0c5e16cc33c56018b6619742f755d3872e574aaffc2e5068d57f625e84c10aed15ae355856aabf7123436c81a5047157e638987070fed57de2a785490ece4a4aafac48d032608d2af9c6d9032a08daaf8c5972bdf217c4a055ed8db2065411c55eb891a068411a55e9924e1b9227cc77d09f2151aaf3c22d2bcb228c37255c38cbe570aaf1d1d51ef6143c8f855e184f60d12aefc7070e2257763d787d0abb7025c08e55d98b5a18e42e942f988ba0d3c17c5549888e110c13e9548abaf3cdc8a282a7221d5756053811eaba71d2413655d184fa0b42ae7c41705020b421a4c6d7107d0d161a4844d068957360af93eeab3f11bcacf42f985ba0be2ae5c5ad11dd572642295c78f8656faae2c02b0e3a1562ad3c80b2b4d34061fe83f11a01570e0af85eeab8309eca28d451068554be1fe952eab7f124c42055bd8f861ff497055bb81ca086aadcc7eb1af556de24488492b5508be1af822eab6b10549f455b38ee60a2aad8c14f2b5f16ec09b55ad883e4fa2933c48524cd557635c846b0946122442486d32aba12b2ad5c467083612b2ad4c0790511569e0cd83daab4b1b4c37a55a391be0dfaad0c6d725d1567e0ae8218ab33121493252a1878e01f495053b790924eda196d599065956763a28266ab3721cc47183b0ab3322ac468559784e20c9aacac46b2691564e35b9404a9ff1ad4a7f559184f60d0aac7c35f07d60dfaac6c8cd0659562e35486490dc149c60729270ab1319242e95587886e0e022b5c5510ad556162d686370c15560e36886f6ab031ae4a02557f8d6a5012abec7ff076955ee1429354aaf3200c40495778f561e943915575813e047aab9c3f9262d1e562418794aae31224254553f88e2038c10c814f02b60254053933f2a7d55b606f956caadf09541cc556d81aa00aaab5c25505a155a634d857caacf155c2be85792acb1d0c27255638ffe2522413c777104d558634f857caabf039c08f555d83c21bd2aadc26f076508be23f86cd030e1ffc11783b52ab3239445355578e8e)))) (q (q (ReplayFast.packedGroup 6 0x25cc50987d90e0928c63b484530d424b749e38a310e7e3256391961f0fcd28c634e84e90d4218bc7348e211cfa15943028cc28b8b005400b84530d4201540298dd31cea399c70587690e7a4f1c3da87230fce4e4ca3d85071cda5174839435780120a4c22a844f0eae0d0c34b869d0d461a849128925002a005c224830f08a6395c5188da905e60d5c2628c95055a0aa46df8db70ed21cf496e93c70e4636b46e287e7272651ec29f8dbb0c4e36f4302858719910d5e5188da905e636842248455061e24942278757068e395c01686a303e207ec34b81fd0afe36e439793db0aca25e44bd8b7117d221e448688db09a202d635880f3062a033c1ab8cbf016a11ec22f86cf045a229444d88850b8a0832518c44908aa0c3c4928e570d461a5c02480470afe58940518a19197e1f4495b8e4b0b0e391a506c5cd06f63292004c4550eae0c544928449061e00240168a0d195a36a402480471bb658946e9872f146132b6179835511aa25d495f93db049e325664a8055009236c264acdb9008e39a2506c6a30d2e379c6e182f3009215fc64a8ec080131154227875706860d1c18a8925005a0024b128a0d0e6228c698588d99166235c1aa400988aa113c3ab8343068e2494224830f0d4607fc34b8201259215fc028820103fe4b2418a802d03fa00245188cad1b6a0bcc1aa88d511b225d443693db0112384c0d981b50382389c7568dc1878e4e326dacddb0a1e3702656c20103fe4b246da808c9463379c76082f30aca310c12d827b057a328465683eb1d69002610081ff259228c400480911b6b219c434927911ae0d541798ddb0e5e2864266400980ba018410081ff259207f40d98db5001206a40d38dcd078e38540e08eae9b9b0174004949f1bd618740e081c71c3100263c68dcd0012389a6f5c78d1bb23ab4004c2f30aca00226dac05d00c238747688e2f0382527c75a4a3180c2141c6e08db514623b426e0c507146237726dac2f306aa23544ba93db1d6e28c63ba83a2941b00b4351869d0d2e1a84b128dd31cf228341aa88d511b225d443693db1cd2014c70587b501220224283806114611ed60ff81fd036607040da8e671c420f1c0d347578f6a1d5c7194db38d92579a518c3a3040d28363a687750ed239b473a80610e4e146c4b7488da69e02323abca310f6a1d5c1498db305560ab414687691b7d1d5e3ab87b51cae589412788b311ae370410081fd022237ba3abca310892115418789250f6a395cb1286970d3a1a8c3509225005a374c6d4873105564c2c45789011b6a1d5c6ea805f27451d5e3c68dd30e6200b4155930b116625dc3d092bf12d222bc4468e771bc61da416292a3143237646e9823f002a005c224845300a61cf46e583990e460dd43ec8a0d0e0a1d5c4018dea9cef1d3c3bd85070a4e146c2978ddb1bba3784029949d25564a3c6e58dcd0bf20e946f2c05d036a4f626dac44908aa0c3c10081fd2c7630fa518cdcf0d2e1a8c49280490afe112422a830f0f6a395c3c69625146236d4398824f116625dc50c87a09b830c7c1aa4db5809239a464ac5650142310a518c049052628c47348565192a0c746da8e6294630a4c02482ad052a28c42b28ebd13b23a0a518c2950e620a4c022878d005a07ec5b887a112f6216c04f8db504a62bc40a08e0c8f6b1ed472b49d98ed20a323dac6970d4608040ff92c90afe2494023844908aa0c3c3c689d91462376c6d4872f0f6a3754146874d0ed2378c15c96228f6b0a7c3da4a31840207f41798a310aca32546da81111c0936d634e844f25520a32518c2f31b7228c4741828d0eea1da475b8ebd00c2146c39382b9293128c618e829f187d27660288047040207fc964802d0526096c4ec82f3146236e47098db51d060c743ad805f06aa4c8c13a4db5852608040ff92c9057a0b047568ebd03821d3c6d58987269e02426d5c52d1d7128c617981fb0aca1cbc9ed8c9516e232844bc831d121a1334268814b1c1a36ac16085271c352766149878d008e08040ff92c91bb636a439787b51baa0b046f1874f2c451ed610081fd063a1d6c02f8275117e50443da81111b9216346ef49258892115418786a303fe113c34b8201124a39dc121824b25923bec6da802b0afe12fc4ec8dc105e658ac6f38ddb1bba3754b148343063a378c16687891b52143c5184dc1897e1a5c351857f08aa07ec2278de51dee3afc7678dc106863a3418e8a35019627126e0c75900760a4c15f82c11b823bac2878061011a4d3ca1349d99ca6112422a830f0d2e1a8c10081ff1cee4b242bf8243005636d41258925089e58ac1a189d89cef24942248455061e07fc22782011d4258dcb128a151cee0d0c122802b097a286425e8de52c6a3afa73bd62503fe0804b13963d13b23bdc73b831d00723a34122802b0e2a58cc1468eeb052658ba4ecd627040207f408881ff04023814122802b097a2762b1ed627040207f46f3963b863e04446e45625ac7658946f256379d4224942248455061e1a8c0ff844f0d2e08042bf84bd005609141a196311c0a589cb1d96371bc958ee17782f31ced3816702831f06363a3a702c6a30d3a1a5c3508df3063a3812b18c20103fa0442750c9250892115418786a303fe113c34b820103fa3a846eb8ea31cca58c417a857f097a00ac12283431cfe589c19281111be924962248455061e) (q (ReplayFast.packedGroup 6 0x2ac271855b04a637ec0248925288d2846700831b1d15281e731831b1be1270e71d8a15089e11541a089f108922a3c184811f03f6284438b8a0713860bbc0658e6d1466511c9864a119c9638ec50a844f08aa0d044f88449151e0c2408f81ff040231345378ee30a0e00ac5088edb15120bbc734851f1ce92a260508c3e94231a8c34e86970d42284495b8a88989b07fc10084bd009200aa537ce3b142a113c22a834113e211245478309023e1a8c0ff869d0d2e1a8410085791dc600ac5378edb189a14f4544ca891d09313676d86a30d3a1a5c35092b71cfa2a2614a820694df028c0508c4a942b113c22a834113e22a3c725811f1c7637746ea8dc91ba60a5418d84bf03fe0804508892500564acc05589f494231a8c34b80490af2028c0508c4f1896167462649f1951e392c08f8e3b08aa07fc2278201142237a41a089f11baa37246e982950b120c6c6278a37141f028401549f1889e11546f483410d4628442248a8f0612392c08f8e3b00121a5c53789f10af2325c2b08a0f142a0bbc0518cb4942b398ca298df10ec21624059831b27e5283e0ff8201005628547598a8893e3113c22a834114de07fc10080490056382470287c91db627c40558a0f1d6629ea773c5891bdd27c64f889fd1d670bbc2c48df09c1328bc0558ef913e929be0ff82010a12325c024802b14de1f247028a07146e0bbc7e94c979cd237e474182ef0b120c6c64b4de99422112422a8a8f0612392c08f8e3b00121a8c34b8dcf14723a84704857918ee144c2848ebc98ef3b6c6f480a3014231dc7214de99db607fc1008de90055382676d81ff040201240158a6f1bd337a471982ef1d6537a65078da785de38ca537c44908a6141c28985112aca39d477385e10bc60bbc7778e1b07420dec5054a3988aa113c6f44a118892115454783091c9638ec004869d089e1a5c25e80171422376c6ea8dd31b4e14240368761008241d46f387c90f96378ca13896912ce49e495f890126224c144a68275238a0d3c2cf84af0dee29ba508ca3908921154547830900121a8c34b84bd0af2005c725811f1c76113cb1883430f923b6c5088e091dd30bbc7344e098ac2142453c80ab13f528e622a8a8f00121a8c34b84bd0af2392c71d844f0682382451c8e050f923b6c7748e8b1d061d4c28985de9dd31d8418d8df90a12380415085de947328d451c85610b1237e2704cdd51b92162418d8a38951f392c10081ff25921a8c34b85790486047c023802b1dc638ec6e7820103fe090c023802b2592390c34b86a10ac2142453c80ab13f638dc150829d1ca238fc2a2948b0bde393470485c9151d3b8e25f8e4693e707fc10089f113e600aa767c7cb1dc53afe08881189d630a7c3b0932692573ac46ee40078a1200ec2d281251256001c43a80ce9d7710741684eb18b0e379a70cc5870b49384670c81c71c213a863e480089d1b017c9c793a29cfb3a1c7418e630ac20bbc65a4e77856a3ac26f5c765108537a61a196309bb31d649934dcda606033a6dec965274536e602895d287a7018499283d29b5736e42938daa9b7336f428f8db89b8b3ba4a0c8eba9b874c946644dbf8cbe140a6ddc3c705b136de75b8e691b6b0184a544db1811a01847234dad816625c62c989709b53019c9f94da5855a52ba6d0c61b2855332603084f4998707fc0fd805102e133063c89338995b0a6c73249b58c6207fc34b86a104023a5c6528e0f0bde17240dc89b5136200aa652c1ff03f61a5c35081711f9e05ba64ac1ff03fa18740d44c4384c20c22578c06100be017474c8e7f24ee3892518c29305760acc74a94891cc9286628f85de92f70184157897a941b0a8c4bdc1c7011d25e634e844f0f9e1f24420492583fe08049eb40099c760024729408980ba06d404442538166033a004c44908aa0c3c492800911b636bc4bc80491c861a5c35180490afe011402382f30e5e15941298e0b1c2e02840518c43196a0a542848e0d1c2a1dbcb0a828c84a70284051897b196a011c0fd8b71005a310c04f8af10282050c268890f10b61de41298e7492f701240238045141a1d8c4bd9392941b07ec5b884490d2e114c35083a10bea32840a58cc092f707ec5b88045008e112422980a5059e2bc41cc8141194125e601686a308921a5c2298da90092011c022857f1bb658946e989791bc61d8c4bd8a19141a15149c980a5059e2bc46ec839908063282506cdcb1bb61a5c3508de10bde1724660497b9b96374c6ed84490d2e114c3508de9074217d45064979855a253445b890d209e377a4b9c0610e4e0ae428d875312dd236e042811e90f313343abc9070119171610081fd067a04421abc5651f7902d604281188013249400a80170892115418786a30d3a113c34b84530d4248943ab834300120a4c1ab82ab05720ad443c80b51cf23bb42e28eb490f3114c3508dd31bc637642e2c73f0ed24f1c64a40b58d2e1a8c492869d0d42489422a844f0eae0d0c004829306ae0aac15c82b50b8a15fc1a3802d002a005c224830f12e6394450c87690d3a1a8405a8e691d5a3adc39f949f278e4a44a3a8628816b0bcc0fe8be903f62dc40f8872f27b625e44bd8879121a236c26884cd016a141c9598da492e725cc75e872f27b615942878a1392f2243426649738eb212dc179878d0ed228c47338ead0e7e1cbc9ed85650e46) (ReplayFast.packedGroup 6 0x21f639584cc8e071d844aa4605901618ba129ce8b1d1e506474141019d0e0c6c6fe409d9ca60a4c4bc809d1472094c4da800901020a4c4bc809d04a626d40048cf3147201e403e84550d3a113c350870305723b347168e0110fa040465683471dda18bc779831f0c0921f676685891db11c0e4bc809d14720a4c12989b5001201e403e8e991bea246c2c48e9a84a7094c74f82b31cc9094e15c82ab1ce9027604e8dae82031e444bc829308a61a8451c876f19e652d448d82b905563b347008e2d1cea12dc0308745136a00246f1801f001e00bc059933904d609a41c7839105d6386c3f381b5024650cc18a810110fa21fc43a8851122a21a412987031d9e022c2ad8ebd0a0e4b0248dc97919e60a4c64b8e251d323a7c57882b30ea639942798745136a246c0048dd710de003c017808b146206d47074cf399e60aec15c8e9499e739dc74f49b5809a26d2656c455089e50ccaa893c6994b17ac40d8e7a94df202c1f04a158096045a4f8c19b03d126d63a2830504d102764da8e3700e602741498e3b001228544f849b5813a38fc14e8e3a813b0a4c4da81e3013a29bc9e393070e721da4054878a98ef044c0044a6f936a0a4c53780a918ed02764da8293013a01cc5378c778e721f24884844f0d3a210a4dac29308aa113c34b86a1136a31dc037807300ea01c41a08e231c4a37b471482a1052a0c6c7168e210f92538ca4584b31c5e3bdc7038e310bea164c71385cd19e531de4da829303fe07f40048043015e249450a8ca51c3e06a40d383cb18ed32961498cad296a388471282ad1c5928561828a1498ef1a74350853d0a8a18924dac9b5189b010c6d349b59dde05ec1498449089e114c62689b500de01cc03a8cad0e7231dc652854522120f843e784af085132960bd869d0d42189c6528eeb052a001263bc7c90e7201d4039806f1cfe026488449b5989a3bbc0bd82930d3a1a840578009022631dc656853d0a8a189c6528eeb000a0a544da8e9c98ef24940bd829308aa07fc34e844f0d42080412293c7051a00ac1a384bf0c5e001471d82ad0f923942626ceef052631dc0578c4d048a3be263bc74302f60a4c22a869d089e1a84037807300ea0d0477c8cad0f92442431780051cfe0a547028e871be63a147498c770c0939fe34e817b0d4218bc227845506823a6c6fa8e991cfe3a8c7548c77064a18163028cf4995b3b6c6564ef98a863be4656ce9f195a39fa777c2930e8a3bbc1344ef78a861eb489e4eef860a002404c8455089253ea775c6a10d2e17bc34e817b0c4e3a247428e831c1a18042e481b916713ba64839422916b1cd41bd88b49dc70b2ca3a4273853e0c6c0dd83ab29ba4cd4139496592ca4c2a767c50f09e53ace0ff8201048a02040154ea18e6e010473ed3312615399e15d81bb0121395e14c808c9c6701f41e382889c330c943ad858d22353826336866309f937a614c852d0eaa529a6f3c925256537862c48e469bb701ecb184dd5801e04426e9d1230999373e03c81109b4f369c08d4dcba5e6372691c849c9b4f0024037811e992f3a7c28d8e9898f331e462580fd17ad31de2c685891da1313e040945e91fb232c47e4b65889e1a744204a8f8b12313a544c513227d29be71d8e51054238da51cca391cfe0ae47454a39853e0a9c74f4a0f91b236924c3d34f130d27ce28a948292570c74a0793a28abb157447746198a321862486c1bd0c02539a2efc0410e6e28e4a7240098bbe24ac76780088bbf047c4868245189a38ec0ff82011b9e27cc14982c7057e177c25f8a0e8bbf177c75e8e751d9a158401d82ef0e6e4c2c2848a39a4de13322efc6a30d3a1a5c3508a1114723e742ef890f0ea6216c6d2820694733adc7348753146745046d24a118a26147c75b49f3921a24ac825811a9337125c215492b8d46047c4868697048a31342bc892b0892115415f830900120284519492b9c9638ec08f890d133627cc1228c4d03fe08044958047005612fc508492b9c76047c486899b13e61a8c34b8245189a15e4004845508920c24519892b0eea028c959492b8d461a5c2bc892b197e311451c85611ba60ab46f14a399d7a0ab4734492b925628e42b080a3196a142428f8ecc94733adc2c38ec0946707fc100802b0e1a1c6c3d749f385d628544f98a32942b011c77d49f3848a313450a89f30a3e378c1778e7493e709146268a1503fe1a74350820113e6270c25f8775005600b40228a3905de39d473c874f0bbe0adc7339277278e4a4c959853b0c5128e60fd8dd31bc6379c6e58737055a1d3ca3894190b9225a46f092bf0a7609440a58b6493e7313450a81ff040213a44f98dd31bc624ac15689ff18f2028c01549f385de158473a8e79209238624cdc11f121a38ec163899b05d6538c4f94a339bbe0bbc8394a159dd2376a4cdc455089e24343b4811f058e0a341a38245189a266c508ce4b1b9e391c72b8e43000f161c2b0800693e338cc1548e3e933714f44cd490d921a27c451c49f39b4e373a4f8c90d13e2047c4f98e47140f14dca6449f39c76047c7258a8f0892115418489f11d421a8c34b85791dc6373c7218e510a3e31da4e1c6a30d3a1a5c3508ddd05de081a486c9f10892115454783091c96047c71d8009142a270c70287c91db6281c01c82ef1422369445988b710ee24344f98f9d2c7127ce3a1804913e6))) (q (ReplayFast.packedGroup 6 0x18224e1c04b04264f249e1497980be41da4afc745060609a24aad279257e41ea492c053209914062a185009243010439b84ce923701c409581d103591a861bd82508b0b003c9594453a7524aca227d43904e9027603b8110805b00b404e8dae8203107c168409d813a01bc63b409d889e115472984530b0a246c0398341012e01d404e81011d963a746ff8e8906362a3c76b41019ca6114c2c2891b00e6025c03880750d3a1a842298627089e11541a08507013a394c46d93d512423b1c0808e2b0c023142490c059013a394c28885291bf637747428ecd01661f2470c8ed09237141c6268009124a4f5495988db9c8639342858e468b0b3134229809d03fe08042c288db1bde392c48d802b097e37844bc491b9c7637bc22782452c1228bc18d8e3691b731340ff82010156236c01584bf1241236e22782452c1227d471b8def063638ea2c2c4550d3a113c35081fd00ea02640398071012e02541a08627189616147128e23063637b23dac7370f69216e39b804112a9114e48d845300ea14ec6268de688a700b46d788db10b6394c626845300124f544af8e471c9625e42c48c771bdd25e60ff820114f629f4015495f94223b1c2868eb888a7313446d885b013a394c22a8449089e114c0fe807300de0d044bc89f71d0a3b1c6fd9465063622fc4af88d714220d543a1939926424f5417589c30bc609a413682c9073927de0378def013a216c46d8979089e01cc22a806f068201c402c81fd12be12dc04e8e530a1a144c75c8e871c561d0c99093d5048251942f18ddf117a3f2470b4979889e01cc22a806f068207f474c8e9b1bea144c4afc09718f1236e46d8e508b8b01b42e247b580821ed24aac88106f64e2242dc02d1b5e255428388db013a15044af885b1d9a3a647428eb702263f1c6fd495f8132002242dc09d08aa07fc2278201008602ac08980990682216c0808ee713fa27fc015410182023a6a4aac09d03fe0804122891b00e60024021802b015631dc490c9ff1c963b9c723491b805a36ba481c0410e6e4c2a46dc9791ca5216e0ff820113ea27dc01547f7858226d23dac4cd24de4c2a016ce5312f200b211fc23f03824e5c45b47518b0e37622e2c7612219094e39b94da847f1cdca20402d810a394c46d802d0a0e4f546d58e50805b00b472842078b124c9a0f8d279292a03c2016c8db1ca607ec100823f03e200b401a8033040d07c611f81f111b6094c2e28751097e3acc0278eb88b8b027402c80810b89094e11f81f1013a094c3da80590b8b01ec74d85c51d0d1ed6129823f0ea33a1c02f8e9b013a1d54a3c85c59bfa4ecc4af4253813a07c425f8eb311b6012c026872b0f6a020411f808504a6171408e4253a8323b7211fc1f111b6027411f87f7001e013c025804d04a638ec43f85c512361cac3da9419284e39e470e875129b63bfc75a83c9268e0c544818909121e235c437885b06b20244128849703664aea481d4191102240c77e8da11b891ed600781fd12d225b493c92bf10da133c046809100ba06cc3da8e071b82325470847b5905a1ed248dc1fd1cd2384c3968ec10e9e1dec4b4896d257e21b4980809101123ab40d98dc11c4d21fe042811c905b051c128425391b61fdc025800f047e07c404e8253011a024402f805d036638347118c9503863a22129c8db0fee0134025804f002a08fc0f8809d10da25b4416825300be37a2129c86d12da219c93c84bf013a394c74182531c1a1e443b68881284e3a443a887411d261f6c391482d9cd2398c39587550ef51fde11f81f1097e236c04e8e5303fe080475987f70ab615d4416891b011a219c4329279120228c49828e691d06090c4af802b00f621fa48dc1ff0402016402f802b0486398a416c8db047e1fdc0f884bf1d6602744168e530aea156c04e886710da49e44b69305299e3a0a3fbc1f1097e3acc11f88db013a07ec10080f105d61fdc4a688b710da20b6046805f1c6d1fde729820103f603c418284bf1d6602747328e6300be1d54046886510da24044b6895f20ee509c3fb423f83e212fc46d80851ca607ec100802d006a00cc0188eb3047e1d0c2ba93d509ce03c429983051ce2329470547f790fe0c546ed423f9cd2384c3a289b5060a09b41c782d683e3236c0428e5303e200b401a8033006208fc2ba8e42847f07ec10080f1060a39a4705874327aa139c2f1854c840f246c4aa41f183e208fc04e8e531d8e0184046886724f2081c2ad887d1235081e04e8061011a219c95f8e5303f6080407882eb060a253483941f1847e02740f888671b6107c6062809d1ca61a8c0fd869d0d2e1a841009279257e1fdc72193050ab603c41758305129a07c410347f7810a027472986a303f61a7434b86a104021d0c2ba93d509ce03c42a685e105d60c144a682071cf601843a98729298a023211fc04d0096013c062809d03fa08fc433808d0122018402f805d03663adc70a8e6d1d0a38a439594db1b823aba11fc09d1b6e4afc93c809d1ca61cac26785c103e23854736888104a23b4c1b781470e8202443fb886d0fb625b4a0b8ed483e31cac25a809d03e201843a9808d264e2194436931112da13d4490882d105e368c11f87049463156c2ba8e9b260a3a5a490c6cb0ea61caca2c84cd0aa224824aac0f1060a41ca48dc5751d7121fe0fd82011bf237c42ba830501e1) (q (ReplayFast.packedGroup 6 0x514e7a89159053244821c1c46d0706514aa3ac017005205c2a38c8e107612c561fa840b162951a615a82b9053e457a79ec29d1e7951962d68c78a8bf3d147a882a11f1951761b083d6a8b3103c4b0545385fa115aa24c23900ee48f2a20c46d02ce03a410c5439863a43eaa15c7f10735505e3bf8722a8271144184537ba6f63d12736c6bd1cd9503ea0782af054641a2a07cf1b052e3c629f9d3f3054a0a8c79453f3a1160aec78d53d9832628e41ed877311954f5e09c81eaa6a74d4c9e4c07103593bf61fa8efca7875554ad9883ca78301cc9e753b382720e8271dc7ab1c75493e31c924ea72f06941ed538f82fa0ed29c6c17b047103be07793229d1b1af47465389ab664a3c144807d0c554dee79c829b1f194de623b83ef09394d7e0d18236a6ab0c9c21f83b098df4d5420283ef18dd4d5658a83ed15d1258636d849512c14d4e1b1812b07314ba69748d50a68f202c421479b8f461e6a99cc165073d4cc6062932384aa0c324f8c41113e11f1e3e392e0a6371eb4186530d889a210a1d6c3ad0d0e08b2983c40721254c1624987c706861dcc74753038f7602fa97bc16107314ba6647827119f94b9e3d887fd1d1d4aee0ed8238a557066427d862aa553092476d52a18f864bf2948c28724d14a1e3489568a4ef1a9c924526f85c6115a1d6c1f5246e23341d688eca4970644a244ed581de3b52923c4eb21953b6616e8ed887bf125407983de9f931b347e45225831655328dec1870d9a126491c822aa283197c2d9937aa27f07fc1b1924aa27b18c40f64fd984c205841cf4efd9fb256a48a548cb9472064c77e828c85f30be444fc8cb113d44ce03e828ca2371b6c921510d8d821a9283bc7f1073941360aa8167005541263f8839e9c9b1e247264fef880e0fc46374fd3a4ba127a74bc6bb1d2d3f3e23d84091b9231427e4ceff093d3f1e269857a9f7b0e7c6f385f29dff48e41164bf988f211ec5fc4efd80f244924b0c96100f20f7a661c39d0736330c22b4efb8302072a77cc27107da452a77bc451088e11540814ef388a2111c1cd4eef84ba02b416c4eed82a200aa775c23924ae06b2773c3650fcd3b761cd839d00a209a276dc36300550cb6979848106593b66ac68898875b0c9c1d682269daf226491b822c9dab1afc1104e8b90123a2a769c951001e0124949854c9da30d0c76383469d9f15542ab82e89d9b013c2a74103a4c6040c22b4ecb809a4ed2763c079279d3b062148ebd84aa0b5275cc493252d3ade1b284569d6b061c1134eb38e161c1c4064eaf88ae498c17187229d5b01f44b04ea984c60c32751cdc925e93a7e91c84989d3b013c2734e9b804206b24a8c54f12a2151a74cc07305113a5e2698576817f02fc1744e9584c20c32749c38308ad3a463d88e8f8db612544214e8d82d60882745c8030e4536c635e8db09d130b8c3cd4e878f861e243e84e858d9a08b2741c47b045939fe23880ef061d1f163e2879a9cf7123422b4a3184aa28c41cc4e798812127273bc17b2af937f62378dfc9ceb061c366822a9ce311b412a8a31074139b6236816b01de0882734c25d05b139963d883289cc710142504311870e0c42728c46f094539360568e3f84aa0b6271dc46d04c60b7c18547bd8f7a1f043914e378556535a718c04b29a538be6d0953e824b14240924ddb9bb2376a1dcc50d0771386614f8e8c80cb019470c427380be09ca716c4c12b89283602f8a0c92f714644bd43d38a320f4a715c6a92b1138a615694d09c4f010497b4d438a26350a712c75328b1388e16094689c43147c7e3499780be265a70ec011248d2bc63628af08d431cd43504e1b891e569a70bc09b2b9d38562d995c29c27042caed456b8b3e15aa708c6cd2c41022601880889c1f11bca9a4db588c6544a438c46d2a6520be1598db4824f00e409343bd807e4c6a1bcc131077907de0328378825307dc094478f83ee21c20fcc82f0f1d02de0fc80b690ab07e442a4dd788ca375a706c0412909382e03694d89c0f14949e04881807e2202702c1d32541380603893529bff11c4a7b4dfd8d7a543a2c5c0530b150c0602683009bf701fca4e4df9854251926fac4bf26f137ce24393749be3164c3ac831f282537be8de880f102e20548dd4ded88d608722b6c7450ad924963a389249bd312fc7594de780aa4a1a6f1c2cd29c537862a1913c9bbf02049554ddd80aa4d7a6edc6db25fa4ee4921876b1019376624395ec9baf1accb0e4dc58d6650b4b0e46f58daa19a437a4dc18d66127492e961c9b6f1ab423186550dca249cb034db18946087c05c929a9b5f05a41104dab84f64d526d3c6d31fdd368e35b86f09b43038cacf4cf38d9218f40c3860b245219f4af24cad908e4ba2652c0e52b99325e0be9228992b1b1435686e498f34b9c1154c7788de0872628c6cd02fe08aa626c0e32ba9312e36a884b0ded2bc6319924e951f122ca794a7b8aa21abc3474a39832612341eb4a3188a2111412a830a945f0d0c1a380b92a49284622684430f5a0c3a4ffc6bf043d27f624987c3107927de367883f107611d43d892ad045915c623b834f05ba126422083a7064d15b6026830504d910de2b685710d490ee601a872b0ea60ee4047886710ca49e498884cf0c6e33221dcc753006a1cac32786452266133a1dbc3b9086e0eda148c291047127d636585ad2be2) (ReplayFast.packedGroup 6 0x3cd2885c2ab053e442ab82d6df14355c0e0bd96dcae031dcc9a28290add3090cb7448618d92218411456ff88f2290ab7ec25b00ad35563288d54adf719446be56f998322f965f28dd7169d3ee6070802a86c70d8c7dc56f78e8a53829f6c36327d95bd60d58136abcb1b24af28228ade71ab43558bbeade31fb49a056ef8e861f42b76c39f073a11b41344eaf88da3abab75c6ad0d522f1a5dac63d17693bb60258eecadd3091416856e781e2047ab72d1ef240e146c7bc56e38e86137a74ec7431d395b861b183a0981b303420383f117a5595624788032ca95b7e22f845d16f12ce632a8b389147228c11556dd8d9257941154eff88f63bfa59cc63d0c922ce2749c38b1d25411e1b09046adb73acc93e56d995c20fc457156d78c3e08e2b6ac63d0c92359ab69c36302a204dab68c73f22115b3e03b807928b95b3614b906aad971aac61756c98d56357ab63c5ad199d5b1691b92f4ad8711bc0fd8edba4c63b6c22b56c180ea0472b5fc63d19195af638987070fe150ae121824928555aee138915c95b719543248adaad73192461c4ebb84aa3aea4ffc0e513fd50ae390870f28555ade364847b2d6b1b9c451822cad6711bc0fd8719017e3adab58c47707655abe6e4822cad5b12046d94c0d97aa0fd460656ab87e22f8ab54c47929e62fc2a96c47d2a595a9e35586a91b115a96349813695ef18f457b4bcfad4a2f3c1a78bccad4b0d441a98bdeabcf1b2423d95e6a9b70e743ed9077a9b641dab51c65510515a863bb87d0ad3f1b143034e9b80323a6ab4ec71f0e2a2032b4dc6bd1bfd0c8624081f506415a666eb925d29e55a5e053811cab3b379cace936d0af55a5620a84b0a4db1fac93656938c8a05fca728c50864348dc47088ed044e0c841d8569182be0882141c28305ad4e3e23f938eacb7596c69c4e158d7a385211fc035047d22c604788b126155a3eb418456ac9f593c69c568d81d25a2e0ad8218ad130f2c212568387a25a0ab43c1d70471578e3bc95e2a63b495498e50f38e7e43cab42c267261d5a0e098967ead03107412d80a505a159fe3f1836cacfb0d7caacc47f2ab159d635f815b2ce94c0e0c693029dab11c476a567b854e45626d7c6bd08e203a46d74bc582822f12b3cc6d9273915fea7c959d26da3774a7a857e839307241155677849a41aa1c0c45b070159d6075821aace70c5c1d856718b5a131c2e7566f828e57629c7c8a711ca4e3ab36c2dd08c221cab35c46b04f139fe3d68e7ea71f0d7c1f4938eacd302140e65667802200840ba560dac4a58341db566586be11dcb12960d076525264a483e52c1a5892b31c27b082e28e2b30c14b1fe9505e3c29416a4db118c9369626acbf1ffc31b8824acbb0fa41da565b8fd6367277dc6451df559663ef87f2ac3b118c0a0961d1b69595e405939eacab0da41ec437f86be0dfab29c27b091649a22dec5bd0fcd583e1af83e52c1d59461f4837c978b051c5e2564f87ca3542b26c3fb292a36d2b25c257014a0b62b24c243048a0b4a936c14b24d9591e0bd87fd1291081625b8204ac8b05fc0e555a38f860d0a4ccc5190ec22662441d5a31105590e3c487d6a68f123c9a356418b5a1742b1fc6372a5d52a60798373891a52a217bc37305ed0cd613d8a8f068a114419a420580da0814705563d951e11446d554e3a9c62272b1dc3fd09394c0e1b38daa866f0cdc981555b882612c242cc7fd2ab504ee09d814910b158e642392a0ac6f1b6c9c6432f8e8a0cbab1ac285068158ce1859631809a10e639f826a865f011c135432b865e10e4195562f932a1a7c97d562b8ffa4e7ab14d60d0931589e23186b102960832b12c477093939d623f8e74ac4756ccaaa8842ac43062c1b6561f91360832967c055259d587644e88df06f955660c386cd076a55641155615890a12aab04c73b0fe549b69368380abe30134a1a55db898612f42f655d3809a012c1cc479f92ea1e7aae7c78905b157160078170ab870e74028839aa5ef096c97b55a989b605b494a457f8d7615fc34f85f4ab4f01242bd558daa66011c1cc4d798a0e3832593cb270cae193c6bc4b2796761934593558985ca036c191557d8e7e1cec1cf557b8e321c4440655698cba55462d9899589a64a52475c8eb132954fe3b9880c866b20c419a5535848e09141a14fafa2fe444c17a8faeaa670e64a6d8268866b0cd41ec55258b66197435d84d30bd9544e0d0819d0055541ea83807d0681543e025804d073d541e1a383410ede4f3a963c6bb258d53ee23393489b33193c6cc54f78ffe541a661c361091a330aa79c45d093d39961378e64a9cb229ca71c89503952a563f481392bb12a4e5498a950055536e1cc8749073939ee1b08e7aa8cb1b3431c94648393229c44a81c89d9f3b3c22b54d980ee069aa6bc2dd05ed534e36c823ca9a31b2c941893b0b321a2430554cf89124992a62c4091e3d4e5e1b09396a96b157c70654af901a3a3aa54c6d9034a08f2a53c7ff0b5a18dc0c3860aa93b0d8470d485390a6023a44fc89f05ed3bf61388efca2ab0ac48aa479b8f761e6a9f9d3f31e3e421415390aea9331b6c92a4deb8ec637aaa4ad25d0939520e3ff85ad18f31b3463c48939126073a637c6b12905208e41185cb10512c566378b1518e55216358845f2907050c106547b832e55ea1c4c45107120c2aa3cc2fd0735))))) (q (q (q (ReplayFast.packedGroup 6 0x1a927b1d7a51ec5294e2e6837b14a5472e55a84c715393d8e25f84bd23963d8c7b785091ef1472e25f84bd2f3e145429091caaf3f12fc25e91d30a1e47ba451c6c908fe228aa57c7150e3e0654a5755fd8f8627bc9798a429e4b124491e4e478d6e57f2721c6b914b9236e25f84bd1c863c9446d8e470a12392a792cf251c86130426190bf0dda1bbc35250bf897e5ee46de85fe9e4b390c25f90d72f6e142c72590ec9c875ecc25f84bd219242ec72185112f6242fa6dec4bf2196438cbd9850f0a0e1c54386878b0f9a0a4c3e790df1e4a426486e82cf059a0b1c39790ab20e64224020806d1b7a5e7abdcc51d0a124332a03c06d063a501c9d157b7897e12f4864850921ad5e96bd284bf097a5edc7af85111ec15ede28e850b1ed95e9629297a4aadf0d84236956eae1f1044b874e4b9c965ec487157b581521522aedc6bb2bb558b625f84bd2c595ece25e90bcaf631bbc3769254af5f227449a85d0a627102498957ad892a211cbd5c467095d453637286c70d8a2a8a557c63d155d2976369925493bf277c97a8a5c9e7b3cf48a657a5897e12f42958519239113462e684d09d9b010c76648b18e6222c27d9cfb320e60bbc8c843bb87820eeaa04c1f70e021e825b4c14702822da2630cc6116be050c56f50e580e65022862c05b0a5a02327f5c05d1fd539f603080331cf93fae01981bb055e023a2b2c05f27b6241c2b2460388d65432300c74126b5177e2b085de8acb1cbc2b245ffaf4a439486c85132199172e2e5903f0c0643522e5c6010bfe410a2e3c5cb1fd6171c7fa45cb8b96172486257a98e625e7abd3d2c101ce379abd2d7a521b6145c86557a58a52144486746f38d6a1bcabd1c72d055a38924cbc7610a2a265abd0c041099d5e7e17882a9261537a602a8de9296d5e76a44897e9a770a9c3aa8d3aaed7078c057444f854e017c2274979863a25e2a3bc29f00be51dcbb5579b80ce1624a33456580761592bccc06100620704047548980a25222102c24104095e5e01a904eaf2b24442785793872e15b2bc8c72b0a4e4f129a7c80f21f134ee3bd934f2ed534066808d3b07d63432bc7c12b03aa06b2bc6c5e10a66526abc5c02f011915962b284cca947149ca5154e98c3a53a22e2c31d0b89374e2af872f1ba616aabc4c2f126155e1e3a3923aaf0b0f1c148578388d60862bc0c7630ede0b52bbfc5090abe1cbc279800109995df63b3878aa25f1aec89785f4889f1d542274a15808a2852190c47b08b60d7c24c832111ed5dee0a194e318dd5de623d86c925e15dde1f89624aeeb1b542438238aee705f497a83e929c95dc601a872f099d22c617882ab116157c61c895f08bef01c402285f6aed35da48fc91d10a3a47fabb4d76923ca1424906576989d21444bb4576f81ca15eabb6c29722b14f6e01793da9caf00cc72b576b80be4f6e14f808ca67b1d8499e4a138aca00ec50993daaed3476c28591f8aecf13ac6b25765a0da421414c8f1e9fa73f4c9154ddf9bbe0f5a8b0c69f0d2a17b2887c6990de13d6e8878f371eb60a5c7a1510fa2c20abc151910ea2c344a414c9160aec71aec2f6576180e60a32ae2c01b2b895d7e10589270dc55d7632a86e8aeb705f423f96dca4771ad432d923aaeb336d49978c50aeaf13ac3035755893a5d4e97686e8aea30f9424d574f892620f24c9c94313255d363b384fcac77116cb1d574b81fa4ab2ba2c6c50c7a1b92b03c463041952ee03c89d885170a2c14487072975529e36694a6877301841dc4a8980ce2a224bdc03312f538861508e209c3b07ec70e553588be5d1275ac47f1d694c0e20b9302a44b054c91247c585ce1f1237ac6b50de91a8601e86a091a311a413c45bd88c6581a1b5c36b0b79112622a802d0f3a1124187457191a215c2517d535145d31b60bd8c6c862701dc189525f896a497a4cec06d133933ce3ff8cf29b8b11946e2515b8b461ba27a6c45f22b53cd679a8f4cae7f1874b9f57499ec6147c7c24af78caa2bdaba3c465041d5d162328cb2ae87006400780f0a89b0914a2653ed8c922d5a655cdd71955456ea4a820ea2a305449f64fd99e960a648a84f538e7a3f6279ecf3d22b60a7c7a94f3d856a3cf28a6cf49229a0a8c8ba574188f631424c7c47b131d5cfe03f85029147228c373573d809e138a74ec5751d393d567a9850d1ea95cee8d4850f23615ce634f86950be15cde232820cae6b112c221839aae6705740f757318dd25cbe97684a0ae5b04bc0b8572b852a0aac79f571984865c62b94c66b0a995c9ea56854aae4b1aac64257238d5a2edab90d28f05ad3a362378e8cac071e2c88487672c050d8e2db8362a13b3c7484e82a721055bc61b296f0ae3f149c8e94e7b83fa39ea6e0c4651b814fae18e93ea9fb3013c272438988da09847ec838907315c76062971b88be083ab8cc24706155c5e35586a91ab55c56a4d857aae271e7401653ed8b764fb2b88c651175d5c3e0cd945cae1b3d2c1519150ae171dfc95153a18e824e843d757098e761cfc1cd53eb8eb64faa885d10b09c15c1e39e84e49acf1aa46b44b1fa47253ca58ecb1f163a18fc6b34b1f8c9618cc58f48f591ea23fa8a9c143039530de31e8649186d0e262368388a23311941a98dc4a21711bc0b3804f04313d3688c915305323d327a0c46f25520e741cd824320993cd68858f41052a) (ReplayFast.packedGroup 6 0x256444d820f018a15e44eb83bf08be15ac4658a9d138a258c427977714d2256444d922b02721c54386801f002e1c7c34b86bb0fe22ad44dc9627093a286c52c847913de0d842088a4314720e7cb3192d89373275c1df8407140a15ac22f88cb153a27144b1884f2eee26e42fc86dd0d7658b4542866f1b7927161df86ad098212f4ba289b908ee0fc47a680c50af22aac35d86c7156a192437248cb877e275c22f86ad0ad6232c4dc977711fe24dc4e28aaa91970efc4eb845f0d5a5d144ac89631136213c915820f1bae04e406283bf13ae117cbbb89cb0ad6007c5128a69155600244658a5907fa286c88d89ee91971c542368361082249341cc8a4304aa4bcc46589ee9397275c91b895711ee15ac1df86ad08be5d14bbb89b8938b1b1c4ddc59f0dcd26e625f84c3157629a436b819b0c09268e9dc92432f6515ae1df89d713461a5c4e0865508be1ab4260856b15561b1c3728db712b2258c52c889b109e48ac10789b9280e031497d49a3877e275c4e084090caa117c3568aab0d8e1b944b1884f143627bc0fe94988ad72a1435386dd1b7a26ec33c86bb134625644b1889b0ad6213c4eb89b988be083c4e08a9d2eee032c2048a69144a127492696fe9347453437286c7151515ae44d89d7245627040a08a58877f29dc42384b114ee268c2b58489108e1b741df86790ce658b497c944f095d0efe2b5870d0e3e1fc453b8489108e4a344d19475077e36f44dc89c52f5a5efc54249b9908e1c3400b84bd24664be4209826b137241cc8e9902514a6482a4e2ca77134615ac1df8029003e069c51a90d89347211c00f871f004a5a544e58a4b0962376c3e18111023a078c524456b94ee211c244871b0e2a1c3400f871f004a29ac2b596952a02272c52584b12a6e56ac3c587c30fe61f5c08887af023a078caed456b94ee1224423928d0e1a00a400b871f097a130c2b589a302de1fcc2fa49a3a9f629da2b5ca770912211c9468a6b142e0efc36e870d097e00a400f8017004a1a4435386bb195a571c41f87b10222271423392332ae2069cb4e84192a621974b018631015e1f5c37181190f3a255c4ac80c5246e247c4d189e50ad627824d1c017003e02bc50b84bf097a268c97a89df2bc627e24e2ca170e1a00a400b871f097a05bc3f985f30c621b8c4ab8959246e226c4f789a3138a4bd424092f314c2314497c8aa2938b27142de8a2894d71224423928d0e361c3400b802503fa5eb4a4c86db11a226bc25886bb01e21ebc08f87d72d0e0b3c2134a5f888e55c2527c6ab1539292e4238489195a20f436b969c946b12fc2618631217e2ce250bc6c70d9227924d5c6e3124e16f234ed149233e0a548b943bf93560efcbdc869d14ee211cb4a92f913ae0dbc01480172f7205bc36e870d0e3e1fcc50b8673146a29266de8a84946b26e41b7870d0e3e1fcc014801702de007c25e962d04d627042de8141113a2254afb902d1ffe02141bb81ce942f12f426186bb0be926be24786db04724ee41e584b08d3b0efc4d58a772f72275c55585a10d3a2a144e589c08d3b12242de8141113a225453483e90d3a19540e5963713dd26ae4d58a6914ee48cc52c49ab935626ba4fdc7ad27e926be1df97b913ad26ae1d289ab14ee12244fd85a1149e49944d749fb908e12244e089cb2b5629224e5c847003e1c7c0129187015204743328ddb2d3a27f408849ab94ee2964bd689ef0d3b1ab436e92ac877f1b74386801714d6122442397c51516168453c8a6d2c5a26ac94689fb2f86272c1df8a1704d21a7452f8a3514965eb495689e0946b0fcc126835f2c391a762448847251a272c4d58029002e48cc0b78a4b028209347f143bf8912211c545928d1396168453c8a6d13561b1c23488d109562784be38a4b0b7a226491b92f525e6297c51a95c705be27f434e83beaf8f2a2c42388d113c2122423484ab251a168453c8a6d0dba5f0c4d5840d255a297abe2c59f15554ab632a92acadcf05040e54a6da51a005c01280a92a6e5b9a535ca6d14d54ab6bad8ac093471b244d589a3135e4bcc2a880fd0b3e4ab2be1c6ad0d56272abe0c48908ad26e632a863d13715efeb169187084d5cee166878aaa8f09341a991128ba7589caa385d29eb319e46de4f559eaa5cec7ac57bd869e5eee16e832d81fa0cb2bdcc4c1097a1afc0728578af6f039474657b58f860d1a81cc40d20714f46014801f07964f42bd9c7150e3e2034bd2c4952bd95e2636d86a4ab771afcadd4f559eaa146c29391a2aed342a478f851b215d5d962878f28aebf0d7c1f587ff2ab152f605481eea29b18c437485a3229a1974542540f924e1ba28f0c4bd23c24322a03cab5028627028f0c029002e05c455a85cd1ff1477e1d081e107354736a079764a323050cbaf4a6d8b3e29b28c3c4bf097a5ed2866c2cd04d5390e0fd8e429377194432b89baa17f1b5c3134f63890e52f26decf63230e144485f8dbd2199461e25e90bf097e42ea8b3c7312f11433625f84bd219a473429491c8a19b145c28891d49ec73d8c25f84bd23220a4c86697a5058e461cbd991672ed2474cbd287cd0f9e47848ef85870f1a501abd9d0cd0a124362a03c759280d433625f90cca32312fcbd990cca30f46442849186af67141c38a870d0f1612f4bd2d7a523a6143490357a58a2614248ee51e1a41214248f0579f8dae)) (q (ReplayFast.packedGroup 6 0x411c406508b8a2a0242004c009247d3d060048f409d5f0024757504d80124aa276dc0091db540e600496c29ddb00247764fff801241327fdc0092a253f8e004924a820700240814ef780123bda745c0091d153f6600495789b6300246d84a2f801228ba660c00919813ee600495768f7b00243de4f5b801258127acc00925313cf600496129e67002494d4f29801255b2717c0091c5d0c4e00483129e4b002499f472380121c8a015c00900553c6e29094b49dd30b2cb684e9f8eaa017c15780331d3e09dc77483f7011d3ba6396913710cd3a7e02f872d055e00cc45e88c3257e21b41288403011d397e95987110ab1395e03a94469c97014496d4e47808e4332721cee92985245e2f181d5122d387e6488ca301fa2f82707c04909c136f6019805d011d255609581d1008a25524ccc1c7133136a600496e9282d33ce0228071025606b49c08174998701cc163940a98c31da416393c0920f049c483978a96d3017c72b4adf8d8e36da560d66d11f12aee161976a956b1d4ca664aaf8a2a39f2555c02f28ed2a8e397804105e244ea54ec2ab0ea12a2e1fd88ca8bdb16cc32d85ec8417050c1054a858012122c16f8361249a44fc10084492ba600acb67963494fb11442238398941f0ab41778a0e94f3002406b8fb894ef002406e9390942b40f478f81b51fd105be0048a150056034c0b74a6d94da2b8c1fe8ade94db100c2048c5894d72da46304a6980121d146604a619b52000c9934a5d80264e2a52cd09d14b23ca414f908a94b30ae41508f1a94a7589c5f649df87f2236e1a984a08013277c00488db1509293e22f97769487167426391d68013290c0044a4b821a57d2521c66d26a127be3fe8af093833fec4ac4893821a124494b471f88b60fec24e470d8db2279211fc0af023d00a6369883a803f249c637400993be211400f935111b6392c0048a7c803f007c4ef4025855e08fa00fd3510cc2199c386871f0fe2007c36986f70d72009200fd3512f6200a400f81fd035227044f788931c3d28e62478840942712149344325a11e43ec1928fc4940b11a493349d781c60c22451c17d1145268e49b975c929f1194637493fa6f60a641599170907b441441e82a9055a0a548af483d94860a5c8aa44bf891220f2004c009097e435c2c390fc8e37195437244bd8e5e284a19ad0732e563f62004c3351582390c00443df891a08e2004c3351582002435b8e470f3a275a004c3351582002442586fb0e350f4626384eb0b3a4722004c00914ed005e49f924e80130cd456093510012005c331866907bd005e19a8ac1108a1c3438f80170fe200968f09100802f0cd4abf8ac080131c6c51c833515824d4433686672c5a28143e1801f0052005c012944d28ea002442283d1022204742a287d7060a4c3a1e8c7c3003e00a400b80252c5a513419a8ac126a21984333866d0a0e2114369870d097e1c7c25e84952772215c11c969d02264f441e8854b1e7a1f244d1826b129e3d6c52480411ba529268839113053e3cca4d1c46d20ed002619a8ac1108a1b4c3e193510e1a00a400f80170e3e009408d80090222297408f84952772268c35a82392e0251d430f93d127921fc433a962d0a8a1f5c5248a05220a0bf41818cc304d52926386871f0fe2092c1cf8a05129e290c15691c29487452c14d917c8e370cd456088450da61f0c9a8871b0e1a007c00b802501e2046c004811114ba047c24a93b913461ebc35a82390fae187c2a2867494730cd45608e4b26a128d674f97409453119c81c4a25a242451c1509110942f503c2de49f98c9646423dac2f10f6927960868f2493c3031408d49df866a2b024ebc02d14b9272e0f1811e938b11ac25449b9821a215a4d5c6ad1355232eba092391435224e0bf8aba89871ab422f9778898331bc0a1889287bf12fc25e8abb15562a1427591cb21750cd626097b906690efe3e195e0866b2a7452784c107be0cd435e8aab0b3e07ec92a86c30dce255c1df92372bf90cd626081fb09864954361870d0e3e1fc419a8aab0aa2167c25e8e612192397c88086e712ae2ad42e188ee89871c3438f87f10982130c55543df949e0cd497e87b115561b1c2cf85510dce255c94183df0b310cd619a8aaa90670b7c38ac4932f690cd626081fb066a495441983bf83f6495436b94990b3e1b1c1df86e712ae258c91b893b109e27bc55d847b2d6e4bcc67980f3148629a41a28eb904f62894502860586a653ca19ac4c10e1a1c7c35e87f1066a130e35e86910b3e1b1c1df86e712ae48dc38a84bf098627044f7847b2e82325c1158abb14d205ec30247158d8e167c3738963109e256c42e8957246e0efc55a89ef0c9211ec11692f301e6290c24987c325c25ed475c87fd08a22894a97845d14b2286c1f18e0e866b130435e86910aa2167c36383bf03f61b74373895712b2258c47088dd109e1c5419a89c1156a2964204845b028e1facac3849c866b125446589c1144a102422e84a12eee0d3c1a98a6914862814086840f0669232e386871f0fe2270420484a1119629a423b9777085e26e45218351140a58b47ac8a8493731f0c934885925c1232e1b0924d14860d44502840f10e11c5642b80f3092a1a4411c86bd0d8e490caf694af0f62166442f895d0dc2562c557456ba5da1272260c8cb077e275c22f86ad0ad6130425e8a9d138a) (q (ReplayFast.packedGroup 6 0x39c54983e3140258dcb01430794de28845398307088611d41238243061203143d682470486275c54c89d327760f8c51f8351140258dc9854307848e090c3d689d71532274c3598a3f048e090c4eb89d308be11e41a894c3140211b41838a552c9a57544de54c38f3a00b4931530b881226f2549c015003a009c0118f4d27761ab454949d788e2275a6e6c0391b9a4c2a4edc9db13414eee3598f4c9417091450593bb22b20a6c8ce53bb852a0ab48b84f3b848a090c524829505563cea9c6d65d02014d5e1f2835f0701477e36392f09fa727a49798aa494df09141238a6e9457117c7e949db93b605f45155049880e44627fac1db0851368e22f86b304192ac64cf8abc94df124cad14a6588da0e624e3c63b19291fe652a8027002a05dc4e995fd0e1e1c843fc96611561267e00a8027138e368c9a8865b02e229944cf865b2bfa1c3c39087f11fe929966d189c726a2196c73b83e313a626f45328a6e9cef1c3c00a80270e42090c0b8904894df3fcc5584a6588f611dc4f58a6f14c9368e4e3866326a1271eac98da314aa274c54c86b3138e36d49ab89bc938f274c55b8da314aa4eec4f591df08860ff43698899113a238444a8e77137a271c0a0938d039539de52a83fd2a3629949d5847706be39da9ddca990d660ff422f847b2eb226f49ab889b11f2286a9abd62715621ad43349356a3bf2a641fe89b113d611ecbaf8a65091e498c8ef8a212c1237128efd7132e31368e55b89d31b4611b44d889eb08f61b34ac991df113248dcba08e75045626f4532817b2775477e54c86b308be091c121820f018a0c226d1cab713a6117c51091df1b4626f47e789eb108a530aabbc40f2aed477e54c94af2c09368e42286d30e2e1c3c39082490486368c33487f123be110c41f880d277610440ea839e9b471b4c6d15609869e5816a158a3eab9321149dc54838da64dbaa15c6d32b914fae3648dc8a7770914124824308225174221839902ca50aa9b7c8451b4548fe31e96dc954f1b1c553521d908a42927d3c6610df13e7eb098f9f1f4d41b6121909320da0bc4b2490b90f9e42c27cfd6051f3e0bc47d14e2785de389a894c6450ffe20924d8c1fd136143de0c394829fe7117c91f4a1d943a0d3c51d4a6f891a091412481a514dd3f9e32a86c70dc93f9632490fc9f871b24356849d1e9a23dc0629237045a3ec607981189f430d3c6e24a518c8a58d2512c245048e1244512464b8c9643f24e7c549059e151a4e3c9bd0c8a2ada4d8c49524c5267e4e3899f1361271e4e389cf14a1296e30f8676948f4eec7474a45893a550c41449a7948e291452d83fb134d3d1e122824322425db48c24a27849a0d3489041018912040234ec24504861a72080c101108e090c51090a505e24202512c10d06810406016810124c5282e1228243144911ae894917f05de3ec2080c46708d60402253cf470532452a235c245048e090c987846b1416129c83c906b0f920d341a18a26894f282c1218245261e00541238027094e0a54177834d211a3e8451387c9145d129e1218245261e427c3e790a488d7090c122930f048e2884126907920d61f241a68343147d04060808a0108ce11ac12282470e42090cb2484b12cc658243e78113213e42c483c908d21ee0d047e183770636289a235c46b08ce005401384a7243a295438787210fe6090c9b8410188d6119c3878245002a009c390824314020b4416a8101094e48743f98fe5048658727f2c497137a2954122824326de05047f38fe51fe2017c3e493eb1fe5040612282430201598e25887cf0e42090c7d390b120f2584cb048a0b06ee43dab2ec247049211a4b8c971308ad267e4d2814b133d273e0a089ceac6f029cb7449c78286051c4e356358d9a05fc94c562d88c65932523ca4707d20f944d44a47934a0fbc5235297a52e1282af1c48f24c5576eaed95e2ac3b4dc44e34eff9dfe1282b09d60520f20bbc84f560585ea0bcc8355603937a29541fd8a72abfb29543f58ab0abc70914121906d210a0a5484955db848a090cb669082aba70d7cb2e55ab9d16179aad2c0a504ae0b42ac3c7c3108555e63b3941aaaef09ec968556d926e23a21a3c34719820d02922c18707d61ffc23f9244a90718dca414dc99b9208aaa89c2bf2781511e00c800f288d53961b084110739530e36a90cca95f11e41a79698a933499444c549582fe18fcb6e54938922043411a54778256128aa3ac64d098e1abc2eb54658812286aa26c34f262d511e36a8fe3021208daa0bc63f0dc9503e0828008a80f1b1487e53d18b76067c3145391900e2004391538b8c7e325294bd2ed0dc924d6aec893518a129a616f9297068249845348308a67f1b4c4248489107d4c9e0bd92ada46e48a2954c6d710754a6e36a9375001208e294cc47b24cf53941155265a46e4bca92ad74b25e5492e22f8409247f525463751e18d7256922e9c6b10296174a8e5c17f28c924d649a88a6a38737746f3839105ad2596019829900be259413b430385fa0c0c22b4dc3806614546e147658eca1f8c3915191853e4e8a8c3c0350a42017c43c517d8172012c004515f8a4a524a8aad23d229b110c10f51498856424a416c03d24f24afc41697a0a2771cdc2e497a0a26f06d46de510780f613fa882cdf9266a537287ec6a90dc9433635b86f6a17f06340cb8a78a13b) (ReplayFast.packedGroup 6 0x219c1658889285e10e2001d0e100b23f1403390a30e7a3fdc2c480030ec60bec486887b211e07dcb9d907e90f71cf443d490d80b2047217dc4e91cb6141c2a1853f1e5e43ac0188eb10386423c045886710ca4afc98884f309e21bf42e5807d25ba523c85b907f055250fa001d0a300b23f147fb90fb05f6141c2a1853f12e23cbc875800303864ffa17dc05905f61cf408e887b858e51ba17dd0a3211e07dc83f811d02360b342a197a6840f145410340599fee0bec03b806f00f601e48218f2f21aa423c83a907f214600c409181b500b2003c14f890d21d614fca4d85c110f642dc165947d08721d8c1b790fb029a51fc9d1487b932e438217dcff71cb62abc83f948f211e428c17d82cd05963cbc85b8031230e3864b6642fb955e41fc02a82fb21d614fc8518e5b291e423c96290d500da4ed4175931921f624ac14e829f10f54c663b1947c90f73cbc2fed76b216d0bee96290d521462abc83f887b1e5e396ca47908f053e3fdc0e1803100be18c472c8e5d121a539c28c90430bf217f42fd808f10ca24048c890fb21c20a7c02f808f10ca4c448e28901277a0e947058315281a08cc1188317096e090402a80f30b060bec16581ef035a048408f8853018a51cc42a8eeb0d4e23c217dd3b5087211b408f810505f63b6a43dce5b291e423c02a82cd1bc614042a18de11c8e4354a4d90a308da4384288887b27ca0d8c792951c90f7140486a90b7053a5a6443d90fa955f43847fb9075211e428c01e8aaf21d64c6428385430a6a3cbc86a82ab038601843a888b12dd14c6655790eb2146092c98c8f2f058e14040898de1209643547d48a9321f614441778587196d4c6601e8085055614ac0e1811f01224f5443390f9257e459a557d0a30a7e4f9c797811f05564f543dc90f921aa1cc41788aaea30f071c0e090eb13023fda83ac1f72145281e8759399117f207487f48b58a6e197c88341f783ee435445a8f2f20ea431c28090f1117e3f1450390fb063a044c5078fa8917f22d479781f721aa41d4863850121e214dc14a831b1bf2283c45f8fa911ae4f541aa82f121f141d687090751f8a22d47978295230e177cb68518783ee435445a8f2f00ea141c28f92b721e141d645a8f2f03ee435403a90e11c424fe487848b5916a431c350907521e222d48638737052a438499a918721f6157cb4e5075916a431c39b80330a4e34ea45ac03300be07dc86a8295116a43c4396875520ea4e8c6fc90fb1f8a53242838d3aa0eb00cc45e8901257e4ebc6d291670a0e3f2e7d493d521f122d6019805f03ee435414a8535116a3f2c7e2831b2942219c43292bf1202459c13a90f90dfa4f54a218fa89f9707dc86a94c9266a43ea45ac8b521d614ac87048b583ee435429a873d0ece00cc14a858b2e7e3fdc8218089036a219c70c92bf2d8643ea350c52121c107de7e581f71e5e145487041f79f9607dc13bd0c70a1243820fbcfcb0a0e5b3c3b0806d052a01246f0873d09ca156c2e090e10a2243ac9cc898121fe3fdc01e86a1115e22cc480887703ee09dc7e2811300de3ea417780cf001622d40d980af059e4c627e5d0751f963cba83ad07521c15ba687c87c921f541d601996cf052a41d487d8b6910ce4afcb6156cfa1e21cb4b6796e91e5e00cc69d56e9ad9e3f2e7e590e0ad9f43c428990e0a75f1cb49d74fcb8ec20a547e58fc52d9e43c451996d182263ea2b67c29520ea5b3687d87cd22055b0e8b3969d8f9243e2b4cd07521c150a631585cb18f94cd65b4933523211ece3a782450a5a1d444b7877b21aa01744b6904310da45f40488ff7038650a430e90ea8f3f207485b478d8abe1e343a7872b0b0e1eccbbf879f12251ece2c3878d120a25f43d95687904243aa483c821216d009648380251f5245f47fb48798a7e15148638f2f0abe1cbc01a806110f1599600784fea29b08dc11a8691229950d61c89434acc7178c74e56618026003c0d6545b808e516ab2ec4b305925e72519c2ad1465595e234950cac9b07fc7948448ac3b16f4493938a990f1b1c3628c86ac274b3c2bd4a69891611141b383691e5229a2b07d2d514d1582622f92eeac0b0ff42b54eef8dae3bbab01c45f11ee23e491b889b245206e410655fd88b657f287bc47f21ed2a2e22d8a8a84171ac410544d1807e13429edc05f27b53bbe0cd96568f0f1e1c777519180be46423b2c2490ec94f4636c93d0ab0f124cac345ed8d6a17b2661c5451985439616190e4a6b7144cbcd4ef78e764d6a744c44d1ded391e39f8e468f4f1e9c7444efd85263bf2775d4491dd515c647f8570abfb0f94b324c6d84de31b21c4c1610711568e22d960ea9ef0fdca7b4efb87ee3bea777c41d1ddd38de01c8e3684a70abc129510b9bfa442a97bc41d25ed530e36b9391107d503e1fe8efea7774eec5ee86a919165c943568b6b0cf603949388ca51d1a31d45758c6508f6116c1fd8dc9151605ec0be8c8d18e216cc36b848f101610ac3179587189e0f729ddc6ad16d61aa46458a012e4a56ec4ff816908864c6e9d5940f10ad4c2e16f8e7e8ad715ac3725265a4ca255a549c0e72635295638b82450e42090cb1b80a7082e0b5436d880d0f9a210a510c7cf094a5922183ca21060e11a4b8c879d005a091c12497c0860f29bc510824704860c1cb8c830d246211c453980c513a6267c51f847906a2)))) (q (q (ReplayFast.packedGroup 6 0x141c85b8777010a00041038fa9057600bc02d8507059243540308e2920fe075403c807d1f8a410c0dd8058840f016c283800105f60b2410342fb8eee021485b82bba11e0b5c74f907f296622fa103d0d5216e081c0ea807d208606ec2ee82fb21d5081e86a90b7078243ec3a982bb0eee021483f82d90066412c7e2820721c1075685182c921aa09140008e5b0e960af485b83c121f607547d4802f12e643e4660881d21fe24946dc87df0fba10dc41c830283ab43540ea904303765a1c17dc2b90ea6016c28380012cc6438487c8987211507560008053025600ac2ee90eb0bc6075417d94ac8bbb021402d87770c6215321e0c2b907825a1a15ec2bd29110f0603080010bc643846a189f30e4e3ea474e90f88593016c29990eb0002208440d90b721fe0e4c2f587f480b700047cc90ff103a00047cc90ff00b641fca4d82a58bc60ac202dd0b700b600047cc90ff0e52014c15282c920ea423c16190a31e5e00cc1e085e325ca55942ad90f922ce0bc445992bf12ee25a43d087010ef50f0615282c31e5e00cc85182c9000243ac1e0904300ba06f471488b11f950f061228053025638140e9807d078e06b401586d90782177495386248783014c97282fb9c3a4bfa164c2a5051a0b0c17d8f2e854b0a947979075211e0b2417dc51b04e50b2602d8c808563206c87542a580024394146d075211d016e000829300b642dc146907f05660a6c79790e5211d0a363a5948880b70a4c000805305760ac41528f2f20fe423ca2d874b2936059413540018002428a001d2a7211d000617d90d5000643c48708513000643c402d907f00aa0a340008fc500de0f042a08575273243fc39482fb21aa1d4c164877a8aeb0a4c15b85fc8593016c83f874b051a0f0499085c10a8200047e2806f00aa3fdc4b48889059209ac057943706de06cc08990431f52048c01b814c8593000c878828d07824e6487f805b20fe0b243cf43c1800643c414690eb00b641fc1e084b307150f0643d90f08717206c87f42fb851a016c83f874b00023f1400190f11fee14dc3168e5725821dd484782a105f639bc87585b32cba241a17dc74b1cae1dd4847862d0a6e1d340378055116a441c05785f90c3a0b248218985216d0a3602d907f000643c47fb8f2f00620a3417d852d21c10bee797908f21e234ec394872721fe43e48e18305023d0a3600190f11fee00c414690f905f625cc86a42fb800643c41c590fb0e9e0a3487c87270572016c83f80011f8a3fdc3ba82fb0ef643844b6886d04d10e2e14690f9000643c402d907f00023f147fb904b057a42dc1c590d5299214ccb43438b8572146c3a989872f310a36146831fa1f61f2c881428d800643c415c8ff70062016c83f8e5b0e9e0a34436896d21c214b43a8877b21aa1ca4a5b90ff057a42dc410978d21d50a3600190f100b641fc7fb90e104d30ae4018852d0ea2022404890d520860704a4f90b680b700047e2800321e23fdc01e81f70e5a0ab4847805b1e5e0c7c87c874304d225a495f8da5129a3ea41758575269643843d990fa84d33cbc87882ad051a09a486a428d83ee423c87882ad04961dd417d828d0eea01e4122904b20e21e4416c83c125261f2ca61431f9e5e07dc84790f1055a00f41259167116e4afc436896904d243543ba82fb299a44dc3a7904321f6412c6dd907085f7141c1d142698a362ad202dc1f7211e43c402d92bf12d209a486a97a321c109a603c93a680b73694b684001800643c4000907f0e5a0ab4134805b1e5e14dc86a90e126b64e94712405b84d2141c000907f000643c41568ff7007a016ca508e2905f6219c4368fa921f24afc4b687430aea2534175934b051b4e1c87d4269800241fc0fb908f000643c41568ff7007a09a418a831f21f60a3487c9167257e25a41c582fb1e5d0e2e00190f1266642dc1398753299a145c50342fb800643c4000907f055a3fdc01e9167116e21b40fb908f29420224417852f208643546fd90ea851b000483f81f7211e000c8788ff7007a09a418f90fb0ede0c54156872d0e864f547d480b31b4a0bbc6e688b70ab621b4271800f00920a349518f2f05b202241e3904284d3283c1348fa884e74a9c86a4269855a4f5487c916705e22362000c0f3000643c47fb8273000200dc0188fa91e5e09a43a5805501e6396c15f80731bd226d496c90d521f21dbc87d85931be20e2c4c185071232519a139c74b00aa03cc00190f11cb60bec7978273057e01cc6f492d921aa1dbc03390fb0b260e2c28394671b5a24547d49411136a37c487c438b857e5e9c08d427385f63cbc079800321e209a6847831b1bf2230c48c8273000643c43a580550c5a395c29b876d25820d1413490b707165a1c29b94e8871742dc847800321e23fdc82183dd036e0eac40e8afb21fe4e640f4426980ea0b249f2826904d60d8c792838b2a390bee00190f11fee0ae402c81c1036a42dc82182fb211e37e4461886d218a438217dc3c7057a527c03e8289279e435418a874d0ede146c530859321f5016615c8e5b220a423c17d805921aa52dc29982bd10f7241c875405985725374432931100b10bee15c94dd10ca4c44882908f254e09ce86a8059a6b64382001cff700b23f14851800321aa14d42808f2f00621ee484781f7053e41fc02a92c5293601fc2e09043036a048c1398089216e) (q (ReplayFast.packedGroup 6 0x5ea40d84025804a3fdc00090c7000e0b1c7978035058a42dc85182c120fe0a4c12294a11fd63f14821917d21c2177c7d440258002431c00382c71e5e0b1485b82c120fe43842908252800f001c7978001218e00947fb8e5b21c2148402c90b704a641fc02d8079298e4b6a02dc007023901660038f2f25ba410c02e8001218e148402c80251fee00fc3b4808b10ce49e444090ff2726016c7d495f120fe3c6c89d90f921d61f2429c90a321f62a7486a405b8002431c2b08127099641fc2e083910fe901660038f2f004a3fdc0e081b5216e4b74821400780b2046c02c8fa91cb64f8483f80732096428c87d90e105de0004863800700d501660898fc5008601cc870805b00b201ae9fc90d480b3410c0318001218e396c9f0907f0e6e1da49e083a500e600947fb84e90a1201ac875854515760164057406b8b96497a02cce5b27c241fc0128ff70ed242dc0f480590a8a4e4c87f405b808600048638e5b27c241fc3b493c100e600947fb92dd216e537c86a850900d6076402d406b8086000486380af0a8a016e85190eb05524e6a02cc001218e142442d82a9214500963b482450002396c02c85f9004a3cbc66180732782011473590eb13b2122c2e5812b03a238041e6802b062648f417286990d221a6c22b80c3042605bc1ca92fe804b438400090c7006a1484012904300ba016c83f948b296642dc87f81bb0e66022c4339279099a157c2b090f90fee3ea202dc2af21c20094821805d0002431c2908035038e0232012c0590bf21da403e802525264352012ce5b00fa392c83f92dd216e0aec00090c721c214841228061004a02447e240598002431c02c948b20fe01aca5d89d9189e01cc86a8f2f0a1e0abc02d406ba1c200048638059291641fc39b804125ba410c0f88f2f198643940ee90eb0a0e14f486a806b024a3f142c484f1122649e4a5a84cf263e43e42e090ff0f9e0e4c215860302e5049600090c72096044c87d8fa90b0e04920f8d0e10002431c02c948b20fe1cdc02092dd20861da472d805d0a4202447e28ec70666428c1dd82ab1c6e02347508fa910ce0bac05c804b042607c20eac55f1fa252d2048c0f310fd016602c811d0122016479790b70576438482590fb0002431c01a85210ea209ca048c0591e5e42dc72d809121aa14e404090eb1c960aec83f8001218e3cbc870915f038f219c93c8f1b036343e43e79102812301647978061216e396c15d809100f2412c72590fb20fe1d646e190e0812342dc02c8f2f0576141c02dcfc51e5e018400090c7006a43842c49795011901661228073008a276418a80590bee04ac283853d0056041c87090d501623f14033805a80b301cc4ec83150ed24f042458e5b27c241fc02290b7048a0004863904328420f6c1b3802b01620164283853d21c24354035805b1f8a02e48518fa90552177a02dc58927e213c202cc045048a01cc3b493c106ce00ac4ec8e5b27c241fc66190eb0002431c0838a6904e613a4285862b18fa347c1268cb880030164797805b21e200049f3908e8003428c048800100b643c44c090eb00b23cbc2a181b10bee172c315904303ee41fca4590b7053a31b20d8c05b21e2016479780cd859a0a9202dc0cd20fe0164797805b21c215048758507012243543a980010362259c9888fbf26b6410c7e29075211e09148be90a314663ea20d8c0cd20fe438404890d52f46428a066c05b00b23cbc00080cd21fe17ac4928db9072e52cc91780ad02e5033602d80591e5e1504158409180b23cbc280853700b643c202cc05921e2081c821809121aa01fc96240918002016487881d520fe522c85b8e5b00a6081c8218e23211e0a8c02f82410256260487581c7048604e472c8e5d096e146415e8fc500ee45f40048fa901620304017809110a62664a73886710ca17e42fd887512024ef41d283a9074e06c43c782330bd252b42ad80cd019e119416e8440857b075483f805921e2396c0008053040e410c711908f130243ac28c948b216e0a8c0e390a30e065354461420780020164878898121d6075483f948b216e071c042817b03da081c86a862b0b96186484782c115ce0aee15a90a2840f000402c90f11302075483f948b21d642dc29a8f99103e43fa0eac05921e2075486a87b905190756157800100b243c44c090eb0a32018401981d5208606f4047886710ca4afc9888fbf0eb243ecb6190a283ab41d4847824500020164878898121d614640ea855b0066014c09592dd00fa42dc015897b0162219c4348875125a43841038fc50b121692103c24522fa428ca468fa883ab0a34000805921e22604875805328c2435449290ff03aa42dc39e84e321c2139c2e08507058a4b74821862b0b96081c157c2ab2145081e0de80611b7a320c432886b2622251c278859f0cb1075639a803312f60ddc15794be80b30164164805b0eee0214000854d040e178ca56907e80b3016484782c921aa016c283800109aa4384103907f03aa0af403c807d216e3f14821935b1222399a103c2c9105e435202cc2bb00b20214000820720fe0e3c17dd55f1bb9081e103886d12da0a9c3aa805b0a0e533215dc001124a43fc40d90eb0bc652b41524207840e0a9683a907e840f0164153805b0a0e00043a5838f21464f6c7d4820709a638c40d98090840f000449294ad054a43fa02cd0a300b6) (ReplayFast.packedGroup 6 0x1d4c86a853b21c243ac02d803b21f2157c3da907f057e4b643a4838a8077001c87880170e9e0c7a00bc05900060004863800721e21cac3bd89672622438450c8fa9002e14ec86a935b0049005e00090c700b2001c87880170e561dec8708a191f5225a493c896b11ae4afc851800321d6151c40d83bd21fe3fdc03e907f04a225541b780a9008641ec09680ab27ee313c245831507b6266c1ac4017800e43c400090c7007600fc0208fa91fee41fc15f94b3136a43fc87c80170f3d016603580591e5d01ae00390f10572428a02cc00721e2023c03590f900b2423c039809121f60a4c00390f11cb626d43a280472dee428c7d4826b25b2257c17e82b70eea42dc86a8383077636b474c83391f890166003805921e102468518293000e43c472d82b905420ab415b8f2f211e41fc85b804712be0a3a035c293000e43c400090c721460ae415082ad056e3cbc847907f216e005c7d48357097a3f1482590fa802f12cc87f8003000e43c472d8301051e43ec00b90d50a760ac200bd0e1000e43c4000878d218d000e88180031e5e0004863800721e200d400b927910fa43842b08fa9209e43e4035809121aa156cbc8872b019a43ec3a7877b12ce25b4480886d218a3f1403d80b9016241fc121856d009a0c1407890a31ffe25e47fb8269211d02c695f8001218e001c878872b04a21fac05890fe80d7001c878829300d5033600090c700063cbc01a801724f2001c87890e1209e1f2c87c4091a146001c87887530002431c0018f2f002e49e4bc885c105720ee487594270ea601844b3896d262221b466494a30bf206cc33a406b856626d483f4017a14625a44338001218e000c7978035000e43c439582b92832528487d8fc52992024486a40038002431c00390f10e56000c86a806b002e25a4048ce2521c1005e00090c70122005c8478073019a502c7fb803f00d6001c878872b24f24afc26788810b8243fc06790b703c612cc572882d20fd033e039800721e2396c980907f008e1d24b5e92d8819b005c847800321aa01ac851800721e21d4c00090c7057e41fc55190f9058642dc40e90ff28da02c693c92bf1c1a2484481855b0b820bac9d04091800e43c400b908f21d6024416189068123428c875805b00d6001c878800328524f94483406b800e43c4035808fa0fe0ab4851406b8526000c00b908f00e6001c8788001008e428c15b8575216e43ac25993e521ca172c2f985c70c5635da02dc00721e200048638043008a011c7d48ff720fe172471340038006005e00390f1002e016615090a2802f001c87887550002431c00b8fa914324382012c1131f89005e00390f10002431c08990e1214638847e2400b8eaa0004a1390c6800f001c84782a5004a016c00b8f2f0002431c39f8047223e435400590eb0a8a01ac7fb805903c612cc057878b21fe01bc3b188811f8a414c87d4059802e3cbc00590eb272a410c2a2802500b6001c02c908e80d7005c797800b21d64e548218545004a016c003908f2916016685b83dd07560164634400b802e3cbc88f90d51c8e0dbc6f182eb004a001c8478001218e4384035948b09663fdc87f803f11022414484890b262221dc445933d28ae3f140898fa90ac2033c0058645280501ae85b80171e5e438488f90d5004a001c84791030f9a43ec8518587053a1712012c02500b7005c7978007019a423a012c507004a41fc39f805b2efa435202dc00104ed016614e90a2802f001c8478001218e005c85b80590a1e149486a90eb214607dc83f873f1dc50166003908f00d600048638007211e01640478ff700b6017c721872f2d39023e00b90b7000e423ca4582a480b7001c847805b00d70a7c851405ba1f6016400b90b7000e423c02f802520fe522c7fb942310ca24040484059800e423c15280592086005c85b8007211e017c00090c7006a522c1658ff7036a428c14f808f10ce219493c89011102464487f90fb2be21f247d4856521f1016600b90b721d6001c847938521aa0164012907f0e7e0b2c851829f232243ec3b187c90f1643e443c90e080b3001c84782a5118621b445e9279000e423c00b90b70002431ca4582cb1fee220487f95f11f524f6c8514017800e423c02f8001218e00d472c8e5d0546009483f805b00b222f4461927910da2464506808f21d606cc0e081bb1fee410c09593850bca435487f933d238a1ccc36584cd278a154435785c3002d016e00086a1218d0166003908f0546017c00090c7006a1d5c012907f000e423c151805f0002431c01a805921aa01ac821938521d6381c87090ff00fa1bf4397827500b643e2048d191214501f600090c7099a0ef42af85611fee43e4bc98fa880d7001c84782a30002431c01a943d0dfe1d6c26690fb0f9243e42af90e080b3001c84782a300be00048638035264a001c84782a3277a0e9c1d28e0b062a254c821802520fe4cf48e285f900b243e43e483251d1e503202cc6cb00be000486380350482396472e872f2ee213342d686af0aa20164479886724ea2834305405b800e423c3e49439214501662a886cb2086090c00090c7096a396472e85ad09921abc47992750c160ef47fb805900a2214405880f900123f1202cc5af025229ea012c28d000f00048638007058e3cbc3508001218e001c1638f2f006a0b1485b90a3058241fc0128867257e))) (q (ReplayFast.packedGroup 6 0x1af404885f4858312e425d8884857f122cae042bd8efa153a15dc47101c64982159c3f107ee0fac58242b1a14e42bc28690a8855f5cd4a2e42a5840e3f5c06142a3829e081a14dc6d5052f06c411c428f9dd220fa146cf510546456213bc49324d109d6086834484e709cc13a8ac702962c9213ac141028e2eca139cb8d160e050c68e42698fce4d04349869f0afa52b200ac0152c99094e00a94c2849f005498d4249802a45f2123c015288d091600a95aa8487005485f4233802a4e4210bc0152535085600a8a84840f005453b41f7802a29e2004c015001107c600a931c83ab005477641c7802a3ffa0d8c0151ff506a600a8fe2834f0054745416f802a3f62096c0151b6104a600a8fb8824b00543de4101802a3d6a07cc0151eb102b600a8f3c812300547994069802a3ca202ac0150625010600a872280570054015402780d24efa011c055286900765888aef069e2bea00ac125003a005414980230e2e1f3c121870f0f16141c3e6906b0252426484f90a10a8614f484a816f212d008e011812d0159008e5378245002a090c41e801d0f9e009c12380410046101c200840b134a03e44d44041860e02441758100804700541498041048a090c41e87170e1e1e2c29e85430a0e00743e687cf222645fc8bc918122ea008c0b7c58703a903e69188100804f0054013816f01f2576a0b7ca73048a00541218027107a007408084690f9e5c62092c015048a090c9874027802a04b40138124825b0074252938c82573a5c34f8994824b0494094c015048a090c835908305323c72093c2190436110c3488238824b005414987170e1e091412180a90f164c3a07cc01506a60c1a068c2ab1e8902c614f8f38803b02c400e80ad802a009e1838353069a29bc516401d802a0a4c38b870f048a091c121801d01a2009c056842b08520e347558a0b28a60f141c2878b0a8a14f41e1862a81a3007400a82930e2e1c3c12282470e42090c01380ad08560e4c1c68eab1416514c34e909d0f1646842a28811232d02b600e8015048a090c0ee9452804f3d1c00a4023802a09141219117229e0a5c8bb401da01a0054122824328a63d1c505915922420a4c38b870f003a009c3c593cb0a0e151429e918b232e463c89d806d0ec224149888fbf09ea4ec482d85f92342075c9f14015940202b400a8a25004602461838a73069e28fa011c023002a280404880f90dba02b485289b1092a1b6c9d680d108de26f454086532136296c33b88432bf61f34212964881a3091412180598f122822011cabd2b02024200ac0912b02091c048824313ae1c74387801d004600543d78a6f01ca04aa00ac1251402024402c909f03f642640688015025a06a410b926281a3016484f824320d602441018fa302de00e4127856301a10056387801501ca1e2427190950abe2a6202cc2470122090c500812513ae02b40fd871d0e1e007401387210492016435f86bd0f5e0c1c0b78217042a498caf18493034e06a409382cf022641dc4d3812883531f4441a87d682df090c7cf4059824a2804048958100b204b6123824313ae1c74387801d004629bc09687d70222046c07287ae825b5924123824313ae02b438e870f002a0074011812d084a11bc81c89ff106a5772096c243048a0b540558717003a0924247816f07c2202c33b8503025905be53781fb0e2e005400e8027004606a408892b3023603947168615025b17fc5404059824a280404880ad048a00740138249024e0b3c183906d00b2269c24783d707b2202c0d440599bfa0162095c111023504a612290851f8240f418d89da824f0074011811d14de0442092ca01003a008c53781112d2d03364278e78815b0404175830708d25c648528a212719024605889d314e60334056845f024a049c4de8ab10d5a2a9c048412788be0c1c175834f14de28744d086ad0caa10242b586c7146d02b60568125933e29ca056ca73024a0334500963713a60f8c05689e908be0914123849d11ee48dc7e98aa514761b3c11680f32a9d02b622f841d07c61c3c00a87210d5a127447c88ff113624dc915974502721fcc3fc8ab70b66197c4f585f312fe4fac271817b015a079a092ca0101f31c5c39084950db65e94921880d14aa20fa067c6b50ce9033606780cd14e5033e23a938c819b11e45378a3e8163547c08040918caa4bba047c5a125e10206aeb808122de0a647c5408185660a6c7a1407d88de27fa039c9a311fd01ae06582f91bad017649f937b22220a9c8a3405b8d6a199c37840598e1e005400e872100461fc47a08e76808711b48234041848a090c5248f3b094d00ee6f380510be50096aaa95b31075005e3ea87910fad002e330937e800f0b5c02382d28007048c031884c8003001c8788001218e000c28f90e08007002c8478059002e3cbc00090c7006a00944b6886d29423f1403c8003000e152c2a787750075009601290f900b2001c8788001218e506418f4025804a43ac005908f00b2001c8788001218e506487d876f002e3cbc01a872b0ef61d4c86a808121c25e5c487886f0077023402e92930c3a410a012c0070002005c00186310a9d002e00b8f2f00be0004863803500b2223400390f100b2002a00bd0e12146005c847800721e21d5402c8001218e286471080251f51005e85180590006001c8788001218e396c03980170e9a) (q (ReplayFast.packedGroup 6 0x49e0ca95ed2be6049c22584430212128cb52820686271af42d985ae800b0c7c0028abe860f116c3f583070939001600289d507760c4a2e4c6d70b6612540808e8f047a59e423ac62f0cba53221ddc6a90d5619ec54d8ab3077629d42e38ca514ea2aa436b84b7097226fc23a8a6710164d1cac387b1148211e46fe8a570e3e23dc91b928325e6166ca5489ec88eb11dc23a871f093a295c22e8e6d144511d647b923725ea11d44f64313862600122e3c3e307e20ff42048a6714ae52744df4313862629d425a84b70b8e27b4364853d09e2393c7228e4907e20ff4204853314ce295c4df92a7091e5c3a2e3c31314ea5e944df84090b8a13c2189c4b70b8614f418989ec8b8b1b1c55445c3908e39822d7c65d0be100160028ab88b2b125440593968aeb202cac3453d897612e40fa86c91f5912ce2dd819f02aa49021e0c13920f90c4e9d688472772187c31191fe800b275429e8313063e0f046f6815f18ee4a7c10e95cd088a110c06e80d30a86001454d86ab157d001618f8abf13da1b142fc8a750966299c2ba819703ca044c0024197831a065c10340059446295c053926b000a0934501457587c613c22a1d2250a8e06a411a43c1862614f41e0854302b6053c2b189ec8acb151c8a645638a8e215a2a1cab3063e2afc4f68a9b0a86037406985368a8712dc25c821b0432049c348844302f648f40798aa90b3e27d21e0c53d0626133c2b286cd03ea12d425b8563144611c40718219156604e40ad85430781159635486ab1519158e29e84cf0d9a158c4ab86e48ac71b340fa84bb097223bc2b184b5096e39147248e4f1ba252b42998e352dc60bd472a4563896a12dc06e85439c8a3924727853309c114f6189831f0d7e32940729249043e56ecb3a844508862afc29e8542872b087c2218547046a45540c883950351151e08481050055150e12789ec8a7b1b1409c85f9096a12dc0fa8ab3078239147248e4f096614cc48b81e11bbe299a259c4bb096e12ca1e0c4b5097612e435483c08a6f06a49d64313862626fa29ac501091a1af411a923d033a1a6c10382a50991140608495ea89e312ec25c86e509e2255c21a843311dd0c4e189817f070627b2278c4bb097215ac21d843d1f590eee35584f08627133c25b84bb0d8a182493a895b0dca1aac18989d507762acc4f68a9b08eb0e4442b43bb896e12ec3628609128a225c45681f5077608ac21e838d0d4e2754115847514ea507c09c81cb09eb0f8c4e244cf863e2afa264c09127dd12f63e19652872b1a6c1524391821212f2189c313063e12ec25b8abf13da1b1487e8957127618241c1c17b27590c9613883b686270c7c25d84b903ea1b340bf8313128a49d4456822b087a23cc3548abe863f133c1ca85c107220c7c192838313a214f429a43838a6e140426783950b820e4418f92eb267e1ec43fe84c9070613d429ed55d0ce913d626792eb0f62140429b933f0ffa132419289cc87070c9427a83828a6f0c9427a8395063e18c429a863523c2272229ac32509ea0e448f089d0864b0c941c88ab8864b14d429b86cd072a1ac426784b5097612dc99f87fd0c0e24f44998325137e1744adb814b14ad14de31b83948a6b0e5418f853513ba18dc29b4535872a140426786350a6a14de2678df301e60e5425b850109725dd40bd89f50d6212d425d933f0ffa183449e89330ba2050c0a589ad2b6e293229ad2eb267e1ec43fe84c913c5140618f8a83099e4edc35b8aa90b3a2a6a1cac39514ea2acc26ac6b5276d132625d84b709721b2c2ca95ef0c0d0e4626484cf0a6a0e4426486630a021354264865b0a6d1406264865b0a0214de4f384c90cb6198c4d984cf096e4cfc42492f90c3e186c531817d207d14061c885010d6613243318631096a12ec2e88939114226fc2678391129e54545114535aeea187c99f45018da213d48668a9a89eb212426744f1a4e22a6a26ac143137d133e1ca8a7489930e542648a748997155402044c990921be21c6c4bb096e0e32183c8f5060d0e56ac98395153512f608280912b7512ce0c38e7502f21822253c4fd09fe1c1c00784e28883138c2f643c3908a13f4a8b83c2872b0e549a843bd8c4e1dc41d14395888219a442283950ab60ef2252c59d21950ef618f83bc88830c7c1ca83cdaafe19d21e1c7bf00510e5632d86630c6256041ca43c1a87617421dec4b5096e435c1dc90c887771b3418981792e810ee6b3284e0872b27545598395137d0eae33093508753135cb00431fa6a218c4333866d07220c7c4df43a78fd6174a18fc31f15660e5625a84bb0d62050cbd79484872710bca7b4391ab0227521c7c3610822386a1c6c2c1127a182218fca75063e4edc35c89d4863f4cfc3fe88490da60c7c25a84bb096e27b4bba93b70ff61be40bd86a7156618c4330866d157226fc3068143127a24cc2e8438b8daa1ae437b43858dd601021c1d1e113990c7e18f935086ef02a40f34359815207aa1abd4f111e10ce609c81e6863f19b418f89be8667151408e431f8cc20c7c55c86310d9a0c4c4a288ad2e820c9435393b714e90c963668313128a22b40fa82c1087a314218fc661063e1b3c3668aa0863f24f43188ab9062712ec25b817f0c110c1e2ea867d0bad0c0e3b88e5686030ebc4b242f984b21e1416c42d38fda0102167c65516350b2632a9730858f) (ReplayFast.packedGroup 6 0x241e3568bac920b1ab43548ba6877b0ef442b40ed89b603b42bd48f5a9360c32479cd531742589c68643bd832a1b641de937c91e3187c9d648ef8f0a1f4246cd5fb084a0acc85c48c7972e293c68548bf88f258ea45bc8b7117e1434bb248bfa19e149c79148b7a176430428d8f2085635da402482b0916b1074726409385be024a458c47b2c7522867ab915d053e45e244bc7890fae20c43e8488d81fa579a440c30f061a0144792487d8d925ad23cbc2b3084a42aa060c79701821562159c881056621f2440c2b31101222612a9230910310241fe8b0290ff412c41a487d9622100c67f487ba6c6345a43ccef3061121de24a87a50f5608cc12988758f963a3a437c3f718cd21ae2038351094121a61b68713279d21364268e1490b71a4ca0a48538b3e5ada189d60126b20c4a428c40f29012136aab914090731e2475e431188a20c4241ac36107c1191e32386e8905b1364bb1482b8d2a030a3f3c5b90fcd026e20e825501365742410d63b1a6120764b1884f2c751ef60cc87bc81d30364074481b8332189c03a81e68ff719543248b328ff31aa43558c288fef199495547df87ea54b23dec18f00551ee627d85488f6b063c0a781e88f671b1c2cf958a8f4319246b440d181a244423cfc1a713f91e4600d800f02e91e3e59c8d99167d1e3632687eb10550c1e1fd864f028e0c1a2e1cb390b851dee3248ccc85ef231c22d847905ba0bdcb3640e981d200aa25bc5b7096d1dd63f581471c5516fe3f081330b7d1d6e59c8673232d0e063f5814707011d5e24595908ea70d7c1f5926c879f0f3c3f1953e8ea3118c10746f38cd21bca3a7c4c70ad102963c280a52c351d36238968c8e57211cae346038d92180a393c6c71ac51c8e2349570800b04dc0154003800a000a09dc00502750036002800c8e4300144264705800a1c1238ec00510a11c5e1b1802a859b0b343eb470f85be12440fe86db2b0e1f0c982845724d21f8c1e7880c8e0711f4ae947019c7e516475e46ff8d8e2f0237ec6c71b291bae1af952c8d431fd4874469d8d8e2cd2347c4d30cee5ce232cceb72139194e1f996ba8c5b1ab45e4461587de3a8a301c6c7186517fe32a8db285174594145912c8537123414d80b926e9177e45288a710e62394b3945dd804a174e13883ed0b8f0d448a545c5a71e4bd22e1c67321d914f617790808a631adc62542c988120b22278c4090ad5133e423966a897711ec1a78b1f25e512e613294f9007512de0ab8994896b2384466847706a209c49aa438d840e5a2a160c4d72bed0ade35d81f709b644c2002c4b9096e001426782b7058218c431e8651071a174c3168a7f154212d407989230b3e042405495f709a62a4225ac857056d0e3615b84952bda0b042ee84ce86731dc430a42c1856e0b0400284cf0d5a07cc25d84b906723eb4372843d086a255c53a8aa90ad617fc2e38ab88673171426743038466172215bc2b713d90b0615b89ed0582133c6ec830305824eb40bd8dd9000a133c35681f31572170c362838c8583133c4df8655099e171400284cf0d5a07cc25d84b90b863eb215bc005099e1ab4160853d0672177c00284cf0d5a0b0429e84350d921b944ac889b041a04e421e96dd02f6257448e84b5096e13c497783e3036e26fc1ac8a830c0602140538531056e280a301c005099e1ab4160853d086a1b243728959113610f41078db3018a3ec22efc005099e1ab4160853d086a1b2437289591136083c062843d1b6603cc5598c6f137e177c977860314460d4c5018635814e0462301c005099e1ab4160853d086a1b2437289591136083409c8ab30c06295c49984bb096a173c3f485df09e20f8c1cf8c6f137e11b412a94e514060fb453345df800a133c35682c10a7a0ce62e18a7485830b042ef84ce858318c426786c9000a1ab4160843d086a195432889bf150618d4115822d02f62aa49798a410152194c4ac889b06720832329c4cf0d92001435684b50dce26ec2c68a9b09a61f0c7614635899e1b2400286ad114a48dc44d8957041e083406281392c5e18d2160c4cf0c7a00140f984cf0d5a1b243298ab90b660b044ac86310ca22a0c4ca86348ca700140f984cf0d921ab425c84bb0d1e228409c960714ae05942ee4635953626ec554462d899e195431e89b68c4702a47e143598cd60d6230cc7830fad185694985050c1b01ec8924603800a12ec1d345ff8d9612ec25b84b9250624ec304817b224a181c07987fd1d22166a2fec45f030e1b346e445fb8b723b9a23ace8f0b661b6c89284750c510c7e0a0840324a5001618f8005157d17de42392f88bd711c40718220814b0294981809b0055179636c81010479001600289d482c716cc26989950a92058c0a984fb005607dc2ab92fa817b116cbbb4005800a02f42ef40eb81b603ac01545df8c922aca05ec005017a0c0e31e8ab8817b177431885df1c2a135c1818199031e00ac2d986bd03f61b5c35280bd2b99177e3288a82860738540af86d7273e54c418181e687531af40d1810101220ea22eec655137d175e27d8090849f125412745d38c7a174a2eac0a9023d150e10e95cd088a110c06e80d30a850e56add80e50d7e59d40a783948ba7192455645cb82ba4544acf8207033202540f34127824e57cc0ad814f0a8d16be36c85b30d7a07ec11b9155283a04021ddc4712a55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6cc535421588da08521d4c47908f62fca039c8211b0e20841d480730b4235c2410c0730b460ea42cf8d74875320846c38821075227dc6178b3119e211ec36392f3246e23dc4ab871f13a6192c6c49465110234ac4288cc49417102407e834f1dfd27d607e8db2904301cc4fb83a90b3e27d4504847b0d921aac67b86550dca5b74bad896302f6352c427848f1016277441048bf8b3e1aac32a847b0d921b94b6e895912c6226c42788bf178528262cf8c3493eb2804039488188be2efa1d4c9f51b0e27d44fb86c71662282c50484b3275a220442b90ad020a0ea4b5384f094132824505c47919e12826b798bbf0d8e281e22f84f18caa13c2501c6ad08be15aa4fac6d913ea12549d688572892067c10385470146047a4fac07313ee28042cf8bc30b3e27d423c8cf693eb1aac2cf962d0812280c6e08d3113ea332a501c59f2496364a500c59f166d23661f788d893f33084bad8d408bff03f42ff49f780e627dc6af43298652163419349f78b3e35924fac9bf1379278e0518100934f1ab43558b80917f117c91581b7143521460718e8c8457258c42788be80e7278c03986c908f621444a996b70dce03cc4ab8963246e213c115817b1602325c23d871f08f61b5c6728cdf268e202c247883513925204999845d08be326c5c380e3023121464f1807313ea2cc423d88512de65a9c4d3834f1392331422d80e31d1a34aa4fac6ab10a3278c039847b0d921b9c4ab9237045605ec4b1884f2d6e03f44fa89dd13ee202c24788219042214464449f78d921b9c4ab9237192e5adc07e8d4a93eb278c03996b7134b03f459b407380e62fec4f1807315ba11e44fa89a517e127d623c89f506a20b224fac6d717ba272422d845f18162d6c12a80e3061a275c3d587a5089a08cc4f9c8430f9620fa4f6c84f13a527ae17082e30ab1278e4f18cea93d31b24b6486e712ae48dc59089e7a5ea3502445cb1925ea34f2006c88b0019278eb64807313b21b9c4ab923718424bcc6b249db969e36d45ff49d98d8e1b2460d493f890224fa4d1c6ab0d522cb2463cdd71b6a327a329ccab173101ce0398cf100e6194c4638cc5069e268a4d4c34f23bd231e03986531662220423c89a90d8e231c5dc49a9ade611e43738963109e277438f89bf1a56276c64249a588ba2722039c9d90ca601cc5808cf70d561b1c4dd895712c64a0c42789a9019b326c672845d26f101ce4ec865300e6278c0668ccb069e2692066c0cd096642b24f1cb370d561b1c4dd8963109e274c57c49d98ca6220403948c788be2722039c073118e33dc35586c71376256444d8b8713a3375c64d48c7adbe11e44e488c6819b11e435586c7019a26ea463c4792dbe1aac4e886c725e20d3c57c4073918e33dc59b80731785272632a84092ea901ce22f80732625231e35586c71376255c94189a912c6213c4ac889b118e2c045c38db5137e272452789bd19a9231e35586c71376255c94189a912c6213c46389d893bb0d4473148c788f21c7c4df840910d6127422f88c716d6276e43b932293b31aac36389bb12ae4a0c4d48963109e21dc23c89bf2c7621ac463932315d5274e23c89d293ab2bb46eb8ac493a70d3ca7940cd819a258a4e8cacb295e2bca4e6c45d2eed2726527948519c5236622f96248ca735943298d5e8dc712cc46c46538ca65b2459086c70caa1b8c4ab9283135212cc3cb46539aca357c6758b210ca6195436396c90dc627164ac889b175a375c65946539642195459096c90d8e1b8c4ab89592506226c4d48653175a36d468b4653937e26f432949bf81be035448b49bd88da21dc4d8830f04c2098c17082e3060526a636c934706e61ec44d44653964225846b496c9175a21dc4fc8d41018a4c8c63a84290ca526de080823893671174a264881a75a067c36c84952892081c238821910ee22024d8c877061926b6034925a8b5f1af436c85af01ba4552259c6d9096626b406e80d30a8e040411b49ad8db212cc0b385650202151c41549a981e6265a0b3c46f02ce08624d3c6ab134526961648b3693470b24598482ba47a1134415915493435b7c4a6937692ab54d41074475a15a15aa15ac1a5101611d2146c28d230a459414f8f5c851b0a3415a89548c57313ca1983c70c551d7e02484e686031d7c18049838f76260a4cfc7bb0081266e7c19061036a40aa4ccc7ad2c85265e3639526930f1e140204985901e485a4c1c48904a50c16182896690d31b5c418862e84af004c12b886892f7114409b8f2492f31b5c9a349778d2618ba2dcc5b9086d25ce83882d692e329f492d45ef809201142f7496d80e201d4a98496ba68a189a29cc5390a765c82041c4fb010525a63e682d692cf0b54bc092a2914358cc187429d91425c3415a829c835f06bc7838f1f038a3c9a0ffc1ff256925963558b30853b0a7479f495da04a3de40da905e92ab0a747a24309861e1d1418440e9805603a406149538d5633c24a6c4631759148e29785231ec1251e2a880fd13ed24fe07e887c92731b5cae3492d82ca55a2495c2e30f3524962368a309247101c2b547a790621e9a416c7ef105924862d9862500fe4e7248ec6851fc9246623b847919c1245e08093ac922b19245e3491387e22e7a3d3c7a7046524463288bb6921f1b1c2a8859f0b2d2436324856a8aeb1b5c2ba490b8ca23562484c6511845) (ReplayFast.packedGroup 6 0x39ec170848f06c207f4937826304c2069c0d88e8f10fe449227ad233078b13d40b484f500e60f1450b86ab0c7e1b1437289591136255c91b883301e6043470889da878b13d416f84690f86211cab8974f16ca0f1227ac0730aba1c8c4d586a1091e13d24d5d5950806344a391c55d13561c8c2de4a9585c6069a391c3e30e4526ae0398a9513551576039855d2b2a35ac350c63f0dba5a6c43d86730d412b0e3558a3f98420714675471bad5a03f46b1455d80e61c6c54a871b147e16f2105c1f30b5a31bc10581430ab916f635586c50c7e1b944ac889b1a2e16f45d64a95947e285e5d48d130caa2a0c50b4a3f908e234238dc9ab0d561b1431f86e512b2226c51f871b0c7e25aa51fc6ab0d8a18fc372895b112a07145598a3f0b3e2a5251fc6ab038a28fa54accdb02822e0a51fc63f147e2e1a4d5c9ab0c062a024d5c95712b248dc44d89ab181216f45ac49ab8d5626ac2cf8a9493571b24355865513564bcc54acbc11b6a34ba32cc76b0cb1073e17281ce90e30d84207825507322a544384abf81c611c4a2082190a0205547928e7a957b038c207825524b629f417081c7012e0a04ab54abb8d8a2ae623c84f0956f1144223839c956b32bc46c8b768ba31ff4399455d8ba210d42ae460b83021ffc3054ab38c7e5912451cc1f114634fa4d5ccdd13562e1248dc23712360452557c10d1547541ca494009891a48f411c810500122a6e022811e9507167c6b14a7f8132046252ac95915362a0a38dc59f14a90716240949480e707140398b3084431aa42b541bf85ca111c35e8221059e042c048407380e61c340e281bf15461c6c03986d7155e1024ac38801100e0aec4df8a7e955f11dc23d8c1094ff127447b92371a92325c61741bf94fe07146af41b788be1ab4364847b037e1b942b581b72db9222e23d845d0c291c6e039870d00e60714b79857511161c6c7f38c268e371b2438d488b94fe07144b1884f1566258c4278957246e29fc0e286c9155e222a559cc1916a6293c6084aaf91025192556cd030b7a2e6a554cb531b6a300a531c6c714c626ea553c3ef2c1907160e286d913ca01ca500c0ab0231194e055811e838b07143298adc90b34b8442c83448ca701cc2ba872b0d9207143298a010d561b9c550cb2112c6213c3cbcaf908ba5ddc58b465380e61b5cac3880710021f0c2ba872b09260b7c0948ed1111210943cb41cf89164cea05ac0b5039d07160e286531541279e23882df01c60c224ebc2df13ad194e4f38aa3038a194c0398963109e1b5cac38801100e0aec511cc170812589422e8bf093cf29fc0e28c2082d3122c0fd847105be038c930830925aa04a4092929082af05a40ab88bf820e042c01547b7891607ec23882df01c6583a0e2c1c50d921aac03985750e361f0c23d86c90d56255c91b92f5045a03cc75c84f108ba32c20e2c6c914fe01cc2ba81c512ae48dc4f342bb82520aea0e2c6c90d560712167c48b068a57fc1428090838b1b944dd82ce837f117c0e28a23143622640df92ac838b48ac22f8a23038a286a329caa314fe1edc32988bf15432a044bec6c7186922fe4ac8aaf11362a82329c6c90f6e2a8c53f88bf12ae256491b889b0caa4bd4329840915511ede5568aa314fe1e5e03982df05d60c5436b84930f86561c38a8343100e3b1c1498aa70566424c859835511a625f43db859f0f2d22fe36486ab0dca26ec37388bf059d2ab60398aa314fe10a421283e3154e2ab45578ab1946230d2557c95912c6226c4278be52dbe58945a68dd717c52ab61f1865515531b24355975b0dca25644b1889b109e5c143294aa785be38ec44487a5154b1b5c1199586954715d40394aa188122f9254ec45d168d2a6e4ab8959246e226c97a8db51bae327254ccdb51523375c6544a8391362a0a546c2c50fa92a166db8c0a950736d46eb8be095031aac38d4a7f80e61cae36b872a94cf211c5334a798ca21b8253ac17d07ee499a533c6d7195a260c244896104723d8c25784b1033e513c53a854694af028416a4a4987e60c92039ca4919e201cc524884714ae29e4243966b14ce12bc5988bbf0d8e119c6db8d2a94f329246c38c2f090203f46d98655166129de66c8db5170129d6050825f14e71e1416a4a678db2121c595865514e5295eaca96f2949301cc524859f0d56299c52b84870db229ca52bcb37186a19542fb8a5694e7211c512883e94df19543248af494d719545614a69a69a0862533c655166d249e36389271375298e4ab9283132d29863558a579a965d6c59b4a55980a2d542de8ad8949329248714a4d8f563aa2524c84700e52906328865515ad28fe5808a1719bd275637489591136375c4ea8a1719211dbe3b791329477426486f831d211128de050811892d72b746058a1716b518964b586249467100cb734a318d8e26ea516c6550ca219245924a25adae43b24e0c64915fd26fe22e8cc4836f06dc4e049b1937e26c2074cf2501d1095e0078256870310241c044b587da12d22fec47f0bf90e36009838c94471ab4b0149bb8d5626ea510c03f280118ae31593889307211c4c149978b3e265a477c7ab11dd0c7e231831e862311b41884a1d8c66501a4a6c45b1299286616f8a8e8e67122cabb44d18e661342190c3e50641283e18a8efc8ae311742b84a0d88f637220e8c1d119e527de1fb91289043)) (q (ReplayFast.packedGroup 6 0x7147088a7704d703cc42387c304d50f1623f87ff18f10e661fd845b09310e0e44a838303950dae91c89b2859348dc9798d9485770504a7142b1ad06529214ec34d29ad09ae38a899114bd06c6a8684b1088e0f241a1412d8a0214d4082812d0992024422280dd040e06c4aa6425788e2038c55f8167043237fc0aa86910a8e246a105c3ef076d0336362941680ab103ca2e400984160a7435580730012015412b86db04d61b1431f86e512ae258c941884f13a6102425083530562279406642b18db64eb44f281a1033a215c67b8c55040e03cc329890f09d633b2135c45d0d5627946ca8cfb0d8e2ae212bc45d0d56095c362863f0dca255c4ac8963246e213cba089d3144630d45fd848f0aa2167c27882c9087610f41a9888517ba16b43e1827b2bc230e41a181570d7a51aa12bc45d0d56180c278847b18750156004820b053a01cc57b805519a2095c36d89e51935095e35586c50dca11e44ac840909e211d46658435086637f42a896c7110901563558cd10d8a1b944ab92372e822fc2004c055041601cc004816b88e2038c1e240098db611c407180090431015602a829d0d56082c039863f0d8a1b944ab92372e8211c40fd816b04ae2fea0b5c63f0d8a1b944ab92372e82258c42789591266238423c89dd0e3e13c42178bdd181605aca7b8c1682d711c4207816a80ab082c238829d00e6038c13593ad10ae086454d805484d71aac23881fb056233ec12bc2df0926275c4f381690e46024c3e1955306861c5412b826b2cb20f3c13f810700560dac15d42b18caa30ec4468d948417082c14e96df0d5601cc1cc87010d8a18fc372895b12c6225442e884f26f221c443f8409170e2e7c087c6db2b0e1ff419c88252d46215c9d687770e52043c0bd83d5079606c40e690850562113a43fc29d041601cc1cc870110e25b7c355863f0d8a1b944b1884f26f2231c43f493f8b3e332a463c6ab0d8a1b944ac889b1bae32c4451c6db2b0e1f0c086827507aa449243fc6ab0c7e1b14372895911362742438d6df0d562aea380c6db1b2a1b1c4dd895912c6226c427887119f604348928701156a1f0cac383452bc24a92438d6df0d562ae21ccc20b053a1aac03983990d8a18fc372895712b248dc44d974116b61c0e6eb8bf0872711dc1c9977689eb11e438f420b80e60a7427a820b0aba1aac362863f0dca255c91b974116b61c8c542420b8d5601cc14e84f50d8a18fc3728963109e2564499889b12ae1c0c4388b87041636d45278cf919be056467248718d561b1431f86e512c6213c4ab88e108f21c7c4388bc3172e15442788435085e10cc7d694f70b5a2e7c0ac8bc690e31aac3628a068e071aac362863f0dca255c91b974116b62fec204845f08f215aa27ac3990d56157437e84f5140e2f2227ac47919f50e6661d81b717910b3e0c0870282d709541b08871073205ac61c429d853a01cc16784f51ad618fc43f86dd1aca37f42cf867321b121fe35586c50c7e271437244f5859e5eb427a470f866e1c6a27ac2cf09ea01cc423863f246606ac387859f20c206040bf8c1689eb0b3c14e84f48b871b742e144f580e6565427a47019bae2f2227ad2330c0636544dd895712b248dc44d84f525ea353a27acb591bae2fba167c07309ea56541678d6b0d561b1431f86e512ae4a0c6b2885701e6265c3d893ad13723a3c9a2859f147633aa167c70109ea56546b2859f184227a42a8863f0d8a30840fa86ab292a10f47d685ad0dca255c91b8e1101e628fc6b487c30d7a0b3ca3587148e0313d4aca80731ad513d614e807309ea21fc355807311461b1431f86e512ae2564941889b10ae03cc36d8cad0f62265c38048a390ae03cc36d8cad1b2a1ec453144f5853a01cc27a887f8d5635ac362863f0dca256444d88c7175913d614e807309e916f6155914289eb13d435586c50c7e1b942de8a55173e5d6c5ad470f94c230d22dec8470d561b1431f86e512b2226c4ab893b246e16f43e189fd0ffa1c042cf896b02fe384430780f30b260d141ea90668e031aac54c8bc28b7b1aac31f85bd0b3e25ac0e289d5170d16f63558c35038a33da27ac6030d562a044ac889b15322f220acc26302b10f169d688572cc2015410c429d878a13d4a8f85bd00e61aac6b586c50c7e1b944ad889508da1c3c4b08d41030235942cf829d04aa4eb445183e3039a072c43f808502724ee497e87012af63acc3b5876525ae0e82451d35305a121fe236870f0db612540e681cb010a04e43808deb0f9e1f3473892bd1d1d0a766a0842918ea0fcc0e68085053916f603985bd0e47124c89f82df08da1c54aa98107002a01a46218eda8b7b1aac51f85bc8e3755ec74746a18b3e24fa27ac3c500e6547c27a871b0d561a8431f89f88e3713d42de86a181c611c49d6969b2cc229a22dec6ab1506228a2aec7c3112513d62de8a16878b0f1427a924d05be554c00a44f5878a01cc27a855d0d421aac55f8a3e8d431aac67480e3157e3a3460f8b1d0e35157627a83c500e635ac355863f0d8a1b944ac893312ae0d842368ac30d42098c1cd839902b21fa409c855d2bb22e9a131c25504c51a86355863f0d8a1b944ac8957081e098c0ac8bad0abb24cc44d820b1ad105662368e7b05c2123c1b081fd24de05641d087ed0fde3abc0d387bf1d1d05660b681590362151c892426388da) (q (ReplayFast.packedGroup 6 0x57c52f4b1d9d120d0a58dc447155d2c6642389ae8487090c0a981f69627211c3e1974f092612c49a484472aa64f1c1a14b07ab9a087406e8197088e054c51741dd813e077400245afa24253bc93594ed233a59eca2f4391872216ba14bc48d052d132e2bd92d309b2132a57bc52315ed2c0e2a597291fa92bfe19b968e8a472bfc291887095ff1474294852b1ec92bee8738f2b03863fc203bc077259a027228bcf7b2dca145c7b64af7ae923de257ac05309c52bbe008800f1d7d028e0088dd48133028c04c802a95db596c8e34ae581be3a5256cc44d05c6094a3b5c76b00812b2eb309364955306cc5544ac793d61a92562c0950cca1ee24bdc1e903ca02a43374235861a0c3c130844d05c206a411c82350d3204240a8897a850701046d4828283ab06a43498691047208dc22581090a8e075409b4ac38d22571a560c4d327e92afe0f280a72b190d9e08395fe82a70d9c0a9954c95771e242a78ddd05b10e4e0c0839295730d4c1a78c5285ef07dc17b4ab5815219ac0f746418c82542a219c5570b910e4e0a086451df61ffc365843307262242556c19d03ed2aa6322878e953311dc30a4a8589b615e2541c66b09a657da17bc57b0afa136c2ab802a8413226cba382090d020bda540c507011529462048a5094ef18e4bbd4a699c2e0b840a84179a94e05e475a434788a20d941a34a63820a029c0a881e486d70dac9794a4b84661fda2b2c2df149503a607185470aca06440744a6182b6086a52fc19703c929563ff83f5030e529c939832486570d441954a4ba926292c248810d0316064455780690c6928fe1f2837e8edf09ec9818a19082e1dba195c32b2a420c9251dc09500551dbe08581072b4a00aa04dc2df0135058624792d129021dbc421415182a2058401543ada46e0eb24dbc17b27ad26b61a889b68137026c4d64a23882e58f250bc09503d5281e50396472a6125c612a841d12e1281e32f944a93d3054401545fd87e217f231bc5ad0c6e0e9a006c00d0299279e08f974301720442478d5c911e24d424edc353136f101c24d489f8d96572a3a7c44728ed106635785510b3a1d3a0d8c483108e1f0c0d889fc88271b644db4305860a547c1828b4328562cc4209933713b6560499b8419113e2b424edd44f2a21227e9db8b0f162e1ad43a98b3c8827212c51493370826120c94684af08b22c0457c8aeb161e2b4416e834d113d0c165a1942b0609251e4a383ed2571251e57083f916050c161828b30912f11e41a88896860b0c145904839891e369c420816f100620243dd89870fad0c165a189e9060a20e45808add15d621149dc8351080e4eb49ee9092912f0fb424c4839aa8211ec5808ad115d6101c22f83510932276c47b4597834e369a182c8450da60c14aa08ad11602279c11186d316022cdc2a892f30d9e03f445288a91136217c41c8b290b3a49544a385970f6213ac47787d316821e941194839aa822b44055805b02322cf4b138b0f24b620e41708dce860b2b7424a93b925fa50149d6935128921ad430f8675112e194c055878902de0c124f3c0c513ce246a4f4cb43285627a2252c4eb09491db63b684fc843f5b8c96f87d682ab11bc7288155040e087a4fcc8f707e226ca4f4cb4313d22c8457c8b01166211e41a788452b024bf442b8ad10f6203cc76c8dd693d32d0c598958115f22c0456e8ad11bae279e44c89dba46e4bcc59b489f849a032c44f8dd684af12cc12b49d7a5e603f4455857093ab11e41f2835f158226ca4e8c89b12352716a4c8dd6935718dcb204991834e210a4b5c3e50bf9246e359971a911b01a408c4871a3aa481c2928f7a90c74acc1d196c08edb441c3b692a706891c3e536840126cd11d658983f11635113e1f783512c522922219c3e905770aec6da43f78ffe060431f86c5244e10ec47b83938cfa218a087c433021e0024039839307ee36346a4844f092a1b6c0b593ad10ae26e4a248e9b2cc240e4174c70f05d1113e0c0863f089e19f41e296ca87ef56541c9c10f001201cc43883f708ea5bcc0668963109e255c47083931abd11d6004810f1a910fde6a38bbd1aba19541fb847708ea280a438c4332f5a5bcc0398009021e10cc438863f1a925d6c61748719a8e1954bad97ad18551c061e2867d2eb510ce08780730e0210cc9d68e9b10ae1b6c24a810f00e621c435e8eeb01821c7e38d85588e031c0403980091b1a30bc38f95951abd1c06087800900e65bcc6c6863f019a256444d8aa92eb62ab2087c10f0e02059c44648c793a633120b3d3ad0a02215c0ce820702ce151a446c701021e04b4438c0730dba19cc00486550fea43a46c487eb1a55091638382448e030024617800910e201cc380810f1b1a37f4b53949508f6357a43fc48f108639941f04871801201cc3808d8d089e5b2cb64871f951634aa380d595021d11d63638d82879f0f3c5c7814717750f3e0a081431a4d09163df8244821f00245df84752de601cc00483cf1b1a03344ad885d112a18fc3628d5f0812280c23c810f19e114d6892811902f659a223ad6f300e600241e78d8d089f03344ab9237185e5d046af443b8caa102494b43cf879e5eb4219d6f300e600246c680cd12b2226c5df8db51a550f3e03980091b1a0f3c20684672de630bc4239615038a33c21e7d6f300e600246c680cd12b2226c4ab92371552) (ReplayFast.packedGroup 6 0x9541308f25047e1a3a0c4c5bb00e5007ebd68b21092a0fdc00f8467246a48cc42b8105092a1b6ca2493ad2cc20ba4127904d2a65007e1fb801f021e125436d9449275a104c55681888827104c08786bb0caa125436d93ad0dba5984775824f0bea1fa45d6872712b621746b589f71a81007e1fb801f0827215c08284950db6512429a43f780e6125436d9449275a067c0fb8857020a104c1fb8807100202b4531468f920a19546b286c70dca255c49d8d411ad21a3c6b545958b2a07dc0c447278d5a4e2c39386e48beb1a7c2fa401f975a35946b495350d8e007c325468f8b5a182a2fac6bb0d1e17d24c4c4952f551d3631e8d54864b05ec19245d38d5237f46b442b18d8e168453c401d8562007466f42b1803a125c4c485d3056234c436393ad031605ec42b80f30db61254a2497a5172e081cae696a71a6e18f4695859f0dc2255c941893b132e1ec474787fd2b0a34d2158c3950561174e4c493ad10ae04140d4809f03161b6c24a944922365e9423c801d092e080c158874d0d8e174c23c8a250c7a0c64501834f07e23272512cd29295e329a3a6cd2f1a0a1b1431e83f114050ac69d68857020a06a40c586db092a51240fe874d099607dc5b28473245a0ac24c4c01d131200245cb89a781ca56ec54d824e931300744c486c708be11e435684f1161d262600e8d308607136c26c83028e9b132c2398afe81d30eec6ff874d029e1a5407444efad2e2d7a265c0e72baa0de2004cd2b00122c3a0d2c0e70f5a5c54549401d803a06942658a2503aa12344d38b8116f611dc1f897a510ae4eb45c28b8301e605ec362863d0ffe167c370895712b6258c94188e11276534442e884f121e0edc1da8641104a20a4277842f0e52262424d4a25834a11d2265c1a508ea5e9424686ad0996293c67244cb91fe24dcba28cfa88eb043c58041a5847a01f45c381a508ea2ce45798959113648ac580814319f111d60d2845f0d5a2894579895912c6226c427820f149e0314672818996564ee474787bf0f96132c3f68188834b069422f8b0119ca33dc23b847495e71ab43728c950d8e33d2512cb010c7e33ea4d4c6550c7a2b322e4d753149d007600e97a503aa446c42b93ad12c204140c581a9013e20d42e4823d2de65b7c5df8bc317922de45cf859f0d8e18f41a783f10dc22316976931690ff5bccb6f8479177e2f0c5bc859f135117269d6818b10ae04140d4809f106a446cbd2823d0b9120d636d84952892174e034811e8b9311e42e486c70ba618f418c8a03069e0d441f896811881174e66894af1b1917266c394af199508f69d68857020a06a404f818b0db61254a2481a183ee047a00ec01d047a068408785c904ae2b422e4c857020a1b6c24a9449021e2b4429ac167038e1b6c24a9449275a5984826885708de37f4b5982e920ed0fde5b293b88343007403e8ad1003a08f403e8bc30db6125424b8bc903421eb454980e72646098c214962316d6174c5cf41a18d8e11e432a84092dbe2de44e484f1093a0d3c16e86a70d0219f434196eb11ee0fdc47688cd12762e7c1ae81a10ffa5a7c2c4858726c1068636d93b91d1e21fc3e5819d03420bda11ec479096601cc2dd96df0a6a08f22bdc0a1023d14d603984b315a211d636384b3139213c42d096eb2e4619742e4423d89662f0a00ec4790d5a117c00e823d021e1a7423a856b0dca0f8c1f88959113648ac09c853508da2c5c13188ba8a6b043c41a4475847a043c219423d88be1ab423c823d0d8e13c421992ef0ad61b941a7835107e2256444d820f018a2be43d68a932646098c57044338c7a2d0211ec6db092a11e424b86dd118a10cc3d68a9301ce2b949918263047a10a411f84750ce6280c8bd8351190d11d624b840908e910ce462845f0d5a11e421984f125de0d3c57944338d8a365200ec0730b7600745bb84332772125436d8a24886701cc2dd801d08661ff44038831100214d200ec1a500e6117c3568479003914d603981a516ee352c056845f08f20fc4b508a44886701cc2dd81a508be1ab423c8e8f0f9610cc00ec6c709e214d4356845f09e2125c977856b07e2007229ac6310c92172459e4433834a01cc5bb8d4b1d1e1ec403986ad0db611e40fe83f11e9a03142bd8535258e136c2194535949e23ec44a88f7119a1ab423c83f11e9a031459b924b0a6a331c079834f26c12dde31885c90ff52d9674787cb14c7569c08f448d891a0d84afa841103264f642808a62937b167c3704835966252bc57c423f80363f1c11f45bb88da547417087ad15ca4fd40738a4d12562a4c36d8495137a08cc2f2949b0b76151c29993d08d3b1b1434e4595833a0d8a0d2c49506e625e42ca880b034a20d4207904a8b931b6c0fe92c70aae15542d9882d0466172449093d102da0ada5acc45d069e535a11ac0e708da1eb411a423d8a8e04649e4823c8b771794080862f0b76151a5a6c2dd069e11e41f68271136623dc47f88cd126e0ca437041d5a492567c06e80d303a92cfe3568b9696674cc4b8d4b2dadbe5bac97745df88ba2be218cc6ad2c1103be3d680ee844f07d40be85df044e0c6c18c959a86f3039c3d6961315250ba60fe837905d2115a51ac47b14692bfe0fe849525fa4ee442b8aff275916061af847d2cda1602595c80910062c9605684ca963f1204a9e48eba48a23acb2f4a5fab9a)))) (q (q (ReplayFast.packedGroup 6 0x1cc01b82d30a6a1aac3508481071e1aac3158bc30d1e117c05488b51f860fc42038c6a8c571b243728963109e2f0c5278d4a8a6b1aac3508ccb09f352bc43f42d380e63684355807302ba45442e5959f0c62081c29a84f8806f04841718241004618ac39387e500e6120444082d3246e00dc38242d382ca23dc24f849d06a20f8c6428255124a029c71f82f926721e943bf82d2806f01cc32f84810d9208b491492f301e605ec01b86511add189694786248fcb09043f2923725e6361a3f2c8f7118d1f662408db326d603f41a78cbe8e4f090438286491b111c16b7984811b6603f46c3462b80e6368463b807302ba12043649151137e5a9c2e5959f0c62081c2b58535812a06641f181e485c7008cb6481211abe09043508d6482430074120802305c630bcb65847900e614d45ad845f295e2fc40908651184a22d461a8bdd0d8e167c1a892f0824311e41c78c17186a0fc40904535985e01cc63b96b90b963684332853522b63092171c01d1841008e1718023048218ac38287270e0a18b42408d9501fa12ec6d98cd12df61d863d68ac08e4f18b42408d9b1b2a19244fa470589021b74bdb911d0f1e1c046d980fd1b291c063548d9a8c570b8c6b5462392e61f522ddc2dd069a565a2c9caf9036e2de227cc6c90902579c2b580fd08ba332a1cbc1650cbe27c2171c01d0482008c17186d7072e45441c784f90b2611b43d6951d01ce24ac5728a4d1e4a08cc0cc87f7273e06922c9c5bb0b26188c496862b0d1f19446ba462b81fa4bccb5b92370b4223dc4e98cbc8c47188c97986491b25188e91b88f713a6181e3248cce8b7707d434086ad17862e7c4eb8b788b275b7caf3936b069e154e07e8cca89f344741cbc3970aa637f42c984f90b764bcc5e181b7166d16ee91b88f713a629ac0db8af88b271b243568ad11786282c5bc45538aa613e453784bb0ff5154e36486a904c22cf45058cce89f31b24af386e501fa258c4f68cca85c7008c12082e31bfa241c27c892d12160e16483838489f30e1432a8b20870b1204188cdb301fa3592171c6c91aca4bcc91b895704d33f946b440ed889a110ca8e402384820074011403d81ce17540d24023987609a4610803d0cbe24b463b802300de11e4b6f82e3121203b41a7865117cd03b636392f1015f1684612406f8d5a2d6a01ec6bb0b6630846fe806f0c622904416952509a61fb427c803c80df0c443d680e7264603b47e3811f023601bc057431196b61ab4171cbf1069e11e44be838484d30c441348c212d7245442a9846d0f5a547454980e7149a06949fa82e105c6292c964455392fa0e3cb6f835908f22cb42b5834f2d550c466108311072f11b4a8e80e707b509a688e8c2104d20c4656d83590aa509a636b846f20fa03940fd892b0f5a547454993f5149a0c44119844d072e09a475787bf1085154e29a897d0dc914d64b1884f091b274c5f843db85c2046ca91811e870b4bbc18c8a9c86b71ab43548b5686b31aa461c42c18c923642130c6a91b25090600f8cde84430d84237815d2b3e065c55f40238b6645440b2846d2a3a2a4c3d686bb252a25fc170826104aa0bdc01187bd142d00de1b1816506b202a445a862b006d020e1f88fc2806f020c446401f803e533c00f801d006e18c45fd8ceb0c7a194467d8ced08f60e3c67283f10b962e1c22f8622806f00741108bfb19d633ec00f80370d4e1ab49248b86806f11ec51e86c903ea007c0d986e52bce5b744ab895902f6018c0c181871276226c67283610822123c1ed8cf701ee09042d68cf918ee2e1c915971b001b00dc00642418ffa181c2c485930b22221477288311dbd088600f801d17f61b24675847b04422e1c50183f1071e3392110c47b0d9245440ae8c772b3e368405a80d301ba081c64d87bd012a11740f283e30ad507e60c383c483a7117411041218d8e280a00fccdf003a007c5808655021e49c49198b870d5a2fecbad8ce4816f05fc32a8700816b1aa467c401f803a11d46758b01003e02dc5fd401f88de039483e97b70272007c5fd86c9081233e435490fd2bce256c0798895016902de0db8b86807b02b41c2401f8caa270200ec01d05825eb466f401d807a4eb442b81050352027c88d89612f4a1b6c00f801d03fa1b7411e8d172a3e56544238cad2772376c25895010f7e1eec0608eb30fb6076c0e9826703e21b042f984d722120174632403d8582007c00e8847135e299c0048847135e1b6c24a9449275a06b409096612b2a2b2c9dc84b1195a1efc95e850510ae41c43d884af2a3e03cc36e8eb3289e203413682930fb2104c59c86dd0ce61d6c8b691ff205e450c90f8241062e01b43b0803d0e6a094445788b30e0a1c8446b855306b60bc417780b703f1104e36d84950d7617d477543f7812a042408e42e98fca0db2160c01f003a345a146c4eb23dd062641e926b27e5007e00e801f2f5a0622131c3391f9a3a3a0c4d3ad10ae04140d4809f031620d424a848d12c24eb442b810503521b6ca24809f017e57b40fe968103124aec749828d04c631d2146d6d505821d32131c9611e6902fe42b86db092a02fc19b922d1d1d08fe05f8e9283134eb442b810503525a0404f84952bda1b6c24a8c7527e60a346f587cd023e3a3c95e950e803f0074bd68b21003e062423684950db6512412b810f01ce2a4c3d6951d04c6) (q (ReplayFast.packedGroup 6 0x154acc86c90dca256444d8dd71abe29c4b9b813d02725d1c06380c912ae24ec0fa81b309261f0c6b2846506c225e42088d6b0b5a1ccc21e889f044a57940bd818528420f5c38e87fd10061dcc433969f015a13ac2c1858f0fa235640458f7f0a8a4822112c2250b221822399c05508220d84b6e8db302f603cca108715088e536a232c0552b321b246a0847f1b6603cc4cb40839052245423280552b321e8423d86490c7a19446cd8d7b071e02a40418d4c819b0d8439980cd1b55275e3248b74839f0d8420881ce93831ab45bc482d93722fc20e7c1cf2b1920a64dc96b8902f5b7c50641d397aa2f6c5e68bd308ee074a3e2c18714191e6e02795568f2f4fdc9e787690a99073e1b0947b039e054236fd5330dbe0e72100d7090f15073e10081ce8dbf5af400793ce8c2b579c5ad45df8cca506c2a544d1824a2c72224c6db2b0d10ce09184d1250228821a3d19f1f2a0a7c8b94309902e485202ac05506de1c8c05b40d780aa0dbc05b810f0127124c89f846d01ce035c224809281af11b416f80e7018622341878309068e00aa02ac055021e177c02a810f01ae2594039869d0dca256444d8dfd0865177e31e861488672cc457c8dd715a1035e02a8073021e0dbc05b87c313461b7c59c81c701ae10cc59095e701e6578430a847b167a2be457583530bbd18560398b408867035c02a8073021e1a744d18b390c29035e02a8073021e2ce406b41c7821e2b7202ac1c700aa10cc3cb81c70c620dbc05b85b3105a1f0c36b92e11002201c1198e890f351e5e0e3836f016e2ce451687c30dae4b844008807015a1f143e887830465071e3cb86c9038e0154a7d8dfd091a1b944b1884f06de02dc3e18829091a2be45908ad108ca11ecaf389db01e6578457548298d9201546fe848d0dca256444d8957246e0dbc05b8b171cea20a409c8b4112471f0c35d86d725c2200440380ad0f8a08cc3f784d9251120a657c88af15a11e5e02a86df15b91d6e7599108838f015415689c106de02dc36f869d0dca2b7406b8b212bce03cc23d8963109e1f0c3cb95e10eb64454ac481c7050a0d123adc2ad2dbe248c57540d78dbe0dbc05b869d15ba1b74339846727f648ccab888470eb60f8c4fe87fd1d660ab4372895b10ba255c91b8b17105239d406b8ae69383015415686df06de02dc395857515ba1b2430acaa10dc90ab63548b3c80ab195402a94fb06de02dc4e084090c2a37f488a81392c6a275c15685750e01275e3648409253205f4b1a847b09e21174658857519a118564e0840900aa11ec0db86c906de02dcb6f8fcf0ad618545cf85750c59270602a94fb06de02dc4e08dfd222a359c09c86c92eb61b944ab895912b624ec49988951a8235a42ba8d6b02fe2acc928881315e12706a7d890729f60154364836f016e5d6c3728957246e35045d685751ad638440798cb3132f1b94445c9591136136e4f0974688771b1c3018575182503360bd89ee80ab1b7c0668dfd06b21b7ca7d80cd222a04e41b780b718422fc4204845d092630d436386e5087615ac4ad835308ee22545ee8c17039609ec0bd8054819b0334a7d86df06de02dc6108bf116b601bc61a96df0d8e13c4372843b08ee25641a98c1711362f74ba38733018a2caa066c6df06b6033461a82b991361b1c98a42ad8d921aa46b38ccf1116353206bc2ad0572450ca708f8881870b94083855701ae030a1a3c10b068d05b60fb802b09b605b405096fc8c071b1430145778d765d8c8b0857712fb16d405649738d5a1aac564494fac3e2562496d5130231235e958941a918f14548fd487f8d2655822f2c491154516f62de91968347043424894d30346067c2f281f710fd22ceba38cce8b7b16f47c448af88ca1ab41064781881e58f2209d2cb082509fe13f878105ad0c0e2d981fd0d765e7c2aa8302911b0b7c2368c42910301fc131487f85ca0c8a36fc36f137202da2e9c5b32b51164e0e3821881df061c57040b781de48cc05b448d8d5a2b4205bc023016e03bc244884727f64f0c00e85f90356090456e8b171cea061c91b905712ae09c49dd9744881b061c91f43c59cea061c91b89572a325d1433e86df078902de01180ef0482007405b40cd96b630e44a78bf0816f48cc06681c50d5a10346fe80b7173d10360e286a9016e3532066d233081a4fec246806f019a255c4708c1717ba06043ff8a48891b5edc087440d86b203344ab893b0bf21b74339863f0d8a211c9fd8c3917ba16b4205860b237e103460b40ef803a090401180ef091a174c56e863d0b261ab46fe8ad08ba72b742fc8b39167a1aa42c9c9a52bcd123659080ef8046090400e810f0ba611e424681c518a248dc47b89d313ba4eec0778dfd0b26095454940ef838a21fc07796ea891b174c08788811bfa01bc066895912c6226c42789dd091a1eb45ee8b3316b522062e9810f06b203344ac89631136213c246922f187252145ad448d891a174e61081c50ba6241a2efc6c50d5218cc2ef92ee90ff1204628923712ae23dc0e28a1d1ace274c6674835821e2d023fdd3c322b11f96af48dd68e4f047408d809503ed1c168a8815d2b3e034c06e82070f7a02540f2462b8f521f5a29ac34d2f750b8e04f8a3a85a709240f64023a9f600dc120801d004630ec35586a11b29008e01b80231b1904860878b2e806f048417182410046) (ReplayFast.packedGroup 6 0x167c2a886e112ae4a0c49d859925ce2bc20c1c3eb2cbd057636286fe81eb26e400e40c98ab24432031c0c30e4e042c0fb9575005500364ac89631136213c4e996f8800b018c06480f506de001400e800d00de008c00f974512c6213c11040f586de001400e8bf1001b0dbc00280230c7a0032064cc7700a9003602a806318ee003435680c906de001400f89071382274c47b923725e62f0a006c06300aa31dc1b7800500461b143728963109e256444d801f09025b740c18db301f603d407e80c900c617040ae836f00aa06cc5b99535041a083c50f800c82bb274c1c240c986de0014011863d06de01540318ded000a008c2fc80c90d5a52ac0a640c986de015420d846700c6001400f848102ca5b740bd8abf089612a2031c36f000a008c36285f9003a007c0318c3706b2090c372406386de00140118055050e18f4031836f000a007c24080c900461b1402a86e52dba258c0c3884f02ba03346a089d3196105765bc89d31759018e1b78005004618f41b78055050e001400f84810192008c2fc86dd2dba05ec0c3806302ba52ac5cf4287a4ee5baa13fc9d311fa2d62064c36f000a008c2fc801d003e032461b8c950487258c4278bf10443274c610816da99e0152092c6a31d9d03261b78005004618f4064836f000a007c24086ad004617e402a86dd1b663254b6e80fd12b2258c0bd889b109e5cdc4e9813900c63592064c36f000a008c2fc8083003e120435685531b65018e20d897a800b018c02a8005137231dc5ad8055000a05b41cb840d024a1ab406480631372074a0e7cc2b039e2f620e9cc3b17ba073eba28353080e5cba0b6c0c900c626e40b68185982e1ab452788ff126e5d1461d416d800a015409280c900c605944dc8c1708ee0fc46e08923185d0496031882c8193015403189b904fd018e00281d300c603240928055081a104463b8b6b06a64c1a092c055000a31dc031814d03a6032402a800518ee018c092865f0b661b245b5891306a6205c77f817b0f861b5c079862727ee0d12092c055000a31dc03181d3019204940a6cb9f078a2f22092c45d00aa31dc364865f050e05ec4898a0c8193018c02a800518ee2de2031c05500c610341b0841128f6122c002814d01921ab40e9847b02ca06147de87ef0fda04941b3816d2d7e0d4c82494f3039e23fc121962f126e08820e7c63d1b1905b6356847b00aa5b740b6817b013e1c5a0c2c05500c6103435681d30c62579c0b680f3039e111c38a4063829a03240e98005030a11ec2e0836f00aa0f6403188f7264e0d8a0c2c055014e1ab40b2816d0c620a1c0bd9229114a48dc44d89572e36375c06281852c5e0886ba296fa830b35242fe8d8c82db1ab436486e52bce2564079808b9136022cb8d414d8192074c02a800518ee05342068450829b0324091c18519a103260e9836f00aa00142e09151072e08840b680638d5a11ec36481b307b223dc47c9237113648a4116922b2e36375c07980630246031406480c7029a0464443809f012a1c8401580c3152d0f66a798353149e31c20b6c05522a2197c22f86ad08f6029c1438fc302f6066491488a511365c6c6eb80c50232041c0b683f11a91088602a80050cbe074c3648c77044248a40bd8287087a059466589bb12463312143c0a72c31088691b88f70441074e02a800518ee56645d68055000a56642c783972a6a074c02a8c772b32241c245841106c20f5c4ac889b041e375c0628d5f1656561cb7883d9250e0a1c056459189d6243a2c7c055000a31dcacc8bad00aa56642c180552b32001465980550d5a566436481650b1e1b9448595691aca26ec6af458f92b2226c6eb89231abd160e6b583c51a8111966eb8d5e88a3270421e974519a110f64b1884f2e0a101c624440d883a0d8413d930328f65a04015810705ca2a3a1ebd7451ad508865bc8a4f1961074e02a9599196506161e28cb0827b11dc60b4005827a00144dc80550dba0f5c24b8359019a06146068221186e180c37281d312c6213c250835317e10f5e09e89b900aa09feacc8c20844b07bc0f286312e0504f602a8005019a492435386c90dba061409e847b044a09fc6a7974512c6213c65894f306a631c213fc47b00aa492435386c9081a089402a92490d4e0574add827f0dca1b9c160859f1b1909fe4b1884f139a3342112c05524921a9cacf80c502ba56ec2e587050c6219941f186e50ad6256422e89bf24b2247c6678419199504f602a8005019a492435395990d920884b6a8d6b0dca255c91b813c84430154002959f22a2172c382820703c6042c08e4185ab3e03740ae95bb083a029c38281ef0cde1e243c3827f09ce177cb4b413d9cea3502066c4110441022e0628118810718f43bd4005800a20b400280552b3232cc23d8b792a6a1b24b7586072bce5b742b5840701e605ec1f183f1189258f46584005937200145ad800501065bac4dc8c3900aa56646108c350d8e1b944ab89631276213c02a8a4f182e0e3c2088c3b019a2f7420388da800b020cb7580050d921b944b1884f12ae48dc02a9599175a11749b595e724520d4c079817b16d61e04bbb8b9e800b5bac04180552b3200140458d68800b1b24372895911365cdc09c8957246e11ecaf38a03245203cc1f1817b09261f0c399871506ce0d142288447156e29f436f827d20ee1f7412d80048117))) (q (ReplayFast.packedGroup 6 0x154c3568193113623e44ac86e52c761c5e3288d228dff02a4269866b02c64d742a445538f860d1400292a70aa624443648b970d4618b432f86d72a621b7e1fe863382f628322a9c63d0aa61a8c5e183712e45154e0028b9106e22e3221ec06f16b6064c44d88f912b210f421d86e50dce18c40578163187502be057890888771b1c21d80bd18090efe36483be89df0d3c07e940e825700ec05484d30cd6153c15e8789179e28ac09c812b12fa265226dcbeb17ea2754609443d8d5a5d121b8c5a1248d0a362d0828c83271ab40c942ed924e375a0b1c0a902c50a1e05484d32ad2152427d80f884871a0434189d483d71ab43558b52827719acb1740fb81f604ec6b44195890203f42d0887c8277192407d8d6901f6065400281eb0d9224143728959113604ec5d6419581f607ac36489050dca256444d8005175a589c64f9747018a001431a959d01f6327c0f586c9120a1b944ac889b032a04647d980a911e6168468841eb807600142a98b4e8277136c27740fb832a0a1c31980fb05160e5c66740fb8c66090c1cb81eb01f611ec09d82ed0b7a33ba176c4bb087904ee23d813b0f860dc209dc3e51b82362207dc55b03d60e5c22f847b0d9207d41768cf913a60d3c25d88f711f2130c5159237041208b406380fb153e04ec49785a58ca21692176c0050e2a1f0c16d83450fea0bb41b8cd4d12f218f46cd42ed84de117c23d81f5074a0d7c1f280bd2bfa3f0c47b88151022318477888ec841f0fe4aa341eb88be1ab423d86c903ea001418c8a032dba1b941f1817b12ae256444d820d041e04e41b8837505da07ac47680a724d639ca121c63304860014324845f0d5a11ec364831914065b74372835307c605ec4ac889b041a04e40f580a718c91a8e23d86c92c091a2e1f287c48c6718cc23d86c916ea1aa434589d70dc91a2e002881d16d918ce5e386c91fca18cc23d881c8c671b240028b930d1648dc3198b908d17255c7f246338d92001491492f302f609047f2845d08f6258c42794f306a62d7c511977717110d2e24992e10696189e3fe826f2bf916f61fe8dc08b1f28c45aa4287850e00ec1ad93ed072e30e21adc03b0b1d0a1e01d835b050d114601d84508b1f00143248c068aa72ffc1cb8c1c89df589c64f44db9bae22bc6ad814b1a1d0a2e0028ca8850f1144254828b12b20a1c44d8a52895300ec5ad4451800a302a1f0c6c713790ae6054811c832b18c401d8005032a24144ec86e512b2226c15c8bad13c21d4215ccb8b09b6327a0cac195057211ec40e86c90c625bac37243bf87fa280a1dec48f07c10ae60ca863100760d6c5ad83bd17da2fac15c9626877b18c4143828b8dca1b1c1cb8c30850f25644b1889b109e589c05e89df13a630545ed83bf17ed065631881950d920a1c3188195000a2e4c5b696df0d524dac1a984ee832b18c401d80051696301c1ad8c050d8e065487e42878d5a1b940cac9591136064e4f0971a80af015ca7788b6832321d49dc41898326588202ec3e704e20a2a01dc191032a446c1438d4f0322150c0ca93ad10ae04140d4809f050e00144dc911b003a02fc24a86db289203e475683eb031211cc4238cad09624ee4a8087bf03b63acc95e803b0be6135c3c5805d191906269d68857020a06a404f84950db6512407c89b922363ab40ca8881031607f457f84572d0652e474787cd023e5ca4027804d0be6259c0ed81891eaa31f2143d3ad10ae04140d4809f22361b6c0c88195050e18f41de8847195a12c49dc95010f7e076c95e803b0b7a31c21dec1910a86446c00289b910ae04149d681a9013e0a1c31e8ce5017e1b1424a86db289203e4756818b03fa11cc57f84572d0652e474787cd023e013c02685f312ce076c0c48c6716c20e3462042878322446c0ca8857020a4eb40d4809f092a1b6ca2480f9050e211c65684b127721efc0ed92bd0be60e9e027811e850f446c0c889b9000a150c42b8105275a06a404f80bf092a1b6ca2480f9003a3ab40c5817b03fa11cc57f84572d0652e474787cd023e013c02685f312ce076c0c48c5516d60a1c624438d88f20e32143c1f308fa0d7c36283eb0c7a1ffc2c083b50d1653020cad5f30212041407c81950cbe0ddc143438d869e0c62152c5a121b10a1e2d983bc8487001469a4191854a5e946cd8243275a064400e82a5072a05ec88d96a7050e3622152c9b9003a090c1ca93ad0316125436d944910ae5e942a3820702b60e34bc18459054a33ec6b58d8d1b2a33441fe87b3069e2312152c24322360e544dc84950db651249d6818b040e215c2a3815b2f060a941c68459003a0e9c6658d4b1aca0d3c23e818307d655121d3c24322360e544dc84950db651249d6818b040e215c2a3815b2f060a9431986c50d5205ec0798221198a357c6a48b4d2baa3212152c6c50d524eb40bd885701e633c41108cf683232794a49810d0d221a6c0c8818b040e0a94530802a872f589c44d89590c9224741d341838fd6060a1b1c005172d090e12197a51b360e5c3568243137208f41b1443da95e36021cbcbc7048726e400e97a50486589c44d8959143a08f46ca8a311b19090ebd28bc90d525e9411e8242870b0ff44864363803a36249d6817b22360a1e3628d931a9a33e42cf835f08fa18f41f587ff0dc255b41da424382ba4eb40bd885701e62efc5e182218c66) (q (ReplayFast.packedGroup 6 0x8265ee89df11fe24dc55841d38b46191a0e7c0bd00de000c09d8005007601bc617845d2d4e34ac07d8d888277057c32f8e1527de013c069884d0f7a0dda05ec45d000600ec00280bd02be04ec35581cf18761b2423d8d3707fa28342b5817b0c620ddcb7d41cf827602f40018005039e1aac22e847b03a6058e362816283a711740e9821d08861f0c1e28b071a1507b623c8bfa839f04ec01d80051816073c31e83fd0d562fec4d988ff126e0f8461a41cf800a00ec09d8003017a0874221844702be4fbc60580dd088a1f0c5838a2f068616dc09b826f02f618f41fe86ab186a305c1f0847706be51c44ab413b80de363405e845d00de000c01d80050d8a04ec1d48c2f1a561a2c6a4815302be11749f780c5032e081c04a8a5f03ce0f8c20b86310ad6254c9dd824d04fd04ee002803b000601bc05e8c2f08f6124c362815f08ba08749f78445088e03743e18b070e2a28bc07981130b6e04dc116817b114e283493a83e3156a08940f78d010cfa18c430484eb1b0d022e355808b1a6102f60378005017a5a9c0f68d8d1a6e073c09d82b901e65adc2cf82c083db01bcb5380bd03da18f40e741ed88f61174002863d03da579c9b596dd01e60d4c0bd818718ca288c68541ed88ba074e31e8241069e4daa0e7c45d0d4502f601d8c3b000a00ec0378c370ff21b14372895b12c6217442789d3181630e45fd80bd2c7e074c2498c170ffa105c13d87c328a1061623b975082c718f4b02413b8c9219446bb412b941230ba08bcc0b049a2f72057c03b17e101fe1f3837e80df000c4ff84472b76053cb3a80e5194a1afc01d806f117e175408f80952ace0442037c3231476045a001c003015e01fc09d400380de02bc09d818502c6000c0c28107021603e40958003015e04ec0378d6501e6042c356890b1ab236cc23f8d410aea35ac27f8370830b02bc09d818503270e5c6b44185815e001468b406f815e01ba0bbc1ed03ca19ac0bb413b815e2eb2095c1930cbe5542057c1cf000602bc09586c901e611ec116923711ee229435695e70c625adc002813b2c7606120f5c93f19890616650859f194504ee23d845f093e263c1f1889b000a375c1a9963b1a4a31742d080a715763462095c47b0d9203cc116923711ee229444d922b0d5a5c6c06289572bce58ec09c80050e2e3f9409d8d34815f073c057803b011d02be0e7803b030a2fc409586ad03e600ec0f584db041223e447f889b126e48acb8d86e50dce04e4062813b015d08264e98bfa83d707ac1cb83fd11f226cc5fb412b84820d3c23c845f0d5a00ec0028c050d8e0e3497885a106b604ac6004185839e000c083810b0d5a00ec228818511f223fc44d893724565c6cb138139018a30e409d8c35056230920c2c4510d5a00ec002843b017a082407c82bd12b21b94318818502a60adc01541858d5a061460982b12ad2303a15ec6bb11365c6c0628c171656054cac3802b0d362a12104c6ad03d62564b5c86e482a706340a941eb9136589c61c41cf800603cc00284a90d9211ec116923711ee58ec5cb419381522a0a07dc47b0d920e12006c00d1ac9022e3508240801b357c3508cea80070034045800300ff359407d895900fe32ca07dca311abd01fe44d8464801b022c03f800301f600340b1cd650d5a0524335816319d649941eb41498d5a031e6b28ceb032a3562006c003196603ec3e183450dfe022c03f86c9000635946ac85a10019022e0018bac80ff00ec0018c2080df00ec610400d8d5a222c373400380de01fc00681930006022ca5786ad0d42332a045cc9b048211ec2de400399e21ab40018cbf032a4bcc65a88a50152022a001c6ad08be33c43ec847b0d9207d4002834f13a612ec2618a2b11ee23e46928a87029248dc1049229045a031c00189290b49064e006807f00de064c3558b870d4213e45b9419396e22e044e988f7246e4bcc5dc400d80fe01bc01d8193001a00ec00281cf08f252bc5f08beb103a28c20e7cbdf05da2fd2006c03b00de01fc0c9845f03e603ec0028bf318062fa4006834f13a623e410480c500762fa45f989d311ee233416e834f0752001460181eb09b6309c37383290c6a2f641388c111dde073a0c9cb4716a62d24006858e82471aac350407f80de03ec00289a10f860d1424995ff00fe02a433581192e8603c40278ecd2bee1e24777879680ff5bcc03f803b011e048c23d8193113623e4b1d41238d92001469581230dce28c42d18d1a824700144ac889b1521023e6178c351462256444d870280ff5bcc01d8b5b06c62444351406f81f600144d0843d00de11ec04780a909a619ac0b186ff2bee153c2a482bd0aee01fc3c187891dee1fccb2c85b5132a04e41de814d2456048c92e83d8811f01bc0478319077e13bc3288cbd09761a3a277c65119d90efe23d83be863300ec00282410632194468d84bb19510c6612086ad0d920014af3838d1c3d023e3648005176e2e5c04789c1170e13bc5e1408f8ca21a8a037c03b00de023c05484d30cd6058c2a7878903a62fc2047c03b00de023c0f983190aa6136c37380af0dc9136e34386c70c063bbc26d455392b2258c44d884f2e36031431a8bcf2d522fea18cc00517c209046008c0508f20d3c36386510631023e5a38b4916aa2d4423c834f0d8e023a21ec00501f6268401d87c3068a10f4364847b0dfe) (ReplayFast.packedGroup 6 0x156ca8f835b0ca2000c19183470b461aac5ad86c908f65adc37080f312c6213cb1d8bc3024620cc120434790ae4eb4084818b00d25752191c00306460d1a1adc35b05be1c5418cc0f306310d6e5a78ba50ab62df407e8318868f547c5d643238ca2168c355800302ba0c8c16f871501e61852191c6510b461aac1a386c908f61b844b1884f2c7609044358322868f1aac5a28b5516920ac44b1884f10d5057600180050aba5e940ae86e112c6213c5c3823516d508562088214846b116c1a89572807b1eb4549827f007a039c18992d3046a046c08f85572a510ca65bf8bb116a2048c5d7432396ce06545a24319ade62eb45df8b5b10a62f0a189c7ad152609fc07393fc851b18ec14642f78c8a182a176c6bb05ed0ba6365864085a711ec24c42c188f226b20b5c0e902d50af622d8a3e830b116c0c2412180e6048215bc47d0b750a963d48618850f18c4291427f86f25672133ca2d164d03366d080cc848b037c446422993460c120f5c08f12e504d62348794822f1c44122410f92ca0c1206bc1b301ad02de1b780b680470dbc01140af826a0ba200fc36f003d023e0d9810e80df117c7e140578d7a0c4a01dc3a5141d00162b2801c8007045c001806f1bda08a41338005015219ac05782b9023e03ccba180b901f2079c0bd81eb10c1001608b800300de37b411482670076331404788472a022c4c0028cb70d42324a002c003108e5a54244950116264f0c84890a5022e00ec0378ded0452023c3648267198a00142d180570dce42044ab8295246e31149798c3e811f023c5a342678d5a1aac5b8422980de08a408b8cbd04ce01bc08b8cd11996197c32882a484cf01bc1148117197a02bc0018267022e271c4ab92371cea56d465840af822e02ba133c117000601bc6f68b7884530ae42ea80b90451045e03781170cd6000c6f6803b01520ae408f80b9057a107c1148b13056d08a6054866b09a60a1c2a495790a9d045e08b86c90006099c356827f083e029caea82292d2d09fe13f8003000a348c16088472102093464042c184fe045c133806f000a567425c8d710c62020a13fc26700de001402b811700061ab436486510dca256444d9747108e14f48524267800656b4001806f1bda0014133884716262dac5c3824d04fd099e001806f1bda0d8a114c0c501e65d1c44c889b246e256411486e502f644f202bd36d29ea3774132826724d612e402b800f0e0e36fa08bc0030076001442395011626045a138cbd117fa0904138834d0ff50a2e7778c3a80df01bc6678649000601bc00287f52b2a000c0028ca90fd60e5c244884709625a54a80921f16ba2c4c0f193c3068d08968d391bb0b9a403a081c36d020501be0019595000601bc318803b000a089414580a90572047c07980c5057a105420f820926da0b4c1608c8a85a75bac5c98c071a0e1b2423f8ed711650a2e1128003000a1fd4037828b0ca256e442391008583093478c9069053e41aa15ec0a905a652f215bc0a913ce0ae2145c6511a390896324806f800a000c03787f50dae00ec112872b108e32b4a8087b1022e44043f58c8b19f214d46c9411797ba045c5fd827f869a16ba112cc0b1a6a1aa439582411a6212044fa421b8152199415c811f017203743de81e705462b1427d84e70f061532104c0790f2d04ee364894f0dc9020e36486ab0fc901be0019595000600ec002806f01060e5c6cd8c392ebe56d46a64083978e2f24002803b000601bc25495b5039e2e7a037cd3718160f14ada8d0a80bb305c08b8bdd00ba2fea001c0831966020c0378003000a04ec104815f27de0374112821b0e99082609d80830f4104ee001806f0276057c9f780dd041208960c7884c8413001401d806f0106000c09d8d5f02be4fbc6108d170b06054c0cb8207012a079c52f866b082e356463a936d0b460934839413b8006020c037803b000a5c5c11287f510f643a409d866518421b24372895911ba247c4998d590b4608246b4413b81060014112803b184235a409d8d6a844b020c0378d5e843702a40af93ef0cd62ad40f3819708461e24b94854f1bba4d7470142099a2e118426387eb0b9e51d434481390ad2159c06282f504360864222958f1a82066c4058e1b1396216a09dc1f51a2e17043f587f5027635920e9cb030fa1073e3f583eb11d504ee355859f0aa21ecc770889f12ad02f63f5967080ff1184126807e8107073c05e806f00063314145808302761aac23d86c90c0e0014856960481071aac00290ad0d92082447f89370dce1b942d186310106074c65e420991620a2a0e9c0a902be2ad40f383e30c65073e05e80ae831f057c70a822527de135c06987bc817b073c05e8003000a063c104845d08f61b240e983fd143623dc91b822d01e65a5a0e9c6c90d5611740e9822504fe03ec645427f8d5611741a997790b3e03ec6c942098d5611ec364845d0412319413f82251a6a1924af3936b0ad603cc1a783e307e20904b1e8d0a84ff05ec0cd8a0d07e2342a104c6c908ba0d4c203936b141a19240bd82251a69074e0bd819b141a0fe41f28c70831f000c0e780bd00760014605845d07fa08240c7822518721fd4b5c87eb216a43a420b8665182e3094bbb92ed03a5063e0c78199040e573461c87f52d721fac85a81db21d108960af865f0b6608749f781e903ce1114069809503b9))))) (q (q (q (ReplayFast.packedGroup 6 0x5da037c847096201bc9d68b1925fa4ee420987bf25ad00f607387ad15260de4166811e8047001401e8005011e2cc4004951f2b2a0014011808f01162b4431e8082801300140478b21000a01c402a800880e3116c002808f021e008c23d8163007b01cc41a4023800a023c56e89b9007a133c01e8005011e008c02a80732a3e211c58c93ad25fa4ee4b308acb0f7e4af49b88eb304d900f600281c7007a00140398071012500f601e808f000a2b7201ec00500aa00f4004810d011e00143e188a3224a09d4590817b04de568c58b403d800a023c011800503d6023c4a68475013600f40bb8b20813701cc047869d03d61b9c1158b2081270014039808f16820014039808f0d3a08a459893ad02f6215c0798005166e088459e408b811e2be2038c6bd275a04b442b86db092a3a6c0848eeb09924b8c38f406f82124144038811c807b01cc0478b350b3e0482011c0b7003a2b5200fcd591aca1db41468d6a802b309461a876d051a30ea006c7892c6100160018005003e0054011800d000a000c049801f01521f0c13b81230cca160a011c00d0006001401e8215003e008c0c98d16801b022c01e801f0152024c001800508f601bc1f881490e461f0c00682771a121994091408b807a007c05480930006001423d806f080e05243b7821518c9008e24582df0152054c011808a8127000c00f800501260056acc80148127042c00180050aca00f404d8c0b01260854b5c812b0329026e0858003000a159416f801f015219ac2498131181609140b2913f117e026ca8381e68263000c2b282151815042e0028003007a0e5c1b7856505be007c05487c30e2a09dc08581230cd630e2091c2df0e2a1f0c24982090f123a1c477854d0f4a2a9446b410b804630e2045c11906820a1403440238216041c054866b01f2054c45f84d72bee17cc2a7819b2c023bdc42d40058006547c002400d878a342a002c005001a090400f80a90276008c68b80230006007c0068241000a120401e80a908be01bc1f183f1080e048c3c482f901160a2c3fa8d371a56199404e87a7026237bc40c881f24410a2e3b08d291dde340a045c0230115048e1bc8c5f0246317209dc481007a1ab431e97451b66256407980fd11360464b8e8d64800b000ca8f800d0482000c002813b0046302a09dc03d00060014356974512b2258c44d884f0652302a098c6ad027626dcb6e400d8262007c01e839701521ab4001951f029235a43b0800c850702a415c8283023d052623d81488263000ca8f813082ef11e40b141318582000c00f836f015200f410184cb0572047c06f80d5006e14dc0888dcf003601ec0bb813108460e5c1458c388583000c00f80a9007a1ab408f80df01aa14dcba2832318410a0e07980c5045a4cbc3a841a588c61ab40b1414987fa01ba04ec99906f100de0d4809c803f007c00180370aca0b7c01e951f0e461c540798c251a46118c6ac81358d9211ec09a40378006547c0a4803d003e069414182c10bf200dc69142c19ab235f42fe8d44850700f400f81490006547c0d28ced007a1ab400f80032a3e118c24082830dae0dbc68083970d9235646a28d7b0dbe22c4037835f273e23dc05387fd11c21f7c64042839ab2058c6be41a5834a0a0c1c78d228507090435684811afa18f44fa8d74834b1ab4231839719da12046ac81631af63bbc6be4149803e0c64612401f8006547c0a4801f007a1ab432886c90dca255c941923700060b7c38a80f32bce08b423f82df0e2a03cc6b28d41097a15d41898d6b0b22357a0cacc210b92305a0a4c003003e159416f803d0d5a547c391871501e605245ff8c050562255c4b19283109e293c5fe84bd0aea0c4c60485911805052601e84630006007c16f871501e6547c32885650d5a308461a83fd0d8e0ac42b5895708ee4a0c60b84bd0aea0c4c61d8591185d007e001951f003d031e17c8282803f00f43568319018e0524011801f034a0f140ca8d4a834b00f44e38963109e256444d83290005052601e81a506b605220d2c319184200f460586ad06460ac461a40c78632000c01e86ad034a008c00f89c712b2258c44d884f06520654063845f24565c6c1608139018a25c464443298d5a308422f922b2e360b0409c80c512e22f720d2c48f0632000c1b183290f5a039c0d28379250e4b4c59580a7082e18d42ab8843107e373c4b4436386b6052401e435b807a1ab432886c90dca258c427845f14360ff412081951a610ca661083290b4630ba194c6510dd2302c191c963109e07b4b1d43198006215c9d68109020a062c0d4830b80d255d201ec003007a38bc071811e83a75bac3b096f282bb11ec3648bc3172e03f422d813587fa5aba01ec003007a02a408f80df01aa14dca8f80e706320ae2098c78905aa5ca4b9340158572042c00a80a9023e037c45f82df01ce11a409a950d090a28140ae87c10f9a1f2c185845703fe4b3c09885df03cd057624282df14263b449fb877d03a500f6001832302ba2ebc3d680e709964c8c01e415d8006547c1918ba106520d1c0ae43299762167c355855b16a20ca4b5b82df01e61c520aecbb10b3e1aac001951f17425e945da815c8647000ca8f832306b6029c1a3955f16a62ee4b888ba308f61684374895712c648dc42792f32c762e043918b8e86b70c8c001803d177d0c8e0018323068e) (q (ReplayFast.packedGroup 6 0x116c545847b0e0213c202bc60300de015a039c5eb02ae1eda037c08f01ca116c5458135153203cc6a787c301510176009800300e60174037407399f62a2c5fd405d88f258ec47b923700b901be61a8a8b1b2901769798057802a30ea009c003003e002432a801300ae308402e8d69028e100c6b286c704d20e0c4ad405d8722023a02bc6d7000606cc00f86c900ae33ac2ba95bd0241015e0048003011e007c24080571ace0c4202bc6d703f6007c9638d650aae4bcc91b89570dd216846ac95690cba134c048896d0f71004e00f80151ad50026001800907f6023c1b7801f0caa005402b805d01265bac03785750026020c239406f8006024c004801500ae017403995fb00de026c5e38b87098a11e418340738006007c004801500ae01744a695fb00e5024e001808f002a015c02e81fd0dae4b1c04985570606026e4fd808e80270dbc0d9842502e61fd424a81fd089204340d1880710024494009810302f6187c26e82bb044a2f1a049c05d03fa000c004801500ae1b5c00f894d011e1aec2d982b5258e15540398449021a068c11991250026003c30f961105d901ce0378b7917862e1c5cf86c708f2090c278406f8d5a58b46db86c7123101760018009002a015c00f894d06de01bc36481b7153201742ba8b9e80df2d6c56f8c3480bb06dc0ae8b8680af2f2437e8db68013000c00f8bad1b6e1b1c6b24003800600140048b0105be124c00f8b2108b61f0caa992690e2a09bc079813515ba1b6c22493050ffa57f458b83d5052100260018005003e2c8423c963b11f223fc44d8937004600549178b41091a2b4402e960702722cdcab482b11651000e0048003134e008a001c01f00062c841fe845b00122b740fa86c908f622c409a8a0d11f223fc079817b126e008c0378b0101862cdc02b8681002a2d0436b8575162e0d7c43982db0f860d2a02bcfe5167a007c59083fd08b60dbc0b1856b05622d043188b290dae16cc31495310bae015a037c003003e024c590400980062b44004801f00de11243fe8003129a2c8400a810d168244941b9817b12922c5a037c01f00062534246800316422b7409a83fd08f603cc4f08f4c8013000c568801f00120054001848d003e2c8457c805d16022d0423c89d3069e23fc59b8a2b126e0ac409c95691651017656883971679007eaca816d108e122436e801f27724bf495087bf003a0174011801511a22c6425884af275a513c0398acb00de3accb3092bd0f1e19cc1369143243e0dec817405d91a2000a00fc847003e24e402e80151a6d017642387c32a3e000cae386c313fa1ff449c8023002a1f4c3d487a30f3e30ec0988acd0b8a2e7200fc01f167e01744238023013600542448be118124be4039827080bb00540028241108e05242408b0b0bfe34ba00fc015003e30ec42380230136001497c8073084e01745f8401f908e008c04d8015000a1224364813b029a4be436b807315a220fc13f87fd0b8a007a0a6cb850c5a2f0424080fd135236ca09dc015000a211c09d8149a5f201cc0a2c427096104ee36481319b6e2d02095c76907b9048e35e969082432c842e28d40821f0f9c3754073aa02568403989830f0a18aa085c0c10d4903b649580ed06f22a4c12c825281eb1ef4ad8802a81af038451b40b793660b2447b409daa022c4a04dc469013a039c3d68a9314224a1c3eb828f095501c619c93b8802b01c400a809b01ae008c60580b7172e565468b8fcf14a211641e040b782fe035c31f86ad036e5d6c0e295e51a2e342c13582408137005407a401f96f62dbc5138b60802b01c42fc809b2b2a008c07280050dba02dc00a8a8b0b06022c6b48b2b2b0e1a6c97d8677003d005601180b70f86030c24980710bf2026c4d380e506de00140458c39002a134c7e392fb0d3e1a6c4218601225e0b1c0ab8a7e802b1b7433b8014816f01c404d95950046269c35f863f0d8a02dc6758c21090207140bf840318a25a4c33e88a9114e48dc09c814518f2233c44a927512ae17ac6b281cd0c12546465980fd0b0e0b74bdd8331069a267205bc0710136008c4d380e50d8a116c5458bfb011611e40bb8c39139258ec33e88f712760bdc60b848f165630d42d08c251f8e4bec34d89f2813717e4038809b2c3a2d6c5458bad17860534201808b178e02dc0d88b86816f211c244807102fe18fc01186c50902071458f867d114e31e444a92750ffa073430484bf107e021427484eb0d365c8c269854b0f923a5a04dc5f90046001436e809b108e01bc2e1409b80e258745d6809b0db61f0c451958704ea189c5cf409b80e258740458bc7129a2eb40118bc3092a07f41b78b8708f205dc4e4963b0d021a0c2d088f92e46074c2398b792cda0d74092845725f60bfc74b408b8d8a192c35487eb286259ba038c00500aa2c3c0388023000a211c04589b90f8627f43e987a30f52069c58b83c515b9022e0028b01000a008c0388b3724e22b4424685f90dba0e5cba28b3d12ae48dc979806f15b901c6038800500aa2c3a038c005164201c4002809b16021f0c011808b01ca116c362800515ba18f41e283fd026a11ec58b856b01e60ab4054c1bf0e29026e038809388b6001456e89a50269022e0028ad115ba11ec0d24083821a124444982df01ce2a4c1898a190f8224b41a040718046269c4dc894d000a2c045908005091a) (ReplayFast.packedGroup 6 0x2ae2121c003060909060018dd28473000cb2d422b80062c52114c0031fdd089600192e88443000c544421f8006252a10ac003250908260018c9883db000c6c741eb800636120f4c0030b55074e00185a8838f000c6a841c580062cea0dfc0031b3906de0018d8a834b000c6cf41a3800630b20ccc003161906560018d328327000c68a418980062b3a0c1c003168505de0018cd282eb000c574416d8006318a0b1c003188d05760018c7282af000c647414d80062eaa0a4c003172904f600185a68277000c6cb4135885629b4098c8211fd104be2a6854b0243199ca5640fb8fea1f9a067c6d30df2033c37b40f5908a4be2076c0031ada04840768d6b0cc62c8432d8d690c6223c4ac08845285630845d692f919d612040a18d4114ea1b3c6b240ed800604bc6af80f5184203b46b685f9024203ec1e6412f8006564c6b640f581f63564bb38d65000603d4590817f0d9a04846b68845285604bc6758945115a2c7a097c0030c6235b430787fd0ffe369c6a0412180064d446b64103900e1f1a07dc00301f650146b640fb800635b435c86b5175a35a40818c21024235ac07a942b164233ac0a1848101f5048e3278a748243000c1d58d6c8207000c6b28d6d020623c46b54103800635b435c8bad03e61adc6af85510d6a35a435386910b5a1b2c0768b2110ae12549d68845108257240a180f302f61ec43fe9585127a250444d8933110a217c4d584350b32158410840fb800635b435a8d690d4e1b340bf8639239624d4409926681f3131c8f240f5800635b4369940526a2564c37986a70cda357c6b485ad000635646b6942b19d61b340fa85f91aca0f0c2a880fd0b3a13ac764835681db000c2fc855b1ada1b54a8d86f31ad24d4442293b900e235943368eb31ab2137c1e840bf88be50b4a4240b784aa11b492d8a69117502be03a8502812711b420e964b07124bdc3bf83650251017623582f105e63eaa02ac6b91ca100ee0018d39191e0de413f820f19a500de00180371b3e00dc01d82eb00ba34dca1583fd187602dc67d403780760bac02a847301da07f436d89b9223612549d68857017e2bfc11e83f712c2062c4408105006e115c04f8189015e59fca5c870b0e323a3c2ac80c90f9a1a9407c811f2e5215cc02685f305aa4aec45b809281db000c00f80fb0006007c07a8003003e03b41fe80bd187a000c366847b08ba0bac4c78dc1141a23dc6c7817b246e3a140798a23191e15fc1a9967681f702f461e896b1aa103d605e86371b3903b600183fd187a33f41b58d96817b000c5e5405580760bac02a805d88e6211457f4055807603b402a86d32856564c379805d07fa18dc67c8fa11b11015607686d3108a4d44a0286f300aa18c4353927f16b62f1c5db80bd0d9a16b449888e1127649145cf8da70ffa5d5c5e1407b80f63f32076cb97181650acac98cdf1a562714698403b81da00ec0018d9f19a21b4c42286f300aa00f46ca87f51b36087c6be8d8d0fd6290a01dc00301da03ec5e58cd301ea30f42b2834710ae446c67e8c8f084603cc01d8d5081eb000c31b8d9d2ebe35440a986cd08f6132c6c786b3050635fc001848f01ea33f46cb86cd25e61544275859d01fa4aba07dc0ed01f61b4c9a886f30cda564c1e186371b1235ec2528d9281f71b4c9a894050de619b493f8bc30fea2f1c5db83c30fd613ac2ce91f481eb1f0c16f955306ce0c2c01540ed800634e469b8ca9108a1b4c26586f300aa34ac69a821f1a4634c41e183d080770d4401d40db82be4504ae6865f1c2a1e6cb3a81e72656036c3de40eb9e9e466c296919281b33cb4877851b21a5035e35e815f0b66573432f85ef109a1ed40f4819901d502d636b84932b0e0d0c17382328153000c6bf40a595ee0a1c05288710a424772052c52d2e3d026e00187f515d9024e0018d57197634841078c7e8123322c3f58c64811f000cb27408b88e21fd46d781231c2a213406c93590e8e1fdcb2c80f48107000c61e406f800633f202ac66d0df1008e0c195430309007e0018d38803b1f0c249827b082e0afcb2a834310120b940528e88802b000c6b64005888608e2001c003000a0152001c003003e01bc36d801d2b0e1f0c3fe8083000a008c00a88a3021a224c13a912526ee09bc0bd92a50116035c0d1408b9a122a9c585406f8006302c00280150116008c04186c90006007c587806f1a6e4c2c2ba93771532342a045c0030482302c0418015004600140018b0f00de34dc20486550dae34c41b580fd1952579c3d68a9306f203b476a86a91cfe5dbc12c87a71a6a0b842f189210121020e001801f1a2d01be5878c0b036e2e5a009c7ff2b0a264c0c14009825e05d2001c003011e00244d3801280af23741c0401380ae004c22d80030012023c0378575010658ec47c88ff126624dc04580930d0a1b243ba8c388127192c61c8a991a99022e07286d72b0e201c4008b24810711ec09e406f80ba58ec47b923708b601bc0418c351b26098407d40838d8e13c405a92f306b101be02e963b11ee48dc22d89c9011e039436b840303f616cc963855700de020c61a86c9026a2a6450680f31a9605ec4bc92f910d21efc95980750231020e2d08ced25e63092037d5690cba134c25b80990f72024202ec47b03d9015e0018009011e269c009800900060174301805700de30ec0458c3880df))) (q (ReplayFast.packedGroup 6 0x35606e891680bf015c36c8237033e081c415811501420402003c0330106015c003819f2759015e36c810926bd001e01980830ac600cc0418073002a02f422f80010e1a01bc0e3847725fa4ee49d687bb0ffa05ec119844f02ae02843c2825f12cd00060e38073002a0fbc019808303661b6c24a805f0e1a215c9d6944900de2584079810502f6067c08080010ffa291c00380bd11b223dc25a815704ca295a003c70d0966081c21284c9000e1fd411c822522c50006019808300be01cc9d6819f02f6215c08284950db651240e3801508ee00042598207003e13241af95d3037e015c471400180be00cc041807310ae04149d6810102f61c340e3801507de11dc05e800108be3fcc46c861f154e06fc47b88f9044a238444d95d3003e096c2e989b1042a05dc065891a80bf01cc0198083038e00541f78477034a0c2c0c087ff0c8a035405e9379154e291447b88fb0eaa24ec44a885d1df607344fb813f00be0a9c394896f01ef0ba409d40d5838e06943ff81810db60fbc0b589e5027605dc03786cb136623dc470893b2ac6493c00f8dfd037d01ce42380330106071c46881771312007c1f484cf017a118c0a081f32c724bf49dc8857275a01bc3d887fd01e605ec23e85812ba61a0447188e711362374467821105220bbc9b0403385e601cc0e394fb003e0fa41af817d08fe07d4aca80bd0276050423186cf2ee6072497a85c5114a22a445387fd1136237442f88e513fa12fc6da831f05220ec406a87b10cfe1a04019859a80e70bcc11381c702fa03b41f7847703f60c5439195c7127227f403981770d8606943fe813b06a64bd4322969303f2556445488a70d1216c421f889511ca49d40e6820b0c1e0ba401884ed040a2aac07b885483f703b40e383ef00de0bdc47b89b3056205dc22f80bd01c63a3452681bf21ee069456c813b24b6055c1a881fa85630ac407641cb931622441f7820b04de016405486570396073409c808507420b543f4882685ef48dc13542b180de071c1f784770609089e07681c707de11dc17981b3003e0d7c22d84252ebe069449c806f0562390411342f3838e211c07683ef05e601bc17b826102ed0bde07681c705e601bc1f7847705ee0c166e5813a85ef071c179806f02fa0fbc23b842f08be116c05e801f01c63a340df90f7034a1b5c17b88e9115609aa17bc1c7076a0ec43fe82252646496c3e5930c85e70bcc22d845d003e1c8c0bb42f395320bb6367813a8587124c268427585da0bdc17983051edd099605094c682eb030c70981f70af600aa09bc485095e1114a8281b1064e0514aa4832902ea1adc866958305821a640d58579026e07da0bac329036212140a284af088e05d40558fa7023a235cb0b41758652121425781b1028a552419384472f5612c4b2b928d065a099495b84d504ea05d2132c11f0586041c078804d14ae41c4132432d890a12c42578447036205141618327088a541405088bf065a53fc0d5954c865b121425786f9088a12c433a95af27be4cfa161c34105860472194c485095e06c40a29549064e1114b2b928d065254140558fa7023a047c0d58107009e00ac07881370d324332194c485095e06c40a29549064e1114a828329065a030c35b90cd0056560c34c96f4865b0ca40d884e309c21c2c38394ff101a4cfa194c1b1090a051405083a6864f121494697ab09aa05ca132ca8d068505d61398ff881a30344201840102e903460b6840b033102c60689453052a02c2023c26526da011c08f405d80ba3eba188c23906210b4e245954a80e711ecae3893913fa1a440d287fd146a472c217845f08ba06fcaac80bd02ee01cc0e341fb88f601bc07e92f306d622a491b8177119e23dc1cc82d3003e10c422c845f065a0c9c05e87b1044a07ec07185e7208e293454a43238ac23e7489181e886431d9caef405380a6110218cc73704a1014e2f6805324750c4e3bf8986862319e413391ba832b050c0ca4269827209a2068c0d122b1014602883ba8617117c22e80bd02d605da183d0651f1a06d481a430585ee144c7c243039472009217bc2ed05e614a42888f7085e714b429588c685db145cb72852f0a3247c2172c53b1cdd0b86204886e808710a4021842a85bf251c9b48b0485b7123c4c8413582e604d216bd0411e5606d47f8427ba95a0e843a1827a8243048496042cd9bea515401442c990ae041429b42c788aa2b1a160c695224d0afe01b887a8547100cb49424f898e478a02ac46f29d6015442b824927590146028824e848f05ec07984b482b7091c36a86b90546056c2a39154828b5eac0a242bbadc623d215ac47b1f91051e31c8146856305f40c2832111ee1a1cb62414787f6051cb1a42ada1623cac0e08ff085230d7c0a0965081ab03f403740b7816e0954049956f01aa385c4f4428f851a0ff42038157081a007a146c18308120052145c78905ad0a1e05e845f08ee46f404142858d66032c00a81c708ee3d32141c73d0e861f5a11fcebd047e0b5213fc0830bfa071a13dc05309cd09de044888f1bc909d686b8f310a1e4322138c0f3057109b6b5e939283bb1114a0941d783ae0772135d2f3027509a66d181ec84c30dac09d40338a3200cc14c8b690e6a0f4c73e886710ca4afc48082511c1616049de42418a42090212cd2a909f9000e0018bf884a7000c5e242458006) (q (ReplayFast.packedGroup 6 0xcc0d2803d037e008c0e78353010603a40bb403d803e055c94f95cd02ee4db410740338066063c06b80da806707b40df821b0fea08e40548779098e470496f91aa8027001c00a81c707e200f40008183014e017400f8071017a004c0d2807f01b601e405487f504721f0c3e6806f189a03ac1a78176802700cc0418543275a06fc09d817b0d96004a03cc1c7003e0d7c22d80a707e211dc36b807f01b602a40df82390c9a01e424d8c4d02ee0d3c03795870ffa54bc4c5898d11c22374b5882bd04de092c53980b480f3193436b835f07e211dc47b88f911f6238446e885d26ae0af43c688250272092c3bb87fd05aa561c421826f251e110c1d884a302f625da038c01f06be00541f88477040600dcbd286d700e2020c037898f0f8623dc91b88e110b203cc176822c80bb029c00a81c707e2107403c80bd011e0b4416c807d0f9e020c13f898f034a23e48a8889b00ba05dc4928a9304d1017600a898f11f2226c47b923705d6017414280c503da25540fb867b04fa3a0c03780fd0275023e0e38079017a1074053825d04b6023c4b482c9010600540e383f104fe263c0d288f7016a48dc135806e811f09540bb841d002a071c1f88079017a01f413f9093050a06941a781ed22a205d4037407d9372258203cc41d014e01e202bc4bb027500f600381c70002060c01e805700fa055c04789b90105023e04780bd15864922047c223002a0fb41018939034a0a1c391808b86a605da03ec057002a071c053841d07e224e40d287ff1372020c0c38e75114e239493a813b076e0ba4137828b015101e60ea8c770e0a5ccc03e808280af071c02b81d518ee020c03c80a7083a1c14b99807d834a06fc337827102f101e6037805718ee06fc9248691223a07b40ea8083038e055c1128a55004a06942e586650152442c263908680af005405e80570106117c03781c708ee01cc0ab80a700fa03cc03c817705ba0d3c1d689f880f3107475d8e3f00f25c2a03ec1c700de01cc0ab841d014e07cc09d92f301fa22ac03e81771d76024c45a825505f24a3c0548a9307e2138c7ee8f030a1e3f6a03ec34f1bee15c2039c45f112e0bdc47b405780de00540e38857275a4bf49dc896101e604140bd87b10ffa14dcb40822902ae0894195403d800e00540e380010306007c0478057034a00f449c806f2f4a01c605e835f002a11dc041926d037e1b5c09d92f300e2229c47283b1076605ecb1540718cbe07cc1af845b08ee4bcc07e86cf114a22a4453923710be239447b8185062e0c74439868d0b3613a4503403d802a023c0e386d7127201bc03880a700fe036c01e928f013600f4053807f01b608e43fa80a9058a036201ec07f014e049c04181f5003e116c23b8073007a05dc16e834f00f901fe0c7865301ca086a03ec01f06be02a406d81bf0fea08e43268ea722ae4654439888303b62634125905905aa0ebc413403d88e200f4b4d80e3011607b410d81bf0472086415d80a90c9a07841274073814e0a2c06d809a80e301bc00a81c702ae108c2ee4057838e001c00a808f0002060c2fc8037003e0d7c22d84770066020c0748543072a05dc0df87f5047204ec0f686af0b5a1b2c2a889b900de0d3c16e8ea51d4e0cea019c7ff045e061c92280f311d20ae44a18070800f071c00081832a3e05dca67801f000e06943ff88472a02055c01988e311d22374455894300fe08e46f6805701063ad40c380f3057201c607b80a880af02f40f9950102ae071c1af951f02ee121c13c83f7088e2abc0378225051211f4b36834d1d0100ce0ab81c70ffe4914087808300de121c58d8278800f00040c194cf27d2107c00388c9108e00cc3fe8489069100ce00f81c72a3e05dc0ab824d07d60d7c230805711c6237403f837d0fd208e409c865f0b6625fc0f680331bda032c05e403382ae547c0bb829d0065015e0ab81c7021e00ce04e806e800f00040c181c7299e007ca8f817727d2107c0ab824d1bb2020c23f83eb06be118446f88e500fe0df43f482390272197c2d984b90be21a4440d88470066043c1d983b5000e01bc137817b05720d14a229530806720448a14007883e055c1f5835f021e0ed4037817b2a1a041c0f3844503ad000603980150066020c000800700ae02f422f81c7034a06040fe83ef08ee1b6c97e93b9254225843dd87bf02761ff4037844f02ae01f416783b5003e0d7406a817700e20954236893b0395035622f81c708ee06940c083ef14ee06fc0d9834f1366371447d81ed112a1aec759880d1df607c43f681390be901f622f84770302113c0ab83ef11d223944a188fb136605dc0388393003d01c612a805905d202a202bc1a50366015c03e816b02ee035407c80a90c8604ec27593b900e24eb452d918c81f302ac3298789023a1f543eb810d021215b44b340d5802a0d3c4dc806e80fb06940d98dfd00fa06fc0f6863901aa02a4338910b01f103560fe80ab0f1204743ea80170c4604348388495047d015e0e381a5002a0fbc0d9815700ae37f412b81bf02ee18e41a984290ce645ea02bc0150366108402b805f8212215a02bc157038e015c03789e5292604342f286910e9e06b202bc31506a20a2477c4007838e01cc00a83ef0066020c0d9800709661c34037805700be055c11282890842171a02fc0570966017c082842501aa132432987f50621) (ReplayFast.packedGroup 6 0x2fc0f68595037d031605e8159002a000c0628f4d253a01bc1308082818b020c06280bd02b254d400a8003093a23dc91b820d01e6046a106c2ed1d05056600a806f017a117c23c818302b2082e182808282b311e40ac924b037d08268da91a502d646ba102c8810c1a098a101d0cb217a05ac86d41fb82da47e20fcc6db099e211c65680a9054a260a0fbc2432b26060a0fac07d2291064e3ac8587032504c60b98130821b0a0cb9e407f821a01fc63383e918b101fe9b4807e83e754dc234844d114107a62cb87bb14710666027803c832706640c941e78da24b1a0ccd3290331078600784e483b739bc883811c80e3120403841d78fd202442338a29035a5e3cb7041d3ade20e74b968ee6839f4734a7e9372839b117451a41cb8fb61daa085d3ad25fa4ee442b8123021507263318036838f196442041c5a85633da0dec1bd038a475c0b2920a838b05c40b191e2837b47f48e7810923e906be0ba816b23ad066e10393ee811b141c04641998a0e074a0cac5070999064e28384f28077149401d418f8a4e00ea0c4c59d0075061e290803a830b147c01d41818a5600ea0bfc51b007505f628c803a82f3145401d41758a2600ea0b8c511007505b6287803a82d7143401d41658a1600ea0b1c50900750576297803a82b714b401d414f8a5200ea0a6c46d10f102de20b80b681f714fc07d414b8a3e0c8a0a4c46f0b25050601a8240827f02ac1454137ab7e0c0a09ac14f02b500de24b8036824718842df4115908a00a2087c3fb07de315a086c94705be2b8a084c51d0075041e122820906a2058a081c0a3004205c207ec2f10e620c6c1aa88d511a625d4480940881f7090c33492de81f33b0421240a1849206ba04bc0a1012e00aa07bd5f9256503664ae80d90372070c78a40218042006c08840eb83ca090c1598a1481b711344f5925681b340947f081bd1e1d0296052854f0075035e85790a91f82088485540d5907a04d2068c6451465032e425813681774aec2144079884e05cc3fa823901a201e480840b58b7202b2054c2670cf21fd40b9823900f240b204dc09b0816101c1fa8b1081370b84b6c4087810e00ea049c54d04ea00ea01ec54b116e00ee01d803d1ab100ee05480cb007501c60a082a2807700ec04980b5176e02ec6da86b31ae2589c6bd840302823094054809b090201c4b498d7c817702ec691403b80762ca205dc0bb184a024c01d80b5176e2ca46bd8c6f028610b406a8d4502461b3c6ba40d59452212405440bbaafe02a2049c0a91092035405d809318021224bd540bb81ae02a406c942b0176226491b86cf25ea351497980931452335a06cc093113248dc68d8d731cea28a46a240d7815253fc06a80bb0126227444a84891a4635ec2338a290c9e12b46a283e3016a2edc6128d7b02fa454a06ac0a901975dd4424933f0196187c37c40cb909200ec06740bb815200ec121853100762b5c44c92370175024e049889d112a02a401d80b5176e2ca46be8645146605ec0bf97751849024e054884906de032c01d80b502e602a40498ff8819753fc05440bb815200eca158b2325e62bf201dc03b108e1bec65e403b85d602a499b841f082a106c05d8c5b019602a4423803a817702a499b84151a8a106c20f80b5176e0bac42380bb0ea6032ca7f8d7a81971b4c99f84892856588c75991092d0902ee20a8d45083e02a442380b5176e02ec3a98c7a81771bd4a7f8bd72ebe31f205ad581015101c63698070807b00f490e80a8807b02ec67680a9108a1b4c1a78351197a32040658d4501b2035c3ea80b50fae1efc6b8879d0f5604a46ba802d007a08cc41b87e11afa035461290f72ebe35ec69186b508da0b1c75b403d815256045db88450da6125c9dc883f184a113497988a51136368c48d80c524b6348c01e930881af02a442280d901963514ac08bb70da6035c9dc883f107635d46128443089a1f24979951d061e22946b880c513a103663d287bb0fa5035e3fe87850efe0fc405488450da6010411987650fb635f406a8c2521ee39d4b3e8d7b114e348ca81889508da095459493b31df503564228347019d032e42286d3107102eea1580a8816b1eb43eb409dab26090a028c0e302d621dc028830c813750ac676409382725424139408f8d26443a03fc3f319fd01f603e840507fe064a03ec15d07f605b203cc079031206640a581c480f3094c0ca814880e71b2c53d40718cb64dba02ec4e32f0e138201ec0370077198c37c40338a0e07a2011c19b100a0da49cf80fa802711bc25993ad092a017c4dc96611d3640e42c980bb0f321c6a003c0070326117c0a4400788b6118c0a640018002060c0e38007002a11dc1f8801302ae008c01980bd007a05dc302803b11ee06fc466816500ba020c13f807322320694037892303d901764dc885700de03cc15b403d88be11dc391813b00de0d4424d88f7246e4bcc0418857048e4eb201dc0bd002a071c1f884770c0a23dc470803b034a1ffc13f89b9275a0c94037403b802a11dc30288fb10ba23e444d80bd0d62117c1f897a50dae020c0399119041a01bc0f695870f86040c3fe8801104602b4b50403388ee07546d0911d2b3e31dc041817703da03140df860511ee23e449d891f294e06942e586650152106409d40238026055c0038015038e0fc40008183003e108c01d8071017a)))) (q (q (ReplayFast.packedGroup 6 0x218a03ec7d714b25bdc9874079ae0e012602483a680e754ec21c87d6807700ec00040718e861d7a02fc6630cbe001202ac78b221204aa023c5450df1010e0f2954d05c500ee58c8005025a000a015c177069e01ba011c66d013900760668002802701ec190941a800b004c0028001003a005404181bf034a125c001816901c6008c24b8183051a051cba0801f246e2af447b808b0941008e717811e803b004c002801d002b06940418001002a087c91981b12d2a565400f806f030601c405e401d802606940df8005010605dc00084970006008c23d8001069e0d4c0378157003a060c0a391cb0ba2007a011c17702b2060c06682390fea007c1fe9183082e055c02396768027001400085f725f225e42ba821f0f621f2c03780830276004cbde81768027000c23880e307b60c3a002c005005607da002c055007606cc9d6800527720154371828d002619cc55482390fea5a248dd400580aa00ac14693ad00be00140118013040e08e43fa819d084a42d2011c07310ae00140898105275a07f436080230202013c0218a471d1e029401e80c1292d010e0028857020a4eb4080804f00e60924089802b03ee141430f803d0a9202dc0d3818d030e3c9a011c6c100aa000c42b8113020a017c9d6802b03ee1b6c24a81fd0ce608140d680f31dd6024c01180db0ab21e4c523804311125a22039c05500e5001602a800500e7269c01dc0030001001608f8857020a4eb436d81fd0076291c0c88e8f0f7601e40398e0f0132194c0998005019101e642b8105275a05944f1820480e700ec74787bb148e047c42b810500be4eb401586db03fa01cc06481330132001a01dc11f10ae041402f93ad0056015436d81fd0a0a048c418803b00e6000c06486c10e121c44abd9789033e1e4c04b80990f161f42039c005029202ac11c87f50cf206f201dcde12dde1d7a015c6db092a07f488d95ed275a215c02f820503160414171802b024655ec75996db0342032400281d5040e08e4329866f09be00ea015c857020a4eb40c582e300be00ac24a95ed040a291c0cc811e8027095c0b381d50025015624a88472f56211c9dc84cf0db612540fe89af00e64eb402a8123047a4f4c0a28653015101ce02a8847099e26bc11e81f9015201e425882050ce6273a02ac4cf108e1b6c0fe86c1021501460199123032900164d3805500a21b5435c8135265a128c06e80d303520012028c051020e01544dc80e90a8607540938e391c7a055c0f6801f037e01bc0d285ad046a213c039813a80ab133c03e805500a2041c087909302ce08aa087c07d00aa014402f81550d22041c4dc81b70372043c42b8105022605220dcce3307be0a220dbc05502ad043e8418f1d053229648358ecb023d015602a807c80ff116c00a407d80fa090c26781b703ea038c9b680dd1372133c087829b010a108403f9092836f01f40719581020f26e408380e8821f038c9b680dd1372133c35c829b036e108478f807f839e043c03f407d8486133c4dc81b900a201f40748107229106e699686b90daa455408294eb08862a6c10b41b7822608ec7fe81d1094505b641791c081d3133c00a4051ad360eec6ff80e301d21a4412b966700a22a6c14b4165a9921f4201dc16d00763da40b28f74807705f401d91ce82db478c8fe816d1f0d069e0d391d31ec205f48e441a7834e00ec0b691ee834f3db40b28f788347185c27e418d9e4205e485d4109830e3caa06cc7d500f600f2063c0ab2b9d02de96f80b7018e03647b0948702ca3db2063c17102123d7c786948703723c4a00ccaf50bd21c1c0638019256505ee5e18b5b06d62e1a0b0cf5d235a061c8dc41598812073208dc11b02a305440b181791ed505467bb818723a1046e7c181fb2179045eabe839f2d7a1e2a079ce9b2cc203c2063c70909b21562062c1c7107d030e90d815b241902de0e1803b02ba060480a92df204d028605091e5241a061c7c440a18142476c0c08f6a8143042401d8f8280c74324871816321ad015ea588e0f023d008e08980a0800f080c00390c102c6433a003c18502ea42ea001c0bd000e005488d80630046015c09d800308be127c47b923725e601ba02bc0072236020a011c01500c6015c05e81ed004601bca5781768047018c00a8023011701bc1a881568047001c05b8007082e029c00a803712f21b5c01187bb018d018e00a828f0116018c00a8007223615d401b84110e461f0c02b80bd08be460425088f902ee226c6eb81eb034606dc2c682b4811700540038575006e1034391808a80c715d40038015006e1034208872300c6022e045815680c70a3c8bc4057802a001c02b80c30aea00dc1b0841128f605440314057800e005402b80e712561eb44fd8a93250e1d2c16d81a70f7e01040628023006d031620880b702c1015e003911b010605dc00a805700dd02fe3c28e6880c7018c0a9818d12f5001e05f89b9018a0a342ba800701e6087c068818281e71f0c4fe90b9100610ac3ab82e706261f52062c28d017e15d439180c5030626e405e821f051a54d4068c08311960692062c11713fa42e485288030792103c161909102ae0a5415090f3210102fe14680bd017e031400a806f0306007c9d695fb02f60694068889511f613d2062c015017e000c003820b00dd02fe05e8159002a03140fb850102ee01bc1a784791b8a) (q (ReplayFast.packedGroup 6 0xfe08e811f007e02f49f487f50fa61f5c0af8427209607cc00680ff09060cd4257928d012220844e19028807f10ac38790aa8077036c3c487d100de00f2019c00901ba034408f811d004600ec06580bd27d21fd4b2187d702be109cb1894bb0a7e07cc07f8483095e4a344e1803f1f0200cc7b4403f81620242019c55f00660f3c784403b8076008c06e87f51e5a531443d403b81a210ac066964280270374068801302a605ca009c00900263c2c8048141200a14cc29f9007201620bc835801d85f604ba009c00900261f5c29f801d212a050484c401d9e963d242af872f007e0142009cf1d004602f406881b50382426481d9093028210ac21283c7212a016417d81208013427c00980d101ba1e440b98043023e081c109804b01ca0474b33801d017a00243e8878900a5002607680d101ba05cc04b8e530182002200ec10b0fa605540888337067e07fa009c0230086047c0098043003a02f4096815f2c861f5c08e853f03e602e407f80f0803b010c06d80d1023a0ab416b842b084a0f1c3c480590fa201ec01e812f01ce3772009c0dd0fea010c06d80d1009e013406f80e1003a047415680132c2e10aa00ec0db01ba034405e96430fa61f5c08e82d700f6297400e803a80a710ac38790b080871514018c0cd0fad007600e90d10062010c09c8f93002203441218f7d05ae0ab496e8f4300da064c3e68f8e808700c400885490e7a019412180530ba900c600e81470ab63cdc7be80110a7e00cc7b3401da1a2017409c803100860ab4165801c8087004400e8043059603440f740318062156c0308011008603440a340438046010a030c86724f20044032853f218635e483c403180c200c409c8011011a0204540405da1a201840188139002201741218077011a020684f82d7055a0a7c96e908c80ef004412180650a7e036c030813910ce219495f8901023e047484f90c305ae0ab486e92dd0326423487a829f1c1603049de8315074a01dc06482311dd6025c04c80f305d623444818ff5084a095483c406582722bea02ec01101a217542a4873d00a7013c0ac401180223cac0bc90dc802300448684039821e03ea017c0d30245006600880191ee63df40ba8f8a803300640ad817924010066907817f23e50046008810921b90046008803900ca4a9c861801922de00bc14f9198805f4a9c8b78e5300fe049ca748df520c643e41d78027117a230495f938300a617e4080861101d237949e9949b20623ed48a2858b005e1c94383825125660dbc3c8405380fe37d487c92a722de53a48318027118621b40d485e3011240c200cd0c32e9a4adc00781072e0d004672990c3094e040400c805d0022003c9598e5f0e0e137c2ed805280cb00e47b38f8b0e7a1d9c032858509c5019604187670e7a394cba692b7254e0e8c080800f1e863c1427280e902d215bc7be809d1e021f349e680b31f1e0a4c0324039835e3d9c03f81ad0c3a00e4a4882d7034d00e60d680e929363cdc396861d1e2e186c87c861102021ddc72993d31e024a9c01c8f430102009c45e92bf04a20dbc4078f91275203da0d6c1a90bc206b47c841af82b6437200cc01925c906b66fa934e835313fc0d484fc824f017c071812709fe06a638381e0834f090c071805f077106960d28175030a404a0d2d01f02c6405a0bed20502b63dda0b8c1a502fa3ddc0b88f8282fb06040be91f8834b48347c4817923fd068606482d505b25e14951419f816e038c06e813b019d067614184e28337032405b80a901a619d20ccc0851336056c1834197907a04c20cac195032e06140b19202832f473c0ba91e6832306448134195a42206bc8fa416ba3ee484c0b591d8832340740b5901483173c84843829920dd00ce01991231af1011e8b4829f1ed50006023800081eb03d40004023804600020c1c1c9000105de0f4800082d3079c0004167838a000207dc0fb0001032e065800081ff03fc0004115822a0002047c08f0001017602e800080a7014c0004121824200020b2c2cd0001057e160800082b34d0c00040cf819e0002097c12f0001055e478800082ab0e2c0004029805200020a9d5810001016e02d8000829357240004147a906000209dd4ff000104d699f800082674334000412daa120002095cda70001049e704800082475014000410fab260002085d5410001041e9c08000820b4bac00041018da20002076c6ed000103a632d800081c719a400040dd8cce000206dc6610001034e35a800081a319b400040cd908a0002064c6d5000102f64248000816f1be400040a98dee000204ec6f1000102663778000812f1ae400040838d6e000203fd351000101be172807b023901263698000801700049c086b7001649ec2be80492ac9010e0009483048500ee00084870daa5124bba9001206e3c4415581d680131a942ec8008805750ac000401fa996000200ec11f01ce3b2a00ac39f1c020aba002c83d065e4fca001c48902890006000800301da000c01d85f70029000e03784970002001400e800302a65a6c00f95cd043a057c0bb819b01a6065c222844700860b4c20b802b02ae4db4b3b406f892e0a340c1803b010611ec000807f02ee117406883050aea01ba03fc4970002000c01d808308f600140b4885100de007c03f830481271f5c3ea811d023e01ec06c80931d3a19ac9ea408b8ece) (ReplayFast.packedGroup 6 0x3482e4017819a1f543df801700061e74016804900260054004802b106e008404187a90f5a02b40f884730fc60492010c01d019a007c001804900b600ac0038243004215043a18e9d15de139a010c01d000e00ac066804900b6000c004801500261f543df80db00de00f4055832f2ec210ac06a401d819a1f543df80490026007c00a80090006016c0158007028e027404782430052007405280f50c4a02ac19784250566065a00fc0150012000c066804900b600ac003815325fa052424a87c9275602dc01194492e025a2409f870f000a04c200ac003019a012402d807f01b6005497e8149092a08143e49425003e05dc3a18745007a00841cf83cb2755008624a8153000e011497f93aa803f007c0668003002a052497e87bb00fe036c7598032803f0334024805b000600540a4942525fa1f243df807f01b6081424a81fd001200ac3d6846d025205bc062836505fe0bf413d814d007a02ac05d401580fe002400180cd0092016c0158007002a1e2405587d5003e00c401b80f9251e41c4010403780fe00540558789019a000c02480db00b601240668013005602a40878029008100c6055878900060334024805b005614e43118021807a3a74500401f819a01240bb840f017d005603f80db0012000c01580cd0092001c00980370e0e1e0c152874105061d143d580412ec2007c759801507c6001c0668009000600dc015807f01b601240098783054a0a0c3d58041010a1f543d882430c62016c01080312a6a1302018cb790062010a00fc12b003e10a4b9a4021800e090c02480cd00261e74015802080872e945b18b79169e14d45be40418faa00f402b97431f9900de0018049019a004c03f80db0012016c015800702ee10a401b87bb0f7e1f2402083650086007c221804f0fba016408e879d005a028c06c843709cd016600380090852026c9cc853b00b2044c7d290af2156052c8534059800e0024214809b01ad010e01b87bb0f7e01041b28003019a01240bb8007001210a403f80db0f3a00b441b81cb008611b4019405781b20462021c049018a51e476e4037800e0024066804902ee10a4009807f0006016c015811510821f5422584430a8a49f4a6d839b020626d408c4033821e1eba018c40902f5008661c8021178d00a603892c31d3a2bba010cccf0042356c67389c51ac100862048cf900d60dac6c04009819a012402d8003026a509408287c92b2a122400380b70266547c06d806f2f56008c9a5817305063acc01e955b00420244410800920664064814811302963e6a010c0cd026a02dc06d81052a3e000c024813326963accaad93e907921f2403e4009812220848198fbb205208848104003819a012400380310f061e240bb8003001200c4199807e801b2b9c0778ad28013001c066804900621e0c0bb8789013610a4009805b0056003400f93b90896110c08180a30042536403f8789000e002429f85452a6627ec50a8242801b03343e980310efa0034024878302ee00ac0038801106e00a4b3093ab014500a6018877d001a03343e988370f061c643b281cb0092004c3c4805b0056001c03f80092dda4bfc9d58102803b3b4c9618950800f001c03f400d819a1f5c3e98783133d001e01b80d100be0074066802901c6043c02b809f014e02540ef81d903c6001c09186930d2e5b4c021800d04da0174019400d80922adc02c800d088a112c06240598fae1f5400b805912be1d143df804102d61f8c1ce405d84da1d2493e830902d5010e1cf81170fae4e8403481dd14c900de06680e3003a078c9f4809f014e077c003805f0fea01cc8398153057e00dc8c99029008646da02cc0331026065200ec10f00be03440718057003a5d3402ac0cd0235014e8fc9205030a4742028cf6b02b647a201fc143007d013eae181d2809b040406d809c809700bc33a403f834a064201dc03f02fa00ec0bc8f8c807f48548fc817f1f0500ee0ba817c806700cc104402980ea00a2019c03f02c606148d8400d873a0e7c2368de2800f034402f80e3001a00ec00380790066029c3ad81150f9a4322019c0d10065001e07180d10096017c06881db000d00ee01d81230d2202640bb403b8076017c00e870700760344071805f015e001c025c10f00ad00fe8d48175234500ee01d93e9001a038c0688079007e077c0ec80a700aa1cecabe873f0096054c0c1404b90f6406489a91ab2312010e154837518b100fe068805f2e9a038c03c800d031900ee06881e30067038c087805700be0074ba680cd02a100760668092801b034402f81db030a058c867801d01a2058c02f81db001a076481f81e303be06cc019873b1fda434c21990a880670344053878b22121d8c08a401d81a2017c00e81db02c6157c86840299cd6518c3ea401d81a203340c28187098a017c00e8f8d2e9a054200ec0d1019a017c00e81db030a058c902401d81a2033405387390f9244240144013812e02a2006c1871e45002602180dd01a2004c019811f023a02e400485330a7e1f5c3e880bd001a007406380592f021094140833d03420442006c7f5259e412c215870f28d202448d9816d2255002601180330026002406e80d1007600fc0a0800d27d21c3c853400d823a047c2158427017a120c3e987d702be54e4257928d2096003407f89c30096062c410404b8fea4064801829f0121))) (q (ReplayFast.packedGroup 5 0xe008800f002a438c002800b23a23f7c0338589027a24a498880030bf2187c27b875d23d90016871818900090056003861d019d002e0cf8113000e19d40af800b1c1e018a009c4c5016e1514031400f801e004c03a9445223e1f52009c063001e00460088101027604cc7074011800e033a007c01d001e1ddc01d8011002e3e0c0c28f6b0eee00ec00380150cea186c7cb92b32752004a00bc18f02b6476c6fa9219101e114c90b4015827613f2008c00f0eee00ec00e8771002a063c0ad91db243200444c240158eee00ec3b88f831f2e06147b580110027203c7ca40118e0e1c4c2f087f0801f003c7c18f8d00221d9c08780128023003c7c68f83002200547bb974d001e3e340088f83002a3ddc00b94c90239005e00e800f1f1a00447c180151eee186c12c401589d2004e001815102764b7a008c00f1f1a00746e38f83010600440a8873d0026000c30981010d4a15541194011803a020c00c400f803a003c90a80111302266c01c4013802a000c080813b016a004c3174011800e07dc00e811b1bea4864ba6813b254e45ac95b91db006a001c82280870376266c01381610f2222f4a45836f257e0c64839400f803a411400b800f0236001c3b381a3030e3b140028189254e4adcba68df5074645a400d85f9027618448f68fdf075e16348f587c90022462c023827701fa406c89c95c50f22522c45c809708de0e1c2fd82012c160c4a007c01d208a05e44c08007021e003a00cc1a30151003e82a92df0486003c09d81b52516408a00bc187003a001c0288017048652440cc4017830e014401d801d208a059477a803b020204ec30d861127a6526c91184371f6e451c9538017003100760b880a1003a007c010921503023e32010c15d029e3e0a00fc171014200740618f88803b5d34080813b013a020c96f4017a2e21cc417a8300802b4adcba6800f02765c1a001c007005e000a009cf5310fd0036003804a801300040ab819a800b00bc006807f019a001c0048105026a122433a89831bea4be4141814527f61e1400987f5000a0652009c0cd001a01fc003802f001219d40828983050604d46fa959527f61e140b98d2d161200fc5c8400d821e054c5e18d65000e090c204816708f23fcc0178d92800b1fac6c940038cea01fa000c01f002a002400180cd0092016c0038013000a1e0c3c487c902ee10ac3878137002e020c3d6959d000201348e6800c802f001c066804900b600540048013000a1e0c0bb8789085605cc00f80b701b615140d580ea800b001c066804900b60054009801f0012000c015801d01b6005c0958425056600c40128005001b06ac3fa81310122) (q (ReplayFast.packedGroup 1 0x340028007023a00f4a64861b0229001e0668002800b043c00380cd0056000c086819d00122bba001c0b70002003c00a8003098a438c0b1801300a5) (ReplayFast.packedGroup 0 0x201fc00280030132048a002c007000a0152003c08b00fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38718 : (runProg 6 (evenMask 217) (s38718,get4 s38718 0) p38718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6663 := (m.poolC false [51, 57] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h72 h80 h88 h103 h104 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3037 127),Z7210,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4306 u62 62) u126 126),Z7782,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1428 60),Z5237,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2198,Z6146,Z2198,Z2198⟩⟩,⟨⟨(R u65 Z130 65),Z3390,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z970,(R (R Z4582 u62 62) u126 126),Z970,Z970⟩,⟨(R u29 Z1567 29),(R (R Z5380 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2300 45),(R Z6403 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z323 u8 8),Z3619,(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z323 u8 8)⟩,⟨Z1138,(R (R Z4977 u62 62) u126 126),Z1138,Z1138⟩,⟨(R Z1814 u103 103),Z5588,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2495 49),Z6726,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z522,Z3823,(R Z7639 u88 88),Z522⟩,⟨Z1330,Z5106,Z1330,Z1330⟩,⟨(R Z1976 u104 104),(R Z5789 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2664,(R Z6860 u104 104),Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u60 Z3072 60),Z7262,(R u65 Z28 65)⟩,⟨Z722,(R (R Z4362 u62 62) u126 126),Z7840,Z722⟩,⟨Z1460,(R (R Z5266 u62 62) u126 126),Z1460,Z1460⟩,⟨Z2231,Z6238,Z2231,Z2231⟩⟩,⟨⟨(R u72 Z179 72),Z3458,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u72 Z179 72)⟩,⟨Z996,(R Z4627 u103 103),Z996,Z996⟩,⟨(R (R Z1631 u16 16) u64 64),Z5434,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),(R Z6474 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z406,Z3675,(R (R Z7511 u64 64) u88 88),Z406⟩,⟨Z1160,(R (R Z5010 u62 62) u126 126),Z1160,Z1160⟩,⟨Z1831,Z5612,Z1831,Z1831⟩,⟨(R u113 Z2519 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z555,Z4066,(R (R Z7687 u64 64) u88 88),Z555⟩,⟨Z1358,Z5138,Z1358,Z1358⟩,⟨Z2035,Z5875,Z2035,Z2035⟩,⟨(R Z2757 u56 56),(R (R Z6933 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R Z3261 u125 125) 127),(R (R Z7302 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4415 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1483 29),Z5315,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2250 60),(R (R Z6307 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3503,(R (R Z7447 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1019,(R (R Z4704 u62 62) u126 126),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5474,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2381 u126 126),Z6554,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z471,Z3721,Z7537,Z471⟩,⟨(R Z1195 u88 88),(R (R Z5045 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1859,(R (R Z5661 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2553 113),Z6811,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z579,(R (R Z4116 u62 62) u126 126),Z7720,Z579⟩,⟨Z1391,(R Z5166 u103 103),Z1391,Z1391⟩,⟨Z2136,Z6010,Z2136,Z2136⟩,⟨(R u120 Z2820 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3339,(R (R Z7376 u64 64) u104 104),(R u1 Z92 1)⟩,⟨Z926,(R Z4484 u103 103),Z926,Z926⟩,⟨(R u29 Z1505 29),Z5345,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2273,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2273,Z2273⟩⟩,⟨⟨(R u72 Z286 72),Z3572,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u72 Z286 72)⟩,⟨(R u93 Z1076 93),Z4940,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,(R Z5524 u103 103),Z1760,Z1760⟩,⟨(R Z2456 u64 64),(R Z6619 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z499,Z3763,Z7583,Z499⟩,⟨(R u93 Z1281 93),Z5076,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1937,(R Z5725 u103 103),Z1937,Z1937⟩,⟨(R u49 Z2591 49),(R Z6840 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z607,Z4220,Z7750,Z607⟩,⟨Z1412,Z5209,Z1412,Z1412⟩,⟨Z2176,Z6074,Z2176,Z2176⟩,⟨(R u113 Z2933 113),(R Z7180 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3043 127),(R (R Z7230 u88 88) u104 104),(R u1 Z11 1)⟩,⟨(R Z692 u16 16),Z4316,(R Z7799 u104 104),(R Z692 u16 16)⟩,⟨(R u60 Z1432 60),Z5241,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2211,(R (R Z6174 u16 16) u80 80),Z2211,Z2211⟩⟩,⟨⟨(R Z162 u8 8),Z3413,(R (R (R Z7415 u16 16) u80 80) u104 104),(R Z162 u8 8)⟩,⟨Z983,(R Z4590 u103 103),Z983,Z983⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z5395 u62 62) u103 103) u126 126),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2306 45),Z6422,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u72 Z331 72),Z3635,Z7492,(R u72 Z331 72)⟩,⟨(R Z1142 u88 88),(R Z4983 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1819,Z5592,Z1819,Z1819⟩,⟨(R u113 Z2507 113),Z6750,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z536,Z3854,(R Z7649 u88 88),Z536⟩,⟨Z1342,Z5115,Z1342,Z1342⟩,⟨Z1984,(R (R Z5800 u62 62) u126 126),Z1984,Z1984⟩,⟨(R u120 Z2673 120),(R Z6868 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u60 Z3077 60) u64 64),(R Z7269 u104 104),(R u65 Z32 65)⟩,⟨(R Z746 u16 16),Z4372,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1464 u124 124),Z5278,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2238,Z6258,Z2238,Z2238⟩⟩,⟨⟨(R u72 Z185 72),Z3464,(R (R Z7435 u16 16) u80 80),(R u72 Z185 72)⟩,⟨Z1000,(R (R (R Z4643 u62 62) u103 103) u126 126),Z1000,Z1000⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5441 u62 62) u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2330 45),(R Z6486 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z429,Z3689,Z7517,Z429⟩,⟨Z1170,(R (R Z5019 u62 62) u126 126),Z1170,Z1170⟩,⟨Z1835,Z5619,Z1835,Z1835⟩,⟨(R u49 Z2524 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z560,Z4078,Z7691,Z560⟩,⟨Z1365,Z5142,Z1365,Z1365⟩,⟨(R (R Z2055 u8 8) u56 56),Z5954,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u120 Z2772 120),(R (R Z6944 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3300 127),(R Z7308 u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4432,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1487 93),(R (R Z5325 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2254 60),(R (R Z6315 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z264,Z3530,(R (R (R Z7452 u16 16) u64 64) u80 80),Z264⟩,⟨Z1029,Z4912,Z1029,Z1029⟩,⟨Z1729,(R Z5482 u103 103),Z1729,Z1729⟩,⟨(R u45 Z2386 45),(R Z6571 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z476,Z3733,(R Z7565 u64 64),Z476⟩,⟨(R Z1199 u88 88),Z5059,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1866 u104 104),(R (R Z5678 u62 62) u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2557 113),(R Z6819 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4151,(R Z7733 u104 104),(R Z586 u16 16)⟩,⟨Z1395,(R (R Z5181 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨(R u120 Z2867 120),(R Z7083 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3353,(R (R Z7398 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z932,(R (R Z4508 u62 62) u126 126),Z932,Z932⟩,⟨(R u93 Z1528 93),Z5353,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2281,Z6362,Z2281,Z2281⟩⟩,⟨⟨Z290,Z3578,(R (R Z7471 u16 16) u80 80),Z290⟩,⟨Z1091,Z4947,Z1091,Z1091⟩,⟨Z1765,Z5536,Z1765,Z1765⟩,⟨(R (R Z2460 u16 16) u64 64),Z6638,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z503,Z3794,(R Z7596 u64 64),Z503⟩,⟨(R u93 Z1293 93),Z5081,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1946,(R (R Z5736 u62 62) u126 126),Z1946,Z1946⟩,⟨(R u113 Z2605 113),Z6845,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4234,(R Z7758 u64 64),(R Z614 u80 80)⟩,⟨Z1416,Z5213,Z1416,Z1416⟩,⟨Z2180,Z6090,Z2180,Z2180⟩,⟨Z2946,(R (R Z7191 u16 16) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3055 60),Z7245,(R u65 Z20 65)⟩,⟨Z696,Z4332,(R Z7805 u104 104),Z696⟩,⟨Z1442,Z5249,Z1442,Z1442⟩,⟨Z2217,Z6190,Z2217,Z2217⟩⟩,⟨⟨(R Z166 u8 8),Z3432,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z166 u8 8)⟩,⟨Z988,Z4599,Z988,Z988⟩,⟨(R u93 Z1593 93),Z5418,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2313 109),Z6438,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3642,(R Z7500 u64 64),(R Z352 u103 103)⟩,⟨Z1146,Z4991,Z1146,Z1146⟩,⟨Z1823,(R Z5600 u103 103),Z1823,Z1823⟩,⟨(R u113 Z2511 113),Z6759,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z543,Z3861,(R (R Z7660 u88 88) u104 104),Z543⟩,⟨Z1348,(R Z5119 u103 103),Z1348,Z1348⟩,⟨Z1990,(R Z5817 u103 103),Z1990,Z1990⟩,⟨(R u113 Z2708 113),Z6875,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3242 127),Z7278,(R u1 Z37 1)⟩,⟨Z767,Z4384,Z767,Z767⟩,⟨(R u29 Z1470 29),(R Z5285 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2242,Z6282,Z2242,Z2242⟩⟩,⟨⟨Z194,Z3489,(R (R Z7439 u16 16) u80 80),Z194⟩,⟨Z1004,(R (R Z4666 u62 62) u126 126),Z1004,Z1004⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5452 u62 62) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u45 Z2336 45),Z6510,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3707,Z7524,(R u65 Z446 65)⟩,⟨Z1174,(R (R Z5027 u62 62) u126 126),Z1174,Z1174⟩,⟨Z1842,(R (R (R Z5630 u62 62) u103 103) u126 126),Z1842,Z1842⟩,⟨(R u49 Z2529 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z564,Z4094,Z7699,Z564⟩,⟨Z1381,(R Z5149 u103 103),Z1381,Z1381⟩,⟨(R u45 Z2096 45),Z5974,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2787,Z6987,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,Z7313,(R u65 Z69 65)⟩,⟨Z907,Z4442,Z907,Z907⟩,⟨(R u93 Z1493 93),Z5334,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2259 60),(R (R Z6326 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R Z273 u8 8),Z3542,(R (R Z7456 u16 16) u80 80),(R Z273 u8 8)⟩,⟨(R Z1036 u88 88),(R (R Z4919 u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1737,(R (R Z5497 u62 62) u126 126),Z1737,Z1737⟩,⟨(R u109 Z2409 109),Z6586,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z488,Z3739,(R (R Z7570 u88 88) u104 104),Z488⟩,⟨Z1206,Z5063,Z1206,Z1206⟩,⟨(R u45 Z1873 45),(R (R Z5700 u62 62) u126 126),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2577 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z593,Z4167,(R Z7740 u64 64),Z593⟩,⟨Z1402,Z5195,Z1402,Z1402⟩,⟨Z2158,(R (R Z6043 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7089,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3366,(R (R Z7402 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z941,(R (R Z4545 u62 62) u126 126),Z941,Z941⟩,⟨(R u93 Z1534 93),(R (R Z5361 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2290,Z6374,Z2290,Z2290⟩⟩,⟨⟨Z298,Z3593,(R (R Z7477 u16 16) u80 80),Z298⟩,⟨Z1108,Z4957,Z1108,Z1108⟩,⟨Z1787,(R (R Z5557 u62 62) u126 126),Z1787,Z1787⟩,⟨(R Z2482 u104 104),Z6663,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z507,Z3809,(R Z7622 u64 64),Z507⟩,⟨Z1310,Z5093,Z1310,Z1310⟩,⟨Z1967,(R (R Z5759 u62 62) u126 126),Z1967,Z1967⟩,⟨(R u113 Z2615 113),Z6850,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z618,Z4254,(R Z7770 u104 104),Z618⟩,⟨(R u60 Z1420 60),(R (R Z5220 u62 62) u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2185,Z6114,Z2185,Z2185⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7197 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3062 60),Z7254,(R u65 Z24 65)⟩,⟨(R Z718 u80 80),(R Z4338 u103 103),(R (R Z7817 u64 64) u104 104),(R Z718 u80 80)⟩,⟨Z1450,Z5259,Z1450,Z1450⟩,⟨Z2222,Z6206,Z2222,Z2222⟩⟩,⟨⟨(R u72 Z174 72),Z3451,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u72 Z174 72)⟩,⟨Z992,(R (R Z4614 u62 62) u126 126),Z992,Z992⟩,⟨(R Z1627 u16 16),Z5426,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2318 109),(R Z6458 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3649,(R Z7505 u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1151,Z5003,Z1151,Z1151⟩,⟨Z1827,Z5608,Z1827,Z1827⟩,⟨(R u113 Z2515 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z547,Z3868,(R Z7673 u88 88),Z547⟩,⟨Z1354,Z5127,Z1354,Z1354⟩,⟨Z2001,Z5838,Z2001,Z2001⟩,⟨(R u113 Z2720 113),Z6887,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3257 127),(R (R Z7293 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z773 u80 80),(R Z4392 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2246,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2246,Z2246⟩⟩,⟨⟨(R u65 Z221 65),Z3496,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨Z1008,(R (R Z4687 u62 62) u126 126),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5467,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2359 109),(R Z6538 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z459,Z3715,(R Z7530 u64 64),Z459⟩,⟨Z1191,Z5036,Z1191,Z1191⟩,⟨Z1852,(R (R Z5645 u62 62) u126 126),Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R Z6805 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z569,Z4100,(R (R Z7711 u64 64) u104 104),Z569⟩,⟨Z1385,(R Z5157 u103 103),Z1385,Z1385⟩,⟨(R u109 Z2121 109),Z5990,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2812 u56 56) u63 63),Z7039,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨Z88,Z3327,(R Z7340 u88 88),Z88⟩,⟨Z922,(R (R Z4464 u62 62) u126 126),Z922,Z922⟩,⟨Z1500,Z5341,Z1500,Z1500⟩,⟨Z2264,(R (R Z6341 u16 16) u80 80),Z2264,Z2264⟩⟩,⟨⟨Z281,Z3550,(R (R (R Z7461 u16 16) u80 80) u104 104),Z281⟩,⟨(R Z1041 u88 88),(R Z4929 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1755,Z5512,Z1755,Z1755⟩,⟨(R u109 Z2421 109),(R Z6606 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z495,Z3759,(R (R Z7577 u64 64) u88 88),Z495⟩,⟨(R (R Z1226 u8 8) u56 56),Z5067,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z1920 u103 103),(R (R Z5715 u62 62) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2587 49),Z6833,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z600,Z4196,(R Z7746 u104 104),Z600⟩,⟨Z1408,Z5199,Z1408,Z1408⟩,⟨Z2166,Z6058,Z2166,Z2166⟩,⟨Z2893,(R Z7107 u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3378,(R (R Z7406 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z962,Z4556,Z962,Z962⟩,⟨(R u29 Z1555 29),(R Z5374 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2294 u124 124),Z6386,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z316,Z3615,(R (R Z7481 u16 16) u80 80),Z316⟩,⟨Z1119,(R (R Z4964 u62 62) u126 126),Z1119,Z1119⟩,⟨Z1799,(R (R Z5570 u62 62) u126 126),Z1799,Z1799⟩,⟨(R (R Z2486 u80 80) u104 104),Z6682,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z511,Z3816,(R (R Z7635 u88 88) u104 104),Z511⟩,⟨Z1323,(R (R Z5100 u62 62) u126 126),Z1323,Z1323⟩,⟨(R Z1972 u104 104),Z5769,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u60 Z2648 60),(R Z6856 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4268,(R (R Z7775 u64 64) u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1424,Z5230,Z1424,Z1424⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨(R Z2997 u126 126),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3038 127),Z7217,(R u1 Z4 1)⟩,⟨Z671,(R (R Z4307 u62 62) u126 126),Z7784,Z671⟩,⟨(R u60 Z1429 60),Z5238,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2199,Z6150,Z2199,Z2199⟩⟩,⟨⟨Z139,Z3408,(R (R (R Z7411 u16 16) u80 80) u88 88),Z139⟩,⟨Z971,(R (R Z4583 u62 62) u126 126),Z971,Z971⟩,⟨(R u93 Z1580 93),Z5384,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2301 45),Z6410,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z325 u8 8),Z3620,(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z325 u8 8)⟩,⟨Z1139,Z4979,Z1139,Z1139⟩,⟨Z1815,Z5589,Z1815,Z1815⟩,⟨(R u49 Z2498 49),Z6737,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z525,Z3824,(R Z7640 u88 88),Z525⟩,⟨Z1335,(R Z5107 u103 103),Z1335,Z1335⟩,⟨Z1978,(R Z5790 u103 103),Z1978,Z1978⟩,⟨(R u120 Z2666 120),(R (R Z6862 u64 64) u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u60 Z3074 60) u64 64),(R Z7264 u64 64),(R u65 Z29 65)⟩,⟨Z724,(R (R Z4363 u62 62) u126 126),(R Z7842 u64 64),Z724⟩,⟨(R Z1461 u124 124),(R Z5269 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2235,Z6242,Z2235,Z2235⟩⟩,⟨⟨(R u72 Z180 72),Z3460,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u72 Z180 72)⟩,⟨Z997,(R Z4628 u103 103),Z997,Z997⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5435 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),(R Z6478 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3680,Z7512,(R u1 Z408 1)⟩,⟨Z1165,(R Z5013 u103 103),Z1165,Z1165⟩,⟨Z1832,(R (R Z5615 u62 62) u126 126),Z1832,Z1832⟩,⟨(R u113 Z2521 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z556,Z4068,Z7688,Z556⟩,⟨Z1359,Z5139,Z1359,Z1359⟩,⟨Z2041,Z5899,Z2041,Z2041⟩,⟨(R u120 Z2763 120),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 (R Z3263 u125 125) 127),(R (R Z7305 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4416 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1484 93),Z5318,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2251,(R (R Z6310 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z244,Z3505,(R (R Z7448 u16 16) u80 80),Z244⟩,⟨Z1023,Z4906,Z1023,Z1023⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5475,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2382,Z6555,Z2382,Z2382⟩⟩,⟨⟨Z472,Z3722,(R Z7551 u64 64),Z472⟩,⟨(R Z1196 u88 88),(R (R Z5049 u62 62) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1860,(R Z5664 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2554 113),Z6813,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z580,Z4134,(R Z7722 u64 64),Z580⟩,⟨Z1392,(R (R (R Z5170 u62 62) u103 103) u126 126),Z1392,Z1392⟩,⟨Z2144,Z6014,Z2144,Z2144⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7077 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3341,Z7383,(R u1 Z99 1)⟩,⟨Z927,Z4487,Z927,Z927⟩,⟨(R u29 Z1506 29),Z5347,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2275,Z6350,Z2275,Z2275⟩⟩,⟨⟨(R u72 Z287 72),Z3574,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u72 Z287 72)⟩,⟨(R u93 Z1077 93),Z4941,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,Z5525,Z1761,Z1761⟩,⟨(R Z2457 u16 16),(R (R Z6626 u64 64) u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z500,Z3764,Z7585,Z500⟩,⟨(R u93 Z1286 93),Z5077,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1940,(R Z5726 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z6841,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z611,(R Z4223 u103 103),Z7751,Z611⟩,⟨Z1413,Z5210,Z1413,Z1413⟩,⟨Z2177,Z6078,Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3044 127),(R Z7232 u88 88),(R u1 Z12 1)⟩,⟨(R Z693 u16 16),Z4318,(R Z7800 u104 104),(R Z693 u16 16)⟩,⟨(R u60 Z1433 60),(R (R Z5245 u62 62) u126 126),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2212,Z6178,Z2212,Z2212⟩⟩,⟨⟨(R Z163 u8 8),Z3417,(R (R Z7417 u16 16) u80 80),(R Z163 u8 8)⟩,⟨Z984,(R Z4592 u103 103),Z984,Z984⟩,⟨(R u93 Z1590 93),(R (R Z5401 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2307 45),Z6426,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u72 Z332 72),Z3637,Z7494,(R u72 Z332 72)⟩,⟨(R Z1143 u88 88),Z4985,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1820,(R (R Z5596 u62 62) u126 126),Z1820,Z1820⟩,⟨(R u113 Z2508 113),(R Z6752 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z539,Z3858,(R (R Z7651 u64 64) u88 88),Z539⟩,⟨Z1344,Z5116,Z1344,Z1344⟩,⟨Z1986,Z5802,Z1986,Z1986⟩,⟨(R Z2678 u124 124),Z6869,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u60 Z3078 60) u64 64),(R (R Z7271 u64 64) u104 104),(R u65 Z34 65)⟩,⟨(R Z747 u16 16),Z4374,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1465 u124 124),Z5279,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2239,(R Z6262 u104 104),Z2239,Z2239⟩⟩,⟨⟨(R u72 Z186 72),Z3465,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u72 Z186 72)⟩,⟨Z1001,(R (R (R Z4644 u62 62) u103 103) u126 126),Z1001,Z1001⟩,⟨(R Z1654 u88 88),Z5443,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2331 45),(R (R Z6490 u64 64) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3690,Z7519,(R u65 Z434 65)⟩,⟨Z1171,(R Z5021 u103 103),Z1171,Z1171⟩,⟨Z1836,(R (R Z5623 u62 62) u126 126),Z1836,Z1836⟩,⟨(R u49 Z2525 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z561,Z4088,Z7694,Z561⟩,⟨Z1368,Z5143,Z1368,Z1368⟩,⟨(R (R Z2056 u8 8) u56 56),Z5962,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2773 120),Z6948,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u120 Z3310 120),Z7309,(R u65 Z66 65)⟩,⟨Z883,Z4436,Z883,Z883⟩,⟨(R u93 Z1489 93),Z5330,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2255,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2255,Z2255⟩⟩,⟨⟨Z267,Z3531,(R (R (R Z7453 u16 16) u80 80) u104 104),Z267⟩,⟨Z1030,(R Z4913 u103 103),Z1030,Z1030⟩,⟨Z1734,(R (R (R Z5486 u62 62) u103 103) u126 126),Z1734,Z1734⟩,⟨(R u45 Z2393 45),Z6574,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z478,Z3735,(R Z7567 u88 88),Z478⟩,⟨Z1200,Z5060,Z1200,Z1200⟩,⟨(R Z1867 u104 104),(R (R (R Z5685 u62 62) u103 103) u126 126),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2558 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4156,Z7734,(R Z588 u16 16)⟩,⟨Z1396,(R (R Z5185 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2152,Z6034,Z2152,Z2152⟩,⟨(R u120 Z2868 120),Z7084,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3355,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z103 1)⟩,⟨Z933,Z4520,Z933,Z933⟩,⟨(R u93 Z1529 93),(R Z5355 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2283,Z6365,Z2283,Z2283⟩⟩,⟨⟨Z291,Z3579,(R (R Z7472 u16 16) u80 80),Z291⟩,⟨Z1095,(R (R Z4950 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1770,(R (R Z5540 u62 62) u126 126),Z1770,Z1770⟩,⟨(R (R Z2461 u16 16) u64 64),Z6654,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z504,Z3795,(R (R Z7611 u64 64) u104 104),Z504⟩,⟨(R u93 Z1299 93),(R (R Z5086 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1948,(R (R Z5741 u62 62) u126 126),Z1948,Z1948⟩,⟨(R u113 Z2612 113),(R Z6847 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z615,(R (R Z4246 u62 62) u126 126),(R Z7765 u64 64),Z615⟩,⟨(R u60 Z1417 60),(R Z5214 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2182,Z6094,Z2182,Z2182⟩,⟨(R u60 Z2962 60),(R (R Z7192 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3056 60),Z7248,(R u65 Z21 65)⟩,⟨Z714,Z4333,(R Z7806 u104 104),Z714⟩,⟨Z1444,(R Z5250 u103 103),Z1444,Z1444⟩,⟨Z2218,Z6194,Z2218,Z2218⟩⟩,⟨⟨(R Z167 u8 8),Z3433,(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z167 u8 8)⟩,⟨Z989,Z4602,Z989,Z989⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5421,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2314 109),Z6442,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u72 Z380 72),Z3644,(R Z7501 u88 88),(R u72 Z380 72)⟩,⟨(R Z1147 u88 88),(R Z4994 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1824,Z5602,Z1824,Z1824⟩,⟨(R u113 Z2512 113),Z6769,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z544,Z3863,(R (R Z7664 u88 88) u104 104),Z544⟩,⟨Z1349,Z5120,Z1349,Z1349⟩,⟨Z1996,(R (R (R Z5821 u62 62) u103 103) u126 126),Z1996,Z1996⟩,⟨(R u113 Z2713 113),(R Z6877 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3245 127),Z7280,(R u1 Z38 1)⟩,⟨Z768,Z4386,Z768,Z768⟩,⟨(R u29 Z1471 29),(R Z5286 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2243,(R (R Z6294 u16 16) u80 80),Z2243,Z2243⟩⟩,⟨⟨(R u1 Z195 1),Z3491,(R (R Z7440 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1005,(R (R Z4667 u62 62) u126 126),Z1005,Z1005⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5462 u62 62) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u45 Z2338 45),Z6514,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3708,Z7525,(R u65 Z447 65)⟩,⟨Z1186,(R Z5029 u103 103),Z1186,Z1186⟩,⟨Z1846,Z5633,Z1846,Z1846⟩,⟨(R u49 Z2530 49),Z6795,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z565,Z4095,Z7702,Z565⟩,⟨Z1382,Z5150,Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z5978,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z7009 u104 104),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,Z7314,(R u65 Z70 65)⟩,⟨Z908,Z4444,Z908,Z908⟩,⟨(R u93 Z1494 93),Z5335,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2260,(R (R Z6330 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨(R u72 Z275 72),Z3545,(R (R Z7458 u16 16) u80 80),(R u72 Z275 72)⟩,⟨(R Z1037 u88 88),Z4921,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1749,(R (R Z5501 u62 62) u126 126),Z1749,Z1749⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6590,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z489,Z3741,(R Z7571 u88 88),Z489⟩,⟨Z1212,Z5064,Z1212,Z1212⟩,⟨(R u45 Z1891 45),Z5710,(R u45 Z1891 45),(R u45 Z1891 45)⟩,⟨(R u49 Z2578 49),Z6829,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z594,(R (R Z4182 u62 62) u126 126),(R Z7741 u104 104),Z594⟩,⟨Z1404,Z5196,Z1404,Z1404⟩,⟨Z2159,Z6046,Z2159,Z2159⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z7091,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3370,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z117 65)⟩,⟨Z957,(R (R Z4546 u62 62) u126 126),Z957,Z957⟩,⟨(R Z1552 u126 126),Z5368,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2291 u124 124),Z6375,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z300,Z3595,(R (R (R Z7478 u16 16) u64 64) u80 80),Z300⟩,⟨Z1111,(R Z4958 u103 103),Z1111,Z1111⟩,⟨Z1788,(R Z5559 u103 103),Z1788,Z1788⟩,⟨(R (R Z2483 u80 80) u104 104),Z6666,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z508,Z3810,(R Z7631 u64 64),Z508⟩,⟨Z1315,(R Z5094 u103 103),Z1315,Z1315⟩,⟨Z1968,(R Z5762 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2616 113),Z6851,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4256,(R Z7771 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1421,Z5226,Z1421,Z1421⟩,⟨Z2186,Z6118,Z2186,Z2186⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7198 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z3066 60),(R Z7256 u64 64),(R u65 Z25 65)⟩,⟨(R Z719 u80 80),(R Z4340 u103 103),(R Z7822 u64 64),(R Z719 u80 80)⟩,⟨Z1451,(R Z5260 u103 103),Z1451,Z1451⟩,⟨Z2223,Z6210,Z2223,Z2223⟩⟩,⟨⟨Z175,Z3452,(R (R (R Z7427 u16 16) u80 80) u88 88),Z175⟩,⟨Z993,(R (R Z4615 u62 62) u126 126),Z993,Z993⟩,⟨(R Z1628 u64 64),(R (R Z5429 u62 62) u126 126),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2319 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3651,(R Z7506 u88 88),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1154,(R Z5004 u103 103),Z1154,Z1154⟩,⟨Z1828,(R Z5609 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2516 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z548,Z3875,(R Z7675 u88 88),Z548⟩,⟨Z1355,Z5129,Z1355,Z1355⟩,⟨Z2003,(R (R Z5841 u62 62) u126 126),Z2003,Z2003⟩,⟨(R Z2731 u125 125),Z6914,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R Z3258 u125 125) 127),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z42 1)⟩,⟨(R Z774 u80 80),Z4402,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z5301 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2247,Z2247⟩⟩,⟨⟨(R u65 Z226 65),Z3498,(R (R Z7444 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1009,(R (R Z4688 u62 62) u126 126),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5468,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2360 109),Z6542,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z465,Z3716,Z7532,Z465⟩,⟨Z1192,Z5037,Z1192,Z1192⟩,⟨Z1853,Z5653,Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6807,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z573,Z4104,Z7715,Z573⟩,⟨Z1388,Z5158,Z1388,Z1388⟩,⟨(R u109 Z2122 109),Z5994,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7050,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3328,(R (R Z7342 u64 64) u88 88),(R u1 Z89 1)⟩,⟨Z923,Z4470,Z923,Z923⟩,⟨(R u29 Z1501 29),Z5342,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2269,(R (R Z6342 u16 16) u80 80),Z2269,Z2269⟩⟩,⟨⟨Z282,Z3551,(R (R (R Z7462 u16 16) u80 80) u104 104),Z282⟩,⟨Z1042,Z4930,Z1042,Z1042⟩,⟨Z1756,(R Z5513 u103 103),Z1756,Z1756⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6610 u104 104),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z496,Z3760,Z7578,Z496⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5071 u62 62) u126 126),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1924,Z5718,Z1924,Z1924⟩,⟨(R u49 Z2588 49),Z6834,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z601,Z4198,(R (R Z7747 u64 64) u104 104),Z601⟩,⟨Z1409,Z5201,Z1409,Z1409⟩,⟨Z2170,Z6062,Z2170,Z2170⟩,⟨(R u113 Z2921 113),Z7118,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3382,(R (R Z7407 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z967,(R Z4558 u103 103),Z967,Z967⟩,⟨(R u29 Z1556 29),Z5375,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2297 45),Z6390,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z317,Z3616,(R (R Z7484 u16 16) u80 80),Z317⟩,⟨Z1127,Z4967,Z1127,Z1127⟩,⟨Z1800,(R (R Z5575 u62 62) u126 126),Z1800,Z1800⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6686 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z512,Z3817,(R Z7636 u88 88),Z512⟩,⟨Z1327,Z5103,Z1327,Z1327⟩,⟨(R Z1973 u104 104),(R (R Z5772 u62 62) u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2651 u56 56),(R Z6857 u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4280,Z7776,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,(R (R Z5233 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2191,Z6134,Z2191,Z2191⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7203 u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3041,(R Z7228 u88 88),(R u1 Z5 1)⟩,⟨Z688,(R (R Z4308 u62 62) u126 126),(R Z7786 u64 64),Z688⟩,⟨Z1430,(R Z5239 u103 103),Z1430,Z1430⟩,⟨Z2209,Z6154,Z2209,Z2209⟩⟩,⟨⟨Z141,Z3410,(R (R Z7412 u16 16) u80 80),Z141⟩,⟨Z979,(R (R Z4584 u62 62) u126 126),Z979,Z979⟩,⟨(R u93 Z1581 93),(R (R Z5388 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2302 45),Z6414,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u72 Z328 72),Z3632,(R Z7489 u88 88),(R u72 Z328 72)⟩,⟨Z1140,Z4980,Z1140,Z1140⟩,⟨(R Z1817 u103 103),(R Z5590 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2505 49),Z6743,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z530,Z3825,(R (R Z7642 u64 64) u88 88),Z530⟩,⟨Z1336,Z5109,Z1336,Z1336⟩,⟨Z1981,(R Z5791 u103 103),Z1981,Z1981⟩,⟨(R u120 Z2667 120),Z6863,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u60 Z3075 60) u64 64),(R Z7265 u104 104),(R u65 Z30 65)⟩,⟨Z741,(R (R Z4364 u62 62) u126 126),Z741,Z741⟩,⟨(R Z1462 u124 124),(R (R Z5275 u62 62) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2236,(R Z6246 u88 88),Z2236,Z2236⟩⟩,⟨⟨Z181,Z3462,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z181⟩,⟨Z998,(R Z4630 u103 103),Z998,Z998⟩,⟨Z1639,Z5436,Z1639,Z1639⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6481 u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u1 Z414 1),Z3682,Z7513,(R u1 Z414 1)⟩,⟨Z1167,Z5014,Z1167,Z1167⟩,⟨Z1833,(R Z5617 u103 103),Z1833,Z1833⟩,⟨Z2522,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2522,Z2522⟩⟩,⟨⟨Z557,Z4070,(R Z7689 u104 104),Z557⟩,⟨Z1360,(R Z5140 u103 103),Z1360,Z1360⟩,⟨(R (R Z2053 u8 8) u56 56),Z5919,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2764 120),(R (R Z6935 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R u120 Z3298 120) 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4422,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1485 93),(R Z5319 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2252 60),(R (R Z6311 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z247,Z3506,(R (R Z7450 u16 16) u80 80),Z247⟩,⟨Z1024,Z4907,Z1024,Z1024⟩,⟨Z1712,(R (R Z5479 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u45 Z2383 45),(R Z6566 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z473,Z3724,Z7552,Z473⟩,⟨(R Z1197 u88 88),Z5057,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1864,(R (R Z5670 u62 62) u126 126),Z1864,Z1864⟩,⟨(R u113 Z2555 113),(R Z6817 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z581,Z4136,Z7730,Z581⟩,⟨Z1393,Z5173,Z1393,Z1393⟩,⟨Z2145,Z6022,Z2145,Z2145⟩,⟨(R u127 Z2828 127),(R (R Z7080 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,(R Z7387 u64 64),(R u1 Z100 1)⟩,⟨Z930,(R (R Z4506 u62 62) u126 126),Z930,Z930⟩,⟨(R u29 Z1508 29),(R (R Z5350 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2277,(R Z6354 u88 88),Z2277,Z2277⟩⟩,⟨⟨(R u72 Z288 72),Z3575,(R (R Z7468 u16 16) u80 80),(R u72 Z288 72)⟩,⟨(R u93 Z1082 93),Z4942,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,(R (R Z5530 u62 62) u126 126),Z1762,Z1762⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6627 u64 64) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z501,Z3765,(R Z7587 u64 64),Z501⟩,⟨(R u93 Z1287 93),Z5078,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1943,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6842,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4224 u103 103),(R Z7753 u64 64),(R Z612 u80 80)⟩,⟨Z1414,Z5211,Z1414,Z1414⟩,⟨Z2178,Z6082,Z2178,Z2178⟩,⟨(R u113 Z2939 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3049 u124 124),(R (R Z7237 u64 64) u88 88),(R u1 Z18 1)⟩,⟨(R Z694 u16 16),Z4319,(R (R Z7802 u64 64) u104 104),(R Z694 u16 16)⟩,⟨Z1440,Z5247,Z1440,Z1440⟩,⟨Z2213,Z6182,Z2213,Z2213⟩⟩,⟨⟨(R Z164 u8 8),Z3422,(R (R Z7418 u16 16) u80 80),(R Z164 u8 8)⟩,⟨Z985,Z4595,Z985,Z985⟩,⟨(R u93 Z1591 93),(R (R Z5406 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2309 45),Z6430,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u72 Z334 72),Z3639,Z7495,(R u72 Z334 72)⟩,⟨(R Z1144 u88 88),Z4986,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1821,Z5598,Z1821,Z1821⟩,⟨(R u113 Z2509 113),Z6754,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z541,Z3859,(R Z7653 u88 88),Z541⟩,⟨Z1345,Z5117,Z1345,Z1345⟩,⟨Z1987,(R (R Z5805 u62 62) u126 126),Z1987,Z1987⟩,⟨(R u49 Z2682 49),(R Z6873 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨Z35,(R u45 (R u29 Z3124 29) 45),Z7275,Z35⟩,⟨(R Z748 u16 16),Z4378,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1468 29),Z5280,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,Z6270,Z2240,Z2240⟩⟩,⟨⟨Z187,Z3467,(R (R Z7437 u16 16) u80 80),Z187⟩,⟨Z1002,Z4651,Z1002,Z1002⟩,⟨(R Z1655 u80 80),Z5445,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2333 45),Z6494,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3691,(R Z7521 u64 64),(R u65 Z440 65)⟩,⟨Z1172,Z5022,Z1172,Z1172⟩,⟨Z1837,(R Z5625 u103 103),Z1837,Z1837⟩,⟨(R u49 Z2526 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z562,(R Z4091 u103 103),(R Z7696 u64 64),Z562⟩,⟨Z1374,(R (R Z5146 u62 62) u126 126),Z1374,Z1374⟩,⟨(R u45 Z2084 45),Z5966,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2776 120),Z6950,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,Z7310,(R u65 Z67 65)⟩,⟨Z894,(R Z4439 u103 103),Z894,Z894⟩,⟨(R u93 Z1490 93),Z5331,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2256 60),(R (R Z6322 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R Z269 u8 8),Z3536,(R (R Z7454 u16 16) u80 80),(R Z269 u8 8)⟩,⟨Z1031,Z4915,Z1031,Z1031⟩,⟨Z1735,Z5488,Z1735,Z1735⟩,⟨(R u45 Z2395 45),Z6578,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z483,Z3737,(R Z7568 u88 88),Z483⟩,⟨Z1202,Z5061,Z1202,Z1202⟩,⟨(R Z1869 u104 104),(R (R Z5691 u62 62) u126 126),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2575,(R Z6822 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R Z590 u16 16),(R Z4159 u103 103),Z7735,(R Z590 u16 16)⟩,⟨Z1400,Z5193,Z1400,Z1400⟩,⟨Z2156,Z6038,Z2156,Z2156⟩,⟨(R u120 Z2871 120),Z7085,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3357,(R (R Z7400 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z934,(R Z4524 u103 103),Z934,Z934⟩,⟨(R u93 Z1531 93),Z5357,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2286,Z6366,Z2286,Z2286⟩⟩,⟨⟨Z292,Z3589,(R (R (R Z7473 u16 16) u64 64) u80 80),Z292⟩,⟨Z1098,Z4952,Z1098,Z1098⟩,⟨Z1782,(R (R Z5549 u62 62) u126 126),Z1782,Z1782⟩,⟨Z2467,Z6658,Z2467,Z2467⟩⟩,⟨⟨Z505,Z3799,(R Z7617 u64 64),Z505⟩,⟨Z1304,Z5089,Z1304,Z1304⟩,⟨Z1956,(R (R Z5745 u62 62) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2613 113),(R Z6848 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4247 u62 62) u126 126),(R Z7768 u64 64),(R Z616 u80 80)⟩,⟨Z1418,Z5215,Z1418,Z1418⟩,⟨Z2183,Z6106,Z2183,Z2183⟩,⟨Z2982,(R (R Z7193 u16 16) u80 80),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3060 60),(R Z7249 u104 104),(R u65 Z22 65)⟩,⟨Z715,Z4334,(R (R Z7807 u64 64) u104 104),Z715⟩,⟨Z1445,Z5251,Z1445,Z1445⟩,⟨Z2219,Z6198,Z2219,Z2219⟩⟩,⟨⟨(R u72 Z172 72),Z3434,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u72 Z172 72)⟩,⟨Z990,Z4604,Z990,Z990⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5422,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2315 109),(R Z6450 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3645,(R Z7502 u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1148,Z4997,Z1148,Z1148⟩,⟨Z1825,Z5603,Z1825,Z1825⟩,⟨(R u113 Z2513 113),(R Z6771 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z545,Z3864,(R Z7670 u88 88),Z545⟩,⟨Z1352,Z5122,Z1352,Z1352⟩,⟨Z1998,(R (R (R Z5826 u62 62) u103 103) u126 126),Z1998,Z1998⟩,⟨(R u113 Z2714 113),(R Z6882 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3246 127),(R Z7282 u64 64),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),Z4388,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1472 29),(R (R (R Z5290 u62 62) u103 103) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2244,(R (R Z6295 u16 16) u80 80),Z2244,Z2244⟩⟩,⟨⟨(R u1 Z201 1),Z3493,(R (R Z7441 u16 16) u80 80),(R u1 Z201 1)⟩,⟨Z1006,(R (R Z4668 u62 62) u126 126),Z1006,Z1006⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5464,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2356 109),Z6518,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z452 65),Z3710,Z7528,(R u65 Z452 65)⟩,⟨Z1187,(R Z5030 u103 103),Z1187,Z1187⟩,⟨Z1847,(R (R Z5636 u62 62) u126 126),Z1847,Z1847⟩,⟨(R u49 Z2531 49),Z6799,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z567,Z4096,(R Z7706 u104 104),Z567⟩,⟨Z1383,Z5151,Z1383,Z1383⟩,⟨(R u109 Z2115 109),(R Z5982 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2810 u56 56),Z7022,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3323,Z7316,(R u65 Z71 65)⟩,⟨Z920,(R (R Z4462 u62 62) u126 126),Z920,Z920⟩,⟨(R u93 Z1496 93),(R (R Z5338 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2261 60),(R (R Z6331 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u72 Z276 72),Z3546,(R (R Z7459 u16 16) u80 80),(R u72 Z276 72)⟩,⟨(R Z1038 u88 88),Z4924,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1750,Z5509,Z1750,Z1750⟩,⟨(R u109 Z2412 109),Z6594,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z491,Z3756,(R Z7572 u88 88),Z491⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5065 u103 103),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z1905 109),Z5711,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z6830,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z595,(R (R Z4183 u62 62) u126 126),(R Z7742 u104 104),Z595⟩,⟨Z1406,Z5197,Z1406,Z1406⟩,⟨Z2160,Z6050,Z2160,Z2160⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z7092,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3373,(R (R Z7404 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z959,(R (R Z4547 u62 62) u126 126),Z959,Z959⟩,⟨Z1553,(R (R Z5371 u62 62) u126 126),Z1553,Z1553⟩,⟨(R Z2292 u124 124),Z6378,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z314,Z3613,(R (R Z7479 u16 16) u80 80),Z314⟩,⟨Z1114,Z4959,Z1114,Z1114⟩,⟨Z1789,(R Z5560 u103 103),Z1789,Z1789⟩,⟨(R Z2484 u80 80),(R Z6670 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z509,Z3811,(R Z7633 u88 88),Z509⟩,⟨Z1321,Z5095,Z1321,Z1321⟩,⟨Z1969,(R (R (R Z5766 u62 62) u103 103) u126 126),Z1969,Z1969⟩,⟨(R u113 Z2617 113),Z6853,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4258,(R Z7773 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1422 60),(R Z5227 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2187,(R Z6122 u88 88),Z2187,Z2187⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7199 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z3067 60),(R Z7257 u104 104),(R u65 Z26 65)⟩,⟨(R Z720 u80 80),Z4350,Z7830,(R Z720 u80 80)⟩,⟨Z1453,Z5261,Z1453,Z1453⟩,⟨Z2224,Z6218,Z2224,Z2224⟩⟩,⟨⟨Z176,Z3454,(R (R (R Z7428 u16 16) u80 80) u88 88),Z176⟩,⟨Z994,(R (R Z4616 u62 62) u126 126),Z994,Z994⟩,⟨(R (R Z1629 u16 16) u64 64),Z5431,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2321 109),(R Z6466 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3656,(R Z7509 u88 88),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1155,Z5005,Z1155,Z1155⟩,⟨Z1829,Z5610,Z1829,Z1829⟩,⟨(R u113 Z2517 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z550,Z3881,(R (R Z7677 u64 64) u88 88),Z550⟩,⟨Z1356,Z5132,Z1356,Z1356⟩,⟨Z2031,(R (R Z5845 u62 62) u126 126),Z2031,Z2031⟩,⟨Z2734,Z6918,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R Z3259 u125 125) 127),(R (R Z7296 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z776,(R (R Z4413 u62 62) u126 126),Z776,Z776⟩,⟨(R u29 Z1476 29),(R (R Z5305 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2248 60),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3500,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z227 65)⟩,⟨Z1017,(R (R Z4702 u62 62) u126 126),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5471 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2362 109),Z6546,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z466,Z3718,Z7533,Z466⟩,⟨Z1193,(R (R Z5040 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1854,Z5654,Z1854,Z1854⟩,⟨(R u113 Z2551 113),Z6808,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z574,(R (R Z4114 u62 62) u126 126),Z7716,Z574⟩,⟨Z1389,Z5159,Z1389,Z1389⟩,⟨(R u109 Z2128 109),(R Z5998 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2817 120),Z7054,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3333,Z7350,(R u1 Z90 1)⟩,⟨Z924,Z4476,Z924,Z924⟩,⟨(R u29 Z1502 29),Z5343,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2270,(R (R Z6343 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨(R u72 Z284 72),Z3564,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u72 Z284 72)⟩,⟨(R u29 Z1044 29),(R (R Z4935 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1757,Z5515,Z1757,Z1757⟩,⟨Z2435,(R Z6614 u104 104),Z2435,Z2435⟩⟩,⟨⟨Z497,Z3761,(R Z7580 u104 104),Z497⟩,⟨Z1254,Z5073,Z1254,Z1254⟩,⟨Z1931,Z5719,Z1931,Z1931⟩,⟨(R u49 Z2589 49),(R Z6838 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z605,Z4215,Z7748,Z605⟩,⟨Z1410,(R (R Z5206 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2171,Z6066,Z2171,Z2171⟩,⟨(R u113 Z2927 113),Z7119,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3384,(R (R Z7408 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z968,(R Z4560 u103 103),Z968,Z968⟩,⟨(R u29 Z1564 29),Z5376,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2298 45),Z6394,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z320,Z3617,(R (R (R Z7485 u16 16) u64 64) u80 80),Z320⟩,⟨Z1128,Z4969,Z1128,Z1128⟩,⟨(R Z1812 u103 103),(R (R Z5579 u62 62) u126 126),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2490 49),Z6690,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z518,Z3818,(R Z7637 u88 88),Z518⟩,⟨Z1328,Z5104,Z1328,Z1328⟩,⟨(R Z1974 u104 104),(R (R Z5777 u62 62) u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2660 120),(R Z6858 u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4282 u103 103),Z7779,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1426 60),Z5235,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2194,(R Z6138 u104 104),Z2194,Z2194⟩,⟨Z2999,Z7206,Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3042 127),(R Z7229 u88 88),(R u1 Z8 1)⟩,⟨Z689,Z4314,(R Z7797 u104 104),Z689⟩,⟨(R u60 Z1431 60),Z5240,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2210,Z6170,Z2210,Z2210⟩⟩,⟨⟨Z161,Z3412,(R (R Z7413 u16 16) u80 80),Z161⟩,⟨Z980,(R Z4589 u103 103),Z980,Z980⟩,⟨(R u93 Z1582 93),(R Z5391 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2304 45),(R Z6418 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u72 Z329 72),Z3633,Z7490,(R u72 Z329 72)⟩,⟨Z1141,Z4981,Z1141,Z1141⟩,⟨Z1818,Z5591,Z1818,Z1818⟩,⟨(R u113 Z2506 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z531,Z3830,(R Z7645 u88 88),Z531⟩,⟨Z1341,(R (R Z5113 u62 62) u126 126),Z1341,Z1341⟩,⟨Z1983,(R (R (R Z5794 u62 62) u103 103) u126 126),Z1983,Z1983⟩,⟨Z2670,Z6866,Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u60 Z3076 60),(R Z7266 u104 104),(R u65 Z31 65)⟩,⟨(R Z745 u16 16),Z4370,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1463 u124 124),(R Z5277 u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2237,Z6254,Z2237,Z2237⟩⟩,⟨⟨(R u72 Z184 72),Z3463,(R (R Z7434 u16 16) u80 80),(R u72 Z184 72)⟩,⟨Z999,(R (R (R Z4642 u62 62) u103 103) u126 126),Z999,Z999⟩,⟨Z1645,Z5437,Z1645,Z1645⟩,⟨Z2329,(R Z6483 u88 88),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z415 1),Z3684,Z7516,(R u1 Z415 1)⟩,⟨Z1169,Z5016,Z1169,Z1169⟩,⟨Z1834,Z5618,Z1834,Z1834⟩,⟨(R u49 Z2523 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z559,Z4074,Z7690,Z559⟩,⟨Z1362,Z5141,Z1362,Z1362⟩,⟨(R (R Z2054 u8 8) u56 56),Z5935,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2770,(R (R Z6941 u16 16) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R u120 Z3299 120) 127),Z7307,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4426,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1486 93),Z5322,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2253,(R (R Z6314 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨Z255,Z3528,(R (R Z7451 u16 16) u80 80),Z255⟩,⟨Z1025,Z4911,Z1025,Z1025⟩,⟨Z1723,(R Z5481 u103 103),Z1723,Z1723⟩,⟨(R u45 Z2384 45),(R Z6570 u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z475,Z3729,(R Z7556 u64 64),Z475⟩,⟨(R Z1198 u88 88),Z5058,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1865 u104 104),Z5674,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2556 113),(R Z6818 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z585,Z4138,(R Z7731 u64 64),Z585⟩,⟨Z1394,(R (R Z5176 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2150,(R Z6026 u64 64),Z2150,Z2150⟩,⟨(R u127 Z2831 127),Z7082,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,(R Z7394 u64 64),(R u1 Z101 1)⟩,⟨Z931,(R (R Z4507 u62 62) u126 126),Z931,Z931⟩,⟨(R u93 Z1527 93),Z5352,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2279,Z6358,Z2279,Z2279⟩⟩,⟨⟨(R u72 Z289 72),Z3577,(R (R Z7469 u16 16) u80 80),(R u72 Z289 72)⟩,⟨(R u93 Z1083 93),Z4946,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,Z5535,Z1763,Z1763⟩,⟨(R (R Z2459 u16 16) u64 64),Z6630,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z502,Z3793,Z7590,Z502⟩,⟨(R u93 Z1292 93),(R Z5080 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1945,Z5732,Z1945,Z1945⟩,⟨(R u113 Z2604 113),Z6843,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4227,Z7756,(R Z613 u80 80)⟩,⟨Z1415,Z5212,Z1415,Z1415⟩,⟨Z2179,Z6086,Z2179,Z2179⟩,⟨(R Z2942 u125 125),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z3054 60),Z7241,(R u65 Z19 65)⟩,⟨(R Z695 u16 16),Z4330,(R Z7803 u104 104),(R Z695 u16 16)⟩,⟨Z1441,Z5248,Z1441,Z1441⟩,⟨Z2214,(R Z6186 u88 88),Z2214,Z2214⟩⟩,⟨⟨Z165,Z3427,(R (R Z7421 u16 16) u80 80),Z165⟩,⟨Z986,Z4596,Z986,Z986⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5410 u62 62) u126 126),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2312 45),Z6434,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z340,Z3641,Z7496,Z340⟩,⟨(R Z1145 u88 88),(R (R Z4989 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1822,Z5599,Z1822,Z1822⟩,⟨(R u113 Z2510 113),(R Z6756 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z542,Z3860,(R (R Z7659 u64 64) u88 88),Z542⟩,⟨Z1347,Z5118,Z1347,Z1347⟩,⟨Z1989,(R (R Z5809 u62 62) u126 126),Z1989,Z1989⟩,⟨Z2705,Z6874,Z2705,Z2705⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u45 (R u29 Z3125 29) 45),(R Z7277 u64 64),(R u1 Z36 1)⟩,⟨Z750,Z4382,Z750,Z750⟩,⟨(R u29 Z1469 29),(R (R Z5283 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,Z6278,Z2241,Z2241⟩⟩,⟨⟨Z191,Z3488,(R (R Z7438 u16 16) u80 80),Z191⟩,⟨Z1003,Z4652,Z1003,Z1003⟩,⟨(R (R Z1656 u80 80) u88 88),Z5448,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2334 45),Z6498,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3696,Z7522,(R u65 Z441 65)⟩,⟨Z1173,Z5023,Z1173,Z1173⟩,⟨Z1838,(R Z5626 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2528 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z563,(R Z4092 u103 103),(R Z7697 u104 104),Z563⟩,⟨Z1380,Z5148,Z1380,Z1380⟩,⟨(R u45 Z2090 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2785 u126 126),(R Z6971 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,Z7311,(R u65 Z68 65)⟩,⟨Z906,(R Z4440 u103 103),Z906,Z906⟩,⟨(R u93 Z1491 93),(R Z5332 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2258 60),(R (R Z6323 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R Z270 u8 8),Z3540,(R (R Z7455 u16 16) u80 80),(R Z270 u8 8)⟩,⟨Z1035,Z4916,Z1035,Z1035⟩,⟨Z1736,(R (R Z5492 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u45 Z2397 45),Z6582,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z486,Z3738,(R Z7569 u88 88),Z486⟩,⟨Z1203,Z5062,Z1203,Z1203⟩,⟨(R Z1870 u104 104),(R (R Z5696 u62 62) u126 126),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2576 49),(R Z6826 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4162,Z7738,(R Z591 u16 16)⟩,⟨Z1401,Z5194,Z1401,Z1401⟩,⟨Z2157,(R (R Z6042 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u120 Z2877 120),Z7086,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3359,(R (R Z7401 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z936,Z4536,Z936,Z936⟩,⟨(R u93 Z1532 93),Z5358,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2289 u124 124),Z6367,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z293,Z3591,(R (R Z7476 u16 16) u80 80),Z293⟩,⟨Z1107,Z4954,Z1107,Z1107⟩,⟨Z1783,Z5552,Z1783,Z1783⟩,⟨Z2473,Z6662,Z2473,Z2473⟩⟩,⟨⟨Z506,Z3800,Z7618,Z506⟩,⟨Z1307,Z5090,Z1307,Z1307⟩,⟨Z1957,(R Z5753 u103 103),Z1957,Z1957⟩,⟨(R u113 Z2614 113),Z6849,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4248 u62 62) u126 126),(R Z7769 u104 104),(R Z617 u80 80)⟩,⟨Z1419,Z5216,Z1419,Z1419⟩,⟨Z2184,(R (R Z6110 u16 16) u80 80),Z2184,Z2184⟩,⟨Z2992,(R (R Z7195 u16 16) u80 80),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3061 60),Z7251,(R u65 Z23 65)⟩,⟨Z717,Z4336,(R (R Z7816 u64 64) u104 104),Z717⟩,⟨Z1447,(R (R Z5256 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2220,(R Z6202 u104 104),Z2220,Z2220⟩⟩,⟨⟨(R u72 Z173 72),Z3439,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u72 Z173 72)⟩,⟨Z991,(R (R Z4613 u62 62) u126 126),Z991,Z991⟩,⟨Z1606,(R Z5423 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2317 109),(R Z6454 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3647,(R Z7503 u88 88),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1149,(R (R Z5000 u62 62) u126 126),Z1149,Z1149⟩,⟨Z1826,(R (R Z5606 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2514 113),Z6774,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z546,Z3866,(R (R Z7672 u64 64) u88 88),Z546⟩,⟨Z1353,(R (R Z5125 u62 62) u126 126),Z1353,Z1353⟩,⟨Z1999,(R (R (R Z5830 u62 62) u103 103) u126 126),Z1999,Z1999⟩,⟨(R u113 Z2719 113),(R Z6883 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3255 127),Z7284,(R u1 Z40 1)⟩,⟨(R Z772 u80 80),(R Z4390 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1473 29),Z5292,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2245 60),(R (R Z6298 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z218,Z3495,(R (R Z7442 u16 16) u80 80),Z218⟩,⟨Z1007,(R (R Z4686 u62 62) u126 126),Z1007,Z1007⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5465 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2357 109),Z6534,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z455,Z3713,Z7529,Z455⟩,⟨Z1190,(R (R (R Z5034 u62 62) u103 103) u126 126),Z1190,Z1190⟩,⟨Z1848,(R (R Z5641 u62 62) u126 126),Z1848,Z1848⟩,⟨(R u49 Z2532 49),Z6801,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z568,Z4099,(R Z7709 u104 104),Z568⟩,⟨Z1384,(R (R Z5155 u62 62) u126 126),Z1384,Z1384⟩,⟨(R u109 Z2116 109),Z5986,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z7026 u64 64),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨Z87,Z3325,(R Z7331 u64 64),Z87⟩,⟨Z921,(R (R Z4463 u62 62) u126 126),Z921,Z921⟩,⟨(R (R u93 Z1499 93) u125 125),Z5340,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2262 60),(R (R Z6334 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u72 Z277 72),Z3547,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u72 Z277 72)⟩,⟨(R Z1040 u88 88),Z4927,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1753,Z5511,Z1753,Z1753⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6602 u104 104),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z492,Z3758,(R Z7575 u88 88),Z492⟩,⟨(R (R Z1225 u8 8) u56 56),Z5066,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u109 Z1906 109),Z5712,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),(R Z6831 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z599,(R (R Z4184 u62 62) u126 126),(R Z7745 u104 104),Z599⟩,⟨Z1407,Z5198,Z1407,Z1407⟩,⟨Z2162,(R Z6054 u88 88),Z2162,Z2162⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z7093,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3375,(R (R Z7405 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z960,(R (R Z4548 u62 62) u126 126),Z960,Z960⟩,⟨(R u29 Z1554 29),Z5373,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2293 u124 124),Z6382,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z315,Z3614,(R (R Z7480 u16 16) u80 80),Z315⟩,⟨Z1116,Z4960,Z1116,Z1116⟩,⟨Z1791,(R (R (R Z5564 u62 62) u103 103) u126 126),Z1791,Z1791⟩,⟨(R (R Z2485 u80 80) u104 104),Z6674,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z510,Z3813,(R Z7634 u88 88),Z510⟩,⟨Z1322,Z5096,Z1322,Z1322⟩,⟨(R Z1971 u104 104),Z5768,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2628,(R Z6855 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4260,(R Z7774 u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1423 60),Z5228,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2188,(R Z6123 u88 88),Z2188,Z2188⟩,⟨(R Z2996 u124 124),(R (R Z7200 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u60 Z3068 60),Z7259,(R u65 Z27 65)⟩,⟨(R Z721 u80 80),(R (R Z4361 u62 62) u126 126),(R Z7831 u64 64),(R Z721 u80 80)⟩,⟨Z1456,Z5262,Z1456,Z1456⟩,⟨Z2225,(R (R Z6234 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨(R u72 Z178 72),Z3455,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u72 Z178 72)⟩,⟨Z995,(R Z4621 u103 103),Z995,Z995⟩,⟨(R (R Z1630 u16 16) u64 64),Z5432,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),(R Z6470 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3672,(R Z7510 u88 88),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1158,Z5006,Z1158,Z1158⟩,⟨Z1830,Z5611,Z1830,Z1830⟩,⟨(R u113 Z2518 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z551,Z4050,(R (R Z7686 u64 64) u88 88),Z551⟩,⟨Z1357,(R (R Z5136 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2032,(R (R Z5855 u62 62) u126 126),Z2032,Z2032⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z6932 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R Z3260 u125 125) 127),(R (R Z7298 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4414 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1477 29),Z5313,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2249,(R (R Z6306 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨(R u65 Z232 65),Z3501,(R (R Z7446 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1018,(R (R Z4703 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5473 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2364 109),Z6550,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z470,Z3719,Z7534,Z470⟩,⟨Z1194,Z5042,Z1194,Z1194⟩,⟨Z1858,Z5657,Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R Z6810 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z575,(R (R Z4115 u62 62) u126 126),(R Z7717 u64 64),Z575⟩,⟨Z1390,(R (R Z5163 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2133,Z6006,Z2133,Z2133⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7068 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3335,(R Z7370 u104 104),(R u1 Z91 1)⟩,⟨Z925,Z4480,Z925,Z925⟩,⟨(R u29 Z1503 29),(R Z5344 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2272,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2272,Z2272⟩⟩,⟨⟨(R u72 Z285 72),Z3566,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u72 Z285 72)⟩,⟨(R u93 Z1070 93),Z4939,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,(R (R Z5519 u62 62) u126 126),Z1759,Z1759⟩,⟨Z2446,(R Z6615 u104 104),Z2446,Z2446⟩⟩,⟨⟨Z498,Z3762,Z7582,Z498⟩,⟨(R u29 Z1255 29),Z5075,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1936,(R (R Z5723 u62 62) u126 126),Z1936,Z1936⟩,⟨(R u49 Z2590 49),Z6839,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z606,Z4216,Z7749,Z606⟩,⟨Z1411,Z5208,Z1411,Z1411⟩,⟨Z2175,(R Z6070 u104 104),Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R Z7136 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3385,(R (R Z7409 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z969,Z4567,Z969,Z969⟩,⟨(R u29 Z1565 29),Z5377,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2299 45),(R Z6402 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z321 u8 8),Z3618,(R (R Z7486 u16 16) u80 80),(R Z321 u8 8)⟩,⟨Z1131,Z4972,Z1131,Z1131⟩,⟨(R Z1813 u103 103),Z5587,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2494 49),Z6694,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z519,Z3821,(R Z7638 u88 88),Z519⟩,⟨Z1329,Z5105,Z1329,Z1329⟩,⟨Z1975,(R (R Z5781 u62 62) u126 126),Z1975,Z1975⟩,⟨(R u120 Z2661 120),(R Z6859 u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4284 u103 103),(R Z7781 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1427,Z5236,Z1427,Z1427⟩,⟨Z2197,Z6142,Z2197,Z2197⟩,⟨(R u60 Z3009 60),Z7208,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38718 ok38718)
