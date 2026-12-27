import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s34531 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 107761669537806) (lf 57349)) (node (lf 990878240020267148) (lf 105561438289955) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719513) (lf 10469769244) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321693) (lf 14362312790) (lf 6510321693) (lf 6510321693))) (node (node (lf 13355835527) (lf 3539291) (lf 118758396592166) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 86869740339216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341855) (lf 6641611585233067819048) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 1130512368188047382) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 116561319460880) (lf 9002839860469435924516) (lf 11745222791)) (node (lf 103915728511117) (lf 711652310450946072) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745161) (lf 963864884700430380) (lf 57730333745161) (lf 57730333745161)) (node (lf 24696946792) (lf 138005219508342) (lf 24696946792) (lf 24696946792))) (node (node (lf 84023517546408279781031942) (lf 107213658587176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973740197) (lf 6346391615862070296604) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003799) (lf 98964368785460) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445881521099197104318) (lf 6124994647185017716744) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1335431) (lf 3391797) (lf 1153049057485979662) (lf 1335431)) (node (lf 8191210140077751713934) (lf 14228676692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516139) (lf 6641602572536254922782) (lf 516139) (lf 516139)) (node (lf 14967038111) (lf 1130504670667014152) (lf 14967038111) (lf 14967038111))) (node (node (lf 79791760605869319544422404) (lf 3211625) (lf 108863999754296) (lf 79791760605869319544422404)) (node (lf 101716168335525) (lf 954858784151683088) (lf 101716168335525) (lf 101716168335525)) (node (lf 175926223028280) (lf 954855485617012776) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257863) (lf 13153894427) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 83567716098072) (lf 972878686393663544) (lf 7748434236364146507923)) (node (lf 97318524510375) (lf 7822194189957278826520) (lf 97318524510375) (lf 97318524510375)) (node (lf 1630351) (lf 819750796135940142) (lf 1630351) (lf 1630351)) (node (lf 13724904574675183108148) (lf 1130522266879852612) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7895918115861830975622) (lf 94566321848355) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 6641602571436743295004) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 954863184882860086) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326211) (lf 6789140484234552836104) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 1153040261795479572) (lf 2483200005)) (node (lf 125905692598437) (lf 1597564) (lf 125905692598437) (lf 125905692598437)) (node (lf 2056371) (lf 98966650126366) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1130537656284774412) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3342709) (lf 130855172161606) (lf 11476787339)) (node (lf 128105521225897) (lf 116553870278672) (lf 128105521225897) (lf 128105521225897)) (node (lf 581699) (lf 7822203208151649861676) (lf 581699) (lf 581699)) (node (lf 15638249640) (lf 16510050422) (lf 15638249640) (lf 15638249640))) (node (node (lf 117110136283283) (lf 89620667432988) (lf 140753059053672) (lf 117110136283283)) (node (lf 106114751783085) (lf 810731504132325400) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 954858786836348974) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 140754334302278) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10330573011789929414664) (lf 864790088998453300) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091751) (lf 9371729701549977747484) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 963875879816708160) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375377) (lf 1107982274484158472) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543577607) (lf 3244363) (lf 1107982275423682582) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 1143997876691730448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559221) (lf 1144001175227007006) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 1130511268542185492) (lf 7047258181) (lf 7047258181))) (node (node (lf 11611119757) (lf 3359103) (lf 17181802604) (lf 11611119757)) (node (lf 15772016811) (lf 6641530511643681980440) (lf 15772016811) (lf 15772016811)) (node (lf 12027664485213765386246) (lf 9371765739143089799212) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8523735147) (lf 1044926383417786406) (lf 8523735147) (lf 8523735147))) (node (node (lf 7822230220957885309060) (lf 864777994370547742) (lf 1153040265150922822) (lf 7822230220957885309060)) (node (lf 16308920467) (lf 1143997876692123672) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771141) (lf 864790090944610356) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056427) (lf 1130538762373087342) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850667668) (lf 100062001020963) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953558581) (lf 864776896805077020) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007711) (lf 786504) (lf 1007711) (lf 1007711)) (node (lf 3440925) (lf 90169349013516) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548871) (lf 3309863) (lf 130851414065166) (lf 548871)) (node (lf 1302559) (lf 116553870278723) (lf 1302559) (lf 1302559)) (node (lf 101716973658265) (lf 139648446742556) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810645) (lf 139646433460320) (lf 1810645) (lf 1810645))) (node (node (lf 7305658333200028598407) (lf 3440993) (lf 135251071254566) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 92363808899088) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114341567) (lf 95668786282536) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 1130534358420930582) (lf 7449944167) (lf 7449944167))) (node (node (lf 1224988445433233416) (lf 13087014928) (lf 882802295128490022) (lf 1224988445433233416)) (node (lf 8707655931444491223180) (lf 6346436649659320827928) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1810629) (lf 11543511084) (lf 1810629) (lf 1810629)) (node (lf 16443662547) (lf 1130522266074546232) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421443301511) (lf 1144006675268616232) (lf 87421443301511) (lf 87421443301511)) (node (lf 103916265447573) (lf 7084261378811794538524) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 1144013269855338548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249059008) (lf 91268592222216) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 1597579) (lf 3424567) (lf 101165002326036) (lf 1597579)) (node (lf 417827) (lf 14362894422) (lf 417827) (lf 417827)) (node (lf 94905178124558540946620442) (lf 774706003769131038) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348696) (lf 1044920334828765192) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92919001325701) (lf 3178861) (lf 130854232637496) (lf 92919001325701)) (node (lf 97318121824393) (lf 954862082686615568) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197744817) (lf 1144006672785145896) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911015) (lf 13288824902) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190509587) (lf 107212585041944) (lf 140749837828152) (lf 46731190509587)) (node (lf 131404458762415) (lf 9371720692151699734552) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966907023) (lf 864786790799114286) (lf 14966907023) (lf 14966907023)) (node (lf 134706416615604) (lf 1130534361507938372) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7896026205551422750854) (lf 1144008874291871788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424767508503) (lf 774704904257503260) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 9371909859828724056118) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3482023) (lf 6789149491433807593480) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 101165136543766) (lf 10000343173)) (node (lf 99517413499013) (lf 139646433460259) (lf 99517413499013) (lf 99517413499013)) (node (lf 9224227824150015983770) (lf 819742000042917918) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 10403037198) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 3309943) (lf 127557845188696) (lf 24740957888523)) (node (lf 8560118009301034123428) (lf 14227767312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630403) (lf 7084360466799689891884) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 2097307) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 13087506460) (lf 1108019660563857524) (lf 99516071190661)) (node (lf 864788446912544936) (lf 100065759117336) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 64327135043605) (lf 9371909855430677545006) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 1130534362850115672) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84122774184073) (lf 98962489376803) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 7896017197248293535772) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691760790363645214744) (lf 12885688384) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3522833) (lf 1153022668803866632) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 11812503588) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 810733698323546128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12685058205) (lf 9371900839435329765406) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 1130533258775068692) (lf 7315693605) (lf 7315693605))) (node (node (lf 17043571204103) (lf 3473791) (lf 17181868148) (lf 17043571204103)) (node (lf 59926403964941) (lf 7895909108658213191704) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503909063) (lf 105564659515436) (lf 15503909063) (lf 15503909063)) (node (lf 13503584176538450182190) (lf 1130537658029604902) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 47830836387863) (lf 954870333990141982) (lf 1153056760509939822) (lf 47830836387863)) (node (lf 64325255864371) (lf 954846692208443416) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206549) (lf 954862082686779444) (lf 134705007206549) (lf 134705007206549)) (node (lf 14020088513050138345532) (lf 140754334679156) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 237595) (lf 12214362166) (lf 237595) (lf 237595)) (node (lf 35737953558553) (lf 954848888547246108) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 139646433460296) (lf 1810643) (lf 1810643)) (node (lf 3359007) (lf 129751768203276) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 1153012773601722382) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 1597512) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 833265998702641304) (lf 6715371534432717832222) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510338135) (lf 1130485978969063432) (lf 6510338135) (lf 6510338135))) (node (node (lf 40133315338247) (lf 3539297) (lf 14496956504) (lf 40133315338247)) (node (lf 31338833158153) (lf 1144006672784883728) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819226783) (lf 810740298346299432) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 11006148635) (lf 7986864231) (lf 7986864231))) (node (node (lf 1204243) (lf 1597456) (lf 140749300875302) (lf 1204243)) (node (lf 1433647) (lf 756688306724732952) (lf 1433647) (lf 1433647)) (node (lf 1810573) (lf 139649520484396) (lf 1810573) (lf 1810573)) (node (lf 9224480056519836713138) (lf 1130534360702631992) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879239) (lf 810742495423397932) (lf 118207768879239) (lf 118207768879239)) (node (lf 103915996881045) (lf 86871887822876) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 105565330604086) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 108860778528776) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3359035) (lf 129752305074196) (lf 1089541)) (node (lf 1466531) (lf 1144031966183538774) (lf 1466531) (lf 1466531)) (node (lf 1548443) (lf 7822203200455068467230) (lf 1548443) (lf 1548443)) (node (lf 193520556818520) (lf 1130537656016338952) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 756688309476966532) (lf 3408241) (lf 118760409858116) (lf 756688309476966532)) (node (lf 128104447402121) (lf 864791188308672528) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197695665) (lf 963862685677174824) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266164902) (lf 15570526312) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465157) (lf 1143997876691820568) (lf 1098986073030033476) (lf 29139004465157)) (node (lf 131403384938639) (lf 7895990173451506008088) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 105564793733166) (lf 5839167571) (lf 5839167571)) (node (lf 134705476960436) (lf 972886381565771846) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 48929945346069) (lf 954870335063883822) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 6715398554930970476572) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 12214829110) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 1153012773199069192) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 127553416003606) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 774702701744422928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575901) (lf 864777994706092062) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 1130522263255973902) (lf 1925315) (lf 1925315))) (node (node (lf 24740957888517) (lf 3219847) (lf 135254426697816) (lf 24740957888517)) (node (lf 3154485291) (lf 786448) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 98967589650476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389501035) (lf 828752501791981604) (lf 8389501035) (lf 8389501035))) (node (node (lf 117108525670533) (lf 756694358199435294) (lf 1153049060304551992) (lf 117108525670533)) (node (lf 105564995944616) (lf 7822284261949826400280) (lf 105564995944616) (lf 105564995944616)) (node (lf 119311307530437) (lf 11677958190) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050111280234678) (lf 1130534363923857512) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 119307280507017) (lf 12080930868) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968320663) (lf 9371756723147742019612) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311374647448) (lf 139650862661696) (lf 119311374647448) (lf 119311374647448)) (node (lf 3162391) (lf 1153030365385375752) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 127554355527716) (lf 4765048839)) (node (lf 100616656707719) (lf 10469212176) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592303) (lf 10603986974) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 1130538756333289492) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750407) (lf 86865915133968) (lf 8560036937906308562980) (lf 25840603750407)) (node (lf 11068532865973856059404) (lf 9371648634557661675544) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259987013) (lf 963864884029227052) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718439) (lf 138001864065092) (lf 17114718439) (lf 17114718439))) (node (node (lf 47830836371463) (lf 13087522846) (lf 47830836371463) (lf 47830836371463)) (node (lf 64325255864357) (lf 963853891463200792) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 954862083492184116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902398014) (lf 78074452492296) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269907) (lf 1144021519950659638) (lf 1269907) (lf 1269907)) (node (lf 31339638497305) (lf 954848889352650780) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056415) (lf 14227865684) (lf 2056415) (lf 2056415)) (node (lf 3490079) (lf 1098975075497836556) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1098975075632054286) (lf 1335429)) (node (lf 855771350710796430) (lf 139651063988296) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499755) (lf 756691605259616286) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 747682759421771784) (lf 6376054815) (lf 6376054815))) (node (node (lf 40134926082057) (lf 3260771) (lf 16376004724) (lf 40134926082057)) (node (lf 10920724715757726105608) (lf 11543085072) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1441187619047702584) (lf 100066832859176) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798631) (lf 1441947) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161191059) (lf 711652308504789016) (lf 1153040263003439142) (lf 14161191059)) (node (lf 11142328850567594852390) (lf 6420241640352802766872) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15906414733) (lf 98967723868206) (lf 15906414733) (lf 15906414733)) (node (lf 64329148440629) (lf 140754334187576) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 100615985488007) (lf 107213927022636) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 7895963154052764991516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 963870381587365942) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 134149546344456) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 828759098391986196) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 1597536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564827) (lf 783713204902936606) (lf 1564827) (lf 1564827)) (node (lf 942183) (lf 10403020812) (lf 942183) (lf 942183))) (node (node (lf 5033271307) (lf 3178869) (lf 17181474884) (lf 5033271307)) (node (lf 101716168319113) (lf 1144014369366392848) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231151792) (lf 1144006672785342504) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638249700) (lf 15973179502) (lf 15638249700) (lf 15638249700))) (node (node (lf 99516071190675) (lf 783715955829489692) (lf 1062958375522631750) (lf 99516071190675)) (node (lf 8781505959783715651726) (lf 7084360455804573614104) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916691) (lf 95663954657326) (lf 14295916691) (lf 14295916691)) (node (lf 69826975031351) (lf 1130533262130511942) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759285257) (lf 11677491246) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730988573316399126) (lf 7895990175650529263644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348761) (lf 954868680561950784) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 1044931879700856840) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 7305658333195195957270) (lf 13221798021)) (node (lf 1368103) (lf 864774695634010128) (lf 1368103) (lf 1368103)) (node (lf 8389107765) (lf 864777998195752990) (lf 8389107765) (lf 8389107765)) (node (lf 8929278100447367282850) (lf 9932333076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11610988683) (lf 3441021) (lf 135255500439656) (lf 11610988683)) (node (lf 11745468587) (lf 5829873772398985314328) (lf 11745468587) (lf 11745468587)) (node (lf 15369543813) (lf 7822239236948668891180) (lf 15369543813) (lf 15369543813)) (node (lf 15906726061) (lf 1130504672680280102) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822122132367603810436) (lf 810734798842003486) (lf 1153030369411907652) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 9371810764144247308312) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319253) (lf 819754094670823476) (lf 134704470319253) (lf 134704470319253)) (node (lf 1024123) (lf 1130534364192292972) (lf 1024123) (lf 1024123))) (node (node (lf 119309428007061) (lf 98964368547892) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 100066027552796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 116556554731592) (lf 778333) (lf 778333)) (node (lf 3326231) (lf 1153049057083326472) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11812519974) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 864777994168942608) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228309023) (lf 139648580960286) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 1130494776001740822) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 105557411520528) (lf 1044931881579905060) (lf 10671480971)) (node (lf 95119232770189) (lf 7084261376612771282968) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 954857685445673004) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712696983726) (lf 138004548419692) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517438318590189256710) (lf 1144001175226966046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93089501971846011145191444) (lf 1143997876692320280) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 117659824472116) (lf 1761367) (lf 1761367)) (node (lf 141304358887615) (lf 81372987424776) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10478164980977407000588) (lf 963875879145463872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288719541) (lf 963856088607408156) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967398977690) (lf 139652204838996) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3227941) (lf 90169483231246) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 108861181181966) (lf 155653)) (node (lf 990895282651873428) (lf 105561438314560) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101717107875993) (lf 85770229252124) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369941) (lf 139652339056726) (lf 8389369941) (lf 8389369941))) (node (node (lf 11208417415) (lf 3318163) (lf 127554489745446) (lf 11208417415)) (node (lf 1384489) (lf 1144001175226662928) (lf 1384489) (lf 1384489)) (node (lf 12953575607) (lf 783718698971414568) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 1130522263792844822) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745353871) (lf 117653516083216) (lf 1153022670682914852) (lf 11745353871)) (node (lf 130304812916909) (lf 86871619387416) (lf 130304812916909) (lf 130304812916909)) (node (lf 12101460469257547055112) (lf 117659287601196) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1990771) (lf 17181925552) (lf 1990771) (lf 1990771))) (node (node (lf 87421443301523) (lf 107213658783784) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740181) (lf 6420178592157042720796) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 1144013269855109172) (lf 65426780905495) (lf 65426780905495)) (node (lf 9408965512754617893054) (lf 792716006916276232) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597575) (lf 3424565) (lf 1153051256509267982) (lf 1597575)) (node (lf 303139) (lf 116556554731587) (lf 303139) (lf 303139)) (node (lf 516123) (lf 7084324430306089467934) (lf 516123) (lf 516123)) (node (lf 2089183) (lf 1130511267736879112) (lf 2089183) (lf 2089183))) (node (node (lf 79791760605869320014209030) (lf 3260777) (lf 118759604551736) (lf 79791760605869320014209030)) (node (lf 92919941079177) (lf 11677319184) (lf 92919941079177) (lf 92919941079177)) (node (lf 175926223011896) (lf 92365419773992) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638257831) (lf 13154607172) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 954846689523949592) (lf 1044936280431722552) (lf 1220629)) (node (lf 105015240155303) (lf 774702705234247704) (lf 105015240155303) (lf 105015240155303)) (node (lf 1958111) (lf 100067235512366) (lf 1958111) (lf 1958111)) (node (lf 134706483601589) (lf 1044942876092203076) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7896026205551489900690) (lf 94566322036780) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772796967) (lf 6715389547731715719196) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 9371900852629469298742) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 8560027915313891016712) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 9003056024455457079316) (lf 4630683653)) (node (lf 99517145063557) (lf 17046986878) (lf 99517145063557) (lf 99517145063557)) (node (lf 1400987) (lf 810734802667208734) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 1130538755796418572) (lf 1876163) (lf 1876163))) (node (node (lf 765696608578928779) (lf 3211639) (lf 134153707094086) (lf 765696608578928779)) (node (lf 128104984289417) (lf 6443040784) (lf 128104984289417) (lf 128104984289417)) (node (lf 614467) (lf 7895990184446622285868) (lf 614467) (lf 614467)) (node (lf 15638233256) (lf 16509788278) (lf 15638233256) (lf 15638233256))) (node (node (lf 86321931657349) (lf 107212853477404) (lf 1099008063262589036) (lf 86321931657349)) (node (lf 106114751783081) (lf 7084369463003828371480) (lf 106114751783081) (lf 106114751783081)) (node (lf 64327403610181) (lf 9371900848231422787630) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805995245751) (lf 1044953871208480856) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10330573028832560988180) (lf 98960878886964) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107859607) (lf 7084360458003596869660) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 117660629778496) (lf 53332287234073) (lf 53332287234073)) (node (lf 3408145) (lf 140749300629512) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 1153022669743390742) (lf 2617319431)) (node (lf 88859811120685952419553314) (lf 711654505045000208) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559213) (lf 954849988864278558) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 1130512368053829652) (lf 7047258149) (lf 7047258149))) (node (node (lf 774704907278172292) (lf 3383707) (lf 135255903092846) (lf 774704907278172292)) (node (lf 8633859947400709554314) (lf 6715317487938654404632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736542807803314182) (lf 7822284272944942678060) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449960495) (lf 1130531060959739942) (lf 7449960495) (lf 7449960495))) (node (node (lf 1237015) (lf 86866250981406) (lf 1153049061244076102) (lf 1237015)) (node (lf 8929043885775664726162) (lf 7896161310237346398232) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307415701) (lf 105565196386356) (lf 119311307415701) (lf 119311307415701)) (node (lf 14020088513050675347548) (lf 140754334629998) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7969822186296669536392) (lf 100062001127478) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813353) (lf 105563585773596) (lf 31339772813353) (lf 31339772813353)) (node (lf 778267) (lf 139646433230920) (lf 778267) (lf 778267)) (node (lf 3473693) (lf 11812306956) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548875) (lf 3326247) (lf 134149948997646) (lf 548875)) (node (lf 10551816850382935736334) (lf 117653516124227) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288604825) (lf 1144000075715805212) (lf 106115288604825) (lf 106115288604825)) (node (lf 14832803997) (lf 17046683772) (lf 14832803997) (lf 14832803997))) (node (node (lf 1122313) (lf 3473761) (lf 17181229094) (lf 1122313)) (node (lf 31338833174537) (lf 954855485616750608) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819292335) (lf 783718702461075496) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 1130537656955863062) (lf 7986815079) (lf 7986815079))) (node (node (lf 149534722342924) (lf 286736) (lf 972874287676063782) (lf 149534722342924)) (node (lf 8707709976289488486540) (lf 6420223625954293252120) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1941701) (lf 94566322274348) (lf 1941701) (lf 1941701)) (node (lf 16577880275) (lf 1044936279022436408) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985504407) (lf 1144021519011135528) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 7822131141761518780444) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215052822) (lf 864791188845625398) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249059008) (lf 11812274184) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 1335443) (lf 3178809) (lf 107762072190996) (lf 1335443)) (node (lf 1351843) (lf 117660831416406) (lf 1351843) (lf 1351843)) (node (lf 1564861) (lf 94568603549726) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 1130531058946473992) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 756688309476966532) (lf 3244399) (lf 135252279214136) (lf 756688309476966532)) (node (lf 128104984289447) (lf 12080021520) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115557171377) (lf 954855486422417448) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577781959) (lf 16845946950) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004497941) (lf 10939990040) (lf 972885283463430212) (lf 29139004497941)) (node (lf 96218744414351) (lf 7084333434206809341976) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040648847) (lf 7822284274044454305838) (lf 16040648847) (lf 16040648847)) (node (lf 134706416484532) (lf 1130537660042870852) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1253401) (lf 810743601377476654) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 94568469331996) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 12214599734) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3514795) (lf 7305658325498614562824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 107762206408726) (lf 11074084997)) (node (lf 125906229502117) (lf 702645106632753168) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548349) (lf 100066161770526) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 16845488142) (lf 1892547) (lf 1892547))) (node (node (lf 15944059559941) (lf 3342711) (lf 129756868477016) (lf 15944059559941)) (node (lf 8560118005452542083208) (lf 116556554731536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1728707) (lf 7822230229749414133804) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 2097275) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 89620667662364) (lf 140753864360052) (lf 117108257235077)) (node (lf 97318457409704) (lf 819738703387082776) (lf 97318457409704) (lf 97318457409704)) (node (lf 102762974726248130400632900) (lf 11677728814) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805189939383) (lf 1130538760896692312) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101715094462613) (lf 98966986031156) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968418983) (lf 810733701276532764) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441764505) (lf 105561438552128) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178773) (lf 9002893888271801679880) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3424597) (lf 101166076067876) (lf 4764852231)) (node (lf 100617059377319) (lf 864776894657298448) (lf 100617059377319) (lf 100617059377319)) (node (lf 12684992669) (lf 963857188119035934) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 1130534358286712852) (lf 7852564549) (lf 7852564549))) (node (node (lf 25839664226311) (lf 3506559) (lf 17181884534) (lf 25839664226311)) (node (lf 59926403915789) (lf 702645111196188696) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 864785694777147436) (lf 14430036103) (lf 14430036103)) (node (lf 17114718443) (lf 1130538757541249062) (lf 17114718443) (lf 17114718443))) (node (node (lf 47832447000599) (lf 963857187447791646) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987412517) (lf 9371900836136794882072) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 98962489540660) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089087) (lf 140754334695542) (lf 2089087) (lf 2089087))) (node (node (lf 253979) (lf 13087719478) (lf 253979) (lf 253979)) (node (lf 31339772715033) (lf 10469572636) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056413) (lf 117661971955796) (lf 2056413) (lf 2056413)) (node (lf 3408159) (lf 135249326424076) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 882802293517877262) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 13087244360) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845495894168) (lf 7084306415907579953182) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8523620447) (lf 10402988040) (lf 8523620447) (lf 8523620447))) (node (node (lf 22541666230281) (lf 3162467) (lf 15570698344) (lf 22541666230281)) (node (lf 57728185999397) (lf 810742494416699408) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114325167) (lf 98967321215016) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 11007123492) (lf 7449927751) (lf 7449927751))) (node (node (lf 1543675923) (lf 8321785872) (lf 8560118003799113007142) (lf 1543675923)) (node (lf 61026049810471) (lf 92369177608216) (lf 61026049810471) (lf 61026049810471)) (node (lf 1941645) (lf 1144008871808827436) (lf 1941645) (lf 1941645)) (node (lf 2007157) (lf 1098979474550980664) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 878300894926897196) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702322458773) (lf 711654511353249820) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 864791192335286326) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 118756383326216) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3391803) (lf 134150351650836) (lf 872488965)) (node (lf 1351717) (lf 786467) (lf 1351717) (lf 1351717)) (node (lf 2056381) (lf 7895990176750040891422) (lf 2056381) (lf 2056381)) (node (lf 193520556802136) (lf 1130538755527983112) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 92369178402950) (lf 3457393) (lf 127556503011396) (lf 92369178402950)) (node (lf 101716705222821) (lf 954863182198259728) (lf 101716705222821) (lf 101716705222821)) (node (lf 869299194305118384) (lf 117659019165736) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908841) (lf 16846225512) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 1143997876692082712) (lf 1107993272284790852) (lf 46732801187861)) (node (lf 7010555477762724118670) (lf 783709904489005080) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102158438002440724053245970) (lf 864786794288775214) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 1130522267014070342) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 95668451147822) (lf 31337759301641) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 7084333436405832597532) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 139650191573046) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 828759097586679816) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 135249997512726) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 783709901133381648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8389140541) (lf 7822284265248361283614) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 1130531059349127182) (lf 1925283) (lf 1925283))) (node (node (lf 9887652990688889487364) (lf 3375485) (lf 17181638744) (lf 9887652990688889487364)) (node (lf 3154468875) (lf 1015824) (lf 3154468875) (lf 3154468875)) (node (lf 11953940565910645915652) (lf 810742499248603180) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389501029) (lf 1098968479434702884) (lf 8389501029) (lf 8389501029))) (node (node (lf 117110136348821) (lf 878294296917508126) (lf 1153051259327840312) (lf 117110136348821)) (node (lf 1466419) (lf 7896071238244798824472) (lf 1466419) (lf 1466419)) (node (lf 134704738771155) (lf 139649654702126) (lf 134704738771155) (lf 134704738771155)) (node (lf 1112522164304265398) (lf 1130537662458789992) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119309428007063) (lf 12080144436) (lf 119309428007063) (lf 119309428007063)) (node (lf 7010591510958326464662) (lf 7084369465202851627036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311374647448) (lf 1144019866925105216) (lf 119311374647448) (lf 119311374647448)) (node (lf 3211543) (lf 9002983960264349253640) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79187223900077411688054791) (lf 3178841) (lf 129753378816036) (lf 79187223900077411688054791)) (node (lf 127005875314855) (lf 85770228695056) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592287) (lf 86869740879902) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 140754333892628) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448974183116652550) (lf 107212987154448) (lf 1153012775078117412) (lf 9961448974183116652550)) (node (lf 11068532865973856010252) (lf 6198817661073102192664) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 40136939708425) (lf 11543314476) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452463) (lf 138001998282822) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 86869740642334) (lf 47832447049751) (lf 47832447049751)) (node (lf 64325255864341) (lf 9371909843336049639448) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 116560312827956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544365527102) (lf 792711608869699592) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269899) (lf 105557948653632) (lf 1269899) (lf 1269899)) (node (lf 35737953443865) (lf 116558702215196) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 116556554829908) (lf 1826971) (lf 1826971)) (node (lf 3522847) (lf 1153022669072302092) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 1153022669206519822) (lf 1597573)) (node (lf 999886538786652302) (lf 116561319559252) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499739) (lf 92369580261406) (lf 499739) (lf 499739)) (node (lf 8523603999) (lf 1130494775062216712) (lf 8523603999) (lf 8523603999))) (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 16510222454) (lf 79790579942186610048679940)) (node (lf 10920940896786378440712) (lf 94566321848336) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1441187619047702584) (lf 9371765736944066543656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 2056368) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 810731500307120152) (lf 8707908129171172032550) (lf 12013723795)) (node (lf 11142328842320922066958) (lf 6641602569237720039448) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 129757137633420) (lf 7084369475098456277038) (lf 129757137633420) (lf 129757137633420)) (node (lf 68727329300565) (lf 891820488761327684) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 118208171532423) (lf 11543085091) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 756690505747988508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 12214403126) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 135249057988616) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1098975076034707476) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 139651063988320) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2056383) (lf 7084360459103108497438) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 1130494775330652172) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033287691) (lf 3195253) (lf 118760544075846) (lf 5033287691)) (node (lf 128105521160357) (lf 12885426192) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620231119024) (lf 11275305000) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108541542568) (lf 16846274670) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117108257235091) (lf 819740898585133084) (lf 140750777352262) (lf 117108257235091)) (node (lf 8781505959783715618958) (lf 810731500642664472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309215443) (lf 11677532206) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386390102) (lf 1130534361642156102) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 48929945329673) (lf 95668451377198) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957927) (lf 783712103512260636) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 116561118134336) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 1062946278210371592) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 828759098526203926) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 954846689523597328) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094009373) (lf 9371810767442782191646) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 10403086356) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 3473789) (lf 17181769832) (lf 95118293049477)) (node (lf 11611234443) (lf 6198808653873847435288) (lf 11611234443) (lf 11611234443)) (node (lf 1026937276495052932) (lf 819749696624312364) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676909) (lf 1130511269750145062) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230220957885309074) (lf 819744752982736926) (lf 9002983993249698086980) (lf 7822230220957885309074)) (node (lf 16308936883) (lf 954846689523990552) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237829) (lf 100067638165556) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040507) (lf 1130537662727225452) (lf 1040507) (lf 1040507))) (node (node (lf 119309428007049) (lf 864791188510081078) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651826838) (lf 819740902410338332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 1144030862041055304) (lf 761939) (lf 761939)) (node (lf 3424537) (lf 78074720927756) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 101166210285606) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 86866250678288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8523341879) (lf 1144001175227432990) (lf 8523341879) (lf 8523341879)) (node (lf 15906676933) (lf 138000521674774) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 13086818320) (lf 1098975077108449316) (lf 11745222795)) (node (lf 103915728511141) (lf 711652308840333336) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745221) (lf 116559775957036) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976937) (lf 138004682637422) (lf 7449976937) (lf 7449976937))) (node (node (lf 84023517546408279848181778) (lf 1144021518340046878) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 93091568025198314593337380) (lf 10201563160) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 963869284625989684) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310388927) (lf 792714907404632072) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478164998020038606868) (lf 12886237248) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101717107974313) (lf 117658213859356) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 1144030862041382996) (lf 1810525) (lf 1810525)) (node (lf 3260709) (lf 91268994875406) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155655) (lf 3227943) (lf 118756785979406) (lf 155655)) (node (lf 990895282651873420) (lf 1144019869408149568) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288703145) (lf 1144000075715575836) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820701) (lf 1015904) (lf 6241820701) (lf 6241820701))) (node (node (lf 13355901063) (lf 3375457) (lf 129753513033766) (lf 13355901063)) (node (lf 31338833174565) (lf 783718697226534928) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575599) (lf 7822203205952626606120) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041038983332) (lf 1130531059885998102) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 783713206178758790) (lf 10939531280) (lf 1153049058962374692) (lf 783713206178758790)) (node (lf 6936768500368374268044) (lf 711652312329994264) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101532535098123517960) (lf 963864886579478572) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986913395) (lf 1130511270958104632) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615582834835) (lf 11275624488) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 6641539521041959993372) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 12080611380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105598) (lf 7305586267904576503816) (lf 2105598) (lf 2105598)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1153052356020912142) (lf 1204363)) (node (lf 319523) (lf 116561319788628) (lf 319523) (lf 319523)) (node (lf 1007679) (lf 7822194193255813709854) (lf 1007679) (lf 1007679)) (node (lf 1826975) (lf 1130512367248523272) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605869320014209028) (lf 3309929) (lf 127555697705016) (lf 79791760605869320014209028)) (node (lf 128104447402149) (lf 864790088797028368) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691389105) (lf 11274879016) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577847527) (lf 16845930564) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944596496403) (lf 963853888912908312) (lf 1098979475960266808) (lf 15944596496403)) (node (lf 97318524477583) (lf 94568200896536) (lf 97318524477583) (lf 97318524477583)) (node (lf 1826959) (lf 819750798014988334) (lf 1826959) (lf 1826959)) (node (lf 134705544077493) (lf 1130531062973005892) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026202252887867526) (lf 107213927448620) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 7084324429206577840156) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 963870382258569270) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3416479) (lf 1153011673687425032) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 91269531746326) (lf 4630814725)) (node (lf 125906229469349) (lf 17046683715) (lf 125906229469349) (lf 125906229469349)) (node (lf 2056363) (lf 9371756724247253647390) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 140754333827084) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3252619) (lf 135253218738246) (lf 1155085)) (node (lf 128105521160329) (lf 589840) (lf 128105521160329) (lf 128105521160329)) (node (lf 680003) (lf 783720899605282860) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 16846340214) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339658901) (lf 10940022812) (lf 140753327489132) (lf 99516339658901)) (node (lf 106114751766697) (lf 7822239225953552613400) (lf 106114751766697) (lf 106114751766697)) (node (lf 48933972254741) (lf 963865984212058158) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323415) (lf 1130531064315183192) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10330573028832560988168) (lf 954862082686738484) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135802102669479) (lf 810733699665920028) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 963875881695756352) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3457297) (lf 8560117987306438590472) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3342667) (lf 1153040261929697302) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 756690501989793808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559197) (lf 116558836432926) (lf 12953559197) (lf 12953559197)) (node (lf 7852630117) (lf 1130522263658627092) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 3408255) (lf 17181818990) (lf 1171471)) (node (lf 1417261) (lf 7084252369413516525592) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 7896071249239915102252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 1130533259983028262) (lf 7449927727) (lf 7449927727))) (node (node (lf 17044108140563) (lf 107212987498526) (lf 1153049062452035672) (lf 17044108140563)) (node (lf 1482805) (lf 954846690329395224) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 864790092823658548) (lf 134704738771093) (lf 134704738771093)) (node (lf 14020088513050675347516) (lf 1130538762775740532) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 972878684850667656) (lf 107214598307894) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 31339772813337) (lf 864776898684125212) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608356753915930) (lf 1015880) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490077) (lf 101164465455116) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3457321) (lf 135249460641806) (lf 286739)) (node (lf 10551960965571011592206) (lf 117660831105096) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495992488) (lf 6346436652957855711262) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810589) (lf 1130481580922486792) (lf 1810589) (lf 1810589))) (node (node (lf 13745036271623) (lf 3490145) (lf 13154779204) (lf 13745036271623)) (node (lf 57728185999399) (lf 11274616848) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819292319) (lf 7084360464600666636328) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 1130538756467507222) (lf 7047274567) (lf 7047274567))) (node (node (lf 149534722342920) (lf 1335312) (lf 1044931881714122790) (lf 149534722342920)) (node (lf 8707709974640019669132) (lf 756688305114120216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1613965) (lf 1144008871808598060) (lf 1613965) (lf 1613965)) (node (lf 16577880243) (lf 1130531062167699512) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171548823) (lf 783720904101576748) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025317) (lf 7895918118056491204636) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 7822284278442500816950) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249059008) (lf 101164197019656) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 1597587) (lf 3211577) (lf 118757188632596) (lf 1597587)) (node (lf 1368227) (lf 1144031961552699427) (lf 1368227) (lf 1368227)) (node (lf 1548467) (lf 774706005648179230) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348696) (lf 1130533257969762312) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 83572078723204) (lf 3285391) (lf 17181376568) (lf 83572078723204)) (node (lf 101716168335497) (lf 98964368424976) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197728441) (lf 954855488301465640) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 14496235547) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190542357) (lf 10201096216) (lf 1062957276011003972) (lf 46731190542357)) (node (lf 131403384971431) (lf 783709902878392344) (lf 131403384971431) (lf 131403384971431)) (node (lf 130856783495310) (lf 7896071250339426730030) (lf 130856783495310) (lf 130856783495310)) (node (lf 1103514964915290292) (lf 1130538759554515012) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 13745439023113) (lf 819750800632234030) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633258023) (lf 774704906136551452) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 100063880413238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3547567) (lf 8560036922513145774088) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 108861718052886) (lf 13221568645)) (node (lf 125905692565637) (lf 711652306021711888) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575925) (lf 819742001921966110) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 1130511268139532302) (lf 1892515) (lf 1892515))) (node (node (lf 24740152582149) (lf 3449251) (lf 130856380121176) (lf 24740152582149)) (node (lf 8560118009301034123400) (lf 1144030862041055248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1613893) (lf 7896017206044386557996) (lf 1613893) (lf 1613893)) (node (lf 1126030764565946538) (lf 2097403) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 117110136316053) (lf 107212853706780) (lf 1153040264211398712) (lf 117110136316053)) (node (lf 105564995961004) (lf 9371765728147973521432) (lf 105564995961004) (lf 105564995961004)) (node (lf 102762089264516544363790356) (lf 95665833902126) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050111280365782) (lf 140754334449752) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 119307280507029) (lf 98962489499700) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 98966515908636) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564376788) (lf 1144019866924875840) (lf 14564376788) (lf 14564376788)) (node (lf 3277077) (lf 1153029265873731592) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 108862657576996) (lf 2617434119)) (node (lf 96218610196615) (lf 85766739034128) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564735) (lf 117658348077086) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 1098963531162615828) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603766799) (lf 3539327) (lf 792724804888477732) (lf 25840603766799)) (node (lf 11068532865973856059428) (lf 85772107743256) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1035945575395639430) (lf 9371810775139363586092) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203773485231) (lf 140754334040102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238650327059) (lf 10940039198) (lf 30238650327059) (lf 30238650327059)) (node (lf 64324987412501) (lf 963853889584152600) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 12080185396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544902529118) (lf 5460866824533992112136) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1286299) (lf 100063880175670) (lf 1286299) (lf 1286299)) (node (lf 35737953542185) (lf 85770229055516) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 963886876812034132) (lf 1810587) (lf 1810587)) (node (lf 3440927) (lf 17181016076) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 891809492772634638) (lf 1138821)) (node (lf 105014031999119) (lf 139646433034275) (lf 105014031999119) (lf 105014031999119)) (node (lf 864792845361676440) (lf 756691603649003550) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510338079) (lf 16845438984) (lf 6510338079) (lf 6510338079))) (node (node (lf 40133852274697) (lf 3195235) (lf 15839133804) (lf 40133852274697)) (node (lf 57727112224777) (lf 819749693805658128) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325151) (lf 819747495990444072) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 11141341222) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 13087244304) (lf 8707691956389057855526) (lf 10134659219)) (node (lf 61026049777679) (lf 756688308603781144) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906611397) (lf 7896017207143898185774) (lf 15906611397) (lf 15906611397)) (node (lf 68727329415253) (lf 1130537659237564472) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100615985488019) (lf 864785690750451747) (lf 100615985488019) (lf 100615985488019)) (node (lf 6936804533563976614036) (lf 9371657643955939688476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881943) (lf 9371810780636921724982) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 127552476479496) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 135249863294996) (lf 1409359877)) (node (lf 29140078370853) (lf 1335392) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564851) (lf 783713203023888414) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 140754333794312) (lf 843877) (lf 843877))) (node (node (lf 92369178402948) (lf 3482023) (lf 134153572876356) (lf 92369178402948)) (node (lf 97318121808009) (lf 12214255632) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602264933595545776) (lf 11275075624) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047028777) (lf 15838961772) (lf 7047028777) (lf 7047028777))) (node (node (lf 83418980840614172431630340) (lf 711654507528044572) (lf 140750643134532) (lf 83418980840614172431630340)) (node (lf 8781505959783715651750) (lf 95667712540696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 954858784151896110) (lf 14430150867) (lf 14430150867)) (node (lf 69826975260759) (lf 1044943975603830854) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 48929945346057) (lf 107214061436974) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730989123407855654) (lf 783712101901647900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 1144014369366966326) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293449) (lf 882802293115224072) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 17181098006) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 810731499300257808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094074925) (lf 864777996316704798) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 140754333843470) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049483) (lf 3391869) (lf 129757942218856) (lf 95118293049483)) (node (lf 7181033515) (lf 17046683664) (lf 7181033515) (lf 7181033515)) (node (lf 15369674949) (lf 9371756731943835041836) (lf 15369674949) (lf 15369674949)) (node (lf 8389500973) (lf 140754334023716) (lf 8389500973) (lf 8389500973))) (node (node (lf 117110136283269) (lf 774708756708950046) (lf 1153052358839484472) (lf 117110136283269)) (node (lf 3691421747) (lf 105563317338136) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 7084369478396991160372) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050110474928310) (lf 1130538761970434152) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 101715094446217) (lf 13087703092) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 7896026204447548293148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564376728) (lf 963886874261880904) (lf 14564376728) (lf 14564376728)) (node (lf 3277079) (lf 1153040260990173192) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3211609) (lf 135250937036836) (lf 9597689991)) (node (lf 100617059360903) (lf 783713199668314128) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523358271) (lf 1144001175227203614) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 10066550806) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961448981879698046982) (lf 94560953065488) (lf 828759099465728036) (lf 9961448981879698046982)) (node (lf 97318390292645) (lf 6346391613663047041048) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745223) (lf 1144008871808401452) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 138003206242392) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832446984199) (lf 107212987924510) (lf 47832446984199) (lf 47832446984199)) (node (lf 64325524299813) (lf 10201333784) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002017000365523092) (lf 954862085371232308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358953199) (lf 9002650693891923230728) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1286173) (lf 107215269199936) (lf 1286173) (lf 1286173)) (node (lf 11511025036863824265240) (lf 954848891231698972) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056403) (lf 1144030862041153620) (lf 2056403) (lf 2056403)) (node (lf 3178789) (lf 82472901722126) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 9002893891570336563214) (lf 1138823)) (node (lf 999903581552459926) (lf 14228414548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1007677) (lf 756691607138664478) (lf 1007677) (lf 1007677)) (node (lf 1827031) (lf 138000521560072) (lf 1827031) (lf 1827031))) (node (node (lf 79791760533807327459983364) (lf 3342691) (lf 2097328) (lf 79791760533807327459983364)) (node (lf 10920940896786378424328) (lf 819750793317302288) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1441187619047702584) (lf 864783492264230952) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 12349300792) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 819738699561877528) (lf 1153049059096592422) (lf 14161207443)) (node (lf 11142328850567594852366) (lf 6715389545532692463640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827015) (lf 7822239238048180518958) (lf 1827015) (lf 1827015)) (node (lf 68727329300533) (lf 1130512371275055172) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 118209782210711) (lf 11544059948) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 92369446043676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 954863183003811894) (lf 135804116164807) (lf 135804116164807)) (node (lf 3285391) (lf 17180983304) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 140749300727828) (lf 2483134469)) (node (lf 99517413531813) (lf 1335420) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466539) (lf 7822230222052832739358) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1130531059214909452) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3228021) (lf 127556637229126) (lf 9597722763)) (node (lf 128104447385737) (lf 105561438289936) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620096901296) (lf 139649252048936) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108541542568) (lf 16375513115) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516339626131) (lf 107212853280796) (lf 140751985311832) (lf 99516339626131)) (node (lf 8781505959233624260750) (lf 810731502253277208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 954858784957300782) (lf 14430134419) (lf 14430134419)) (node (lf 13798700558169410289718) (lf 1130537660177088582) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48932092846101) (lf 107214061666350) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107957911) (lf 95667980976156) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 954868682440998976) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 1071953477465128968) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3457353) (lf 882802294054748182) (lf 1105927)) (node (lf 30239724199943) (lf 10200743952) (lf 30239724199943) (lf 30239724199943)) (node (lf 8389107757) (lf 954849988058873886) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 1130494775867523092) (lf 7315726437) (lf 7315726437))) (node (node (lf 10537246853) (lf 3506557) (lf 134156257230956) (lf 10537246853)) (node (lf 15772000427) (lf 6346382606463792283672) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 100067101294636) (lf 1630279) (lf 1630279)) (node (lf 130307833233580) (lf 1130512369261789222) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822230218758660702340) (lf 878301993499017246) (lf 1153049061109858372) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 10201137176) (lf 12282388627) (lf 12282388627)) (node (lf 134705007239381) (lf 9371765743541136310324) (lf 134705007239381) (lf 134705007239381)) (node (lf 2089211) (lf 140754334613612) (lf 2089211) (lf 2089211))) (node (node (lf 828746454143238280) (lf 107214598111286) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 9371765730346996776988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 14362001480) (lf 761883) (lf 761883)) (node (lf 3375389) (lf 6789068428839538032652) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 107763280150566) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 954849988058529808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228243487) (lf 774711501327269928) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 1130504671606538262) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 116553869975568) (lf 140749300858916) (lf 96217938911367)) (node (lf 97318390243469) (lf 7822131139562495524888) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 954857687324721196) (lf 48933166948361) (lf 48933166948361)) (node (lf 24696963180) (lf 134152231018612) (lf 24696963180) (lf 24696963180))) (node (node (lf 84023517546404981246148614) (lf 783718705078321192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 139648178307096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 9371909858729212428340) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099734106334) (lf 9002677715489687502856) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10478164998020038606860) (lf 12885450816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717107974297) (lf 963856090486456348) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 14362083414) (lf 6510321749) (lf 6510321749)) (node (lf 3309861) (lf 11812323342) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286727) (lf 3260711) (lf 127552879132686) (lf 286727)) (node (lf 8117414155484147122316) (lf 1144019866924638272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288703129) (lf 10469998620) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369885) (lf 17046683744) (lf 8389369885) (lf 8389369885))) (node (node (lf 13356032135) (lf 3408225) (lf 130853024677926) (lf 13356032135)) (node (lf 22542605918217) (lf 819747494782369808) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575583) (lf 783718700582027304) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 1130533258909286422) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 6442999824) (lf 828759099599945766) (lf 9346855575561)) (node (lf 8707709976289488486564) (lf 9371657641756916432920) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1486246156182241290) (lf 9371909854331165917228) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16577896691) (lf 1130512370469748792) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 1144006672784883747) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447589) (lf 6715326497336932417564) (lf 103916265447589) (lf 103916265447589)) (node (lf 103366625961301253300994070) (lf 139650057355316) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249059008) (lf 90169080578056) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 1335435) (lf 3408183) (lf 11812372500) (lf 1335435)) (node (lf 352291) (lf 14362001475) (lf 352291) (lf 352291)) (node (lf 417835) (lf 7895981169550786134046) (lf 417835) (lf 417835)) (node (lf 17114587295) (lf 1130522262853320712) (lf 17114587295) (lf 17114587295))) (node (node (lf 92919001325703) (lf 3342697) (lf 129754720993336) (lf 92919001325703)) (node (lf 101716705222823) (lf 98960878764048) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197744825) (lf 92367298822184) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911047) (lf 13288128539) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465171) (lf 83569326710808) (lf 1107986675215024184) (lf 29139004465171)) (node (lf 131403519221927) (lf 774702707113295896) (lf 131403519221927) (lf 131403519221927)) (node (lf 1958031) (lf 9371765740242601426990) (lf 1958031) (lf 1958031)) (node (lf 134706416615636) (lf 1130533261996294212) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7896026205551489900678) (lf 1144008871808172067) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424767508519) (lf 7895981168451274506268) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 963870384137617462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3449251) (lf 792724803009429512) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 11812388886) (lf 9463472261)) (node (lf 125905424130181) (lf 17047249022) (lf 125905424130181) (lf 125905424130181)) (node (lf 2056347) (lf 7822239229252087496734) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 1130485979371716622) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559947) (lf 3277175) (lf 17181491270) (lf 15944059559947)) (node (lf 6789194545579406164104) (lf 8322088976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1614019) (lf 95669054717996) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 2097179) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108525703317) (lf 10469531676) (lf 140753461706862) (lf 117108525703317)) (node (lf 864788446912544936) (lf 819738701508034584) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 64327403610133) (lf 117659421818926) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310323383) (lf 1130533263338471512) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10330573028832560971784) (lf 954870335466537012) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802102669463) (lf 7822230220953321111580) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438565912) (lf 9371909865326282195008) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3490065) (lf 8707691939896383438856) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543626759) (lf 3277139) (lf 91270471270436) (lf 1543626759)) (node (lf 88859811120682653817520134) (lf 774704900767711248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685058221) (lf 954849990743326750) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 1130531059751780372) (lf 7315693637) (lf 7315693637))) (node (node (lf 17043571204107) (lf 3441023) (lf 135256305746036) (lf 17043571204107)) (node (lf 24741897609229) (lf 702645109585575960) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736550504384708614) (lf 864785692898099244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8523735087) (lf 1130534359494672422) (lf 8523735087) (lf 8523735087))) (node (node (lf 30238650343447) (lf 954849988058832926) (lf 1153052362329145452) (lf 30238650343447)) (node (lf 31339638579237) (lf 116558433779736) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 9371810779537410097204) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050675216444) (lf 140753864188020) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 972878684850651272) (lf 12215148598) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953558569) (lf 9371810766343270563868) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 17046683720) (lf 1827037) (lf 1827037)) (node (lf 3522845) (lf 127552744914956) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548883) (lf 3309867) (lf 17181032462) (lf 548883)) (node (lf 10551960982613777399830) (lf 589891) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864792845495992472) (lf 6641584558137745408030) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826911) (lf 1130484879457419272) (lf 1826911) (lf 1826911))) (node (node (lf 22541129293831) (lf 3514795) (lf 13288996934) (lf 22541129293831)) (node (lf 57727112241161) (lf 92367298560016) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325175) (lf 810740296735686696) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 140754333909014) (lf 7047274535) (lf 7047274535))) (node (node (lf 149534722326536) (lf 548880) (lf 1107982276497424422) (lf 149534722326536)) (node (lf 8707709976289488437388) (lf 7822176175558769311768) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1941725) (lf 11543740460) (lf 1941725) (lf 1941725)) (node (lf 16309182643) (lf 1130533261190987832) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834823) (lf 810742501865848876) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702591025301) (lf 711654509474201628) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415315) (lf 864791190456238134) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105536) (lf 107761266884616) (lf 2105536) (lf 2105536)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 127553281785876) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1144031961552699459) (lf 1400995) (lf 1400995)) (node (lf 1548459) (lf 9371720695450234617886) (lf 1548459) (lf 1548459)) (node (lf 193520556818524) (lf 1130534357481406472) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 92368171745412) (lf 3375473) (lf 108864805060676) (lf 92368171745412)) (node (lf 128105521160359) (lf 1144013269854748688) (lf 128105521160359) (lf 128105521160359)) (node (lf 141300197728433) (lf 9371900844932887904296) (lf 141300197728433) (lf 141300197728433)) (node (lf 15503777959) (lf 14496784472) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801155093) (lf 13087473688) (lf 1071964475265761348) (lf 46732801155093)) (node (lf 131403384971407) (lf 7822203197156533583896) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 864786792409727022) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 140754334285892) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301653) (lf 864786796906020910) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424633258007) (lf 9371720694350722990108) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 1144014369366736950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522823) (lf 8707610875103090622472) (lf 3522823) (lf 3522823)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 118757322850326) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 756688302966505488) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575917) (lf 9371765731446508404766) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 1130512367651176462) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3187075) (lf 134154915053656) (lf 24740957921293)) (node (lf 1400875) (lf 14362001424) (lf 1400875) (lf 1400875)) (node (lf 11953940559313576148996) (lf 810742497369554988) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 747687708499165220) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 1144003926019784732) (lf 8707908139066776682552) (lf 99516339626117)) (node (lf 105564995961000) (lf 864774696171208728) (lf 105564995961000) (lf 105564995961000)) (node (lf 102762974726248130400632852) (lf 1144009971320225838) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050111280365750) (lf 1130533264412213352) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 101715094462601) (lf 107214464090164) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505322663) (lf 810733703155580956) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311374647448) (lf 12885917760) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326229) (lf 9002902895471056437256) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 118758262374436) (lf 4764917767)) (node (lf 127005338443943) (lf 954848888546885648) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592311) (lf 9371909846634584522782) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 1130537656821645332) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750411) (lf 83565232717840) (lf 6789149506826970382372) (lf 25840603750411)) (node (lf 11068532857727317475340) (lf 702645113075236888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933166964805) (lf 954857684640268332) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943791) (lf 138001058758712) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830836371475) (lf 10603749406) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339638464533) (lf 117657945423896) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 1144013269854912564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14093884496544902529086) (lf 792710509358055432) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302683) (lf 1144014371850010678) (lf 1302683) (lf 1302683)) (node (lf 35737953542169) (lf 1144000075715379228) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 9371909876321398472788) (lf 1827027) (lf 1827027)) (node (lf 3473695) (lf 792724803277864972) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 972874286065451022) (lf 1204357)) (node (lf 122606218043535) (lf 139646433034307) (lf 122606218043535) (lf 122606218043535)) (node (lf 516157) (lf 7822176178857304195102) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 738675560167014408) (lf 8523604055) (lf 8523604055))) (node (node (lf 40134926016521) (lf 3228003) (lf 15973351534) (lf 40134926016521)) (node (lf 57728185999369) (lf 954857684640038928) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581121) (lf 819747497601056808) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 16845684774) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013707411) (lf 139651063988240) (lf 1153022670817132582) (lf 12013707411)) (node (lf 11142112669538808283150) (lf 9371702677753190219800) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14832672909) (lf 810743596881182766) (lf 14832672909) (lf 14832672909)) (node (lf 68727329415221) (lf 1130538758749208632) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118208171532435) (lf 864785690951942188) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 756690504137375772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 954863182198407222) (lf 135804250415303) (lf 135804250415303)) (node (lf 3219847) (lf 129751499767816) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 17181081620) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 786499) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564843) (lf 95668115193886) (lf 1564843) (lf 1564843)) (node (lf 827427) (lf 1130484879725854732) (lf 827427) (lf 827427))) (node (node (lf 1006739467) (lf 3506545) (lf 135253084520516) (lf 1006739467)) (node (lf 128104984289445) (lf 100063880069136) (lf 128104984289445) (lf 128104984289445)) (node (lf 1153027620231151800) (lf 92367299018792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282128667113555558440) (lf 16846258284) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86321931657363) (lf 878296495806578716) (lf 972886382975057990) (lf 86321931657363)) (node (lf 8781442908838841073806) (lf 783709906368053272) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309199059) (lf 963865983540854830) (lf 16309199059) (lf 16309199059)) (node (lf 69826975260727) (lf 1130531063107223622) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 48932092846103) (lf 11678277678) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104730989123407855638) (lf 7822203199355556839452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 12885491776) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 972874285662797832) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 792724803948953622) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 819738698689216528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074909) (lf 105563719991326) (lf 4094074909) (lf 4094074909)) (node (lf 1990819) (lf 1130485979774369812) (lf 1990819) (lf 1990819))) (node (node (lf 10537246859) (lf 3416479) (lf 134155988795496) (lf 10537246859)) (node (lf 90068884478223274941366282) (lf 139646433460240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295801989) (lf 7084369473998944649260) (lf 14295801989) (lf 14295801989)) (node (lf 13429788191944845590572) (lf 828753601303609382) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 6641530511650192507012) (lf 783715955963707422) (lf 9002902928456405270596) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 864774699660869656) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 7896026217641687826484) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372058511608756486326) (lf 140754334580840) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 119307280490633) (lf 98966986260532) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925142) (lf 819740900531290140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564360344) (lf 14227767368) (lf 14564360344) (lf 14564360344)) (node (lf 3293463) (lf 8707908112678497615880) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 17181212708) (lf 10134560903)) (node (lf 127005338427527) (lf 810734797835190288) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228309039) (lf 10604216350) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 10403102742) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 100066497314832) (lf 972874287541846052) (lf 96217938911371)) (node (lf 97318390292621) (lf 6641539518842936737816) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166964745) (lf 7896161321232462676012) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718383) (lf 138004279984232) (lf 17114718383) (lf 17114718383))) (node (node (lf 84022336846697872777953286) (lf 1144003926154002462) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 64324987297813) (lf 83571205996568) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834291348) (lf 963869282746941492) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304358953183) (lf 1152999579059339272) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10478020865789331144716) (lf 954868679756505152) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11511056563710617518104) (lf 9371900838335818137628) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728667) (lf 14228095060) (lf 1728667) (lf 1728667)) (node (lf 3195173) (lf 792716007318929422) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 9002983963562884136974) (lf 1204359)) (node (lf 999903581552459918) (lf 14227767363) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516147) (lf 6420241643651337650206) (lf 516147) (lf 516147)) (node (lf 17114587351) (lf 828747552714588168) (lf 17114587351) (lf 17114587351))) (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 107764488110136) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 864786790262095888) (lf 97318121824421) (lf 97318121824421)) (node (lf 175926223028284) (lf 105564391079976) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577798375) (lf 16845832248) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161436819) (lf 864774695835664408) (lf 1153052357631524902) (lf 14161436819)) (node (lf 11142328850567594819598) (lf 7084324427007554584600) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1958087) (lf 7896026214343152943150) (lf 1958087) (lf 1958087)) (node (lf 68727329169461) (lf 972885282054144068) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6715326495144419672198) (lf 13087637548) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424645268) (lf 6420241642551826022428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 116560447045686) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 6125057697579801018376) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 9002983966861419020308) (lf 4630618117)) (node (lf 95119098552453) (lf 1015875) (lf 95119098552453) (lf 95119098552453)) (node (lf 1466523) (lf 810734800788160542) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 1130533258238197772) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3277173) (lf 129755660517446) (lf 11476770955)) (node (lf 101716705222793) (lf 1144019866924613648) (lf 101716705222793) (lf 101716705222793)) (node (lf 565315) (lf 1144006672785571880) (lf 565315) (lf 565315)) (node (lf 128108541542568) (lf 16509747227) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117108525670547) (lf 954870333855924252) (lf 1062977067220303976) (lf 117108525670547)) (node (lf 97318524526761) (lf 98966247473176) (lf 97318524526761) (lf 97318524526761)) (node (lf 8929188018558074372242) (lf 116559910174766) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421719) (lf 1130538759688732742) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48932092846089) (lf 1144009973803499566) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802102669491) (lf 783712105391308828) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332377) (lf 9371900858127027437632) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 1098975075229401096) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006706695) (lf 3162443) (lf 972874286602321942) (lf 1006706695)) (node (lf 56628540203047) (lf 83571205406736) (lf 56628540203047) (lf 56628540203047)) (node (lf 8389107741) (lf 10603790366) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 1130504671472320532) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988677) (lf 3539325) (lf 135255768875116) (lf 11610988677)) (node (lf 11745452171) (lf 6420169582758764707864) (lf 11745452171) (lf 11745452171)) (node (lf 56630687883271) (lf 819749698503360556) (lf 56630687883271) (lf 56630687883271)) (node (lf 1957999) (lf 1130522264866586662) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 864780749256523806) (lf 9002983994349209714758) (lf 7822230220957683957892)) (node (lf 16308953267) (lf 83571205799960) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237781) (lf 864790089333997620) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056435) (lf 1130537662861443182) (lf 2056435) (lf 2056435))) (node (node (lf 972861642219094152) (lf 954863182198366262) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1515577) (lf 7896071240443822080028) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 1144031961552699464) (lf 778323) (lf 778323)) (node (lf 3391773) (lf 8559955859918876213260) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 108862791794726) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 10603446288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8523341871) (lf 94569274638376) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 1130511268676403222) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 116553870237712) (lf 8560118002699601379364) (lf 10671480967)) (node (lf 130304007577765) (lf 7895918115857467949080) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 9371900847131911159852) (lf 57729259970569) (lf 57729259970569)) (node (lf 24696963176) (lf 138005085290612) (lf 24696963176) (lf 24696963176))) (node (node (lf 84023517546408279848181766) (lf 864783498371137576) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93091568025198314593222676) (lf 1143997876692549656) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254295) (lf 12080382004) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445881521099733975230) (lf 82472499068936) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 846763051944411276) (lf 13087801408) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288719529) (lf 9371909845535072895004) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389402717) (lf 117656066457686) (lf 8389402717) (lf 8389402717)) (node (lf 3326245) (lf 101164599672846) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p34531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x214c46787b0a4eb0b6419952738a962364435c8cd10d546463ac9190a4e3131c937c04d09b549b632c875f0e1617e2935c69d0d75126e238849a91ab23543d2c7a5110e18b23b1c5ff0ec5133e25f84cea4d3233c4295267a0d2424c1449078a4cb0e9c64a5263844608e23b2c7590ec9498603b80ac8ec71d643b1525f8eb211643b247f98f761fe292ec36f0cc6010411d525b8cc213ec35b5259844a01b41d2826524af0fd440088cf1055495616c80c10209494e08a8158a4a306343108220a49f189c24a8780a33f12348cf524da0da18b2925c75d0c3e1d243bf524983d611e40b3820ea3cf11c48f3524788a6475e2ff861120ff18bc836c49f200722344478842a00307bc10e482f85b20d0419c44bd89121e020b0c1e90c5a151c0fd415b82b6005c0b044bb8456012c340838d0572095205ac4bd085612ea059c0b5002602ca3cbc07701651e5600887970f291f6e31787730f3b4614442459f8682475a1fbc8cd0fb502462498782811b08b41e182af04fd001e030806300ca017c048808d011e167c8009003209a423c83f805d064a48fc85e822d105e1a1c3ce827907860f341e490a11d563aa40038001069e0d2c24b82e508c60fdc224882d05ea1e5c83687f72457198c11c479d80ba48fc85e800700020a7c153906d2142198c3ce482f80ba48fc85e822d000e0004915827d0502428414f83d120da4314331868b0f3b1adc45088a30f2e1e743fb882f04720fdc172849706994006030805f200214847fa522b845a491a822c4c924554006046809100c6017c82290010992017435791fb09da064c5ae50458b3e023c046809100c6017c8229000a48f0a9c1e1827ea08b1abc11684c900ba13b4923904504fd491e1358d9aa48b15942e852438b2e13b2920c6a304fd48fe11686a3055609f2195c0c10656041243bc6730d750026004800110ed48f61af8448a477132435084eca4730d5c1ea521d80ae05728f3c453093d4306916882ca17f233c44f504583262c323c1c75d0f054026456882e8b3f0184031805f00ba0e84804859f1fea4114823832523f540261d0808f0122018c032805f00ba001c0009003211e41fc192822d050209e434386a90d460a7c86090bd20da198c8f386b7243a22843cb87f704720bac28590be8b3f018c02f859f200314847fd459f80ba0e848fd86af0992018c02f9009200213b430e859f0a42392c72492378a1217e2804c3a100ba08b4357827f23f6023c048805f246e0c9c19282ab2012479c803523780ca017c8ff5235898e136a919c6090bf148be91786b6a46314742cf85f8a45f2284916c8d10fed48ae2cc84eca45315145ad47ff822e11223d1c7a30ffd1f3e3d187cea44f00bc061c1f3018548961918321089121de33086b723ca1342438c8ad10ed1fa643887e88f5b1fcc31787ad1121483e90787e8a4471b7c19c5001a0024234192907ca4431d7414086a90d5a1e0a90fc6ad04fd487685791fb20f9486e1168280a433046c0cf5217822a067a90ac2d9067e0ce2909c6f702060ce2908c46b0405483e4718884a41b054409f802ea41704ec0a5802ea413193c394520785b20ce2101c60b04054816304856ea40747c431752018816118c1a284b2a3ff3ff4290908e843f18940f78103043d47be0f691eea3fb1d7431186f70f0147ee11686af050147e623284b88f7723143dd51e78d12479a8f6c1ed23d9213609a884d0f9b22b43e651f78e0e1c9a425c8d1109547d6357827e90db238c43651f38f8e221a40ac8d7102947c68c7888690e3238c469486f911e21c23d3c7a710dd47be30691ed88ca08128f5c3430969213e42788830ff947a623191c8a2f318348bc51e78012000433084cf0d6e479642588d11141478e23a847f1a511b2636486dc915f0d0c8ea46fd915e1bf28f0c823119a23628efc2d90669477634f86b88d870b6436d8241060d1b06360863d0d85476e8b988dca3b3031436791c891c31a943a748af91c2238c45748b381263e2a3d4c7a9116546e622d91b8a3af118c25951d5881612ca8e9c40722fd47461ee91cf887a0cf28e6c0dd0409472e11782310891472616c830aa3471d648d151c7851241d28d2c46f23491f7e41e87c791ae1f7a3d5c7ab0f8d471611e84670609470e08e821c9043235c41051c1899617e28dfc0df04920c328dec1230e2615c28ddc6d505e146e630386d50ed146d61ab91b4a36f114c2288beca36b0b642338448a36707a430381faa363463c41e51af88d246b60a284a2a3570c2c11e834ea3530814100846902b9469e18e8427076d46961aa83b6a347181c3b351a1829a079a8cfc1ef031608728cec67f09b5466e3fa9199919e20028cbc0c5021521163d6884491271e4c449863a91d31dcc474881d916a207240cc8e31031465608a802ea32707bc10f51918dfa1da4458918f91ae23528c6c1eb08e6127c108918b9076462647187e8a30f23ac3f8c88f0fe1461647188e0a30703141855181880a45fe23084b2a2fb127c8bdc8e111c620ea8bcc1ed01c211ac102517788e245d622881e9093e033c42181fd22e71eac3f2517183d2033c0fe810b0fbe235c3e1420383da051c101516f8c9e191c0f7821d031a45b60c58752894707b410144a18946105c250516b83d2180422881fa8c6707ac30a8473041d18c631985d90c61) (ReplayFast.packedGroup 6 0x1c463af871085c708bc171477d8eba1df23bfc75d0efd1e063ae878084fb08b413e427b845a09ea0ffc1ed03fd08060f68200840f07b410342578456095a12ac22b04a90946115825084a708ac1294279845a09e2366c7610d9913b626484ec86c708c41b1424f8456093a10dc1ef043508860f78220843307bc10c51a388be468a90fc083243d4c4e311931291971aac465408d8106023291fc07f247d492e247924aa49f1d7492751fb810e47ea9b3c43d086e0f523cbc2a90f2d4d960c1802ea3eb0ab48fa42678d1e089493c8266861f01e411682a9064a09f2184c309085e0c3a96fc2bf015542fe02192de90031a3440090bf257146d624591b48fcb1f94214888f10694d8e1b2815ca63f01e41569308901720e44054853851a4c7a400c22509822004429826709ca0e842bc81a4a6c30eec224534b8d4a4d2a9afc68d25491f5614687d4a6bb0a340519279a4f21ada90fc22d07a2487a3cac79510a94d6e11683c50d5a09ea13fc22d04fe09f41dd9224a35318348d45309845a4c229acc88710d3235c43452df897e198496f5357854e47d2453c0630d6e229c9a353558fbe12629a1c4c126854d4e08c85f8a56b159c95a5351844a0c5413244d1897e13429a7c65f0d6d4d361128266a63f0894347931ea5f30894988831525f14a263469288a6971dd43a6409f820e027a94ec083045a0f4494e53498d1a138a8fac22d23e94d1e01a81bb01414d1607d802ea68715f427251f5878647d299cc65f25714c263569308914f229c3db53138dee0242822c1d5267116862d0931291a3021482245558aaa17e2294c5290bf1232e26480850b4613b2216c06d0859230e3048570912b0b0c35e47db8c261f6a3ecc5bd16cd003634886c50e7a230c46588d1107222543ec863b001a05f29a0c48307ad4cfe0dc8373267b0a2c1d39257014522ae46288aaa677075c99cc04901614cde2b085d2a66b19d426d533381461c14998c80b0e4220e4460532f8c46470226dc56309b520c6471883108514cb635092caa64b15f499244e18f6e20e442d84c109c14c96260828b0d364c94995c3a525f521ce0eb80490159172642988cf10e61722994c22d23e949060e480b08aef08b492045738ae617a42bb531d80e24c7297ac07101464bd4405532788c60c12992d2e909c94c8e3058200a6431a7c35d42b18d460ac494647d18086151408984d102fa212431bc8cf0fa118d631b8635263f0e9413348c987522164464873ca63b4bcc97480a2a5ef019497b80a081470894051531b8e1a112298cc5790ea1087610e92a0a62f044c0be50458d42411291fc325247d4c5626083b125b24bec974d2e910b1145e28b85f8a62716742fc524389921a7c92153118d26138a987c06525e50f3e311878287970f2c1e78448a61b234444a863a9193220c464530b845a09fa946c6750d7d0296112806301471a649464001814600040525309878a09fa983c4bf0072134226dc4c709b54c163e387eaa6070b842245301807249ba2b4c5690e4d136e02b84daa5ff1a8c97ec2ab0d754bee112869b04cd0236351808c8f4b17943d2887aa5f321649748264a5ef1edc97ac83910b64a12979c4c10d2e15ec27252f183b60afc05952ef892a189c80052ed914a1ada3eac3a506e6495c3ea52eb8026008c33f856109b50c0618082f708914ba644188088f271e4c42452998d4a1dd494c864f0df14b9e32e86b68b2b16542c885f8a5cb1adc934889ea4df12fc335854309a116b6264926e8b5716ac2f785aca5c7172c970c5350b514b7e2a284d0a4e319fc2b09270a33b131c8ce52dd80c205f400180a0a5b70ec43ea52d98d2e160c27252d7a572019496ac8a50f6b02841edc8830f690f661ec843507b54976111925ca5a71c9c1ad872a8fab08943ea52d1900a1ef646287bca59f005c009819ea59b004c0d047d58d1e01b4133442d844a044c0d783a504ce05f4403839f915a1f521cdc39f085a0e6a8fac08723e91cee31d873b112a234446151fd892647f2965c6750d714b269638d6508ba3322963c453089a113c66941a7834e40a40dd90a2834f06e40df902c8347069c00f81a2a58b4b14963907105224292963c295052e41aa962cf951f1a0a4c7c352c3a1d241dc1bb9036a58308ac028824ea57f11cc30a924ca57b2cfc1f98d628e6304540ab472b8e62190439551a9804a035c8d452bb91b6205e45a8816a5731a3435b52b78d06095a95ac5570bf14ace05e80e2a5631c1c39452af81f200ba140c48d09220a02956c48b07a54aae08a81a0a55318f431f86f891d30c743ad88e8914f20e445352a78d1e01c435b92a58f26227a11cc223007a0bac11c52a3822a0572950c0bd02094a5e30e85f88eab1d743c447518ea219243aa51c383de470c2fc413f827e4a5a94fc22d253b1ab4140482f890a20ba10ec62504394a6e47688378852211c41b48e7876e239c414c8cd10514a6635287750e9d4a5e30584a2843f124410f420583da081294ac7792527121437c48bb91a222ea948c22f05b600ba947d1810816055a946c3a704cd4a2e24284b2a5131ec43c9c79310a6138a943c0210cb14a1634d84e38982138a941c4c100e2139245fc8ad117d4a061ab8448a4ff015c0ac527d845a1aa432c453f823a164429f527b813e1fde3fb88d10f6549e68cc889ea4ef)) (q (ReplayFast.packedGroup 6 0xf62a27c27107a551368d8876886fb11641be8766a89720a43f654498d5209eaa23c07f067151168c28772a88714e409054418cfa0952a1fc45f0c0e50f63678768a87705141cc5439847a0e5aa1bc7a90dfd509e2318341284d50d629a85a6a8671c4c1cc5431829a0e6237ec6e70dfa1dcaa17c12b03f50df68f0837ca85b12cc21b8306a857054c251542990be23aa2a5c86b0a95509e24284b8a84b121419c45538aa617e2a11c7390ee150861aa883090df21bc475541f8d0209428bfc48307f245faa0ec055049d506e0b1873307ad50661358332a82f19dc12854158906100425b5413842241660858fab8f8a1fba7c2c48b26c20cf27c0d0591f0a01c40378f809f0b41647d5806d1f094166030806300ca416293bc06309ee1a6c050927709c94aae0e492aaa8234f6c1b890c0a32b01f48ca540f8d36099290dd3f50891001e03f921a800302840038000a6db15249b651cd80fe4732a06c68f0d6d502e1b2823aa8131a3c92d54079062204c178540580a2094aa01c68327d550063fb823aa7c701549f153638cde4d8a9ffc62123254ebe3418059275d4ff602a8681072609529fdc65f27f300d40dc9170a7ef0b8c22453f58d960b8a9f9c0390141027e019805f013d4fc608a838b02b94fbe2cc91a4a7db0acc1c68254a7d7016491a51e5a3ca133a9f4c51d0bf14f9e28485938b2616342fc52ed87b64bb29f2c1ad01414ce602b9338a7630a949d853e3857619dc9f0c38b04a94f6e1b893daa7bf19cc35c53dd8cde133a9edc66d04754f661ab83d6a18343041fa53d7822a40029eac69504c903ce05b831501e51afe35186bea7a7020c9d853d1a79e09fc31e825504a60e0417a922508920f0413c53cf85f60e1c12753cd8d5e09f29e5c2f50891027602f931124ee02729e4c07901614f1e3c887b901a549860e89260a78b010c1b7823aa78701b41d2934ca7831a0412a539da73a22829dfc63d04a54ef623391c8a777061c09053b98cee094a94bc535252d4ede2a284d0a76b4dd43fa53b38cde498c42784d0a7631a8c33b93afa61609f412a91b504a54eb63418254a7571a0c1295315a62a05f29d4c2fd04a54e9e0d893a5a68615f42e44795822602dc01d8794a74701dc0e780aa8f2b13043ca9342a743012c127539fa4ba198c917539da45a08ea9cdc62520014e6602680aea72f0514234860d09454e5633186b6a6e31a3c9b85363808a134411d854126c54e4e347828f04c94e463d78827076d4d1e031828f268d4e3e3c78785094e1e0a9c6cacf15a216cc564521b86621aa490d51cd866247322afc02f032a04122aac55f0aa94d0e0379342a7171004259538986ae0e529c3c5b9159d4e161708658a5ff19cc97f53838d9602fe05f82e2a703121c25c537d8d3a4df29bfc60d26b94df633886baa6f7123c22453798f8e45aa1dec3bd0349214e0368852a6ef227c9bad26925094b9634684e30cc24b929b9c62723254dc633086b6a6df0504090536d8cd613429b5c16b09c91e663cc80f2a6d30d5c1cb535d88ca128a99fc487043143e62468218a1eb0d6409047bda1f243d23ccc7bd0f311e4e3468792a67b0aa403c9220a67315ac8ce532b80f648ea992c627044105de0bb9315873e00428e8c48b23a14bf662583e318814be6312821aa5bf1a9c27652d9a5d24bea915d22b25094b5e1d08756a457216c4058264a1f343e414690eca4430c9c8e6c6a904f946ee3128495232546e63e68010834306840d2848d0c4a464a8d2c6af09d91f460d887d082c318040b0427f854e09fa8b8c4f925ad42fe22d917091c71a3c9ae48d78d264be2467c063267923360389324918f08b491048c588ba46ea45ac07525bd22b627a9338913b1a7444a489b80c64cfa31ac06d0c69226633892fc912f01c498a488f89824b62446c0712655220e111922a83f707a40fd420b83d6082a108c1eb0421220630691cc846f088c11b423b844608ea0fec1e903f907de0f481f683f307a40fc44d3897e134a43fc3e12349084e0f58212841f07ac107420d83d60832134c22504d10986112826089cb13042724265844a0992131c22504c51dbe3ad876e8ee31d6c3b8476d8eb61db2361c33f0d8521f63ac91b88ecf1d643b344e78982139a3b4c7590ed11dce3ad8772908f13ec85f4073908e01ca3f9c8470fe51f9e42387e68f93211c3e4485f911e217a41cc88f11191e6e41c879a8f4320e43d047b790721eda407c883101d1e7e441879e90b3220c42c47d791061f5a3dfc8830f7d217645a885c901b22d440647c5916a1f12411c8cd104520d646b88348f5f235c3d7486191c62182412c8e3104914ce456853290f722b44634833918a20ca408c8cf10211e4646787908c77227431d4879913618ea433c8990c75219644b863a8bcb22042f2486390fa1792430c8790bc9217e43f85e4906b21ec2f2453390ce14ca283c8650a0d20ce43085069023217c283480f90c6141a214c83508511ebe419842885af203c16b479b90220b5a039c7af00e500463cd80108f331e6400847918f2200423cfc79f00211e863d08010a64707b4991531180d64c4297dc07125f54c3e27b930e850308b414052b784564ada11cc669047114fe265853ea50b01c4942525183de494292ec29324b9167e242859e897b1d7425e432b80fe0caa090c1f10241) (q (ReplayFast.packedGroup 6 0x50e29a3c501268d4ece02293b2877b010c9db411b82360ef2299c4c50a650b5e11382d68f37089c3cd4833898620ca283c4c30a0d203e261880e9023130c40847d5835e1f52a9ec33f2a7954de30d9536a84711eca11550988be5422aa4c07b29e54f7602293dca81f01c4a07545b8c06516aaa3c6a125194c0627e9300a6db010c9b652ab80ee4aaaa15c60b28554f3e15993cea7df02149f7488f80de223a440c1ed110155162328202aa5b1894a9654f1899253c29d5c0592755469604391a4a56f016495b55438c4e493ca86919f0d4a1d4aa9fc48123124614a9f5541890e52c2a9fc61b2a6e083c39981630b5154f624986f304de477aa9dc2072672146a906c4a3040a02f4906553982a2081aa9bc4810ee150ce22f86070f8e463c0fd9433234554d6301812d08be07ea956c26b2559508e30b9422aa67113c24c55318c0a5262a97c61b2312461410783a90ee154b6248810304411676355859d09d954ae309862caa53221431655278f1e47f2a92c78f249d548e30895218c0218b287cc19d21f10eb68c287730ede178c1d68830aa3f0f9c250551d8422546e7d5810caa3311a41014f31816e00ec79855178c3205a410755158b7218c2a89c6150eb618bc3ed88850dbe462441780e504215446316950f8f3a1dc2a0cc48b2831543631384950efd542e0c5848d07a5542630381fca53f01fc94f5325892a4c921d1c3a3062d541e03c82a9015d541602582b528e9145628a85f889a300e433091710d1a198495c80391142227c425926909a216d4a724281850240029c9c0370cc645c29b1c06327254cae425922d26c516b6995861d0cea16b4a7fc6090a6a17e2a7ec675010e48d491d94fb8c124a5a71cce39020e3922a7cc377047553a61598398a9cf0ec44f354dd8a86375aa23c3a504cd4f1603e81a8909f19bc427522b80e248aa427c045109d235e03888d6a50f008c943484f899e213c93147b5a78a06e43da87fca4571a6c9155229837648a29e2c66f278929a6a238a55025a29a2a23c133025e292a785c6a129b93b863fa863702f93b4633084ce9d9f480c3b44e5b888610e49ad9447261138a602c94749c3f01fc72d4e199da238a470c828d1c3d385e7678e171c320a1470f4ed79d3a0a5c7584ed19dc23c2a767ced105220a2c7674ed19dae0a1c7684f0b9e160a3c76b4ee1852e0a2c7704f1b8326078272dc1f303de0c940824899a9ce396c74a86a311323a6272dce5b1d3a0a0c1428f1aa9cf396c1418e9d1d620a4c78dce9329fa3a6272dc2830be617dca7d81ab03aa076c0e794ff29f208b498494e90b5254148d28f1b1cee3aa47578e5b1d463b0403794e6aa0b19c435f54f9a9f2540e14186c0a9ff0a0c03a807900f653fca7cc2831d3253e4a7e8e92a9ff17cca7f5501808e02c2a7fd37d0a5953f60259474a9f70a0c05954f99d2a0a24758547585fe51d29f6c68127d91af633b82b70d7953de44e852c8fef1fdc92e519ba336498a271c4f309c553d616086c0a9e7011c05754f183e207cc1168087005d49ee93d9262a9df0f0c13c54ed871615c29e6c61b042146e6303845f0ed13d0e8c5849c9e6b021c9e64f31a37204d2466c4f711993c8e0da857d24ed3c7e2938e489e373c6c79a84f109f63cc278dcf1b1e4613d478f4f359e863cd2a75c54314415366a6c8ea29e8713bc7a154e983e207cc263804d005d539e2a285c8a413482436e47f98ff2034aa5ec0552979539603284e4a9c71a2c35b54df80ca0a44a6f54e18516537e0df80a0a9bb19c435c54db8cea1afaa6bd4d70471536675484f11d61535e3fe83db0001535634e92caa9a71854a4f53178af20e8403081ad262d53462cb83d6a99f132429654cd88e61272979c169041917262bd85c925e54ebe3578087275d532e2de8ac4a99311bc1d994c7893a20a441f54c58c0250baa61c197033600baa60c6130eb607a43008834a97f16ac2d785350bad52f61c99492a9770b7c19c54b9891a18840ce9000a96f192431e872ca96b1804a4c54b3891a062c10c421b8c42063410d54b18c42063480054af891a066410c54ad8c025264a55d1f30c5952a63009499294f47cc31754a5a41e18c2a51c63102161f263e48890a9430374103549f84220bce907862c85df0bcc20c82eea91b172ca46549da30a4624240947904221b7c072852ca9371874296549988b6033c0fe54978c26185462d454f8a6216d42a754958c461dfa8f0c14507350dfe8f0837ea9271a0412b433b8c3a13ac2964337867610dc19b5323828e4c8aa3bc46928ed524613583d8a8f71d24a3d548f9ada0f846cd548d828e15ba42fc85f28b5522e19c82a706795226356827aa90f14f40905485890a0d2a457c485115d520e02480aea903118420384b6a8ff01fc13c5463919646941ea48d9a8c62362a3ec6e728f151ee0c983d6a8f3120430d8772a8ef05140ff54758cfa094aa19c1232865501e1689406a8e7118425b522381ca488aa38c83110260bb240fc81f063951be31184bca8db19f4128481f8fe2207aa35c6e70edd51a61a184b8a8cf0b44178546584da00baa31c86b0a9d518613a92aca8bf1e7c43c545d88ea1dc29c5c4832715516e22c871f0ecd21be4378588a8b30d14a2bc3ff0965515611986cf0619514e37387728cf719ec91a485f90be2372a28c73302c6) (ReplayFast.packedGroup 6 0x463ca1e556daa4e001a9ded1db2a1148568c787c70c0e54243b480c50d9e4ef28d6c6f72429001e003878b2b12114c233961f08ea127c41e91ad2356588c5dd51aba31e1f1c2338607286646cca8491a30ed210f409180c50e2646aa8d6c00708a6587c23a849f107a463c233878b2ada51dc8d6909d05fa17ecafe91e0aadb587c23a800708a6127c41d91892b4a20f48c791850f1655b4af095bf2bb2568462486e7215a550c1d3876eab7f119ca1993b717ae0d3cadf8b9aabb3114c23a849f107a463caf0960f0f8e119c1188435087a0d644a1860723665424aec8768928711d424f883b230a2f5c4a1942317f24abc92855e18e265782b11c1452bb5587e0038e06ac3b17ec8d755f38ec20b74224556d88e2119c1ab8453093e20ec41e9189230a463ca198c052c3a55b4af9561d86ae1234a85818b07ae1ccc35687710c1e1764110876701fe1c4c9db827c875707ac8c48819075620c2ad2c61b2b490eb61d68318ac1b3434aab8c04abff54bcaba55f3a79a2e3a9b2c18926c9575603a80aeaab32314614554b8eca081c38980c52a964782003d397000e57ca4dac6d505a20bb2003c007136a0d5ca3d95dd08ce114c24f883b107a46248c794331a720514a1c95592bf934e6b0f8bba936b123c1ab84670eba07bca85818b2c46472c22482590d524c9436f82db2baa039407f823d072a550c09c8149136a00ba003c0072b4234e2aedc0e103fd576609180c523571b3c8d5556d971e03b45dd4d39ab52119c229849f107a463c69c81452ab21da43b386cf0e2650e48f0843d047a0d3cab64d39ab52114c24f883d0f8e463c003883b231258743b3871308a61e3c85695ff047a576a003c627092a55a424a86272a4a001c36f95a908a6576469c849f10821f143d4810d0dfe022c04b86b32c1a321aaecd3972a4a1bc424a86df08ce07bc3ae95a90f1e5434a5895d8aa8711c418f954323cd58962338449072a092494855d9abb21d4a8cbc7c5232d588e233848f06ae1d740f795830316472c3a38741264a575411e93b7072a04e40a4814d255e190c3934d01aaae3402b00cc292aae2e3a66dd60119b558860c19442a55f03fc957561f971e58245fc55598bf65562b0ec5d90c0e08445c7561b8c0e1da2b0cc83d10761d640f494332c2f0d4c4184313884e0c4c1da561588fa0842b09d18f0ed14d160809344ac23181c22f960303f503f618b8427077103de07e80f6ac1f09240a4839aac1b08f4165560b8e920f5aa50c14f29415826076847d2ae15756a85818b2baa09f2b03cfff28fe41eab02c25b20f5580e8ed91a2ac03555c5eb55ff996a0f9c6d555d988a60d6c383844907320b3c091831d10361f1caec55fd8e261d9aafdc49f107a50cc60055f9810609f2afbc627233d57d62da8df0abe7352c6848c010c0e45daaf8c727073157be09e814f005d57a668484531b56300423795e8abdb36ac1f48b74abd710f419a55e9aaae579e3ef849eabcb062ca9655e3a316127aaf0d1a31801577e1cd93ab0ae5577623884731869576e1cd81232bb346cc60054c3a9864002aebc1451801575603f9324aba7231c03f9372aba3096491c4007800e231c0418220ab9f0314a8451aba3560e6aae6cd092aaa3002ae5c5fb23814e1621e842f08864e125b6cb6d02e62c02ae4c43d085e0e5a07bc0f7005d571e80091c3034936965a38da502d23122ae2c35b0e21570e1cb839900aa094aae0ccdb07d22c8a90ac4932b060b64081952d242a487c19e49e586b200ba4c1c9e507ce260aadfc3e722510eae18b83ab041556f622e86072aae476c3b455b388a656c424e883b107a46248c787690bb2181cad98bd6ab771c4c1ce55798e8e55e2adcc13d005d56de19a95af0671401e23481ed06ae401aadad5571801401e249875d0e8e1d049c24ff99ff63fe41449006a70b472c9c28448ab672bac9248b8eab6311cc2378c48ab5311c4ad455af80fe4c2aad6c7df094156ae12d9078ab5311bc69052078926481aad3c35b089156960768210ab4705cc10555a19a9603b4638559f8c8218f43a9559daaa20e72acdc44923960b7432c400f801e04d2accc083118d565e65a959581262dd2ac9cf4324915646233838127951c2e3858658ab1f18342898204ab1b01e413c429d8f8a2034087829d018a08cc186558ba3fa55aaac4c34d2139561e1a8909cab0b030417155838c4e12543c155818c061b543b4557f82a6081aabec6f30cb155ee8fe8d16aaf31d0432c520d8c164832abbc2dd0d9955d6422849caae70f1c80055718c320842ab7c2b3061955b623580e1061555ae1a7909caad303948c9556781da059c10555658dda1b32ab1c33f21395586aaa8c04aabf123422453a980a24ea2a15c469285555760b98619041d556e23381532ab3038410355578c0e5262aaac87d0c0e476ca4c55538daa4382aa8c43d0619553ea198c04aa9b0c2418682d9069d552e11982eeaa87206441d54fd88d2128a9e8c2a127a11f6e3ad87daa9f35504aa144d189e21342914c4fd2451538603194e0a9bf13dca6f54d7807a535a9e9c2a527a54b9627892e4a35300548d4545388fe514aa78d4f129f9538e32f94e2a91b19b4a7c44e380ca138aa3dc48f28f550ee29a948ca5e71864979543988d250eaa17c457285d00060198000a8130a34a0453b788ce)))) (q (q (ReplayFast.packedGroup 6 0xf7c250883f07ee001c05993b7046e07b43c7841316ea46d46f08ca3012e38d28e2d3b705b208dca9d833f01c24712a9dc007046e1e3cb188b752ab654eaad9c61728a554ee6f085d72bc245329dbc23708ce5934ad9835707f64edc22996410e261d9c3b285fb0d9e0384a9d55b3800e08dcad98b752c7e556e305955aab67593400395b3057e2dd4b27878f1f39593e04a8de0ab67001cad9564d800e02cc1a7878f1bc23f0c04b80951621328e2338ca32bb61834aad8095024632ac0e3c5c1038d592e23395db01c20e2c1825649a59e4e8ab23c0b31f1559160ce83d6876f059c1db564382c64002b20c8df108a479c6a5563f8bae3784af09090abf73784af0c5c11be155fe305957eaba7186c924546ba91247ec13c80830b550a7623783e9093908de14e876b0f163b24766909d046e46d41a783fb1c0a0d5c23a846708a657ea11bc007053a1dac3c5909d046e0cfcae98413215908de003829d08ea1dac69c883b230a20f43c5909d1c0a001c1a7823d20ee0a0c8c7847505ca0d94af090e90cda08dc3fa922d23322284b1f82c1057e0a9c86d8f9d21164d8c5ba809529c651aab1fc453215a46ac1c1563d82ce411ab1dc789213956ee8d991a3024656eab1cd08b2b1a3e72b1bc0490729574eae983f307d2325aae9cb4707ce2c4214ece072a4e0a72ad9d5ed2a9f1e3c85653738c4e1254ae951a796ee353463995671b5934e6250849f08a20e0e57583e917ad0a7600382e506ca1d543c78ec9213a0d3c141823d20ee469caee8d3907be0a9c16083fb057e128484590db1f3a20ec331868f00c6381c40c8825046e188c3fa919924d209949a68383053a1dec87592db20aa068c2bc84e71d97147c863429d8c46128441d95dd1d961df48728733053a1becad94383a13a119c3c0877f0dbe1ccc1c1844906020b3c7f6810706390e0e1ef835307060edc81b81ad16e934e6aee8467215a57b46a58357276e1c4cb1b8357107a34e4925954ea34f1e3c003909d069e08f483b828305ca0d949b983df054e0b041fd82bf0942422c86d95a91f3a20ec331868f00c6206441282370fea4664132934d1c0e1254313924f2a1a40048c986df0e66058c07291a6a6e71e3c764875508ce42b4af68d4b06ae12342388449059e4dccb1bd1e7093e11446015373907620f440c93732a9f553c7045373a49e4dcc36f80e5063958d62298766ac671d243c14d39907a463c41d91891a72468c5bb8dff2a2e31cab18cb7507e632d23aac7551d99207e373881eac5f352cb16d5a518e158ae21a83592c534abc8c956278f1a42b2189c3130edd588e30e91a4ac3f05341cd555188ce55441ca561983064abab06d4030a3557f617086ccabd31ccc3c155d98dd61b32adfd24f2adb189c24a956b8a4e464aaa5d18901da50f61d585e10421506e3f59608a44f352c63896091bf9485698995b70d5a0cd266dc24307293016121839a94771ab4ac149e382920e5214ec825180635346398451062603b41d540079c0a001c204829d0ed61e244f1909d22f20d424f1c007053a0ff44f18dab2bd20b64233845307be11d424e883b230a20f48c787c723121dac3c48ec91802181ca8492150ed2031410f86cf061a31c41c08ecd0c3654dc912820f0762422a4f1c29d000e10243b587892ad50a7600384090f1e42741a89179000e10243c7909d06a20d3c8fe829c8d8f321c0768c1881eb074c800400788a6001c07a86c708d205146028357091650e41ca87130d0228ec23a849f13c620ec41e826b230a463c1ea87670e6617643b84a3b8d8e30141ab943908d205141ca86810456001c07a8cdb255a090c0c781852a4e28ec017860d01ae081a66dc25300a207fa602c6c7028a11a407a845319b611d424f883d102a463c6028d0899b71b1c0a2846901ea001c229821f2b62127c41e8815231e549c6868c058c1a1b54aa546c7980a0d5c07a800708a634041a8826b255a542c0b1819319b611cc24f883b107a46243e3820f0c321b1a66dccdb185134063c7909c99b755545c74c0581ea001c2298c050ed611d43c5849f107620f48c287c719b6508c3638de3215a54bcb004c0581ea001c2298d01180a11bc24f883d0f8e549cb064d01aa4e3432602d55517ad278e2298253093e014441e8207231e17ec3b349e1aaea23b24c1d5371287461c1074941aa6e506c10747bf8bd2146a363cd0117f10a6611889e481eb03d4233962281eb30143b5878b1d92001ca1e8c050ed61e2c0039563180a11d4229849f107a1f1c41d918523121dac3c5846705ca001c18880f5215a0a641f38bd7189227844f186072c3254240fd861b279a51e401d80c7041e03a437082d702261e7a14ccc972a5e306207ac45308ea127c41e918f2bc2583c233849101ea0e64a1981391282250a07ac4532ada12441048475093e20f48c795e12c1e210440687c705b2119c172831104620d644a186072c3254243b486c7018a031c367830d05ae08cc3df82991306040c07a4299818a03dca968189244d03d680d810701ea01a414c556d892211d424f883b230a325ca118cb102064942911d47924464f326f1c18d2a59301623380072ada588c14ecde30f160b642338453180a181ca8f8daf08de127c41e9215067e32e435a80970539547e764943d9d9a46d214ec4532a3e0f9c41e8841053a) (ReplayFast.packedGroup 6 0x597406782d1118959be355874eacdb11dc23f8daeacd718948cf5665a312552cad28daea6830d5c9a047cb8f9604d2462d5570fc6205c462565f9a1a3e246145603ac06555a1d1c7eb0fde1ebc40e83a2acbb03f46845659852644327d6c47d08fe31d27d4cd0b019e300a7cfcfa91f3e0a4c7d656578bea17ac2b7564d8fc6205c177564bacbe3e3483d828f214958f631391c099631a74658563785b20cfc18355bb8c0a56eab12d3290a5906260c492f8abd3181422895bb825a07eaadbc28920f509de06186f5005e09dc19e4007800e3722a30c18f28c156aeb328b3291673e2c45980931665542e24384b6a6fb59646d552ff8d521be2854d44921514b3e12d96069307186c240835707aa1b1c252c73302c6260a11bcf9d2c92415207ec23701fa12942428dc8a4ab035406144a5846e03f425284891b91486695792f88ad3117c8d944a5846e372407e8569094e129484e45698ad23dfa5ddcbbb1f122e3a7bfc785016915a607e848709060d14254965b1efe47ec13d9449291251fcac686a30ad13dfe07e8483090e599c1a2965b0952422c12d8d4a9287120430d894328f103f607e964c90ef422c1d390ac81fb119c07e834110ee12e41fc84051efe0b643c28ff78dee4c4c35695b69eff03f41a08467097203f41a080fd23be1bdc3c24ca38902328a43bc59f01f91b1e1ab83d281fb08dc07e88770d8e37247bbc407080a0fe413c947f0106513c6d58b752b4231c40b38ff68d8f08dc3638dc89d73117cadd4c35812630d464bc07700ea086261ac25b1f4d1b1e43b80fd1d723ddc1fc8405080e3dfc61a8c9700ea3ff436380ed2b5631227bfc07700fa4bfa7bbc46707f2101420392cf1eee3dfc182830924aa486461acd21166658f461a5219a0423ff49be92670d8d3dfe95095012432321c6908b33186a024c0b38f7e9eef101c20283f9259e09240558f77192f22cc5888c972c7a3062967d2cf033e02ac012810525ff3ddc90cc8b30d8e3ff275cceb9168f18948b448b3ab5622cc5a35169a00201f48c9509788ce053c06d81fea0cf02aca80804903fd3ae675c80fd10ee101420380b320f23e2c834828719693ae607e8877080a101c12480ab1d723dda810d0791ffa0c5484b4f77990e22cc5994eb990ee10142038249015603f41fc8f8b196a56ac0498b469d2b1d743c2421d83de087410c4e1fa55e086270cce1d1dde0a5c77b4e178e4e0e5a6a2d26b0d7632c634f8782916b4954950830a90ef08dc07e8467096637221e8c047015903f607e83d1046e372415383f9096209e4a3f808304321d1ead0900e87a3592c65a80fd046e0f446e4461780ea041400a88b487a312c476484b121163b34ac8907705121b0486d43cf9e323d5c13ec2971c6903f6702964b2c9a03f43a3861706ae08b423384b70f0a0f3c1eb86ad0eea09f4011807907a20e5c97f92c487a3092c17a82ff0d9a55e21e7c08307a248841e7481b9dae384a30bc357190e185c3638c191f1232e43ae8c1908fa09642338e1f08920b3c18b881b286645e45cd461786ae52e465886171972189c800919307a24734ac1461788ce185ca29917911ca50cc5cd4747ac9a119c3a384b68ad315a4a4d8d448ad315a483380ed18ea526c3738c6b0e7245a23a3d64b01fa5124a4483cf0f0915a67bb9021052e406a07ed64d2c96119ca8580fd2cae12dc1ab83d50f0a1ddc3ba875d0e821d1c2b48d4a8e8f0d5c1ea87850e8e0f4cb1b88771c32385a2b4c35707a6119c0c781851d2a5894224864323820bd4ae4856907293a560f98e951d72041418a8e4881fb542cb25965701fa36acb2c8c7120f6096c599809302ce3e348248077243258da07ed64d08ce03f425b55d78d3e1d3a07ed6572a16592c702878501fa36aa843c075015e3fee00a810481fb352c638825b01da41ec7fd862301fa058c1d490890eea421caf495d70246096c22f860723661f9c46f87690df61b0484155e9a0f60774b2e95d481fb11e410587ef0fda2074414831f01fa1b7caf456698b960782b33d0671a415996580918716f135166908d451a9e30d4b31c6190902508c0b98942a0cf31246d78f8988fa461a7c3cf8705220a2c8334f879f120a147c3565facbe0a341458f94acbf420c14b8f88acb7321c64b8c19197211dc8c3550bac9a592c0f7965b06ae0f4ca85963710ef119c1ab83d5096e1e143ae874708920bd41cb8cb510ee4b12866d0cb219a1bec864565bac96596cb2b8dab2cbe352ab30c69f0ea6190435d565f84b641ec51c846703de3a5c8e596192cbb092483386c10526420ab2dd64b2cb62ccc6438d2101260fac0598f8cacb7595cb2d8daa870b0e14224565b84b641ecb2cc3eb16e9595eb258cb4ac6f119c03b96370155595688b8fb1052243cab0cc625200258648c956538526419ab1bc2492c6d59462338249029e0e5270fce1f1c91593e03f80831fe9593611b8dc8ac9708dc1a28dc8ac8301dc0d251ab88be46aa70cce1904961aeab1fc489096d58c60419220ac4b119c224962502924a42651c2d90666477c07286df19464f32af0c33906661aa4a9dc0792615513e13c947f010608629dbc345230147161a280b4909f025442751878dce5694651d18728f120fe0cc944e846f125c11b8e0488270b544494237a76e0b6411b91c508260cfcb254413a38a)) (q (ReplayFast.packedGroup 6 0x1bd6240952e8747011ca83414f89024f32003c14f043e001a1c1c4d702aa481211bc6090a3503f67d5804b0729001e7028007046e03f41fe83fb186903f611b814f2a4e381c003814f091608dc07e963b06a209ac3ef84530f163b34764835713060e0c12f8c2908d220f436a86f5102a4384a7e83a28fbf31544c18dcc87070e0c6148c552c0211749be43838706250422e87dd1076555c12f8be08707339c686845308e6127c4a0883a846f053c003848b06ae03f423083f922fe12dc1a18383046e1d7458081ed28561bd491295c10d8e0f543a487770ba2342490b86d5200e429c84290cb136a4aac7cb81bf05162c421c1c461000e0fe40a7917f06860d5c07e95cd028a451ca3b423788c2001c1fc814f09165892003cdab046e0e0ca1580070f1e175c3ef90d2986b03f41a88c348fbf57ec5ba4007846e001a1c1c383046e0f7c07e8d092a963154b0095b10fbe54caaa5cdc908f254cc41e87c72b694df63ef825e846f36ac63884610706101c2028b01046e4df436a954b0962563c84a554b8706101c202954b046f1e146388cb516ea059c0498236a6fb03f42028407029e2c8c63e937d096247f29bec1670126411cb248f8a87074df41c1878f2a9747f40a7537daa960e0c230814f092612cc1a1937d01fa573468486d5214e558628991eea6fb4df465a554ba72e2c025bcc0e52c152c0607e95cc87075744b1483831892315458083e92c4d0e0eb1495d10f1642b41c195ed1b1d0e0e07e954b070650acab08dcd07d22de2ab0c47908ba54bc41d88d304be56046dc4383aa96558423c952f0fba555c1c18be0ac53053c23084852c4b1e1425b560bac4a0cf2ae8c0072ba2574e3c29480aba3053c24280069f630a347d855c1a9fa59faa45c2cf0dbe522aadcc627020654b437b93132b4f232c29655a585be035c0615561aac23432aafc6b50e0131ae0b5816718d5540632786470ea553f633c86dca9431ab43a949e193c21dca196c7750659519616f80c2a89f4aec3b2544b8c3e1e0a9fac4692afe054c8a35303a8960eca7d5c395136a094a199d3450666030ca324f778cfa1b7237ac76126050cb619683d4868f1bbc37a86588673461419c86df28f10ce63ad847903d646248c293cd068e039441882cf06710ebe0cc8195005d0d1e23d861b2a6e0ebc10743198ebe569a0a7c0fd0632053c1fc83fb068e0ff461ad5972c8d053e07e814f11670d34680414f829e122407e8319080a0d2c2038f77069602cc45947c1ace62cca0a7c0fd029e1184b3a414f81fa053cb3a40c181824fd20a7c14f0f8203f418c84050696121c3c284b88f8303f43e08d09019e47bc600414f81fa03147d5814f2cea179cb2f80fd06321014243944f22d209e41a588b3916632d20a7c0fd2cea03147d581ef0632121c61a94fd029e04f4a8084b11d9a5282a80c48703de3a6ca50d1cb280930d607e8319018a3eacb2f8405186a352aa27d39b00ee540261acd0916ea36ac65a8c3504b6024c25896389f5703f4b3a87c181fa0c6420384051a9634245ba82d11f5611743e04fef8c1a11a4a504c35890e352c6008b751b5632d4a2780cf0126096c61a8fef2a023e9aaacc53d0bf1336e234814f19b5552eae08ce6a80b18948e09628a28b53ec6e048c5889e127a409c25907a50c6618c878f102638120e1c7ed07ee070a409c8c503da11a48a2875d0912472c4098627242e45a49a0d42b08d207b43069397110246a49a04813acba11746a582d10eb2451424488c508d21b54a02881311a6519c3b480c50c0655fc6f8540598e211f40f595a12312552c418820b244e36ac1a981632c154d06adc94fca42f07b430691c0a28f26d4a028394a28b1e1418c50499f5a38248c38c7298c758bc70349418c3612044a047c18f8231c24a0d189230a250218cc0fd063256224dac3950d020e6241fc6252c551b2637386c92552451a40fc08503491b2636a86e7228a1b248a3476f891a20fa1d6c3572abd0c6646284692c7e0c621d1c397089208cc16782ec86332314234950b01fa331418c8d4d18e638241688fad01da207a18cc0fd118a11a4a858cc5209211746a582d1074631d436a86e7136a0c6440988d32ab2318c3b443199f5a1d648c28819075a1dbc18c96670e6657424dac6e705a211743ac843509060e5c6248233075a204c4da43a3918a11a4a8590492cfa352c7d695ab01fa33141d184b6a0932314234963f2091318e06286032afe318a824c8c508d2542c638968301fa2314234950b198a1c4c9a09049096d207e40f95a4a09303b4a858fad05a2120cb3287ef103a0c741d186e71c110e8ea858fad0906599407682d103d606ac3ac845d2cce059c1d18fff209201f4950921703fd4d066a68d4f08ba186c24086d50eca234c8c491852ba6083ca9b8d2102c61ccc9a05683918a11a4a85965f16663eb4ad5565fa72e2312662d65f19895a063f88428acff0e5c33e95c2acfb50e421a9480accb5694ab38dae8f8303b47d69665196a1f0404981089f573eb46398e09196e569407680931f560422a2fc25907a90eb623f8819075930160a48c0484bf11d424f425d84be0974a2f567b80fa067a189c477230a20941898830acf346c424f5677a542004c9595675869a58eab22c3572c8959ce0498c86918b23146005671890e464a462ce051a96) (q (ReplayFast.packedGroup 6 0x543439994c91a9610a4a8491b3018a031c06581271b560d5423b8dc9093e20ec41e8825106220848c783b5044e0b3c16a837b0e3a1c5c51b825c8853115c3e3883d093637220bbc0071afe07dc3c783a102f6189c24a820903ee001c927950d0666062c201932501ca38140d586df08ae352c51b8a331b9211c48f39543107620f440c87c72b660c74a8491b320c60b4c065812700da05da199d6652ae642b20fbd5cd02f607dc2148cb5180230a424484630682001c1998d81139e272c61f8d592a964624aae86c31aee4c4c37b873f105e432c8ef43339852122423183411c0a1b0ca9e82d90eba001caa59189146a23748b99509018a3a648e483052396112436c823f1f5a0ccc32c4a3588ae586c3678c71147228d46d595652aba19646fe873f262530a624483412cfd10a6ae681f702f60b641a08c2883ef32d40bd95cd28b2300470280071afe07dc1a28d4b08be118c3ae92272a1246cc0628e992d1e31c421487f0a44f5a3c3ae87dd2312489c2098df08fcb1b3c184437988ee50820fbc0071afe118c1a291d503ee38143ac86070eba118c24481ef2bf60de4167845703d2352c5ba8dab285e11dc1aa87e486f3181c182844904660d4c5ba8457025653a4a1741f79c0a03143ac8d4b06f20b3c0fb43798912118c3ae81ef2bf62dd4095837883ef115c6d5847703ed51660bd84892b9a118ca2c43d7831e0f5a6ffc6230cb255e43788782885311f4214431b88fa03b48c488192c12082c6ff81630e920f643c182590dbe0c6a911d68f0fba46243f84d398e924b8a651c0df06090de6224835306f105ee0bd8e0682ff1c3c29e836282f732d4ae6817b1a72488c0038c71194635fc00394c918e212043c48ec90eaa3724226849d107620f48c287c7180251540bf54c99b9253246d5563986be0f52651c33f04d6122c651562d98e655746ff55d1867e09ac24591de93c311d44f055b5979654246c05457a8ae52c43a85085a10a36aaa2bd4b1210a43aa199c3610665488e10f817aa1970b6413783310cb21b6436643618ebe0d842244fad8caa00b41b14d4fa3124614911437d8e3e180c097837c9a7357340bd8c638f0a509a0bdc17b1969104e74c94fa8627120ca2b417b82f657347038d4b1f5a58bc189844d093e20ec8c4962c862730047028dc9068a118c22b8fad2ba254248d980c50852318a0bdccb51c0e352c0038d7f02f630020bfcdab1be2508cb26417b82f6353cb3e8dc9089a127c41e87c728aa56cc8c7883b104a1e240f78e051b5628dc5198df10826181c8d1950923661da41aa90cb0cca1c5c06380cb024e1b4412e417bacfa1e24189400582fe00140bd4313acfa352c7038c01000e35fc6e484512c72127c41e87c728aa37c46e4963908a2127c41e95b3107646140f783131a72100c78c55b3ab62381269cd5b32c990c4eb1c8dc908a2127c41e883b2b9a0b94189963a924f04bc5f84413ac7634e441d9185107a463c76695cd05ca001c2098bcb18062f5ca2d94230e6f2fc4a7d8bf8882746143e38ecd000e11441898d81167a46ccad995b486273b1c3ad80072d0e42b415f82a705660b047ce908b20ee436c11280630d1e00dc33192630fea48b48cc88a1269a1adc1aa8313012a20c439b892708255a1ead89686ad1f51548ed945aad1b0fbc9aa942ead0f5a1c6c05575ab6255d2b45c22b045a0b22b44c52704315a1e5bb83ef1b9555ae24686e721ca1894ab5567dacfa32d2b42c23f01be0c22b3ec7852cf9475624391d4ad0705ac473567f88c6515a1bcc4570c0e0de48d9567dab9a0d142438463097153261f08d7ea19753241da81630e66432c31092e2ab6b04b4ada56738e924c4ab2fd189230a053ca3c80e52cbd59b619391a50a5959966e483ef16e9474623a861b231a127c072883b23124614107953728f2058c39986df23a1597e36f833cacbb31c46d58df12cc65936a7d8dfca8d31214a345633891e58cab24c48307fe12d2b23c6a10cb155ceab9840eac7311c423f8dcc83ef07a46d581f716e9353eb368d2108f6353a0fbc12b06aa1f940fb562f800e35fab15c26b23a15736ae68e04865b09aca0c8337087a0cb2b09d1e7231a20f42ec9612abd708340b19491255a1dd4af555b188be56c2b14c35d25590cbe29c853706c5030619780c091cf11ec39c88e72845580609381310f4157ee5ba83e51b551d9641b88df0ec9482633c9208abdb19dc12a536786424d9a18fc2d923b223943f5922286370c7c210831aaba31f748c48c62ab83135411b55b78ce61aec32487288fe3489ca7d8df08853117c30381e90eb21fac3f8918f0ed2468c367836d06160b3c21455b59aee53ec6b855b18f8e463c8d983732345531ea63887eab1f0ddc8d1545588ae181409981fa86f711643b2945506f555f6237849ca3b3117c30387c7231e4762911c4812445208e024815686f31f843f3882311be0de43b482330d9e0c1aaaec4792ab9552e22f86070fba234c8ecd50923b21da2a99d48928921e0aa97c0cf2c9a555aa7ec7c703f54eb602c93aca9d31f844118378a79b19cc394537d802e007c05552abab6e4292909c4cb098e15b2865ce07210b1ce46fe5007889e0bb261ad4e9073930a624892128ddb1bb4abe42f1889e0bc2580c39900aa0e5a4f1c0290036038a4c1c24313c51f7e30d8481041d) (ReplayFast.packedGroup 6 0x149c25e4dc1ab7e0a6a6dcc0971bc1325e0bb82830536325c6734d8f87c636aa014d28700520412673d1fd069d325e14d8b8f08c658fa62ac37106de40ea5f0c70d06c52e3e14d8007171e333c6c08bcb08ba1b54aab80cf0fc6205ca33957a971f05dc1418007171e342c7d4823517c23f8c960906897c32f8414d4b8f971e34225f0d1fd06952e3e0bb831f1801040608083369043102c8e2480d83d207ac5c742018c1a050c10047c1830a58a23cdc6252c851cde20294728bbb1884a6143c388d6576a18fc235063d0a6e14d8e06863f1b54a97431b88c612141a0831e8537001c6bf85dd22f20f0c18d87c1213a0d3c18885dd05ca0a6c7668ec9101a11d4226849f107620f43e3918f1d9a1d6c3cd8b8f18062f5ca2d96630e6d1e6e8c48ecd000e515441094551d8e181c24c87690ece54248d990770da61b441b680c7019620c43cd885109a64eb485c480d97c2372c62a8d8f2d1e598c8a28db8853717741e187c1063642741a78c9707be0b6476681771d92122c63884810c363724226849f23a246344208259064e0c941dd880d21ca3e1418083031fda438408386fb0535325e0bb90ad07da37224e5c60b08d6036ca9c47c187860c6c84e821f069d0f0e2ee8463000e0f0c3e09545284e505464b8ce70e56272c874871f1be1325e18d950b215a599c1f1965a8f831774a1383c30bba118c3e08c9719cf100424394571b551f060bb84b7282a42b424383e32ccd0f0e2ee942707861f0464bcd4b17773e2463847c18636177423180072a16325c208956b0f810f0e2ee94270786272c7668ec91776352c303847f244650bcad543c382ee1774231831b000e121c25b83c32b2e3e721e1c41127360f0c9d1908b0092012c96190770512339a64bc4871f3a325c8334d7781da5472493c12b124d34be1f196048bbb177418d84972b0d1d96a3692c1256e08da2eed62f0eca37242ee8d0899cf56dc86d45dd86361772662c23520ed17760038cb5046a1774651c0c523dd2ddea4284b68ecb0c6c5bb8d0885cf1154173837106ce1d925bbc177046a001c83b85dd28da554c7d445dd9fda4b0483b4333846a41a218dce0705060c6c1998b772ac60a0c18d8333000e125ca6484750bba55ac6a54b7796ee001c24b94c904d64b1c8e8821f18e12dde24b95888bbb31c48c38d4a8bb359946bf433382ee45e418d84972c76001c6bf831b092e0d345bb84a1107a463c41d91852312001c963847502ee07b4199821f1a123814a2d86d51b561da463885d92cba54dc10783b11dd90cce18d8497069a2ddc250883b230a20f400392c7215a4744638848b08ea463c3ad8e051a121b5492f87690bb21774081833298531874a9f43338666522c3b94b77864e0c9415382ab0552455480d91511f92041c37d8ff30a26454a100c0dd040128d60ce952c9467114c3b449cba09235324e4c60b252d06269578189005d21fe355926c903b04bc2a743b78fda20a41db481585a211543d746c988ca4e021dbc35507ca0eda18dc17706361b246e444a5891609ac240861b255a12941ea46c98d921fc61a2909c8d9338140bb846528d205dc66286d52ac24382199c8150f5e0dac17643178fd61fbc3d7881d06a6517c18b431ba2f20c6c10f8ce71b963734697834d0d910c6e23284871d9a07de31281ed2396183444091c3280905de0fb878f02ed05ee11f8ca282ef05dc8fe817a82ef32d460080071afe0ccc0bb8431089605ec18d95dd0eba1fc2410cdf31b5a53ecb164499ab1e46ca199c499000e35fc0bb844b085607dc0bd80070636189c80081630efe1ccc199919f2b5236ac1f094c68fe3127c41d883d23121f1ca2a87f0902701c4972449983ee1e3a0bbc1f70f1e05dc84e4429804e00840824427891e188c6ff86eb0f050eae213835310260c5a18dc1f71b9105de60081f702ee001c18d83ab1b0235346e58dad18e6115caee83e101da126441d883d108246243e387c52c5a469c105821128aa058c2ec8df303f604342e581230116077a1d5c31b03ee05dcae680070eb2117c2148c3f1a2e35846ac80ed08fa584c367849f107620f4420918907561f1c3e2956704160b3cada91b3021a2cf40b180c50246022cab781dc8853181c22f8759063607a40fb81772b9a05ec21495dd093e5a3441d883d0f8e463cad895092366586c8d180c501961b3c38e836d10620b3c18682b5056e0acc7c690a5020e45c47ff8521214110a6b478db90f1e18246978c5501da363c3ae8ec9201e188ca7d85f91b8214e40b993c520a90c6e0fb817702f6001c24784291b0235346e58c7308ae5774076849f231a20ec30785d906365a342018b7688530e840bb81f7000e117c21489c9139a30fc68b8d6101da11f424f918d107620f4420861923121f1c3e2820b2b6a46cc086811300c2031c06581ad262910a622f875903d207dc0bb95cd0852577424f883b107a1f1c8c795b12a1246ccb0d91a3018a1b3c1b68831059e0c34159954e885307dc0bd8d2f18aa03b43c7848f201e188c1bdc5270f0105de600962f02f605dc0fb800708ae0dec6a68dcb1b5a11dc24f883b107a206441287c728aa37cc3c7860908ee189c24a81ef0eba493ca8686df0e6621fc0b1932501ca10a418e437b83ee05dc3c7837a88530b3c224832f0bf10dee3ac845703d205ec0fb95cd000e))))) (q (q (q (ReplayFast.packedGroup 6 0x597639086392785596e93484e6a0f741ac83d82871f19579eaf3916aac9b16cca9156438c2a18bc3ce95368bb311942ec4fad9f5a520ab1fd5d50a59543e309950eac7718242b656398bfa18442a7862ba6b218aa2eec4870bb958be0b3847905e55676233823d2b3947c6303862923e2468ab16c569260a083ab14d42f260a545ab10c3552d05586e2448784a8630d5c1fe9430ac2b114c36a944d1189584e3008a70ac0b16dc31855fda00618c294dc75b05a24a6ca2948d9a8b61c7c46c55fb88ae07eaaf8c24f04a2004c31e930aab4721142505393852a4e4aa6fc03729bd46a60f691a89f5711447d5556588f2568a3e0c4030f8130162048c04aa171194a8554c582765882170c2e12ac95236020948ca8cb115ca6240fb81f65192377c6ef2bf920060388800aa271204a89549d8c3652723cac06b0f29157e03e855e8fa312fc3e84ecf8bfe3b3aa31c08528c50d860f88360abbb184c63c54458c2651143164d2788ea11c42378d26961f2c3c2e185bf19412c3e58785bd1619576e59285b91a05573622e8766ab6f17fc300894cab6b116c0fe4fab88b63eaaad9c6ab0ead4eee09c93baab5717fcad0c601180d566e30986150c2231baacbc5610731454e0769152ab2b184c30a8a82ab1f11cca8b5183a866542421e9182aa2318542409510ab1703b4b0a557f8c3a169aabdc5ef0a5955ce04284ecaadf007400980e2a1ff43fc317556b8d5e1962ab3c8870c5d558e5be85c31bcd5586309907eaa97114483f554388b607eaa87d50f0c5d5116a228884972f1f1c0fc8b96aa7f10d42158396aa7b18c4a9cd003094152561159494aa5f11d43ed528b88c24a2a7d5c45f19d50d6600b835902823eaaa8ec4692afd515ea2b8ac4a6df14e49b750939f16424c1479078875b07bc1d654e9a866221aa64d2c524bd531e309862ea987132c32a864b0e9e16baa4fc45103f952561178306a91717fc2fe8a2484bf114c12f53bb8a7a4eeaa42c7c7110e18c2a39c6730cee0e5aa34d4cb28ae2b02a33c5ff0bfa36f2a2fc7391b8551668c588c4a6f7380c2d98df8a217184ca8850f7a1ee442c1438fb6853311a414c8399072e08acaf74ff38c4612547f99000a53b11bc92642818d5a4a74140531b84564c6a106c6150f5a08327f9c623092a560ca58919f26f63fcaa2bc5c314b94dbe1ac936ea7770d649dd543b8e4a0e5a81dd03b284316e42e18ddca5574aac83553c5a75615bc1c9856ca70f005400981048abb4e1c52e45538aba154a465c6232b0612544659000a6f7195c3268752a6b7119cacd4bf58bfe18042fe8bf4a63708b4163531587be12721f3cc5707ce306a956c48f0e8258e202dc14900b54a1e228844f08a62eb2907c07b2227012c05750ffa41e083a179c61505e6083a878d5790f0543be02595d49f8b1d741ab937a9f47335c55894ad17a53e86308862c9f3f3e8c7e28fa105120a547cf4fc59f460a5c1468f9e9f433e8414790ee9f473e8c7e2828505223e7a7e2d113050e3f127d1d0ff21e20a2c7d1526d829204e4957525f9626170c65252278b364002886cffb16de16cc5b34fb99f72441c88682971f4d3ee69138fb9051a3eca913c28f0516448a850d0a11b85488e09c81492689486e2df85c31bad1b1e03e807f0d8d279623481ed2396279422451b1a36212828e8d4cb1591472630a862e8c93192431e87269c2f08ac1188e16a38b114cb3c9634a3672c0c2df8c64a34f31b42d98c649c2f195c3228e16a31b36ec2de8db687cf0f9c625518796aa16fc6dd51559e8608428a9c47d29a5451623891e7118a30b2865c7ad042142862d98dbaa0c729fc824c61508e6527a81dcb6f0b6e2d72383c3990e0e406e4da95f09ffb20e43184ffb8b7216fc6f545038b8602542814ff98b72370a7f9c18d2c32195432587529f5b007c009815e9f53056c81347e588be1f1c8c795092c3603143f24f7d82ee2b421bdd35b28921df214dc355102905de14d837b02ee562a0c7c18f04ea0f626d2d2c1283a07fa0bbc29b091205dc23284b905360dec8fe817716db45e41a5437b86f642723dacb6d1b490ede23c83b686f70a6c8fe87b506f60a6c244949486f70dec8fe829a897b1a04394437b86f612f420587b58f6a05da6e0c60b287512f60bb829b097a1ed68bc834c8e8f00e43da432b86560f2a1bdcdc106f61d1a2ecc60b040912f6232963e86f70a6c31184bd000e1764856840f091e0dea25ec29b1b82188c7c2817703da1d742328489068a12f406084490e1a12dc1ff840506c500a621480290cb13dc603a8ffb015931ae7c2967a96db31ac5b64dcd804a0d7490d4dcb8c1615ba6dcc0db028607fa673c40f2159325e1e3840e971f1c7c0998f7c8c2f3f8c7c581071ff910460e7900082ef05dc84e43bfa6fa5902055c04b015505de0bb82830536339c5c78dcd05ea325c1a08463053612240bb8283000e0efc2089495053612243ae86171b963ea422480070e1a0d8c00f8017050602bc6dc8f708c2f12243ae81ef263653e21dfcb8f1b9a0bd464b8463053612243ae84010c2e11241df94948c2f2e3c64b834102ee07bcaca8e130c2e3ea6ad08e489f0b009400f81048e17470438585f89b9b0a6c2449495171e325c0bb8283068237049ad8dcd1f0a540c0bb4f71ab423dc27c2d5a11ff1373614d8dcb8c46) (ReplayFast.packedGroup 6 0x168c7a384db0ac239a444d8f5a8b471404a7045838b461aac3a64051887611041e98a0d056e014478685831e2e1d7c3ae889711c213947874583ad5a01447108ed900c639f450682b71e1a0a0c219844125b620248cc83db113e160c358850109fe3c2478284db256e565ca0146b1a9c63c54a5e8e5f006a4f922c1ca0d056e014478682832d5a388417f8f0f0d6213e42c18f068d631cccb5885838a3e139637d8f1080a3283415b96ad05061d843af822b09ca1ccc2c1873d1dc63a1403180a50366200c40483db1eee3c9425f80390142026cb4b84c9119e0d940288e5304821ac432c4e538d320894a4982571ea6196c33e87051e9e4c34362851f1ea101460288e3d020e14847294f7785060adc77180a510120f6c0d987332d3e1ac495b8365119d3c862b087268d630adc771806305060bf471e80330136041c72985210a4e1ac239eca0d0e7a1bec708c8971d6d355eb4d8eda8e7b13945068583088210ec1e982830d16225c39e8ee51cf23b9c32e8e110d6e227c934888f1aad384627c8d578a3e3b7239ec8970d16018c0519199113e1cf47448e8725ce13e428f8e80912f1d846ab473d80c6028c8cc889f10120f6c34581b3119e0d9439e88e301420004973865b0062095c17f82fd1c7d1cf60d988cf06ca018c051880907b64fcc28084f9100e1cf428f8f292806136c2b08e6b0faa3d7a39ec7330be217d42d78f1d280615042b185610e79201e7998f211e921a9cb4f4583856e5ab41418e2b1c36384434788071c8638bc3538e25112e160caeb84f51c4d390e3b086fb1c5a355e17f8f76900f0a0c96d9199113e5ab43b0875f04565a7c71196911c4a132432c867d1c5a1bec28f8e2e89cb283415b844108760f4cb5682830ebe1d7427288072cde38ca403c4c90ec21d7c22385f10bd61d7411588071dc639e4775806103661aac43f969f0eae1a0476d85971dd24fcc76f8f810f65201e03188070d0e1aac7aa8e8d10a606cc404919907b6227c9f98f2d1c861404a018f4b0ac615846ab53f389fe4fca403c06309921d843af875d04565a7c32c865b0d02201cb5396b50eae165cb5456b5a88e3a32b54c75f0be21d742fa874f0b515a9e403875f0eba3a147aa8f251ea606cc3ab80390142165c3d98f451f03212c98048078ebe1d744038f551e4a1d5c27e85971e89201e3af875d0a0213fc7968f210b2e1d5a272ca0d056e110421d83d32d5a0a0c3af875d09ca5a7c40396b92d6a5a5cb5787572d3a15e47c092dd89f213fc78e4f81ad5a575c71248079f021d7c3ae88070e9e38ca403d2dd100e5a9a96ec75f0eba1d3c7464807874a06cc403888d10a63cda403c75f0eba201c404839f07b64b74050857900721d5c79656a78ebe1d74b5344e5ad5a3e0450682b7088210ec1e982830eba1a1cb548ee31c3639e476e8eeb09f25aec3d8926926321392b5dc1b309f200040508e3b0072143476d56a98d0e5ab47c08a0d056e0a0cb5486a51eaa38cc7468f3f09f2214c0d9880923320f6c44f8e43800202849a78e43006a3d9417e94bd1ce15aa6b568f81141a0adc220843b07a60a0c3ae86b12d520e947088e850ea23a0427c863d0d0e1d7c2f885f50af2169c272885510b2212c452934f1d161c9c2b085411cfe198498356a98d0e0adcb5682830be217d49a6880710120e7c1ed88592d5215e42d396bb1e6e3a04712842d0366398c96e84ff09b63c72b5dd6ad05061394aeb84f91d0a5a5c21694030ac6399aaebd6ad050638ac70884f1085a388c26d8e0e941b110421d83d32d5a0a0c2f885f5059a575c50686870d3a1a842d78f011f0210ec22083d31dde3bcc222843b066a1d74b5d8e791dce0ea42c18d230dce36a2b5dc0a310122164b3f8e7aad6f3cbc2798e34941b08ac220843b07a65ab416686772bae1d843af969f0cb21324220843b07a62834b5a96b72d7338cc79f84f31e595ade4f583a7076239f2b5ace1b1dba13cc76d56b3874e27aa6d3c43308761d746d356b19db239f478388971e2d28362f885f5099216bc220843b07a61d744ee8a0d14321ce478b8eeb074a3a32b57d6af1c4e3ccc2798f20ad5f5abc71184f71e395abe27784fd1c49575e3af875d2bad4cc678484f51e0d369e259878a9aaf39c43ea8f648e7b5a7439e8e791dba397477483a90b060dcc6ab473d874e1cf47458e571d02197c1b9870526624bea39ec853100e21ec39e85831e7a1f54731473d874e10b46d38d570e7a1c5c73744db8d06136ab56c2b51d355aaeb5584f109ea3c82b55cf3309f63c72b54c75d0ea15a9e3a78eeaad4b1aac2d18756ad473c1c0388ed8ad43147c773569f8ec21d7c11584c70d061962b4ec68d0d1e3b72b4dc50b1dc95a6628590dead2f3cdc79284f31c555a56330865f1e555a4e03c804b054602bab48c66109e24ae2b43c46503fd5a0e2bd86970e7959fe037858309cd0d262588348acfb4a5c8d2567b8dce1f6ab2ac0ed2ca959e6239861520fd597622e86d51d9d595630a85ff2195593630a8ecea483118c8ec50f1891643c245dc7c7231e20e40b0c161234520b6096856923e659320e1c16724920f940e1482b80ee01249204635874a0fd4415882d233218d2416c82d105622ec8cc965c8c7318e43905257a4ae4bea7d2d65505160a147d256678742466497d52838d364a0ab32c3a12a75)) (q (ReplayFast.packedGroup 6 0x142c2868f4f1c7a1b140078f4509b6002c7a944db86ca01449fe838d1cce3c340dd88ce801700cc112854106ca17d4389870511861c841c5800b1e1a0254467400f8d6202944058f250d06143471e80332d3e1a9c7a8850b1e9e1b1402893ab0456277477182250be213242f58761088e21fc7aa94030a821a1c9d6836505ca136c2b08e671ea61c1439088b91182002c44987cf012a003a005c8b9117a224c3dd800b01a51ac640585010d6a13240288761088e10cc2f885eb088208ac6d38683275a5a7ca01887f0d4e1ac47a484db0ac20e649c78f628d635a7c35385f1099208ac2f58761088e1a0c43f89dd09ba014437d881f1c521ac47ae938f1e1d369e28f8f290df6355e79388971de130d64058e232d3e1a9c71780512756029471584450866142c2868e430615202e2d184ff186918ee1128705076218ec134c80b04d130d670a8a0d80a2483a2d1ceb3014b08ac33b80a48b074ca4a6891a480a3168c115805113ba19f414f82a50b063bda2d1c5a31d5527763b0875f099255aa44dce310ada53722d1d6ad0b463852409d4030ac6565a2d1c5a300a20a9475944e189c202822d1c051053e0a0c34684f91026168c973881f8a163be2409c06505064b94028829f1de1201e3af875d0d5a1d3232ec05527e1160e77c851f0df63bea079c445086603ca25ec75f0979014602882b31d3515ae3d8926926324a0a25ec38d097903ce28680f2896b12d42868e3c896b111421980c501e7142c18540a380c6041c079405181463acc32e8e9f00a25ab421985f1087611042fa822b056e19dc052856b0d3e0f542c188070b4a369c25a880110262d746cd83e91b6d204e3af84330882172c0e6901a900f369c3ae8d9b1bce377439c8f6a9003523c6db4583845619dc052858328063bcc27b8da7088a10cc2208f4d266a1584285850d07320c2c95b45839b4e5adc7a0456b845619dc05282b70cba3a7c02896ad0ec21d7c21d84412d3e19642b58edd10025abc2c183d52d663cfa2c1c75f0eba160a400c75f0eba20043a6874f0b36064c4038f3290033b7421d844107aa3cfc1d389dc8ad715ac780844108760f54b598da71dd915ae2b584f305061d7c3ae874d0e9e15e42cd81930742200476f8807837e24ba400d2d9250515ae141875f0eba3b6c34d856b1e5a1d343a785790b360e84b5792fb25d253922b5c56b1db5197605196ad1c560adc70e45838b361d322b5c43b08821ccc1d383d513d502963b0875f0992591a051ce9f00a25ab435982cd0ad6029470d8e230b06389405180690a423832051d6ad0b06389434782830ebe1d7432e889f2332028c9a68e3307425a9232ed6ad0b06389404294091c4e166472192df1c5d160e1418812814b15acb5686b3059a0a0c052806525ca13e434685830b4713e4032935e814b15acb5686b3059a029478e851f07273ca437d83928b074b9c1c9c8971e4d0296141866109fe029442588a10d6e503434496a12d39029614180511d3e0e4c05284ff0cc2168c1ed88a5281a160a2d1c28300a23a7c1c980a509fe168c32e88011dd24db472e480189fe19843af875d00c6099c9f983a10372355c731859b2b65168e330803909fe4c1c2a0828300a23a7c1c980a50456015408a858300c6168c13393f3074206ac0ae82451d561d8422385f10bd6132440f887f0b323d2a2c1c75f0eba3b742c18eea814b13fc330843b08821ccc34583d50d6e228444f884b2332029476e8ee9010a4c049b68edf1cba166408a81cd03490e4e27f866100720a0c1c9868b23ca1ada1c9c68109fe19843b0875f088e17c42f5822b1002132432c887f0d0e1adc45088a510960f6c983865d0a820e4c397480189fe19843af8edd281a228442593070a821c9a32eceeb1ce2018c0dc93f28ad73a7cb5686b3059a201c44d8a0d0ad6014471b8115050630d471d88010cba197c44b8f5a900300cc27c940d22e222940d581bf07b6200404f807d1ca115ae71b856b1c1d38ee71d865d0cbe390428c8f5a9c770a0c74f96ad0d660b34403889b141a38dc61a84f9254d30d661a80330a1a38ea61acedf037e30d48b882ff0cbe52f47744e37850638dc72e8035112e30d271bc2831aae38fc2868e369c1f1a0c3af87269aaf06fc0dc8e64986b3b7c77281bf0cba45c2506c807113613e4032868305061d7c5068c351e423ba261ad69f0d0e4a949a74a0d9136201cb4f86832d5a1acc1668e9f0ebe28343528f212d3e1a1c14184330882136c61a92b705fe355c7074e3f89f24bda71bc033006a38da707cf5f27f639aa6abc4f91c1e1bec7ad4a0d900e226c27c969f0d0e3a7c1418a0d1aae3d94707d377269d355e341875f1e41283627c828325e9226e40386832d5a1acc1668e9f0ebe386c5068f2100e25a7cb5682831c62197ca0185410ac6383c1b9889b266638ca506d6ad2d3e0a0c71384f5263a38cc44dc6a51135201eb4f96ad0d660b344038e250d4e226e7218e2e900f0a0c74f96ad0d660b34358d69f099a225c3588edd1e72018c32e86fb1e761a9479f88e30a02500c40385630ac2398c44d8f3c8d635a7c34184c70ec2111c2f885eb045621fc35386b11ec21cf637d90de8d635a7c35384cd0d623d64773865d00c6238c2809403100e136c2b08e6b11363d7a358c4cd0df6355c052850d101238fca0183db0066) (q (ReplayFast.packedGroup 6 0x323c98794e506ca0e2c79685790b6a3c144c083f50c7a4b5a0c0c5b10bea17ac2b6800b00a23282004c7cf000601ac268868d001600242a185451c6239bc055925b1d16227c934934280131f3c001800b0d1a0024972400380d616c4223800b00a21d7c00181811e4a38ac03283930d024ff4b2b8e670e5e48a40dd8545071a078c2e48f0d1eaa0a2c90f8ee28727111c0c08f2500d616c400585eb0bea15b4a6e8f528303000c0c08e23051e3b6c778888f072506060c0844700d616c400180510ebe0ef425d868127fa0e34b2b872e897701ac2d8800b0bd617d42b684bb112e136a25dc06b0b6217d42f5856d001612ec26dd4dd1dfd12ee035868d000612ec7ad84e31c5912ee03585b10bea17ac2b680030976136c3dd8e3089b7002c2f585431bb21b5445c8cee897701ac44785b10bea17ac2b684bb001653721dece191c42225c147880b1db21bec4478f108303111c0358003001601442f583df052e386444b81810d024ea428d41819c4616c42f585f51135000e03585b1096a111c0018eb2815701dc02881c90155000e03585b10bea17ac2b6804b00160144346969500063cac0c093431d164e8c00184da8303002c42a884b077a39bc0c084db9e2a0a347748eff112e4cf47ad84bb8df63d7a0c0c0511869000e03585b10bea17ac2b684dd0be2000c25d84db02c615f42d3818100d6002c34685f509ba17c42d881630b4e1d7c21d875d08820f4c3ab86a50cba0a347888eef0df6225c787465d9db23b6c2a1876c89b7000c03585b10bea17ac2b684db1d2e0a3474f45c59cf20a3473e44db809601ac005805109b6171473c8071186a395c3c988468b8b012c02893a289b74e8c73f44bb80065a5403585b10bea17ac2b6800b0b8a12ec2a185471e5a39fc73088e3039e197225dc0030b8a17c426e806b0b6217d42d285eb0ada012c02884db09764e8c74644db8be213742d885f50b4a17ac2b684db1bd60a342bd8eea8b8b01ac2d885f50d1a17ac2b6800b2686215c43d86b10a861712358cf2d1db61c141d896828b8b15f42f884dd0b6217d42d28dea830338046f5871f0a86151c6bc838b1cc1000e03585b10bea17ac2b680030302171226dc5f109ba16c42fa85a51e2e136c78245c58e423c020c0c06b0b6217c426e85f50b4a17ac2b68897267a1ac437d8f6109b63ca2001c68d00d6002c02886ad243e000c9a18e7b267a0c3c74493111c8d000e02886ad2a760e842fa84dd0be201ac2d8921f0b4e4c7c399800b0eba215442b884b073e21c42e2806f1952355c2a1926f00060602654c68d0df632a42a18f29267a3bc2654c76d1d3d1716028921f195239ec37d933d1d1106062be8def0b8a37b40c085ff2c8532a673d88971d0d1db60db93a480d71f3c035800b0eba37846f38de50bfe184c3148885110e46148c787710eda105c37d8768994f019401a81b90141260693487610ebe260432c86ad250a3b6a647cca719421c7c6474c3580960e2c0ea937d02b930461478ca4896b1a0425a406b9d2a01aa543c3d505164992471cedb1e0a01c447148b985fa146a447c7610eba0c9c97f406b9172111c7ab8f4d1ec63cbc7818661001601443b0875d111e18f437c852706220c9c72a8eed00d648ac471828f1e32230671a88bd83b602ca447c6610016014445e8ed11092212c93488a1111e4ae474788c1150e58c47764a87851a0a3c78c93a31c6923063b0875f0036012c93e8e35051e3bb245ec051006200fc12982fd1c8922e63e7887f9d2a1bec78188971eb9207e02a93e090173c3c14b8e2c8f9f111c74a8f568f770a3c77447218bea17ac2b685f109ba1ccc2d28ef11dea136c77f46b18bea17ac2b685f109ba16947ad8f271e8e136c86f44e3a602212493484e2896b01443af93fd09691a9e65486e71905136e2a184bb8af637aa25ad6570e4d002e005844780a21b02005c00b1d65003e96e8e2509e2388a005c00b001e3aac27c8e14801f002c028804b001e111caf693ad278212ec79b8f3d2d5602cc03c969d00ee3a0476e80751c9e17c421d84410356076c0eb8f07096a398a25dc051088e4eb402595ed09763a942788ef68977002c0288447275a012caf693c1001e01d403b8079097613c475944bb816606ac2f8843b08823c9476d8e4d1cfe3cacb4e96ab25e2075c7828e61096b0dcc26d444780a202cc00780750be2008c00587610ebe08ac22384bb1e6e19dc25a86588977003c03b800b1d0201e476e80751c9e06ac1b280510be210ec220969d09b63c1c0ed84ba89b708841ef828d074a0f4c5438c1101da4962223c00f03560d9403b8079088e13d427886a707be1c84358843308823a0c26d8e7e8e4310cc2208edf1db6136e0eb84da8d630e9414692568d4f10cc22084bb03b6075c78284dba4e20e6225dc00b0bd617d4b559331280612eca764447888e3acc0078075001617c433b94f6888f003c03a85f10016111c75984b58d3a14b2223c00f00461d843af822b0cb219dc77b400f80a2444a005c0510016483c61a400b9016029426480510ec2111c2f885eb04561ac47928683275a500c4ee887f1dc63d540078e291e9e002c3328f530ac2136c7a2400f814a014425a93aa80171ac4052880b1e4a5a7c3538f510be2132411585eb0ec2111c341887f1eaa2774771868700a24eac1729403275a) (ReplayFast.packedGroup 6 0x18042289678938f1d74b3c85fb265d264e2ff84532cf12606a5594548f3b131c3ce90b8927f18042fe893e9253175c2b84917a0061272484c915296a269244bc1ef112d23ce4a488e3805a2902467c601217d070e09781c2918318242ba48b988fa58a2451c3f9096d227623e8d7691371324310818d2972530a44bc75d2c79223e32186550e5121fe1a183ff1efd21ee26384cb1b9521c6305857490d711843f0484d892a52c2409c4f31f29202e3c681768fc30d5c1fc83988f773ff446e429d88a60a721e9c35707f2120c1e9479d8992431c2be84f121b515262a48ec923811526220843300061e743dd87cf0fc2000c76a84c71e5e132c73985750a911f860018ed503b23c641b889d48f9f0e740ec83968f7728442648f41098e008c00d80ad2d6d1e762638f2f099615b4a758f4c8f27132c7b38f690bf11db69cb91792cba264a3b0cf8720f51d5e443918f28b51cbe309945c8e431e7431446b191e651e448b46a7868247a2340c5711421199e24393fe8cbb118ca1645c9880e4a2a2e2c48524e915c62b885c909ea17143258643098e1ae485945c9898e171426490ae8b8b15c427784fb099215f485e45a58bce128a2b8c5710afa43222b8c5a5098e15c2196c48f0659169626490ba8ae313c4858456b8d2e59fa2a4c54906ee271a25dd0b1217613cc7c944478c2a11e487f402d94221324011801b098e15f422390af216613e47c780af098e111c26490af142215f485984f5005a18c444387c70ad213e47c790b1231e468c25d81db213e074482587d520fa0aa484644bb8046006c056402d8976111c26384c9215e28442be90b309ea42c427c8f8f03ea0d94016902b025615ac49481db213d00b6016801b03ae055a2b5c3650c86195426383730e5242d2223ca110afa008c2b584f309de13c48648f950b4a429422380c52a1221cc3e387e7205e221c46f863123460dcc25d4447942215ac278857d09de43242798f950b4a4294011801b1fce00fc4399261015a40bc82881ab0226111c443863109760d94b4785711435111e22395b1109a463c22391a30cd6134a2d2c0230036076c056456b942213242be90bd09f642ec75584c729b2190c32a856b0e261c9c2a9860f23e228e22b5ca11099215f485e84fb147218c444387c7088e542451080c50ad5168e096902c8afb192c32186b88ae3190c32a87290ad7131c26586090aea146c09186cf096b12d42b444e58d6a025c37f810d0dbe0394a6744e3844e08a43d744db88fa5952268c7e110d6153225ec475093912ee4848007139d12d68ed91b8888f1f1c8c785690a92468a1fad3bd23710f562a484d2879f0f049b043bd80f2411204dc10701350e2e030838a87274664934936b26990e36032803724f50e2e01b81b30522028213ec1cf2c81060622e86d50bfe1da2079c465241902ae1a092408013199c00440a58d6a306a035c06b209a15fc862406b8afa15ec82940518cea2272005ccb50d6a3782001c0030f9e0294028800b194a3a5413e40038f9e014400193ad00d60e340798059001617c421d844121de5a4c90780af280601dc652943507a617141108ddd1b3605cc62f40a58302014400193ad00d60e349fe969f0016397c1c58e21015606ec78680a50d3e1a8c1c98f172d46500c2a085c8871706040288003275a01ac1c6969f0d0e016400580b3241e02bca0181ab1e0e01dc2a093a51cf902ae0288003275a01ac1c68683001608ac71080ab1e0e27746088ed88157014403593fd00064eb41c68e5f1c4200d40c081bb0d06131c00587610ebe01940558f17261e216c3db93470142142c76c880b24fa1392055c05100d64ff400193ad071a397c0c0969f00161d743568ed9268e0a3c055418180d6014400193ad03021c4c9d5800b2ab61d745f58de11bce379430991f08303014400193ad00d60e349fe875f0866110480d406b80a2000c079806b0d06207c2f585f50ae24faa035c0032806014400193ad086611041cc814d00161d74059806b194a1e141e7406b80a2000c9d6843308820e640a693ab0a161114286830b01661504079969f0d0e0d9400580a50d3a1a7c351806b1c423c1c7878f091e223c5c76c84c10d8a4c3c11288551e2a1994382930c80d7110421d869f0d460f543ae838b00d6060464a8b0d0d4e0fa41a08c9c871717c42fa85a51c3638cc7128e27074e15ec6cc41818d461a7c1c9828b00ca3b7c77581bf0b9103ce0288003275a10cc22088130716000c0798761098e1d7c341927d0a1606021c5c0032d3e03cc3518eb281e7000c02893ab01e6014474a88c11d2a3bb4a7a8eb300a2002c60841819d2a3d8c37d8f5c81571ec4b33856a80d71a7434f86a31ec23d247888ee7037e233a001c003030201ac0558f37141a38aa055c0510cee0294712926b01563cea035c18100d6000c005805107163c7479b84bf0cce19dc1de93e3097a398c79e936d10921aec343869d0d3e1a8c79d8f3f1dba1b14382822511250ef6001800b00a20e4c35e8ef287273c1c21d84410d3e1a8c79f8a871db90e2e2d1818190fe000c755851f1d7502ae02586df00a217c4b1f406b9c223a6a004c03f099d000e03585b1096a1f3c346800300d616c400580510ebe17ac3ae85f5045615b4b4a80091e561adc44f88a324d240249a18e7f0302151c73080ab1c46)))) (q (q (ReplayFast.packedGroup 6 0x389624381f69c47184c46ac5fd11aa516a710c527249d387e37b92069c3b048c3e385689c374624319477d8c3e1df270cc44d0c0e5a3270ac7c7231e15a48de87669c2311d48854e0f8de21bac32c4e0d806e0a1c031919b269937fe1d483a5221d0e9e83083a720ad24160bb89049bdb02f4027800e9bd3464c21582049bb70e6c9d582369bb356b4a4c49d5835a27526e5c5fd0c59369e2b48f312a1109ee3548327079e09ea6cdc7531f8a1d32007c00f232903ce00780f29b33003c87845dd801e177214cc00f053135de007935a9adf003c9364d57801e488a4f2c00f13c933be00795ee875f003c1d74189801e0622654c00f26c932860078dfe884f003c2134c9d801e48621a3c00f068d1bb600786ec992b003c9a04277801e09da647c00f1c3d30d60079618907f003c41f4b77801e4d12543c00f255d03de00780f6948f003c9c24a41801e55e251cc00f241928c6007920a8abf003c2af4a2b801e4a42514c00f24f919660078658805f003c0174a258d1e018c3318291006e28949a68a2901420f949ce940c9453198c9764a258d1e198c148927894431e140bb46398cbe18e49a745d3839a16642b185d2943701549d8429f853e4eba50cc2b5241d16560e993370a121652508ca111f2213bc7c74a1189fa13dc85749ff8ac648724f5c5ff0c2627aa4f1c07905524cea46cc60311b1275601b80610141271e08a81c900924caa4ccc8dd22e651924bdc3e12af925c6347842c92930cfc057493f85861b02479c6710db9238e6f48bef1ade5a3c6ed489b85524f2244bc5011949223e19294ee902b205441e487b855e1b02438ce951d991e76b2d87f48cab01dc0e480ac8c9718f43a645f18232470c21584a28afb0fbc50d41f9825a07e22b8c4892895132e21e842f07290bbe11a82ee89932c4c64983ef193d131e00b92cc803733fc2df8b28801f003c44b8a38801f006c4b885b1147217c4007857111c625240a3887a801f28e430a85b1001e266426484cb0c3e169c0b186332312221426395b70c5d131e51c85f1098e3704a45862e801f2844007878d0f39006e47988710be2006c2be4643891a062c1fe93d88afb28e431285f1233e087c44d8643127e15f44cc8d272a962522321c5f10036226c00785f10c96190c32a874d0f121c9c87590e912f627541ab83fd287121c6a1585f10c86195439488708be328e44718949112e16c44478c350be1223e44b85b1111e17c40a9887a912f003c4ff89e311c625245238a4103da225c22989c712e1278e52089dd88ea184c4d2c5ff150d267e300952b200612f24ccc00f13fd25d69bc888692d311341f7849c929b114c95f47218c261c84a2944bd88a212f23a3c2910e8d24f62409517126f16e4a524929910a18c244bc8970c1a23ca007c00f22f223ca37ec47f0df9139624184e4922b0fe491c49118c26514a484c47f2cf523ee242834123bd21fe84490e3062a40323dec463115d003e00788f28a93116cadd44e587f24f62016c3431821003e272802d001e28e449492170c4615223b9c6d52c991db6240951689cb139430581ed001e4704311878489cb28e4272946f11f51ac63de8969050a59622b8ca210b6628a212bc40723c100b60168257147225244888a470c26180431788870f8e52d44cf4257805a192c32185710d7611943c286b10c1a128c0ea82568d632ddc05a402d9472006c016800f10fd00b64b88615005a27722b8c00f0ae223cc484801b242e183c30f954514721dcc2fe8a25110a221c8c4918f0d62516c3b6490994721e1447dc79d0a91194623f929a8037139400d8ff28afb184c3088a30805b180401694a7121115c62be840b090a0d0c60889e30ca215c447d893d1332033c7f14651881612141a18c11122a00b432886430dba132426389370daa44fc896913909e224f248ac40b090a0d0c608894d0b6228e410f8975134a245430a94ac942717fc4fac8d5030127c60ed81cf0b55275652089d50e3e28824f5c8d50ed126c6232938a931712148f5492f8c2652b22f8c92f0b7e2882007c75d001e15c451c85499332284c50c80238c265972007c5f10bd6192c0078e9527be1522007c5eb098e003c4c5851b0046278a4c5c6510c861b72011c5eb23da144c75b400f898e17ac367851b13c610cc011800f10e6128a007c4c70992003c4cc86d514250c1e222830692f727ac523873914511e4e3018531025e23622a4c5490f2525a6883828922452596200859e90e3131c265814710e12576a42946492033f344808fd092a711cc46242578356190c264801b218e436c7ce91af04ae4e4c83b490189e23f62272c4e511e61d7443fc623242d1dce48089688d6325d44d889148d0311c424f430780060c1a291c4812889003e007969689cb27d432586510df2148c34086df043e28e42d884c90c6222144459189230a1f143d486b112ca1dcc4bd84e50c2a262c43f89f108f255741078a3102c6530a3b9d185043e28e426486130ee611eca4e895d09ca21fc4a9496589922864a4e896493eb28e429186df0f1a27d47668ec92b9527d63ce8a192a5e27d2512c62f0c2a25c24dec003088a10cc1a08306936328acb0489bc920326c448084db144917161a085c4986b182c9094c1188ca12ca543c4532499286eac7918b299928360b4905493bb24dcb2e894c939f) (ReplayFast.packedGroup 6 0x3a1e28f90c49d0b431428f8e7f8df6438a292c50d1fd5028ea7d91a48137426c292809b2069027604e90e28137403428694f51fd642ac01d893f1f3639fc04d850d1fd619d4946926b2a8e1a8c87190c521120a2c051409b85060adc83a805fa01a017c2868feb0136224e3d98703a45a08e4b4c40898116551ca6d80888a4b149483a909b056e1b0229fd23b29f6500a292d0350a4a422491f909a8a4b39e484d8e7b1f360a1c02082230cea3b0476284c10d3614347f5852721c63a1474384f721a253d4855850b21be19a417582390d8a38343fa8893074a1c0c82985251c2e135c29f92369d0f0a1c97b4e8583723a0ea7a90aa9d034dd48624e7f837e06e48689335206939f6a4690e69cf701d416193989cf314848624e738a3e438a6e0d0b726ea21249ee49c7a06a271c45045378a6e48ca28bc1ed0c3e14d428b8dc09c2f48d46e6c5090aa217e269cc5930b9d069600b80130349328602593c8948f1a7435e40a3862a028c968940e948711748d88768943751948f98e2a93f70ebca9649ad88a249324c1c61f130526ae228883b107a46243e38633036207ea473c29727f1181603688e68afb11342be429f80060a7a0fcc60503f10f560018a1a8087010c1ea498f87ca58824c1c1931a7124de00193d2922b120c48a43bd855a0ef2222c43708890c1e2198306922f1b64abb42e785d60b9a12ec22504b9107e8b495c68757107c1d542778c9a09da482c1ef280923de0f88dcc91cf0a34a23487789263fda41fc3252cd91e1e2478ca08ef3000cac8474f80064f423a6c409130512ae118883e888b1114523446d926e563a21cc5ff197510a648b862c873b08bc118875d09121122082c16306aa239a010d09d045641dc7648ecd08e2125c188864d0c8a195c118839d00420ca41a691791aee25144e88e4d12090086104822d21160c440108027062a0414807439d8622194c326839d0df2290c872439dab7e25b20cfc22f1d9a3b241188449045611942308e61127226ac2558e56805710a44fd819f136e195c326874d21d608b484580210056124424581a91cf1067e1168429211611b4215864d0c8a00840158657046208ac22989b70922122c3a790eb08721c9c874898f1c2e0e741ef8123093a20f43e38569128a05140cf8e78887310ec21c94fa8853124c4db432986524394115842b045e1e3c2548429074d0ca63bd83290ef21e1a3bdc6530c9a122494943298652436c32686450d710ca6194909c88530c142899494865308ac83b822d21160a24329864d06521be42448495091e1dec2148f9d006e39ec1a682e5110639cc3fa4429845a0d3c21482bf201e21dc47b89ad01da256a73dc4f91d951fe601e87f924c539e6a7390549ce74dd47654e619cc20e9a738c6e704b6447a737d1c7211139ae24283411cc11bf630986fc9cd3113c71d4e6788ea5582502c9af0dce2812521c6e71485399671480ed20b1394e49c86e7129d393622f85ff2bce39161bb91c49c3b12c48454dff8b6e548a508c60708a2127c50891c4943b0fec7224a118e2620f470e839a93cf1b544ce487790ee43aa1bec35506f9275e30a9248929717fcb1a492b88a24d54af448f38b7e372a394c5ff23890ec62cd85d4874f1ca4241894b11e61214243802100560e9c2028407033e08b44c2896d136e24ac12d816720ad0e9e32b87290912120c326874f129623cc2428487085608b4118822b072a275c4c2931b13ce28441d883a720b50ec61d88dff220d28468938dff20c1279e010802b0392067a4ebc22d045626dc12d90ed221e441c1d483eb0522415c49581c91f4d252e394848313cd23ce394899d0912120c2428487147a11744b689e703d6274452189b706aa186c32847298e5210cc74a84b88e5323cc50e89d7133a284423084650e52393449586d512951ca650e89d7142211942308e4d133a23cc3268645045a195c11581db08161ca47298985131e15cc94692669ca7191432b8729003208ac01380e31cc5284611782311421393600c802b03aa055a4ebc99d0966394c115822d0d620a0c32686450d75252e4eb8e4d1295394e479846108ca261432b968b279a25144e880190456009c0718e63121a033c7294e639fe20bac87d4a1d943a4272726c12b204d28761178231142212b450e822b045a1d824c7ca3d131e274250ec4ad26362612479ce99239623cc32682830c8a08ac11686bb24cd263e38f8a1c91e726142328461131e0064013968b01c623ca4c7c46508c2006401584ad251e274432286570e5208ac96148f38ca623cc32b822b1fd2429c8398e4d279a263c1b890dc9cc308bc118846314233a6422445a38b7e168a25dca11097522563268645045a08ac83b908b05120a1c86d909d112a3e7272bd077215a0dbc72b44998f8e463cad8849920d5397e0678fe89cbb147c2d54e5786e258420e3c095038d395622b968c9ca73f841b88fe49ca30dbc92e81bd2181393e95a851a9c9b425417590689c8f2514067899c9c8b09ac91c40ab8156221a721c10d0f9218ba561c007158539067a1820e9c7f0d5c1fe83989c7b1d6430188349c7711ccaf1958a9c6f05a42dc82f2905f1bdc4174e35890a0d0c8c04e338b7218b2718c6251473464c8b48a389c5f18446e54e2d8e8a1cfc32c4e2b8b72548a714c6152b15389e229944d093d)) (q (ReplayFast.packedGroup 6 0x53417e92b680b300d4855806120ea0164159909a80c342ac030808721120a9c84d409b80ae46a49294087a156021c0308041006a4ce4873865f1d7e3b0c347909b057e3e6c01b806301364344a0682671142227c452922d23320f6c441823b04ca02841b5837508ee0b440da93908137018484d82bf1f36018c3478087008200d402b8ec11d8a07642b1867b21be02742868509022a3fac69c90530472535c86283930fe9021e03080351d823b1484d82bf1f36140427c90d1218a07642b185091a7101867608ec5010e3e6c04d9089013e140427c90d100c2431204fc0411949026e0438f9b006e010401a933921ce197c031809b03560764868850125aa503204dc0871f36010404d889721a1026e04d80871f3600d402b8ec11d8a158c91a863d013e13e486293e709d9027e01a80570ac619ec86f80871f36018c34780411d823b14586809d0a1a14247f58d39047243143fa8393022a414a04dc0871f36010401a801f013643140429053013e0274868409f8a0206d4586409d80ae158c4ff81590712143428482048137007c031868f006e010401a933921ce197c27c8b0d0136403403e9053036a0e4c86887f5281627fa04dca89020e1492043c03503aa02ca020c03505060104855805920ea0a541448f9b077a422202cc683103d0106141803500ae0a5c149828d1f3641d48448ca10d06500c0a68254806b026c86c909b037600d4855804105060a5c149828d1f3641d4844804d24e23284341940304a6095403c82fb129250c4ac640418082431402c9053010e00d4855909b0136436481a809d21ce239c3ea8f9b21120134a83409d8082431401a90ab0376026c86c903524e215847cd940309f2329c3fb907480b30164043c1bb01364364331865f20ea3a248734059806a42ac04d90d9206a010486281bb11ce3e6c0269260808306ec7608ec5008241d4a0185510a3a48ca020c1bb006a42ac84d809b21b240d4020829300b23e6c026927121ce498482987d5035e4224a0886af0552599202cc059006a42ac04d90d9010e42243ca8a24810f06ec7608ec500c3588c8d2858d246d016601a90ab0376426c04d90d9206a3b04346868f0d12431484490e3053e4fbc8d2933d064e41d482985791f3647ec92e8061035a044c1d08ee0806b426c04d90d9006a1a3473f90c4806b06ec84d809b21b240d47608ec5042a422415382251f36021c01a907500b21a0c9e7829f0e9e4ea412990c500fe020c7f582f509f24034829827b020e06b404e4087a136085484482a7037608947cd80872442438c04d90d9052a027c7f585190e79021e04d90d9052a40d40dd80870106431482984f913aa1ecc91692eb1cf9089602681db2791027e84d821521120a9c0dd9035044a439c9388f9b0ab6224c4ea809f20a64034b27888e8ab7426c04d90d9206a165438187d2844b426c10a9089054e06ec04d90d9206a52343fa86370ab608942cac2a709f243149ab9329234a4c5c829455ba06a523491688a101364e5486c42158136436481a821520ea0a243bc8e511f36156c0298feb0b2a439ca4687f50ffa0f6c04f900d26ea39e22cac55b00a63fac10a90750136436414487791ca23e6c0dd90351d823b1444989d50b2a414a2adc21520ea1de47288f9b0376156c873867f0ac248d22adc063013643641449035291a1fd42ad8e809ca306ec453d2f121351de610a90750376426c3bc87958136436403184f9218a156e28590df0ab60bac292455b8136436414490350082096444187f52332099428f852110fd08560dd909b013643647608ec505660854a01855b0aa222f47cd84f927d2431210ad09b0376026c86c8215051e1de69788f9a842b426c02c86830566094c76082550ef24ea47f593ed21ce06ec04d90d9206a0854112c8bd1f35085632f806300761adc133889f114a0e848cc83db04ca028404f8311035606b48069053042a31aa0ddd09b0136436481a8ec121a208947cd85010f2a431472890ab1cfe06ec83a805927da0a7c87390890cbe0a3c45341bb8136436484d8795218a39448558e7f21a208947cd8501206a198c14a81bb114e42220ddc09b21b208947cd829521361e548628e51215640d486881bb0a024d5c15381df161939fe34786892112438c04382a7244139463ca90c50136436486882251f36140484d9035052e39fc83a8a25273e394484486890742438c19391fa9cff026c86c90d1044a3e6c14b8795218a140484d90351d820a7c844868f268e0f6c45292e72d311e5681a90d1044a3e6c04d90d90a0201943ca90ab052e4a24653479581364364346903521a208947cd81bb0a0200d484d8ec10f2a41d402c93ed21ce197c2a39171274e0a3c829908901061d3a3cac1bb27250896868822520ea3a34862809b21b21a343ca8663213640d473f8e8f21563a5c42c88a50d6e0a24844933d21c61becb4c4e9781364364346804d26864e8c8294e8f85264e7a73fc283057e39fa746d0d1044a41d481a809b21b2426c026879500f6147c05790e305060afc3448e7fa73e42aa3cac09b21b213d627a90c50a16147c73f90de844b434484d809b21b2089427a8794844b434484d82250f2b2864862422581364364346868321360ad49d48feb009a40d4aea9693015e40348448077044a1e548294e8ba50a4222744c5612805) (q (ReplayFast.packedGroup 6 0x1694800400980123e6c01c8ec51d820a0c01990d921360a5c855828f21120a5483a805921be1bec87590e300820c9ca24801306920eec1e093cf2795016633e82ff28ea094400a8013070e0e0413f92250c8e0b8c1e782788073016401990d9000242dc0048f9b007222844258ed080b3000485b803321b2198495c86b7218a014601990d90d1239ca004c00900b23292004c0590066436402890c50d1a00248448001216e0a8c15690752156017cb48939f138d017e829806f0066436400092e5216d016601990d90506016483a82932156017c45e90d080bf0024844803321b2016483a829321560ef481a909b00a243143468001216e211c42492692686414c0e7879680b30024b49908880a3426c0049089234a15e4357962300f208b400090b70066436433082a907460c3c9948f35201a0e8407d803d21a2014481a884710a21e8c02c804b20ea497485591f520a6019c3e8405980f208b444d802f03260d74a434051809220ac01781190b5100f61d182a91e6a03ec191932907421abc187900d234a15e403c822d006643644f18599206a414c089806725e242ac2c181af06ba05f401787d3009648b492e9074801300f483a800921be541484d4009807a41d4025803321b2000485b909b056a286405990c5015e014442580091fd60bf4ab79397049d01460388855269100f601e90c5006643641448051113e466412c851f0a424034034805e80a300cc86c800126e242da01ec0011b8100ce360803300b100d616286c08067426c74180352112018c00090b700720a2c01e803310120f6c42c94e1014243440d9905311a2019201ec03d20ea000485b84f3218a1a8435e909a806700cc862803521120a2c03180510a3e017a028ce79006700f483a822b006a42241458063000242dc01c888d281e4bec82983110742014442d87b70066028481a81ab00aa04540308a8718d5018601e9075006a4224145806300be291c84d4051806a3a2a01ec03d00a21ecc425806080cb4a14862406180024f7485b405fa112438c43f93d480a300d48448063000242dc01e8747206a0a2c01c94e10716434482988d1218a00d48448001216e19bc9da823b27b60d9487393df0aca52da01ec03521120a2c0318001216e00e427984fd218a434435088d10a42414c9ef83a521ce4f6c3fa919904c2147c43f40358d820aac84d403389e6329a000c0011f3600f486c803305624222019c035007a436499a90d100023e6c01990c504b201c434d805f1056414c035909b1cf6014443f80b303aa139c855885b074a09a202fc03d21b2000402ccf9b0586426a019c0011f363b0476285ad007a4362000cec11d8a00f486c805920ea017c8298001218a021429f4001806a00f486c805920ea4f8c8558ec100ae017c829893721120a2c08a933521a206fc1158ec509ee0184806807d1bda3fac019800124ee1ec42bc919925f60e840d48217256a500a030c05920ea00f486c8ec1006a015c02f9053126e422499a90d109ee4f8c855828b11ae438c34e909b056e4a3202fc035007a436499a90d100b241d49f190ab1d82058c02f90c5119a42241ea82a500fe022202fc035007a436499a805920ea4f8c045816303ca434485581bf0cea015c7608ec50a7e53c499c9235003e42248738541051618d41b292b722f2055a02cc035007a436499a90d10cea015c7608ec500b2431491a85670aae018482981b50a52017a030c6a129f655ca02fc03500ae00f486c8ec500b24314a789089050e00dc02f4059807a436402c8283050e536c8444059806a00f486c933521a213dc03284dd006e0164829806b036a138202cc061211200d401e90d9266a434404690ab00b24ce48734061806a00f486c933521a213dc01b867500ae3b047628f230d36414c286850b1fd648d486f92b50cd208e417594d70fea38341c681ab23320e84083940f201a0c4410b8c6a80b319b401b94df06e20a44a0040418506488484d403d806a015c99c90e70cbe010402c803d1f36018483a803727b648b445080870cf6437c37d90e301364ae4743409b89f23a1a043c06120ea016401a933921ce010401e8f9b006e4f6c91688a10ff622fc1b885410ac618e428090d080c300f47cd8061045a00d499c90e700b2010432f80571d823b14a0185410ac6028c86890c50a0206fc34693a522e22d748298033027605340418feb005e036495b403d80c200d402b8079007a41d43419403054609540a680b0807b021c868806100b2010401a933921ce3b04762809b0ace00f491688a1115a59f4862403d806a4ce487393db007a027204dc03500c2010402b867b21be026c11c809d9fd60e8c84d409b806a015c33d90df010e434499c90e7008248b445088ad1d09021e030803513c6426a030c0352672439c02c865f211201842b1940320ea021c3028a2520a63e6c0e4809a810f00d40308563280641d4844805900824ce487380871f3613e401b90c527b6174c3fa90532332214a043d089006a01842b1805903ae026c8298853100648b4043409b80ae48d4322811500ee026c0174087806a01842b1940320ea015c33d90df008208e42924061a1a213d402c86b3006a4ce4844868f21ce010432f8057269e1814452905307b6018432a8f9a80c30f7c01a8ca521a2022c0df82cb059a00045ae94031fd6) (ReplayFast.packedGroup 6 0x4e5c2fe917913b2268c22a966b13da0fd494e8a0287eb08041edc48702ad0f5651b8a3f03d618441e7c4c3098a1d642ff87a4879b124407b82188777180c1c343018eb212fc26284c30c061c7c18043a78bfa0e9a03fc07f12590e960f587a480ff0f3c0b4807f126a05ac49d848d0f3503ce26284c30c5a03cc442841d0836218203fc3cf02d605a451b8611074a15e403f83cd147e12fc26284c30eb217fc22987a501e60eec7508ead035e158c72c43cd82c625844ed848d27350ebe26284c109861e942948ea682a30f3491940f3898a130c2148423084a1e9203fc46502d2058c03f84a30c160ebc4b3407f82d225bc0b1816902a205ac99f807f01e6287a0a8c46502a2013c4b38205090e027203fc163003e020403f83d502ba0f4c4ef43d5897e1304857856321750f3e51b84c1098a18442c387a7111218c21e6c53901f50f262ff862c878311942438018877b119424382308777173c75643af890e02749ae43a78c5615321d2ca3f0c061d642a08579098a130c1c385d1074a3ab430887a4874b2734003890687271d741c943a399621ae21d0d1bb0a56232a1ced3972856248a1c9c51726450e3694b853503e607c41c6819109d650d21c6c0a3005e135c2b7438b86460e262bf9536870f12fc262945b0e3e49ca1b8c76b07420dc2056c04d00f602b21c0c13703110dd61f4892a86e31d4439c800086d71f1cae7434986ae0ff4a3d43478c0e12fc262812d09a254d2194c607097e13142a6812d12590c8e0f584c5098617943f9820e863f114ca66430f8a760942181c759098a130c2f2884504bd0c062a5886285d7118494042c9aa3a054c23493f505f20e5215bd1511fb20a2c88e42b5856a45742799162856b13fc27c915885674d4c90e42b18986131441a42ad88be3b3a154c5bf28b6236446e85df107223ca153c2a707ca0fa46b142a7967e0f845aa42a59afe37c438f8e0485470cfca0c429f8c26185463442958c5e184c30a8c788513189430680fb051210ec2199001001e128a144c1ed0be217e213fc4651c4909eea9a826d8b7e5212134c44f1ccd099e5618d6a84cb10d48e742638bfe18ba130c26104c62b9c0998b5a84c704ac0978be884c32f1459d812d1ad1006600c8e3084b300644fd4255803237b2128c0191c1d093e00c8e2c8463006451c400f8032003a079c01901e508be00c8d98845b00642ee422b80321c2a112c0191add085e00c8d56842b006467741c980320eba0c4c019031106fe00c8ca8837700643c341b58032109a0d6c0191939068600c8346833f0064376417d803232520acc019191d055e00c8c3482330064482410180322dda07dc019150d03de00c80f68163006452040a3803228c2050c0190abd027e00c8658805f0064017409d8bce400204dc44d1ccd00a623f88e8803300a404e801922f20e9a014c0190ca61934322822d0cae02741d3809b08c60314a4a86cf1d320e7474d909d1cc239ac2439295065200a4729902107ea26ea04ec0191a01026e00c822f04564c9c1d340899f4a445c88182871f91021e83b90db0512422a042c285223901f68a891170512440a035c4530bfe019636a919080c711fc2ff967a80bf185471d402ba30a462430d805f041d009e076900a803328f40138018804346ec29395248033018c00c890d00ca05dc44a802112fe0cfc4d784db12be00ac872924f140900ae329864d2ada1be2010c895045641dc7668ec9045a422c32686450cae08c44a280210056472c1808d7706063fb44e890e10472395c72687f507be11bc8cc84a104c621043478695286d01968bc8063804e279c32286530dba4382013c78f0033243403184af0032009cadf846308ca10ac312919301ca05dc03289a9119e253a032c6530c8a1b7487085ff0daa24244c64027843e0066031846308ca11844868019068625144ce8985063e274200cc6450ca6006401380e30c9a195c014896d136e391c0768fda80c7018c03288712395019603281ef12d90196322865300ca0d0436e806300d6472c4f38eb480d7191432983410dba279c75b40658412018c48686530c9a191432b802900ca03b47248e4b23950196116822f0456067c25889b30bfe1854317965d110e222c4c6918f0f8a0d144be87610116043c062830d0d9e46e48bc893880c7195c3228653090e1934242802909121dec254890d00c60d1436e806512ee255c4aa86e70daa459a032c0652aa62632032c0ed204a408c37386d51351018e32b86450ca6121c326848500521224241877b095224340318065045a256c4a88e7112ad01964db80ed0dce4092031c22d13de25dc4df898901da096c80840618bfe389a02fd4512a6d0166136810080a31ad404b850480830b3402582c8807b0f341e484488067044c03387908013019c05b87988003000485b803321b2002427884ff09f643147cd90d10082426c01e8a191cdd010601990d9000242dc00484ff1f3613c4862804120ea286484d4041808242ac0048001216e00cc86c84f1218a014427d90d109fe3e6c02c81d103ae414c81a925d0fea46649e19089007a426a02cc0412156002400090b70066436427890c500a213fc7cd807b09f6434484d803d211221cc0569035002e49743fa91992786414c2cc85210341010601990d9000242dc00484ff1f3613ec45390d08073)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ac81d8631110e15448c7943e8aa31824443888b0f8e463c42e95090ad2468c06281230e26146cace903b1bba13340288cb28a975554681453f8632366a295ce011c0617fc4848d468a4b2d1c0be451d8bfe18bc31886130a03170c6ef43cf9a0e2424661405f9bfa0f3c02f95270a0114661f495928a0338042ff959b18da140428bc4730a07114c83f4501879e370a02fce0118da2b3c280850308a6017c6a345038bfe34b4076847d1ff2534a280cb53166213b6229805e879f37f456783cf18da13b48bc85011c0113b630a84ed08c60d0470085ff0c5e221c8ec8bfa89db140430a84ec8a03185427ad65d1a0513b65fe94a91a09134688685d1212113168ec8886879f2b3c7008c6d079e45e426044bf8f5a38a21e7c4bf0c2a17fc26d8bb908be18bc442888723121f1c8c7924903f650bc8d18d1f02460f3c68a44c381c21a9a196c26b065a0394af544c18c2a136cb2e8cc2897f136c59844a589b6351a13cd47f04f2020c99f443bab4a00ba04ed097235e51dc0a285e901aa06fc04e843502420622213c48307fe30421dbc3b7249110962e890d28847118c7e283f90162092cae443f588ea45f4a2943c981ae06fa1e0c47120fd0eee22f8e66874b019c1a3c0ef06531f1c029845f0c0e15a40fe811300764f1a158c35707f61292144c481089a0e92056cda520d1014e0298a3705120ca40f780ad09a20fd2056ca37144e18441588a3e80a7014c05689fd08a20fd41948a372b7226e4238822c8563014c3ac8a370c02109205ec48f0e920c8a056ca3f015a109c1e48a2700a61d6451b860103d2184415840ad878228dc05680bd1266170c50b40bd884e25bc0f78053147e1d6451b860103d20ac43ae80ad017a28dc308843b0b8613445054329884e25ba056c0ad146e014c51f890f068e248c318935906510d1e51b8053097e13041a386311116217421140ad946e014c30084c5098628fc3ac81e90f4a109c1e080ad12f20eec270c1ef089721c4a7d40ad946e014c30084c5098628fc3ac81e90f4a1844213875d0876112c4b58427097e1304a7d88f112c63aa47518095015a384a225ca3700a6180426284c30eb207a43d28611097e130422584e10c62222c42e8503141513860f784d18eba53ea225ca3700a6180426284c30eb207a43d2875d0c2207bca7d8902887728dc3088427124a24640f794fa88671d242724427884e1d6451f442780a628dc3008615084b07a4158c2b12acd02f605e8a3687eb0f0452243c9aa8225ba1e0ca370c26014c30084c509865304ab343bb946e18443098a2e875f14d4614439d891e1d043c143938a7657121c6c5cb0715056626a84d704a205440ac95a72b050e2e304838c80a7014c51b43878f1e05da191c623079108c62438621070e199a029c053128d051e06b80dd005d03ce275957e80a728fc029814701e502f605e892c84071b54521414780a608c45228147143e051c2ff8759098a130c1c5884d272e25bc4e981eb0c2a217a0a3d2112a8a080c9918433028e281c4cb851713f20c0e308965c828f080c22581470bfe1d642d884c509860c0c0f5861508e60c8c430816310764c540f04303840610ac18194b1072625e2181c20308564c8c10080d7060625ac5178627037e4002181c5b7141d08c6029823106050e2e51385b3143d0c0e51385b70b6616e41c583bb144e16e42d985b7073a17fc23a8303141224848bc84bf1d424adc74881471cb239144e143038c2617fc181438b8eb217fc3098a27071616e41d789192a8a0e9c4b0438b898a130c0f5942907150eee1dd89230782247a1ddca1f2a8a27ca1c5c48107150ebe4b585b312cd0e9e2298475074b184c2ff907e846308c40f683a5040610cca7d43a580a60a2650f85bd141d08c602980f3925a170c50740bd8b7e287a014c2d1005101fe07c828880a701fc4a382310eb628dc51f85ff144e014c05e80f3075e2462079c0bd0bfe1884a5c891d01e6247c24383bd22d2248c1dd817d123503ce23d86130eb6131426084c30f4a442c0798ead1d4e0ea42cc8e74817b17fc309876b0eb6131426180bd12de55041d340bd8bfe130c26286130eb60e92029ca270bfe184c3ad84c509860ebc1fa87a50bfe18b4445885d017a014c4b740bd824602f425f84c11d423ab42b188ff0847140c50443f593ba27f21e7c71310d50e9e3d287891d8d08b6afe849e817b12fc26283a680a7188425f84c10cce121cb4380bd200208b402990b10b3242ba118c07f128e08c451f438784aa4002118ca27148a28dc1188615070d08c61e7861f13fa25bc2328489046245a450f83bb02fa274a1e7ca3712de213449683cf13a60f561f7953c879f54f41ef83e913d212543a4964487931e3c3bf43af898a130c0f586150f490c0629e8197027a43d203fc94700fe28dc3088301147e0e1e0f583ce86030c041c38973040608042158156870f0c04aa28a370c221d642ff83af12c2114c1c343af8c1a07b41018201264610ac21980d7037e400410c85ef075d0c0651b861107aa0fd41808967272e08044e28459070e0f6c4fb43878bfe1d6426284c30f4a108c9264301946e18441ea83f50c2245e49cb8201070e12fc1e483010e3e3a848ce8ebc879327041ed8958870f17fc3ac84c509860f241c387a511222644211841b908a23121fac9731446) (ReplayFast.packedGroup 6 0x14f4294957e855304bc15446358c621f24087462b8b7a18c215ac2b51201186e26a963a8c1728ac06140db8be2036cabd46058a761c422f8d57f0b5e16c43998e108bcf11344bd41878322061a06dc6df2a5d035606a80da8bcb2df42df8df88bbb06442d3807b03bd174e226907e863f4614a9b91890c66252c519831f0e0a199437a800c8b3b1d5c3174595a89252242b8458d8e92064c27245838e3e31020c3c187005d130638f8b6686fb0f941be44bfa96210d40c694c50359124630a84be803f007c009815c822f2dcc2df8dee804b009408b93f6884b44346fe41198c4a4f5c08c4421818a0aca1fdd10d0849036e06d802e87e7167429643cf81260fc40e243cda21a174489e413d83de0fec11e83571f8a132c3b7965105b604f401743cb8e6240a21dac2d90b290db61e5870d2941060ead884bc8073124416c846b0b5a00e41e680f724aa06fa01cc183026e00e2066c45703f9014e0298e0080d71b3c3df405b88c60d148ea405380a6125c02d40539bfa016c22985ff019a01acacd805320fd01aea93806a819b087c035cdfd1b862b3c229806b07e6127c41e918f084245e42c689cf18d901ae6e18acf00be07bc066834d213a1e2c313919f00d60f241e7406b88e201aa066cdc3159e17fc02f84c1076a033441d883d1082189441287c7231e1ea48cf894b1466349c8bc85832a1215a406380cb074e36a41b68d48876b370c02f85cf0f1e493c5fd8d4708e20ed4a8645cf892a055c2d6c46b1b7113066e185ff00be13043c5909d0c4a02741a7919f0b06102411e8d271421130623381ef00be125497791bb03061e3c84e950d249e0d3c35280fb081208f429f8149099510860c084c1184d0f3e2ff84530e52127c389883d1086463c41c842122ea579c1e781230c6216c42a385cf19ed10860c08ba6876b114c39495e7093e210c41c86310b5a151c6f5436d8cca0e9c3688a2d1afa0db41f081270e2e10841da45cf82b215ca1dac25d0769108621086e50d161bfa0acc75d0c4e48cc29c8537092a05622d2c6db0e4d152ea8591f908160d2a252c14723dd062606a85e9031206fc090405b80b6370c2528dfc89eb1cac84c44a58b4a1294567821f09ea18546139555171912962d2821f00be55142428acf18da185425287852902152a252d5450bfe18bc443888b231e1f1425286230dee11944578485080e0514a3b9147018a10f41ab8b790215169623183410b4a087c2ff8bfb23b2221c317861518d917261a085c88b4b0d0416c8463090a017c4d891f9115e1e142cac6f710ee23ea2a5c5ff0c5e221c8c784a5830233dca2d8ccc89331f1c8c143c98c4a0804306807f25f20f246f4405b9b86016c6fe84a5159d0dee258837b1c3909fe9d6851a84fb4c14a5a424d852e3ec202dcdfd00be2b3c2ff805b0f0a3b3484e827f0b06152c24381570062005c3129001232659ac0d58463068a12dca3f827d01ea38747ce90d30a421b0486390db051e49da123c7610b4a592a02dc05f2376091c02d8e20848f1d7413f91bb01ca57dc9b992ef0c4e2b3c83c824d048e152c5dc8bd504b62e62123c48702ae189c20580a9059a0b1c65882470d71093683c848702ae00c40c181ab08c64754259827d01ea3e2c84891ff0d82165202dc75d04fe121c02f81572bee2b3c25884af00b60d2c2a5875917722f545d382d12cba11dc22e81810bc6234c418835306aa1d345e4405b8eba09fc24395f726e60d145fd91bb02ae0394313805b093232cc3b0964b049a351224cc45f0116012c08687c3093235e202dc0df01ca0894b078249072a1c4caa891a30db6236c96987c509ae0434045805a8b07160c5ff45ad8d4a07bc31384950eba14dc3a9818b2d110bee17a82fb089112962528c6c8b4b19dc6a24595a12649da2c6cbb909b62e322c1cbf912122ee22b3c75f2479014e23a847318dd00ce02980328013014c004456580a6369a2b1c0530c751586029960084bb014c12e401180a600422afc0530f410036029800c8aaf014c432455180a621e2295c0532619147602988668a03014c3cf442180a61cea1f9c47308e230ca178c09502190ace04a810e84bf1174ac0405f80be37f2101c46b0031017e02f8b6e819b479c12f8d4880d711bc68f405f9c0214ac02f8acf00c317fcb0a820300d6060436a842107e60fbc46d88dd102e1ea441c82f1200e1c0431880cd0cc608ec34485c3245d017e2958e010a3a017c03095b9074e380a030c5ff00c20f3c15983a71afa0fbc280953c85670e9c6a491e72ab6210c6f788390b7e18c2030c55100c233341f7953d0b8633c2030c0611a2a0fbca9e85c31a6d01863ae862503de11c403086cf01c20f0c306851b256a0aca2a8c55122f2330a2a8d1e7108620e431885bf0b8633c4aad8dd48a5714ac6e1451d8a56017c70085ff0a3a2d4c57484531cce2dcc8dd85510aad156e44388912b62568a2a8c5ff08a6399c5b986270eba07bc23891e70e520184af3883d10861b3c3e38839293e18c4062854716c608dc26b81508a3b017c2958e010042087c2ff85510ab614741dd8d488a3b479c42188390a39156e6e389091a59155e10f8b308aa32f7c1d38bfe8a5737f4295821f00bd04fe8f78881027e035c0e483cc8a57380402f852b16de1d7413f855117f635e481d895c8aa32fec567827b0a96)) (q (ReplayFast.packedGroup 6 0x211453f8ad50cb20bca07fd3bb08ce52c410d843701fe03ec204824901be18e205bc38b0b6245e40909613004210b430e878f1d921d541c58121000a119c172900f09b2163c2cb873f0e8a17e429682510c8e144432d824b1fda553483b80b705061fe226cc78f071604843aa8ec929f6492c00285d7057a0c8c3be843509b24eec30e824b04920944305853b09d606442d744d988ce1f3c389872915a510b60729062871710b43aa812109b21e3430e838a89b310b43aa81210c3e1e3c1c5d0d307164742216c1210f1e515c869439faa6a2b3215ec46f08e22a7215ac0af241e011caa841d98eea0762153c7250c35048602b9179056a1d541cf82a7139e1144002842d0f1a3b248da842b0242127c4218839057910b6a93839e885711d42378c4e824304841d38c66873f0a9c4e782b508a20e7c3408c36873f0ad41538005108620e44e7878f186e4274238834f047a18c48d98c770812284215ac21f00420a9c22894b91a4e41b4a5c8d27054e114424f82a708a2180415a82bd907a1f1c8b5918f08a218043188e670a8e252c70542b59cce37e2153d179056a0a9c44280050eaa462421595270f1a3b248da820d057a0e7ca9e42b5854e22444228885230a00148bc821f09420f7c15a91bb085a19ec07fc0f901fe119c9dd8225005e092406f960f072a55441ad85a4885b45e4106442b977a38a45c8439f97b21bd45c842bd972a264c60542b5857a0e9c15a42bd9782479c60542b5981624445df42a7a2f208fe318820d97d616f45f941d9922e093a0e9c74907b1073e6298c3b28aa2e220e6c68918ed05e62ff860117c904865fb89cf18d1036e6c380db1bf1044633b86b881b751546044005800a015e3c78048809b172c30e8871071501264388ec929f5001600291d10c622b2444387c722f229c4a2a8aaa801b29b45608aa72d1e2b1a002c2a70c3a45e402485b110e200143c78ec917ea1cac8748663001a43ac708858f0b2e17e486385110a1e142402b90b9215a013427984f11f3a436c360893f057a0c22026d48f2496238a006c72b21d216c42bc800d218e015ca52804c801b1cac87487051d9221c40d585790b32164c82a8057215a0ea428f85210a1e439480790e100ce199400640578b6218c4448884500ad01be03780db09e2204a06dd0bd09fe3e42037d0af216613e47c7404da15a1a5c382804d20aa23242b5405787be1282026c163039a074c3199037215a0dcc6204005854e01240d5861d22f215e41048de3031a1b64002878f17ea1cac4269001043606b482a90e9218e10d407f81110a7a01bc331812102f216bc2f881d703b21f5c14088e31f3a42b4404908b012e2232002c2a7031a378c0f7804910e2187406f80050b1e17e4800850f0419001636c82a7031a082402481ab0c3a15e42d7853b047e1a1c3c7800120aa431c03784e710ae0e7c0bc800502260ea481b81d9215901263c7872b22f20124874866309f6431c86981cf0c3a169c29e85ab17ea0a9c026815f0dda077c81b81e100ea029c2a380db081a492c6fc404d8e5643a4869853b17ea015c21590b90c8e13bc2a187450e960a548db8d9711c6197c62e4049839e187427d85a70a7617dc2fa85e90b5601340248528809b18748dd852d21f22382024c2a71bc6073c30e84fb0b4e14ec2d5873322f21e3c5fa8579047e1a1c3a2869f0e961ab426c804d0a160ad402480a9009610341a786b10d9a410488c914d085a4192026c0df0f7e013436691611faa13e48b246cda31a16f46b9809b1bf113ee3c7872b039e0a9c30e917909d213ac43884fb0dda1af428786cc8ddb057c30581e103be575415f909c8d9b21c430e86bd0a221b3227dd0e921a6015c85c85430dda190435c90db09f6375a376c0df1fda191c290900f0a3e041c48b909d1f3a027c49f804b0d091b661538521043513665fa88e309b2478c88588ed231a21148db849e8857037c02b87be847f191c06f842b0f7e149c11f46cda1c23fb43668521201d1b36083909d1f3a147c49f90e50df6436a26cc8e30c26478c3b8442b9bc60834928423f922e136404f420d885610dc185830d047e0d3a0e7d1790f1e2fd41538193031a434c39590e9041a061c06c81ce841b1cac87490d301be073e7f681630d5e200485681cf03963e7481b81070a8e083462e46bd83e2556202bc04d00ae077a35bd24f092a5a22357c5bd1b3e111c632466f8bae1aba153c5d722f20a9ca5c866f02b61e2c8699037230e09842de85c316d2264c57e42a78cde103c15396268d5f056ca34869b2059182e30580d9005d1a7629395828d3729a45378a5b02562aa2347c495064519fe30a90ca8cdf1e3c925867f054f19bc1538d908d1b2cd4345c5bf1a7d1a262c18c648d0734c43188885231238a462b466f854e19ba33fd24b19cd19ee3c786528cdf2d241f78d5a8cdb36c41f48b7a87bb47341ee46639ac6373c38f8dba8cc30f84214465f88ea2214aff88908cb3019c18fd18528f22aec18f8ad28caf47443c48652853b51a456a86130c5a22444228abb15a6297414e8ab48cab1b3404f46538bae434a326d5950c5a22148c48a7f2092053c55f43dd86ae0f72323c6db0db2027a305c60b005d19162ff85fd159509fea20827e8c7711d44b4424d849a0ada31cc34f06090e1600183848c6f516c5b5452981f6) (q (ReplayFast.packedGroup 6 0x13542b7405789d218741ec8005014a0c3c02b933d1e6a14b202bc057014a07641ec86c100ee15e403e81d703a2436c856908b206e4154146897080fb015c00283d9014a0c3c30e81d910e20e340e691790d8201dc0cb807d05fe02120cbcbf5032d015e00280a503b245e403b861d10e20e345fa81cd2a82101c0ed81d50e56434c81b90e90a8e015a052c00500ee0f640ec91790c3a21c41c68bf52a82118c05282b7282a136215bcbf50d82093425340a5aa821b0420090db1f3a13640528e1c839b001403b861d09121e042938077000a122423184b7000a07648bc80770c3a1d741c68bf509121dfc39f87810de2191c925954107b21b04203837b21b6403c39590e9014a3e740ed81d5010a073496180ed1a31029614780a5056d076603b917909f201245fa81d889f3001424381ef00ee118c43894fb0cce12dc2eb800507b21b0403b84fb297251fa274c07721390f6600280770fe105fe2c783d902fd1306241856683b3175c0ec90d2897703a4073850086c3245c16c861d02f61e14b19887682f70b64361817b04de0d84080442d8c3e1dd42d7407780ee1e121e2c2750b8901de00280770682118cb3993130dee0ed439f874511f6167c15086472c6d0c263a4891484571c1c27241d9a36612443464197997a242464440b78c3e58ca03bc7850456149c290861d000a065c187807710e21224b1985710d82136439f874503b2424c3238439078a02dc15b830900de092c9d643c58d821874aa0900124be166c866431f9616244458b422b800a118c0cb8077063e02cc9c5861d045614b494c89f107a108ae30e88712a9213a4907851f1d320c2448b87850db6143c1158570863f01dc4388197000a199c30b80b7818a187400284630d82037c06c85110a1a1af401784eb00de02dc84984d90106120c9c594bf078a12ca05bcc831cca305203bc197000a01dc05b830fa10e550405940b78f0a001403b8527122e039430e81970d8212c42b89633253e093cb2586db087202dcaa084a6856f320c2488c14816f1b0492f94a3018a4334ae085d680ef1e14002861d10e2065c15b80b3071a022cb3891790d8212c45fa80770b6207440eb84bb0c6218d42968887018a4cf43ba86f1231e16bc2f4853b0c8e5834aa88285085901de15b80050c3a21c418f80770db6143c44c81d90bf20c3c2b84077863e001430e8871032e0adc059838d2ce245e436084a90962021403b8fad03c23c6cacc92ab098213e203bc61d016e14b43ba85ab105601dca799550816f01ec05b44c197ea02cc0458fad03c23c6c0b192fd0d5e185444e8d3a863f00148bc861d10e2065c15b80b3071a2fd4b3884a6816f520c05b42b7800a065c15b87850c3a21c41c696710d8212a4258831f097614b43ba86f10982091c96295f905fe0bf4a0187bf0b5d13068bc861d071a2fd425344bb8b2e147c2b8431fa2f22fd40f281932b32592c25342b78f0a001430e967122f2065c36084a9096221c417282b70bae1504a7d8e9d1c263ac414b8e3908720bf4286831f1d263a8c04a93b2856f187425d82471e6a51ac2969631056d12ee92f84391f2618c48519005063e221c08381b9012a2e5a253cc890922306a052c0a5092232220cbc005068a118c0cb83d1ac3612ca1c5cffd11d50c1630e838c856f1874b1987491cb9015e02b8d3e82230b3408882c6832f065c4388535000a0d1430e8e992465065e0cb80050816175a0cbc005032e0d14130c8710825065e002840b080a45e40ad84a7068a0adc2938521060a065c7b8902704c212ec28594030a1a0c220cbc61d2002065c07d43058c3a5a1436d878503b24e3a15bc61d000a101420583452ce20adc16282b90f0a1cac18285130a1a0f44342807709d607642d5430588c60c2418286db087a076430282510ae10ade8488617243646cc0628e6507150a4e2608b7a850b4aac142828d2ca50a1683882852105021617a82fd241e500c02587bf0186061cabf407d80fa0214146829321e5093615b824d1f920a3c88b4085810a441227dc0b31c3a436c8698f9d051e2c3a1b0c361013d069e0d38f791f1a06f47c941618fd646243e3918f110a058227cd0c9051a4202273c1f10ffd13668fd947f2892526a216c42d22a6305c607945b183910b66428c8b28b632021c5cb2f0b7a2cb218fcb0b09222bca15ecf85270e057207fc30b0cfa0c1202bc29f0c5e22148c48e29121231a2015c45908ae2f92002c05701fe0b643c7802b000a45e410f91fd292e46345fa90d30c5a22148c48ec90eaa18746e88c57029e52742eb80e50b2613ac9dd850f056a182a07fc02b157600ac8c68683005646348bc8005004203fc15e429d88be0a7215ecbf50c62221c3e382bd12122ecc6958d332a6a2caa15ecdbf17ce374ca9a8b58853b239445d88ea824323cc8f9953480571e3c002802b1d9a3b248da812122f23b3476496130af2087c8fe94fb2b2a0a748e881ab0c5a193444288871122463c4228a7f15aa0c7c239806705e50ad623391be816f13ac15a402b8f1e3b243aa838b0b6245e40909613000a119c30e94fb016e0af41ab94b92b2a193431680e5110a195c9dd83fd14fe2b54239949d005613ac79a874d0c150af605b87550f1e3b24a7d838b0b6245e40909613000a15e415e829d035603fcaca864d0c5a22144438891231e) (ReplayFast.packedGroup 6 0xdd4923805286eb11c40cd87290e264a1c24f883d0f8e125c0c683a706ea1932329ccff2aae2fda326c3cd0f1e1ada1e6cdf9181254c46884375829a14d42e588c2833711c4943849f107a1f1c09ecd0f296a301a010c02106ea066c238837b0c22140c1bd942b000a125c705864d027a1e3c1a783cc86eb0dd432945038bfe140a329c49728561e3c1a683cc8c9b2dec33686218b7254f21bac49706e90f062fe907e86eb1e3c43883910bae075c1a6913c8337125c3b587892856066c1fd4021892e0dd41e0802118110f0624b84710ed61e241e08005085740ec2ea90d287834a1c24f884310720f0402f8aed0b2617fc60343c18c26125c3aa81ef29f608341d243758c720dd41bd861108a218041e0437588a21804238849f22ee210c41c837500be576ca914375892e07bca5c8375092a18840f7844b06461e3c253842a86eb2ca422583748c7311443008e668c37180423a91748c2f1804aa545f59816344ca5a8ad68be32b34a118ab2874b4a1c5fa924c8603113c59342218c0226b20d6c2210381066e1808fef02fa066c0d642e38b8618c208dc75d03de046c1718448851f115423e828e86ff585c4a043698f0a3df21b3d45b0e3e04cc1bf42ed82e64c0cab242e788e6479c41d883d231208441d2820e851f0b4436a8759051e0d9c1739406851f1d64a388369289e0bb2146c28f0be20a3414b8fae8be3446c1458fd6851f453c7e3828f222916d62da8dfc884b06ac21245ef89b241e22f4c1a50e611096afa842482770d7409d94428bb70fe41ab94730d761afc34f891485370a6c47245c589ae07222ddce070ea2421400045b58b7637822cdc1dd0b36079a2b1c1ef23761254a86924f2b0a158a21bc2dd2bb10ece247923927b210dc3c14139827205240174393a31250f216ac45f0eb20d54093871706e61c743d783b305aa0972127c7e92ab908a61278392826b1d340174011802204d2113c227045220c22d7c739169116ae22c845f15c1169e22f8e14893711c41f08355102a126a2d2c0b10f0515ae5728b5102662ce22b2c1130ac90b8e2b582e285df4aec177459f87fe0cb21eec357075a119c1ee45378b72184c23d87390a6e176c8854537a84605ac29b459988c2228a24dc44f093508860b1816b044212346da45958e3e20722c9c6111c65164623183ad07f24e222c6c463075a0fe49b4458b8e260a622b5c0c10ad50cb62448343065a262a265c4dd0b150bd617a84ca8adf0c4c20283b48ad75404ac14423a36a3b24280878e87bb463c3e38eb8875b08f43ae8467075a0b6c247835703de57cc125824901620724ac183dd26490a66247875d08ce0d5c0f6844905b657cc1fc965108460a6427280832471159e2898aa28ac71a9429f454785be06f2151c0f7054510be21e842f073114ee44291851221139e273815c8407123410141c582d6071229bc73910dd14a6a2f8d908a33120471b451388fa38da1f5c4730a3106de2ff9614835f1144300861508e606dc3168429035e0bca0e2c09307d607121bacbaf19c233fc23783748a1f597459242ff880a262a0dec48b250106de22881bd05fe53343ee81b71c3506f68b5845105fe06f4a6644c9889e2e0220ac415215a13241f892bc8a1316fc6b941c38c2a070a280c3f9062513fe438923081b71f1c06d41c38b7e070a0b3c167156d0a6e23f875b053513ee3dd818089f35214a4c44e9877a2b22253cb250b7e33ea24ccc5f0b862c0a21bc6a92bf110b630e949c83af486c0eb442ba44e434a0d7c1af12e905fe2c8817e876b0d041da43f38bde0fca09ec46702790e060a1838085ff18044d5406d80da0bfa1c8c1ed13910e161c8838482b307bc0ac44138b6638ba164c43d05910bae24182ea86e315e41b843d98ebe14da1e8c5b50f2500ae226802a871b11cc215437b800a014a151c2d905450d862458a1c86270d0494540438cd6010a173c75905cd0c3e2398e4085ff1a642b142fd8b7258e213bc10104ed0ade2388473186d0a762ff8453085107661f7844d0851075e3ec8b5c83ab211405a40118f9a00420e6c5bf17e5015e2338056816b11c44624077a32610dc061400d8506091a002c005001a509c002800d090a0d0423187851c3e1bdc1b088fa80af463c0e64013ac5e2ae2006c00d00260122006c077000a075c0098057001a5504aca80b50d82436c35a8ac4816b45e405a400d8c3e1d740eb838d000a004c24481d7290201dc02b8a8d0d8245e400686b521b5004e3c2861d03ae1d741c680050c3a075c03b805708c62a340ec859503aa10049c596330b1a17a4360933d24424b1400982fd04fd0766002805700ee075c54684890c3a118c36091d103b212cc1238285061e012ca0182ff05fa483c05781910a5a1efc21641d9896242440ed9092816b2a1454780b51521075e0ec81d7009107660eb805728d2194a0ebc07703ae1e1479a80050c3e1654b1987490d5257e4a5f41d78f0a01dc059800500ee015c54681d70d82424a0ebc4890c3a12c4059824683ab136430e8f352c661aa4afc842c839b50fc24c419782c610ca05aca8b14ca0a74488407780ee00141a28057016a20842029179009219ba052c34508c60c4a03bc005068a118c03b83d0810b2a04a3e8ad680ef21c4002834500ae102c2029179082619ba02bc00500ee509c02b407d8c12)))) (q (q (ReplayFast.packedGroup 6 0x2f646038b9d08ee096c7cf83b9008e209caa8918f0d9e1d8a0cdd2d30cf20ad207ac11b004200fc00780f5029a069c426819a834f119c1fe82da83371e3c92784950646189c0f7959f07b2094207ac84d2142014c308809d17c654844438627092a1e3c6e791ab081203d41a7913c82ab221c209411b807e003c31384950236101cafb91d326e60d2c1ed8243015230141658cb127bd046e01f800f0042046c8dd80e50141046e4268be30c4e1254234919f0335028655d88cf19d101ae70e9078801f00fc18e811b001e01ac8dd80f925de0014230837b034e0d5c1fc8591014205541b541a7801e12549db92ef000a4dcc1df92ef034a12549db91bb0c4e1d740f781510ba244341fd8b13212212c4123406ba37603e424a93b70c4e45a4977800508c21d74a159097042a419c2e8910d13ca0724b43937305ee0be487b8b12801f003c230806b032b12540fb400f86f616e48dd80f9092a4edc313916925de001417284610eba07bc0be800f07f20eb42c8858d032a0ecc2ed92451056073493f82812c963e4c837884f2161003e97791bb0c4e12543ae841f034a0efc304800f0ba2069c1fd84b109a101ae1bd96130b26221c8c787c70c4e1d740f7841724660564538806b15a5105e569837b159220b4538436b8c2244345fa862d110e2bb4a198b7a84f717fc156862f0d9e221c1b587be839b1564919411b807e0c740e68a5d15a6137cb0981ef0c4e46ec97780f904f612548b4846114e2105c02f81a50236164c25594e8882f1d740f794fb08322a620e6c03f063a46ec26f80e5039a105c59388cf15dd073601f831d09be073460391bb01ca12e64678d0e839b07bc01f8627063a46ec97780f904f6125426f916908c217fc0e6805f034a046c2dc8593095653a41c5427b88c21d741ab83f905d645fc0508b01018256141a5839d0c7e090c3938155271107363ae81ef29f60734aaa827b19f507360f7875d29f607341c540b988c202e425c44df892a11840fbc75d03ed133e0ac823688331064538441d848a50ea035d50923720314035441988b62b240a095ba882f2c94aaa8aec873f13ec5d1438b89f62eaa18fc4fb18fd0c7645980050f1e10aa12ec5b916a9034e6e185b71b6d00fe01f802104ba2aec6e880d308fe0c74002831f0e66190c294431f8c02543a18ec0d30c2652a467440d384ba034a17ec5b317e5097624395d281a74e5c5f1403f807e0084069825d17c624242ff85fd285636f212ec0d31ba108c60c08a5083f31b5437e40d381a62bb42438524820f121c1fc86c7295d034e08381ef0f0a034c0bac61302ea017c29d88f3035b112c5f941758b720e2c488412594e604760c08a66820f121c2928c0881d718349ae82310409034e24391790d9202e639b834a811f12c483c4073a31e1f1c22f95090ad21da406281230d9e376a02ed4231685015e28e85570a6620cc3d2403f804217d4312866d0cf601740299523110e1f1c01f8ad7073e298201fc6012a46221c3e3918f0cb222148c288910c2207a401f8b5912622dfc5b58b2908be54242b487670ed214c471e80c50076031c09181290e261c6c38a86cf0da221acace880f0a0e2d3418f85510abe097404780eb02ea137c039403faa4622241fb888b0f52221c43487c7110a21b440c86110c0207a402b8a491bf614c409681f92b760bf42a6803f018e106420b841d0f4a02e418e80e5020e06b205cc66b0a621b943718811101e22a4424889f0aa21b5c26787050e02161435a969080af548c44387c703ea54d433386531b7e0d14202805680bb17d433d860100a6548c4428887111646143e3918f10ba196402e8a6116fe2ca422f95090ad21d9c3b480c502461c4c36782372b3a2d842668051063d017630085f50cf6014ca9188870f8e463c32c888b10ba1f14308862503d207bc705875908be54242b487670ed2031401d8123024a1c4c36786d1046e21c426684d709aa385c9198151023a14bc3d280b91022141c3dc80d30cfa5674305805d0abe285402889868cfb269c67a855f01d60bc232cc1810cb119ee029866f8b7216dc5b045f583de112c1364549a90a52d2136c00503ea19b4136854919fe09ec594454983ea0014336826d0a9255545304549aaaa2b340c091db0a9109b65bf85f504da37ea336c6011211199e22f86012a46221c8c787670e261f1c2b4812311120fdc4168dbf159a32bc43581c51b45198e2dc85b316d519663088ad716fe16e4a5644538b6635ca0a0d1db030104769b78141023a230a16dc3ad2711030e16d80c28043008468c8021092e07bc6a885ff08a6196424a83230f1e493c36f86f123221b54663800508ce0dec29f8611248e18bc23788871122348c8c78845075a252c250871307be572232cc0211aa2114c2ff8e671aa5008601086591555197e2ff8601179d1966010865906f611c49238d848cb3008432c849725921a04421883907922cfc1718d6c8cb3008424b92c90d0220f43e38cd11b0a555c5e6456399f616f46794375808e4aca0cdc3230f1e54042b1402186ea00840cd809d000a15741bd861108e22694569437580422b4c238837506f6195e30884532c2641fa1bacad308e2584cb0a8a988337125c45940218042066c24b809d1165066e0cd837b06ea1936238924686eb18442388617180d066e23880210336) (ReplayFast.packedGroup 6 0x50ac0da41c58c2217f42d9924d00420c020dacb69036e2c820cbcb1f2cba2d5a0b3c121285611f4a8b9189110a20ec28984130bfe519c05a8cfc8243048457c8af5160a058623881b682430474a158280823b164c4438891231e21148a28c230302316205cc47d294a545a009c053042a0b340099397017201345fa849123a212443908ad4817306ac10a875d060a2fd408e812102c202e43ae830517ea12448e84161800a18540b08e2915320714562412189222b4a08ecbf5092229c205cc47d22a623f417b4013859a090c10a800f002502762fe8df6802702e418c80b9002617fc2fe81210c89004e05c826d0c3a001423e8615092251a4a69862d05e622144438163230a463c4388085023a07b430691ef013a1af40a3801309d65272090cf891bf5004e0098a6081731224002846101720484a1581670bfe112c21f8229032e06d2114c49128ad06d62ff861522a618b4443918f286604720b3c1210912001405c844b02ce065e2588e9882cf112c21f942b0912001423084b3069610740b380b70e9206d4375822882cf56840b38c0728ae03b425c4121800a04842ff847d0c2a075c8a982f30c5a058c4438433231e060417c4121824211f45fa81d702ce065c1794121800a47bc09080c503ae059c732864485f32944b178a9482cf11f48a982f302ce297a166c215001e0b3417c425584aa07921b1d5dd29590b361b19397009a0b344844363800a4e5c1b18a83185e2e5430094b50f8e221c14a4363a72e00143ae836318ee0c1453f8c2b2aaa08321b1d397000a0c74194c4fb18550c765408c2d0a922e4a17cc00f05f10c663c2804885f71c8463c42f9800a30ac63b849909f50bde22f861529a60bcc31691f303ed058622f816085eb37e42de8de684531c8c11442eb8bfe18045c942dba49a088426442cd8c0217f45c542cb970206045c942b595b22bd443e8b04850317fc2fe8c66849319249ef40298dce00a2033c60108fa185417994d30c5a019c0778887231e21f4194424380a600144594215807634620e2c5bd142500ee0e2803b1aa2003c61b840708c2085469f9545177a0894663837b0c2a17fc121862e844b1854b2e4215880e11842ff822506f608545de85b30c2a372c121c885110e4624a19955d06ae348a10ac37b042a072469142258c2a5974663421d8c2a52a210ad1af0bd605140f6840708c2120c1ab89b105f64e2201dcd51001e00ea0fbc0670aca07ea01dcc37132634c2008c03b0021073630085fd176d07160e28d18839305cc22341c5801e0c7423081c5186e35445de86152cba17fc3178cc7110a221c1bd91890f8e463caae85692346348c09187130fc1071661b8b351aa21854b2e85ff0c5e331c442888706f6556c1e1918910d2146469f81232aba354c2a7858b1a45069e0f6844a824307b43ae82eb016e4e0c8f740c18bfe17f46a0409d81ca0bac27283d30e861684a4d92a90d9628a2010c5ff1299003e010800f013a346469880c12a82041eb3580f48183121caa08053080e57dc060805b272e2ef49b98611154618048dd80e50c4e390c0458247191103068dd80e5272e2ef466388cf154502760078d19013a003c060402397822e7c0118bbe81832cd40608121034e041c8bc837b034e118431888871aa62ef429b8d2306ae0fe4a198d50820f041c55141a78b72351a083c121020e07220bec1c51779041e08380f482432a8c0f781cd000a05f409086131aa505f623080eb1779030659a846103ee017c2dc807f018235442ff8593110e22243e3918f07ee2ef441683dd2a1215a48dc91a3018a048c36787132b3a133c0be40c19546017c2dc86111aa217fc0d38593105a52b444380c1198107de0f7800501d6073455181c9839235420e6c44b0d15072631888870f8e069c0e2d4b5198d069e27d8b9e82fb2a8468e81c5190903d607a8d46820f041c0be4121a95a331a07ac7510002354c39c8d22813b003c0108d30801f003c55580f5013a003c01081210b9e0dec3088d6300b646ec0728bcd0c02390c64980971ad904860078d87001e03d41bd809d000a59ac08dc75100021ce46ad40f581ea003c55540f5801e046c07a91bb01ca2f344678cd082370274007811b2a82069c09041758e1e0d8a090c05302ea04820d3c09d0f0a121c2a541758c2252a4668412197422f440fc8bce81831f1c8c79509034e46e204ec00f167e0304007809d22f236141bd8175110e463c3e38611179a0484a8491b9018a1b3c2678d7282eb164c71585ff179d03060078aab001e2cfc07a800f013a1d740f781c900be18442dc81750181072666894fb1b0a142427d419588ca06520bac6110bfe164c44387c7231e05d4aab882d2a1246e466581a7818a066e36784ce82eb59745d0409d801e02748bc8d870cbe242208dc00f0042358a04ec00f03de03d4555809d19aa3624aaa8bd0813b0274336817481eb003c010807f1ac503065e794ad19a5007e951801f04390106166804124c1027652a8b1b16825554570407f8c4a1194440807f2ce100fe8dd8627092a5614060916f2b05003e007803f109a046c07a849500a6184497781632376474cafb9373080e02749db84670c4e07bc1ed82250492583c17a83950e260c640cd87251a8a0944ac187330492069c1428cbb08be3b3c36782b4834f119c124839506a6)) (q (ReplayFast.packedGroup 6 0x91e3aa8304802f012400b84072a4e1e24ac3422f843e0bac250883d042f1f1ca93830882932e443008091972229fc62b80899bb230aa037cd8d1b2a17f42949510802f02443c2806f0092005c0f38145029246840f2809121a63e748568089042e0a5c17d406f843e012400b81e7028a024403742178916064c2cc82c880df10e4037829483534dec8d385b32cc6367a09cc35728c2020c09c40918092005c0f3814923420794249952708c2024437b9313042e487c19e843d05be061cacf91f72b850246024835728c21d7404181390e0e4c4a037c8870f8e0a2a00bc06f0b62087c02481a9029a172c0ee80530d82005c04841a98352118424284b70f0a01248e9806f045e173430f81b3048e4c2c360832103224b140ee881b070908be0d48461090a12dc3c2806f0b62087c024809100a61bdc989859b0b2e085ca4d41a980de16c410f878f23fa06a2048c611087218b444288872312463c180955d193101be024835728c2122c148846123a6176c25b8e950f0a020c1a4813903ba38fc9c489b5275608bc3919463033e01bc652964b243e48942f98090845f0d5c23089b509161c1c80d923926ce193c26083270be608ba148c78f2b0d0a2e18f8c7e835301243c48f9d215a0f9c0d481dd02c60a44145829721160bee17d90da852310e4179848108f2326a0d4c615009205340a4814517ea18b4448884503520a5c14890db277241da0d4cc9f12a631fa041c1f30a8d005e962964b010606a49858017277d07460e892ee863f2e74a5a8a8c86273684a118dfa8593014c9bd90a105fa16cc23a8601271a45d467d4167956e52a466f404980920d9404c81670eaa0b248da878f1d910b26090804906f60b241b2809923fa1e3c0b3c04906f604841b280990626140420283b5059104860248365013204843ae842306ca02640909527009204841b2856f01310486024846706ca026416c81670f0a509c090837b000a1d5418f8ec9037904861b2809902ce01243c2942708ce0b641bd87551d9206f4090432595fe16dc57d41178cc6045a05dc1eb0c5a22148c4888709025114885814f0fbe138c36286910e6a16042ab87a5017620ca18cc5ff0bfa2da2184cb951506526461742a78896014a129c5c31bc907165fe955d17b506ce37987450ae10126024836501320c942498319285606cc2d881c50a6a187c08e82a70f1e38d41298d45061212c405994c886130d9404c8325063250ac0d981c50f1e38d419841c580a61574aed86110b7252a457641b38f1e06cc192831902ce0d9404c84611c6a071425883590612188c37b9313107e0f4c26381012b4d0c2624986230dee4c4ca80959f1a8a1b742ea90cc838b0c941b280991c6a06cc8bf81c50dee4c4ca80959f2cc21b7486641c58baa06ce1b28099064a0c64a15878f1c6a0cd418484b103663abc22541b38c3e124c05986c108961bdc98984431d3a384cb0583b11dae039473b81b303890cd61b280991c6a0c9418c8331a516124c22586f72626110c72d8334864b1e14024c319009210aa18fc1a3141a0b2218cc36501320c648fe81d7064a0d9404c831f06861e3a18fc32506a212c42eb80b30d82428c7c990c9052e0c7c65d4309816e0c9c184432583ae175c84843198bae075c3c290d284eb0c9413a843a860330740c08c0c85ff53f444342fb810615da17ccb1d28462ca202ec05d16b10b361cf8bda859315e43a880010b5e2df2126c43d083a1112044c24d2772022215ac45b0c0207ea14cc43d06b6067c19a41c5838a2b6a136d5092b6a2a6a121c331147656ba118c46105fd071652788cf161105c61e68ad482cf0d9410f8098823b14d41c14099823a090c04c83f90906059a0a9c5ff0c022bba04cc2150026047404c8243001e0fe41ab84610c2208a444288872312054c0e2847d04625824107957105ca23bc52f8a4b02e20d1a0e2cb0528662b620a9c22907f211840f681c51f8a054c1649389047a2c0c118c885110e46248c796090462297a0e2c1c5110a4624581960914b9090e04c8013001e2c0c5a4955d23122214114c6110c5e17fc5bd41c5882618442bc910d0c5a17fc5b441b58172319a04cc013023a0854007809882d71d7431185f88173060461240998b7202e404c416788c25892090cc4b0a6e31e204cc12118ee17fc2c9888b10ba221c8c787c70b72059caad8b91237215a4a8491a30d9e048c0628713046e56742668c1b0132317a0b3c5ff0b26221c8c781811855048609085b918ca17f417d412188c231dc2ff8593110e21a48c7818102420d5c1fc943318562e441e1829902461c4c2a78c64824315e42e885b9034604840b38c4702d6413a0b3c82d172104862ff8593110e463c0c09179185504760098215001e04740908b551606264c5bd4121824245e423685b90c220bac2c98891108a11c48f38221172504862dc917902f2144c2c98c591712221c445882d08be1f1c8c7885d18a607ec0fe87690ece048c06286cf0e26567411b8c13099a314404cc0990d6a141208ec0130c2208540078121023a059c2389287093e20ec41e9189231e0ad40f58e3b2ae2083c2389287093e210c41c8413107a1f1c52f87590bfe585427181f715b9059e3088196823b048408e85ff0c020bac0bc8bad08fa5164ac7411d8a260472090c167024211f43088197038a) (q (ReplayFast.packedGroup 6 0x2242041c40908d20d5c3e0808328c2336c01741258042047610f80171c6a315a07ec615110a221c8c4918f2aba0244158965d1b25029e9dd814508d23fbc306820701ae051c0c380a681970d5c38383608043008400b8e352a4d008601080cb05ea087c00b8053056206a2065c0210b620124019814508d24eec00b84090c1a081c0a38191014f029c0f14021809200cc010878500e6032cb0e80c881971854a33862d110e463c0c08dce812306046e940218f0a01cc67480211a1d021ea548aba80b3125ca9340338066016454c4033843e0164019808714fa060446e88390c5629ea043c03300b2087c5404033810e2fd430a862d110e463c02c81250122021c5fa86150c5a224442288870f8e22148c4805906220124ada954301a22b2c489812912a62af4230840700122b5c019832d0521032630a862d112221144a94091810e2fd430a89f4810f01648e840738462005a02cc0590ac6083410e821f18ee30acaaa8b9080b32fd400b8073090a0d0c04386150c5a221444387c7012252b402c8171027a0ac422e833917b1016630a94ad17ea18b4442918906861214230804908120cb427d82cd038a11e49dd805881232eac5fa80870c2a18b4443918f0f8e22148c48073090a118402480170812024402993bb1a1e117ca1995090ad2468c3b4843d06b6031409187130d9e30141cd86ef04ee091404f4059a9a6039437b8059284a52ec21e81348123005c2308049081255740488d1105623372048c615065a3372039cbf5012218543168891108a01cc4a982168123087c04886130192032ca938b948197549c1b140c9aa4e30ba048c11d185500263ef8009029d01f617e8bfa80f301f468140739756273c6744017802e50ac0394017802e2b4c0248073029a01e401980171576101c2d895df0e26087c0488a7f0c2a584c0654091802e2a62039c01723a200ca00bc09128560124048814d006616c403c801700e6185406484072bbe1c4c07e94a9180d03f62ff80cba4065732064c61500f759746e74017809202440a680330b6201e400b80cb19d21184203807b2bbe03f4389843f054e2eac6878cdd049e468a057c5ff0c022eb2048c049272e00cc0488df70b7a3792048c03300e608942b1407d8b6633ea03dc049002e21c409c4073843e31dc6158b91028252d2037c8df030100ce03d806f00f2005c10f8365009206acb0980910a82053403e86150c5a221c3e3807308c2101c07e8357015e244c54d8a73156e09b415a84790192034417994d302da00cc3e540af86ca01240a68461080e03f41ab96130c2a18b4443918f0a8206ac0c0961314ce2a5447a847905ed01ceb0986150c5a221c8c7854106ca01240d58a6b157a23e48d182f70e2611e403983fd156101f6024814d2c262a045318a7908c2101c07e844100fa221ca91822e80fb463c039871300f90246037961300f2005c18880491576118420380910c2a29c4316888711221f1c13680af12262a6c56582b501a204a409180fd06ae0a4655b847905e60024a6940af94e2584c3e3826d231e07ac3ac845f286646e41a9835715320ba441b84791569024610f8a7f00df01bca15806f00f2005c10f8091010e18540578d0f295a301a117c30500a502be30a8049029a118420380fd06ae17fc3168885110e46248c780af295a573438995df0b96014caae839e815f18542ff862d110e22148c48049029a118420380fd06ae02bc23c955d05e6076e02981632cd102be8c78ba3015e468a08ed4ad1721032e10f8c2a815f1c4c039409182f2024430a822f023a18543168887231e15041b28049035626545d282f7234611e43898fa307fa01ca048cc5909f6308a037c079002e032c048806f1b9d0246024814501160242037c0af0c2a17fc3168887231e22148c48049002e032c14880792a4e1e2467495cd0e2601bc9dd82c903b6434a164c291028a11a407e91e1085e10d4025810106a25782037c0532aba01ba148c14508d20d5c1fe80fc819702bc30a8bf50c5a221c3e380cb027904e6203846106ae04e407e422f97ca52b467540cb815e185403c8017042e13ec1178049080e118430a8bf50c5a221c06594331755032e5fa847929a6039c179816d0eb218543168887231e1f1c0f5831106a62eac4cd845f2a1246e436887af01960a2e25d82d6845f1214024840708c218545fa862d110e463c442822f295a57343898bd906ae21ac1cb8003027108be0248cdd06ae250407e8d110eba04e210bcce9023b52b45f140af80f2005c04580870092051410f8c5701235a1c0628634810f087c18e821f065101f68d195cd170101e603c807ba72e012203cc497002e012410b85b1012208bc239828b23a2053429a811d0c1201f49e280af0322177403d807903c2187c4f88789151a4c84043428b80a6195c569422f8122087c53f4091842e125c3aa80490122273c0a4c14900a60c1410641498b6e2faa048c217092e087c02482eb0292125c5c88c2b0122186c1f3834918f105262d88049234e053463b8149172230ac1ef96030e26577a10bd287042e584c95f8497043e2a044ee95271505085e24b875500920a2c02982170c2a11cc18283a4842f085c3098497043e0a2c0298049045e0f9c1a48b9506c630ba145d2870c22085cad592be842f125c10f82eb05b618b423a8217110d) (ReplayFast.packedGroup 6 0x15cc0f39209008e1efa020c0a9005207bc313807307b256e4a7c84950eba0044afb860902d60cbc01f8449095a12bc1ed814b26e646ec07c954100a6184497785b103a2149cac1959f014647743d380411f72222421c8628815301cc0f7844b00e600a431381ef07b21254191878f249e1bc48b686b681471ccc3048163031606fc2c4959f09ae14bc9588574805300a4051954100a5028e039802900a6172c29a818d01e6004410d80f9014652e40ef81e1097e02a4206405981de2f62014c3c901fa18442bc80290c02087cb358059121203d2014c0fd0c2200a407e86110c4a087c8cf800f17ba2e8c5e98bb108aa0fd2014c4870c4a087cb35919317ba2e8c5d880e5005103f607e81e90c4a087c00784572cea121c8c980e5026a0dc44678d10826b0d543088ad51546194454c41258b6e2b1207ec21f18122eac60381f9177902be0088bcc814f16dc50940a1a84636c2039c3c900e6028405395411b75029e0398ac900a62fcc67d86112951028610f8073159233ec5f9860122ee34fa03ed5e51b3d01ce03e80732a8246ec07280a70142029c228821f001e5154b4787c7107a1a046a840a780e655045f180732a8201f410f800f14e202f405784a1107a1f1c8c7945b027901ce10f800f00fa1254313919300a603942098887231e516c039407d80fa03f430080a72a82087c09281350c2618e4a548ce2826b04d46df40a781fa01f405381390c260504a548cf6828359ac0a0837119b10506a5a87dd230a508c6cf41399bde33fc308937b2959029e10f800f01fa07a403e8aa1159e029c54b413599fe45dc6a1412580fa2b2207ecbf300fb17f403e812501fa184c0108129a94e515207ec01101fa1f1c443841300a655046e8412580fa17f410f800f28aa1f1c44394c7001e51543e3883d08a21a046a940fda8aa2abca988cd480fb59ac07e807d2a822f8a03ec5fd1812184c03e862d110a4614029811da8462f6207ec625233e087c00780fd0bc2178c3098baf17ba126c5e040fd843e003c07e844d078103f62388475178103c6201949081df508c8bd85e6815f0f845ec40a7acd62b34559829b0be102460c08dc481071ce45ec4079910a221c8c2918f05f2508c0c08b4a80cb11740324073980e12e45694021843e003a00bc1f10a7205aa009cdd32cc6364a008c01106ca005c009800f004200ee1818c7680430d940398011804256ac008402180425464024401186ca005c009801100f200ec024802103560244057845d0c22020c05340af8b6e3792053ca711c762f8a048c365002e004c00885b719e5004602480212a3256ac01080492a320d9400b80130c2218b44488845110e1f1c01d847d05e605bc44294d301e203bc03c80210a8201240d580a7016a2f8c7d580912a8656d45008010814f11f41b2804903562eac7d5809103f607f44d0801080f300841b28049002e004c01d95452b5606ac03c8083180e136c538408388fa150430880af08b62b4c053887c80f356ac2488a9880b3016466e402186ca012400b800f004201e49cb8b9080f30d9402480fd0042005c009808300f103f6b0e8bf4810715e49cb807c80f30d940248017007600848a9939714e100861b28017002618442bc800f0042469c07e8082804318041b28017002615e401d804908fa00841ab83fd00f202bc9c6952305e6221c44881630f8e2114aa180b502462aec230822a815f09f4b0440798c0215e403c91531531020e1b28073802e003c61540218c0211f40108073043a2ad2039c6010af205cc179821d2719008623e857900f2454c17981731529005e03980490042053410f8017015e04740418b90823b0474092805300e6087c6258c7708de491a057c12500a6087c03980af185504960108049023a125c123411d80e6047207ed4ad14fd02be30894a914fd029e46988dd231245cc1078091a3121d640f58211044e07da039c017009200840a680730106024405780fd014e014c8e485ff1b6255748c4883b12a503f60488615019718bc2ff8d0e815f0124aa2861500f6098c6754091910a2244422809112a6221404880490042005c0399545014e014ca9380fc814f029c0244091a3120124010814d002e01cc0418615012211cc05380532aba140c66f40a78812172c05340918092008403995450121020e23484090106000c9c44091aa4e02ba039c0732b564722039c891108a01cc2399287093d01ce443918f110a46240248017081218540658125056204a43c280730121049606588852312221c024801708121854010814d024a11e4aae81db041d04968c7812510fa059a092c18117b5032e44291890092005c204861501960ac40928129aa4e118419641258f0a01cc67640cb802e008402480af2a4e124c443918f110a462420484610686032c029955d19be2e8c8d1943323721c4c1ad86cf2c3e0b84122809f04de0a62065c3430eba05342e585350c3e032c9028e990a29032e204814d08c206cc06581252c3e0e64122835b033e1952092c7250e461bbc04f40cb849a1c8c21740af8f0a01cc6744059957252a45ee4033815e18ba010c21f00420a0409280490066051423480170812032c625846f00b230ac09491a71f42014a02cc21f006600840928017026a01646154135809210242d880a680b311bc09482812a56016463c41298836))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c8c487c710ba5574a848d23018a34ec28d840100b216dc26684d709aa01446448345061610f416e8a2b01620f5a033c14300ce027c26d8b90813f019c0a18065000a014c30885ff0c46118c244875d09b618bc15688870d9e1f1c8c784372a1215a48d180c502461c4c0928c41080e55441cc886b2b3a583c125835b2a66306c128809f0f061aac29695d50019049630885ff0c5e221c3e39509018a222c42e82ad0d9e02a4ad88c65046e317c26684d709aa16dc0288c1b068a102c74c8e172241019e0a18a7114fe019400280531216049403341439aa20194569800500a6050c0abcb931c524624442960517d9050e300849118ed01960a1800f0c4e00cc008806501d60ef42e8872b221a0a4c86740658066055c0328adf1632555452940658286003c0ab80330c4e07bc3ae806515ba5a3c5908159089648cc029861104f501960a1800f02ae00cc00885ab0eb2054c36a818105a2234c52e95bd2cba01942f186110dbe0de457485710e922b8a0abc0330286003c5938b3715de297c0f482d108aa233ca5494b501ca178430887dd264a2dc41bc819d1695050e01980fb02862cdc1128b18828700cc06a84db14b903ee0198b0281ab00cc5bd4047808e099203bc04914a9007607d8137070201dc00e80d481f716b40ab843508d607fc0c484a280ef18940a18137070203ec03b4147828e08120d4d2c1283a081a0cfcdb51a5e32fa0c6d49928aa33fa0c5c6010c2216cc4c0413d9b2604f46c6407380e62eca0c3cbc1131e2ec20c2c3ef08e20a720c1c3f515bd05f65c88513177905ee5c8876d181105d623a8b7b02be08a20b8c44d07e905be1fa8b3482db02640078af682bf115c44395751121032e30986010195054662b818318ed052e12d835507c611e4176414988ae0d9a023c807008d00fe312803e828b090ca3f41419ff6109209ec6030b29005e304801681d71194075413b842a345a090c1ab024102661b28098823f047c0ba40c381b2030a09ac33f02f5049e30083ba808f10f41b6402583e2009201fc1ef02a100ce019813519e500ce0198871008e04d41828d02806704ec6ff8885231204d401f8c2b110e1f1c02380332a8a049c311955d0c122a646878cdd2c12117cb26950902fa1b3c06286f70a360b841ce84d50375049e09d8dff110e1f1c44285b7007e04d461591892aba04ec30081e9006604d40088a9919a2266c6888cdd2c12115cafd80cd024e1d6c2408523029e10042418131018e0dfc370828a827704d401980472a8a2eaa09cc4b1212904d609a86152cba04d430a813929522b4a09cc139044a04d209cc033008e551460341358066011caa2803f172229fcaaa8c76825329d4a548b8281eb31e43098a7f29522e42053c611014d011e0238cfb01ea18542fe80470022343c2ce8cd081eb00fc6158047808e00fc07a8c6481e31b0414240af80223612023c03f0022011c03dcc5f1ada379422a8772808f01ec02385fd0b7a02bc30a91530bfa16f43148887231e00cc232801101e223546a888af1b4a1b0465d82350d6a41c2078c1811b0902be0088033008e00fc2de8c771882284c2ef88d902464dfa03dc03f002229fc5558615299623545694047807e004402385bd18be03c46b64047825217f427c80470c2a02bc46a807a825300fc0088a7108b629fc55585fd02660342089cb8514ee24bc62240fd84aa079a07ac6152cba37da078c5fd0c2a04a45f540d18c2a0bfc31640cb9a9e54a203dc61517ea301c4c08df68077184c0684033807633a401981ed0196112c01f803b00f603d430a80f081eb314c3158c5081e3519c31740cb80f600ec078407b910e463c442918900f600ec01f80cb2a4e060462c8e291a6503ceb2e8c5880f701ec01d8ce881e3034c318407b807e00eca4b807a81972aec01dc03b01e2185406584730022224442292c7093d03c601d80f2813b334c1d38cd4807700ec4c9803b0c2a03c42278e3b013a549c6a840f1807611cc0db8ad2813b00ec04e8473036d027601d803303da03c4225803b12a6210c41c803f013a0a52078c953107646244218839230a014c70580a30c6102a63ab84128077004401f8033015207b43c791fd069a00ec029844b0e56452c63b81810b06237c0ea8c30807700fc01d40a9815217fc63b40d188ea10a2054c26918f1021e6e98dbf2d1e359a039c21528aa34aa02cc185027500ce0198ce900b200cc0398615010d01ce01980a880b32f8c019c03300b200fc03989cf185501ce4e78601019e52648ba8dd90fc61f1c23783df0f8a221ca5486310c22043c2d88053011607940c98c4a80b300cc4e780d080670044023861508e601640398ba1089a127c4218839006501ce3ae8953108620e40a4863080b3011c008805917422ebc1448bac80b3011c4a9883b108646248c288390c66058c039878d0eaa562484e835118121cbc39980f100b2014c182823e80e720ec8c48633108620e48c2801117a218c439785b100e615fc1d7805281a300fc53f4009910a46243ef88870f8e180422d82b52b6a0344089918903d61d6c2408227001103ce01f8c2a815300fc62b40a387121f7a039c011178e16f45e24047807e2e42020c15f03e24d4a01fc029092a189c3ae807303de004430480a92bee56e40ac816b07b20f6c01f832f029653e422484ad0082) (ReplayFast.packedGroup 6 0xc6037821502b211c4007803102da00cc1bd924718ed00c6037821502b2003c018816102ce45e43c7837b05ca42741a7823d20ee088c0bc89cf09da055a0bcc61514e20b9c5694167955613b46c241618c2a00440198b1b1cd229520acc06f001e00c46e78c5700de085401884db157505562ff855b0c5d054e30b8b92828716fca9e40c78bfe0fbc06340fba42200ca06ac03314a20aa454b40bdacba338a00ec01d006502be8bc803281132d545f18dbb006651541bd87c702a901ee0198b1f295a2b92037c07b011201bc05780bd2b720aa406a81ed01f634fc8f3884310720b8c6eb40fb8c4e1d74a7f40bd815e01ec03782a908b217fc04480530b26221c448918f108a1da436780bd07de128205ec0311b7600c455d80530b7218340ac851b1b6e031404a8634815f01ec044806f055202bc06a83ef03560d9401880bd081e553a06ac1ed0062112c6dd40af80f601bc2ff80af07de014c063d5390b2502be2ff80311b86315c28995271a6101be0578c77018e00c46e7844d00f60fbc238849d108620e403740c7ab723542057c07b0062373c22686150afa0fac06a8e008113054c30f807b015e050c1f782a90bfe1d74002808903de53fc67d8bf31bb22b22044c153000a01ec0d58031015e050c1f782a90bfe0d9405e840f1d3a031c07d8bf3035e02220a9c07b02860fbc3108052828700c45f194650f8e221c1718db6815f01ec01880af2b56301c50d8e551c0211bc06ac0bd1b61031e01880bd0896103c74e407b80f645e406a80c700f60d94018837b15da2d544e78b0304524bbc3478887192e56c4aa741358c22098a06ac0d5024b00c4a9340d580f604d400e81350c4e07bc09280c700f6001402980a90c221d743268bbd01aa34fa09ac125018e01ec0028053056e11648eb4125818e00c403d800500a602a46dd8d31024a48445f141258062031c03d800500a62aec0548dbb0c221d7426d8c5703de189c06ac15904f648ca063c07b16f6001402980af018e03548d68d5081ab11343408843107258146f240c7815e113400280530c2231dc4e78c07018e17f49088df6818f11cc83f40af8062373a047d467242205e203dc0d5006601ec592808f2b722cd2047c03102c22d5203dc0d508b217fc019803116aa59e4581403180f600c48d6808f00f7031c008807b015e33441128c40824700cc0088b411636089457b407b80f6031e10f803080f701ec047c067006101ee04781ed00f61d74063805302460aa409294fb18c904963ae822529f633ea091c0c700a601ec0478c7703da1d740918db1038653ec6fb4123ace600c2063c0c7011e119403d80310c2216e43188885111246241fb81232cba30ac0b489d7079e33742cf8c7e8247031c03d85b90c6222241fb88852312023c63b807b0b721844232803102d2275c1e78db10b3e32ea07dc44b1591031e53f861515a6597454c408f80f606ac01880c700a64c4cb398733011e12644ae8b90811f185404783b702ce2f6a047d65d011e2eaa063c07b0062184450d85b90c622214443918910da463c165816925e6039431193130dee1ccc265852c80f701ec8bc80d50132185407d409f964e11941b281a906662c5204cc0330a1d01ee018806700f602645828ad9149a555457a409980f6185452e8b25044a52a4577407b806200cc033c2d90682118c244875d105e4c4c37b88fb122e04d443b8e99065501961bd8032806300c403281ef001e01fc03d82a900ce0dec02981ad011f51943e387e7110e237c171887d19e5019e0188065001e019c03d82a908b217fc03f8a1b0b26221c445918f0f8a1da43678bf30c12056428d842117d501ee018806500fe003c60394650f8e221c037c2530c61019e56980650c4e00c43ae800f03de0aa4033837b00a603ac03d94650fce01bc54c407ba9f629ba033c2a9143613a4538406580ca085401881ab013236142ff8aab09223102032c067000a014c30880310eba01ec22c83d1011e01940f683c301c2183476786cf018e027c63240c78bfe164c44483f70786048c2dc84db02d2070404a8d3a811f00140298a1b011e45e4531408f8bfe159a03dc00500a616e45698631110a462463b8e291aa1019e018806703da01ec04782a9018e089427d8c650b720a9a047c5ff03da2a8c53f82a90a260a9c564407b806206ac04c8ad318ee343c6a88615113a025403d40678062019c04780c72aaa08945c840c79856136c663408f953229c44cc818080cf2b4c63b95ab09223542032c5ff143605f2018c06522f20194002803100ce054c0298611001e2bb422b862f110e1f1c0fe9455018a2dec156819b16cd00c60338065003a019403391bb01ca5504029861100b600c46448aa31aa217fc72180971a7500c60338065001e57dc1ed80312376039497781632a82014c308937300b6049404785ff08b202a43178ecf110a221c44586cf104a463c3e287670216031426787c717e6367c0f480c70ad211dc16a408f80ce019400795f700b64dccadf8cbb1b6234bc12d808e824b550402995f70c4e07bc56980a915922a3455a83d91a5e096c04794f8813f188c727406780ce2cd4033809f024a136c581412580ce297204fcb7b00cf01948bc80650286019c5de8aa3000a014c30885ff042a02a422c8463091230dc69f86090c5e593444288871116)) (q (ReplayFast.packedGroup 6 0x1ac1a181a9198a2c52035c4652c92027a031c21f0245003e462800f093d010e10f8af68053087c0004023815e04a200fc371189500760e48d94803300c46c3400f889a2c6a000c063000207bc00c8613003a007c03580430896003c1bd8bb92952330a007c0630c4a0064309801d0062007c014806b0086121c000800f03de286c2dc81870c62222c3e28023177e116476786cf10e22ed491982b305e2031407287bf0432030c2e240438002018c00781cd0c5e221c3e3946500022ef2014c01f003a00640008063001e07bc014844b0086286c2dc83d51765010e6968bb908ea03e2014c01f00e6006200fc031003a006403186250002003c1b281ef00fe007c2258053131e16e43c58029069a3c0c89e8dcd0aaa154c89a903d2296010c1b98377109244a487e91990eca0a8415d82b9222245049b18fc28053018c03f81ef0896014c000800f0406346c0638d24803f007c031801d00fe006401480530c26000404188f305c634d2041c00100c6003c445888911221f141fb88450c7634ac694812f038e0bc41f280e521f2346a014c063003a01fc0d580190c26000400785b9018205e423a81d8803f018c00e807f0032184c000800f03de2a7c31d8843107223cc550844b2a2a2b3a00ec001166a018c04180010032184c00e801f005200140188106805300c40148b1929522b7a00fc063090e1894000800f14a6007c019805b2cd62a148008a9d07c60412041c019003a018c000800f010618e45df85ff0135020e0008d3080e700040e6861300c6003c31788870f8e026c039406b80022a8a00fc00100ca294a00ec01900c601fc0008063003a2cac1d38b3680330494000c00100c607bc00c844b284201aa00cc063010601fc00f801917ea531a041c063000207bc00c8083089602d6a8a8052810700040d5801f00c6003c035861302e2461a035c631003314ec00f4001803e19b400c8aed00d600cc03195410032007cb35837b00621d44000866d0105023e577945516d101ae035808f00c6003c00f8613089a006423f86170305023e00c806b003e19b4572406b80c6007c309800f02e2007c019808f12110066031806b01d6014c2328487001e007400c8b7b01522d9a035c063003e184c00781ef00d6014c2258171003a2d442fe890880d7018c00e801f0c26003c035844d02dd01ae00e8911169e05b4475401f80c6003c035801f055200c40f780b500a6112c6fc40b5806201ac03180b5090e036c0ab800f003e17fc50d859311161f145f786252ad20bc206dc06300fe02d605a8063001e007c018806b03de112c02986110b7206146e840b580c6003c00f806b0552062200fc06300d602d400f807f0062003c0f7844b1c0600c450d8c08803f01ac05a8063001e0d940d5801f01b6221c018819c81b700c41b280da81f7036c443401f890e183423291ef26ba220400f40f98c02395205ac0b500c607bc153806b00c6003c01885b907aa374a05ac06b00c6003c0188dd31bf60fbc0a1406b825201ac018878500c600cc02d8031197a118c2439415270212dc6d9827904b63872035c03306f601ac32680e880d700c405a8b7d006200cc1bd861100d611c430b8c0a80d700cc031819b00b659ac0188cbf00c6003c13c8db5033e096c03540b5816a03ec09440b580c6003c07c8031015e2dac054945b16e6237c075884516b202d48bc8b2881f303e407d803116fd03e6031800f00620f2407c844d0d02210c41c819d8bca18c207cc6250062066c2439671200203e45bf81bf0b5a00ca0cdc0311ba506260188df8830300c4604417d889600c41718dde82db20e4b02416780622c1c62294650f8e221c1718c6082c3169cab3414795f2286c61d412980622df2074c0311ba1021601886010bfa2fda031c0850c26051c1bd806301d205840948c1e82c300c4484860101ea2e02074c14702ce03a20a3c063010a051c61b8579122223ac41c86310b720c920a3c08501d2018c07d8c3705d62422074c06301d20dec0428c37006624444758839236618c2042c063010903a603180850502242410a8c39015230c2042c03118f1018e0b0808500c600c4074837b00a6051c0b6860102f905b630a80310c5e221c3e3816d02fb069c01141478066185401880c10c5e221c3e3816d0046185410a84810182174c0bc84650c1a1f6c36f867f01ca187419d88710d7a051a0bcc215165634cc1548d2a82db00cc10a946529522c62074c16d02c2018c49e8085166a12043ad82150c2a07ac07d8bbd0c0234ec317950f0cfe1f6c2db8885110e03a407386e105e605e42c0850710c105b60b08063127a12043ad8085042a18540f580c10c5e543c33f87db110a221c07480e70dc246243ef858110c2141c0bc816d015e2cbc0548b3682f31f1c22b95fb09c615820b6c215177e02a45db4161824a02160318f89010905661c88052810b018c7149189110a124426d86010bfa18c4042837b006605640b0816783da0a9a0b0c03115e20b8c5f7415980621792042c631006216e40428b7f006203ec604408580622dac0578bf680c72a8c0ab8063159e2424b0981a70c89018e0ab80630062021437388eb128620e40b4841314be2b2c01992112c2624220abc03115a904960188d5280df1bdc249921480630494037800f0062048462080310242056403781670429) (q (ReplayFast.packedGroup 6 0x54202fc03b001e00ac02a8475045900ee011807300760dec029805f2972273c0b3403b806200ea039c02300ca1844035c0311ba205547054063806246244eb8bab17f6138407a405794b2179c52b4055801e2f8a01dca1b16f9008e00781808033003c000803117ea008c00c86130c5a22144438891230a1f1c422803b08ae018ca3280cd28aa508c0628b45062600cc4f595b10d9e12f43538d8c8077003c00c8bf3001e020a00cc02300d6006402a948500ad0066035803100ca01cc00c80868047003c5fa80010046184c316888711221f1c422808508ae519406695fb28aa031401d808f0d3627acad895570d9e12f459086a70ad500ee0078bf50046184c31688870f8e0214a2a8457000200cc00d808908ea00eca22815f07da1b7cae88cac8113003c5fa80230c2618b444387c7010a51940444085801e2fcc00780230107388c603407983de122c16c84630d4e112406f80d906ba03dc1e2802e8047003c018806b0046019407d9522804701ac000805500a6018c02b86150fce237c03c8a35004501e6018863716fd01ce0358001006200cc032834108c6062ca9184c51bf501ae007803117ee302c15480a900ca2bc2031c37b00ca003c300862d110e1f1ca3295fb28aa1a6ca568b2080c3003c5764019889a003c0428611003211bc33040558062286c02a405f801e00c45f38abf19da52b40008031043e525a02bc37b00ca003c042803128ca0634530405583162daa00dc00112ca00ca00cc00f00622f740c58da2801f00a400d800f024200c400c805522f2015c030809c80af01ac00c85ff0036003c090803103da2abc53b8519054d015600c801b001e048402a8057001e048400d801900aa184cb2e91791841015e2ff801b001e048428c837b00a6015c30985ff0c5e018c4424057844a332202ac031188a08948bc8cd48033015c00c81ed054e015400740578036003c090805722f2310c6ba805f19a501ae0078121003645e453b8aa91526017e2fe85bf0191015e00c801b001e04846b28c431aea16fc49e806b1af501562dc8631001e048400d888523121db462040198036003c0908018804700c463d82a918d1006e00d81ed0896014c00785b907aa008a00dc0550046113400783ef0c1a07b4000801b0c2618ec4f0883d10861b7c8c7883911e6015c00281b52a5a040c27f949a80af003c00d80230c76210c41c80b48037008c007803100ae001400d8acd05522b5a00dc1ab00620f542df801b00c237ea02bc023001e0fbc0d58031022e54f202ac031001e008c1f7844d299a20ec8c2861500aa517439989e10dbe0004239915501ca0c3c0b1849702421e3424b805680ab003c02a8023089a0fbca668843107215f40f6817c80ab003c30a802307de1134a66883b230a11cc8aa80e5061e058c24b8121006200043c6805513c2517436f873300af06ac20a90ad2c56103a02ac023001e18541f7844d299a210c41c88f30311008e00780230b72014c0f6844b2435008e03c8459001e0aa42ff805f00aa008c30981ed000218b44f588870d9e463c26187670e3a1c5c039805301d6015c22580b880af184c3168885230a46243ad81eb0902053c3ef94792a6e089c07381650d221b1402b407380e60004007805500f2116401189eb0d9e130c309898f2cba3372039c07908b2008c000800f00aa27ac36784c30552184c2ff862d110a003c039851900c6014a039c0012cba33ec0398c2a80f3020c03c81ed0896008c0078053131e36c2048c3f120d5020e03c81ed0896000403c800f00aa01cc0118053127a31da03cc0792436003a03cc001043e31dc02a8023001e24f4029806b9252018e30e860d085a21c427586bd0949017e007805f0b72014c0f6844b001e017c0d5946880bf017c02a8023001e000403180eb00e6014c4c78ab480c7017c0f6844b00a629fc011893d001d017e02a802300022b4c22c89eb0d9e1b5426180d480ab373c011800f0552184c0f680550b720dec029844b017901566e784590046003c2ff8613024207b4000862d13d6221c367918f00aa018c035844b00bd01ae01186131b9e003c000812108b227ac36785ff0c5a0154031888510da263c28c806b03da21c408186252a5a569491983d902c614bc2c384dd0a5a068426a87bf01ba09646c580a719ad01ae0798c2280c7183423582d901c2272c186830b067e09fa02ac0230c26373c2ff862d110e21a422c89eb0d9e003c154812103560004b2e8ce306f611ac16c80e107860c344c7813d00aa000c24584e680bf024467240238046003c15481ab03da03a402f8459001e17fc3088593110e463c3b486cf2cba000401884c31a21017e02f837b01d6112c0188cff053e5972011c0311c15003e01180af00d6018c041807901de0dec0074079874e2d2a031c00122f2018c8bc80230c260264057802300d600043099179032e12143ad81ed164e2d2c22a847b06aa01e402980eb160a07ac22583190c5e22144188339085a0b3c1a193292cbd01e6011806b015e45e401880792c0a2d7a035c023015e01ac0419179001f02bc024802308ea003c4218839107646148c4861303da00042e983a70c620c6422580530146087c582408380920e9c5a0406b800245e4035806280e7119409f406b815e008c3099179032e11943068049000200c43c28099164e) (ReplayFast.packedGroup 6 0x12142bc81ed0f0a1834100935d026e129413a9461031e4ab49a58777008e01d40068049800232d2021c0011b5500ee0008d08803f000400f4033800231c200dc01b006300a4015c001000e2b42014c0011afd006e0008369003600440ca802380020e1a010c1eb08b21d641aa96812ac9006e0008c710012006c00880010c32116471d8d4a803f1e3c7be401d88fa03b430c94128037000463880011a9600040088177003655143c7401b80220024000847d01da18640f584590eb237246f88a2128b6122446988df23122064ab282131b56058c20083ab106e0b448bc8d08803300046a54013800237c2008c00115a1003e0008e068013000470240059b920006000821f0012001402480650036007c00780050022012400085c9003600240329663074e3642007c009000a004402480010b92003c03286110036004c6268c5908f6054a009c0050022012400085c9003600640048065006218e4009401b8002001400882d90092172423380310f163b2476681bc8033003c5c98009000a004402480010b92003c03280312cc61e2ca8f8bda801300640028011009200042e480650c2200c43c58ec91d9a46d40048c5b071a185a004c0050022012400085c9006200243c58ec91d9a46d400c85ff139e00140248065002200042e480310039006600485ff000a01240328611000200442e4800f00622e5428b8be68013008c0028049002200042e4803118f6273c6e94005800a0154014806300325554668400580560154014800500120dec00d8084800b00c400c800900ca00cc002846300020d0403080650c22002400080330682118c01485ff0032003c018805717a1002601485ff0eb2006400080090076184c035845f0042017c021837b003618b44f58887231e468c33280bb043e18e40a3403b801e00c400c800117a2359c4e7821f1889002601d806b005201cc22f80650c2200cc2ff87590012006400086391d9e18bc36786d3110a221c44591850f8e2174a11950900ba031402c82371abe133426b85b700a202ec64682a3187501ce014803b00d600640938aa480d700a400c800f074e2f0a01dc0650c2200640078001006200ec5e840298032000402a8601005200ac3098aad2952334ca89821f1885018e00c8aaa80c34e2c08d405f8c2652a2021c6391991008600c8077154a06bc0108a768053015400c80290c723592014c0311b1100260158613003201540048029155252a4665845306f500a600c85bf0b6601941bd807729522c6a004c0550032003c02f8043001200a4018815b022630f461085a3000a1742004c043001e017c0ad80550c0200ac309862d003214641bd8009295a332c2eb85a280130064000831100122a4a021c05f00aa180401586130032000403b94a90c722c6c59c95130085017e02a802b000200cc16c805f090a0d0406580010032087c620405f803200ac02a86010c2618b4442918500ca508c02e88870f8e003c00095e500be18e40e7405f8c26006424082211ac5017631c8d5480ab003c00c8bcc8077359c4e78617188a11bcaf28d5c805700c400c8d86803716dc2dc86010c26000431c8b4f015618ba00cc0190b62006c01586010076184c02a805303ae182429a816104a62dea02ac579207500ae007802a8037006c00c8001006601941a084630b6e01546f291d9110e04d202bd1d92acd015600780652b5618440198001006230243178463068222148c2942327162f6200dc01900621e2402b805500ba3b2400d82a70b7205d412e401b80360a9a02ec0650c2200cc002805500d6006431c80d280ab0154018800f2b56026c6044057803200c402b805d230e51a42f2910d0c360014253405d8032015c00080310066019400285b321424dec4e780ef00fa319202bc00f041900ae0158060807700c4ab1402b8b862faa00dc0310cdd006600d802b00be184c00c86010c5a221c3e394650076015c042808314b9015e30986010c5a22148c28a5f169652b4a11837b164d00ee30986010c5a221c3e39465112221144429185001e00c402b803b2b62267c03d805d06f500ee5ab8b4b07c2267a00cc05f0032006c0398613007617fc316837b110a00ac0078bd900c62bb2039c01b00be00ec2ff86130c5a22148c2802b001e508c571851900522e1a02fc01b005601e4011402b800200c40198c6300ca00aca918885230a017ca11888700e656c44cf8d9080e701940159523110a4614050805f806600040188c6300560194a918891108a00c46d985e71ba100ae0328611001e008c0158065001e0dc45ed402b8bfe18b444291850239006e015801b00e6017a042c00106f60d0423184c52a4501ce22b8601000201cc03c861313d618b436788870f8e519406680c514ba1a9c041d4ad164901e64ae812880e7180400080730c2618b444387c728ca2dea039c4570c0200c45bf8a1b0256014c0688a3518f5017e01d85ff0056006c01186130c5a003c576845913d61b3c4429189071600c4007800106f626f403c817a8077003c603401b803600ae01d861300e6017c04186010c2618b444387c728ca463c007875b005600045ab8a5900f627ac8d1837b0e3a02ec10f814680e700ec02f861300e6020e23a822080e7017c01d860100ca548c4438891108a463c00086130eb6003c0158dcf13d6468c38e80bb2bca)))) (q (q (ReplayFast.packedGroup 6 0x3b47c4804b2c0d004e8bc800f001a004c03380328027002c00680210056004c008404b87c602d2009c2830066010c00c80ed04b617bc07c400f80160034010802b22f2004402b800f0096016400c803300ca0024076968f01f20134009405985060162025c283009604ec02cc2d900dd012e06d848905060c4412d86232a6641e2007c011000612c41a080cb050600cc02180ed259d002e0068021005645e4200800f12ca016405b805300b6000c00482830d820044005804b0112031cb0487eb122e1f1c8c786232a1246e48d18091018a1b3cae0810480170a0c00590a4809700cc025806480b7004414180092a0600a400c803300ca58243f595b10016448a02cc4632716003c02b917900560034200877500060024008802900660194076968f0026260c02996090fd656c408d8ffe809756c4a0d400f8022118c9c5800300963e24007404b80660036b3580590682015c258802101ea0a0c13c84870c4e00341ed804b01e10166aa0848700420a0c02b8463271612cc0288627237610440a280f28043016c0108059010a45e403e801101363e2404f831b0131019e004800f06360192010c05b00ce008202cc06b00210086004917900ca008402d8059014a026a02cc0a12d1e45e400880210802016c07b848908c60164029801900920d1423e80ed0162582202cc0210802016c015801108c6187c4c1805900e61cac04180cd020a09c4139834501da191c45a901881430084200917900b603dc244802b0022118c04480c7014202e409d80ed068a11f405895712b16014c307898300b202dc039947b0e56041413886eb145210f480c92a101fd02c6303845f0eb21fac3e3918f0fca07f43b48241018a1b3c18582cf05ba02c418b4021a2f2016c244802b0022118c024840b068a03440298043005203dc032800900660064076955d08f218640b980210fd61fb4b1682d3231e20a409882d5234503463ae810301ba036c06c968f060a0342081c75d0022040c04480c7017204ec076847908be0c1439581051dfa468c892901911a63e148c4839304160b3c1d4844917c24522081c75d00ca0024b4783050025016e02d804881f3010c00c80330052052c02940f5aa820142079c4890962045a039c1930e860d7c971807281df00c401940eb835607d409583ca81bf066430540c38c82192a053c0a70185033e36a803a817b00a405583f1009102ee0ad872b000240ca053c6d50171021e34a9350806300c403f801e806352e400480310176004401580cf03de087c06f80f9089602f4069808701a20004aaa80a701d60d1425884d91a5e020a06fd68f015e0df406e40bd81de037c06640bb8056033c0f7821f297203cc04480c10276036c05d847107d224ac22580bc81e7033c05594b9043e0024032800501ea3862075c44b1f5103a609680bc819f2134aa081010021024624785a4807314d429e815c8007048c00c8011019e0d0401d8091000e002400180c10daa5554044954501d2236c3d4955f0205000e0488009007a000c11a906b07c603ac055954501e6328c01c40f381f212bc00d88810c1a014c9ae813704ea01640834091807a000c1a080070052027404840ebaaaa0192074c0b904be02f2067c1230091032e02183e30051027601d82350051023e019807f00c9000e001803d8962015a001c3410056004407c84af1b4a000ca0f803d27425074a0b8233013a1b5404780c30eca029c0a4871f171e04cc14b9042813b00ec01e93a1283a505c96080b901d21d9406780cb02663f7c7ee82971ed900f604e86d50131000e00880f9068200ac960946d095e50749d080eb00063694a0b803d1cbe01f201ecf97214e0a5c86a4003a8da3ad49d0941d282e000c04e80f3051a0774af88321007904969be882282470d0c00c41218d82002c758411d818602a6053968f015103ae09c811c81bf03ac06f837d027504768538f97037240c208dc48f0c46149c3c14117a0f23e2c84982871a8a19dc83440018002249a089c0010b69041e0008a20820b000415241038002099a080c0011015002e000800a81f700043da40f9800205da07bc0011019001e000800681eb0004ad440f380022c8a077c001166503ae0008d4c81d3000460140e78002171a06fc0011a4103760008bd681b700046ac40d9800236b206ac0011b5d034e0008b6481a300046ce40cd800234f2065c0011be503260008c48818f000461f40c38002333a060c001167902f60008d70817700046b040b98002360205ac0011b0502be0008aea815700045ba40a98002342a053c00119f1028e0008b1081430004648409f8002321a04ec00118f9026e0008c188133000465b408f80022ea2044c0011795021e0008bf0810b000465c4083800232aa03ec001173501ee0008c7280f3000463a40778002382203ac0011a1901ce395860480d748043de848900b600046a580011776003a032c0011801018e0f5828e80c300046c18e0928b637d202fc4930dee0404a5d405d80020a9427a40598326074a02bc0011ef901560008de0808f00041b4401b8056000400d8d7e807300046ce945b0daa0bba00dc001003e551439582a50036119445780391b4a011c01d801102ee012411a90fb0962363c8804039808e006c00f85790072019c028c0010b75011e00d801f08ca50544d888af0802) (ReplayFast.packedGroup 6 0x6c00180270095006e00d807d0091006e0728465000e00b4aa288af00ba015c3c284a900360052017c07f03da4dfc22582bc801b45fc213800c805b0134055400d804a45e40068465015900a60208002803747bc9bf888101ae0454951802f0322006a00ac01b0c3e4bbc00880070e5604148058f8523de129400a80810a1a0112012c00306222db200fc4af003e02ac008800703da4bbc9bf860d110205ac01c8004803f000c025834525de12c43ae8311095e12a4055801f02d2014c0e980b704e223dc252401f8022001c001804b01da11f41888ff504163e149c387ef232e019a00ac3a3002a1b02002c1a301f61754089904e80030094002801f0022000403f80652cd602ac00b848d0012555425a803b0d9e00fa012c01f000a004403f8065068a007600495550075001600f966b0056015c05e800509620072002c047003e01fcb3580ab2376001497783c70d390016008802b017a005c0148fb3024a40e2000c01100be59ac0008011000a0402000d66b005601fca5c81050ba200040a080aa803b004405980831f19005e0388064802b015c00880350cee19c400a80730045005600887850ce219cc00a86090046122400b9181020a01bc8a140178f0a004400a80230912183403286090bf617b401686230cea19cc31f863d05860d0c257806d074200c48dd80690a4e5614082853f0f0500560168785006a19dc33a86710ce618fc3c7851b018a00444388489004a15b42b980170a6a013c02980150246046400e8032802b013c244801118220464ab792b301c648ec00a8037003201060768032804b122428d862310e201640278025230230440204025809e004443882c302460d0c2578119004a00cc0768007009e04140ae80fd00a901661cd810500b20b0c0354059873641a48a1912518aa029a016c78f006a19dc33a86710ce6016428d802d03e617dc21f81ed08623ad41cb8073014e038c02788c1020a3c4c736836f1da501662fd85110c1a182403280730b9a00c4036802b00b2450c73180a9014d01b60088123006603b401590bf023900b63c2878f091221c401a86770cea19c4339863f02d6146c03680e108ca00b405f844900f2112c2eb8c1104ae0aac0bf407980361752016c489005901b633a86710a361e140b5878f006a19dc31e80732ade01e437b931306860fcc036837504d6044203cc6750ce2146c33b80350f0a1e3c039956f02d6188c03c87752486163c036852d0baa57dcb3b4079802219c43c2878f0cea146c06284890c461acc3c186df0a4e1bfc45888b70f8e1eac03c801900f600c4a5985d480f70194a84810b01da01ea03cc7850c461e3c24487830cea19c428d8677006a01cc9c1816b002221c403c84af0892001c08f40798f0a188c3c784890ce219dc01a80732ade231c3c186df018a004435986ff116e1eac163808b021d01ce1a2865c80b31e3c2eb8059020901be067800880ab406480f901d058601547ba406ba16a3e6402a90ce80d301a40378fcb00d63f3a037c07900aa455a034d15b22be01cc7e94037a02e404c0359014806b19dc16082c50cea00d4290803700de1e3c20585d504c2175a01bc03700d244da01ac01f07fe10142058677058219cc02b8785237621c484c81050c12021407d85d5034600d482f40859d324a5a002d527001202ac032860700220084002801908e23952038c12b004100fe31281ef060e5a14919803f0a72037c10c40018e5600040ad903e80df44d489d80731f8501b62c7959e80d33edc039912a80cf5a1c2ec815c80b3474c23084352a7e0e540a682488037006c0294045a16a430c03790d6806b00d401bc0710112148401b91a50a3e0cdc0228f73010e3ef2022c0550a3e1a84ab991a50a421b049ef82830d724cb4898865b202644bc896910920ba1b1418a806700da1dac0619132806f01c429080890d4241a4275851f008a015401b851f00aa13ac30e80590a420cdc9969013225e02148844037806e147c29086a104461b049ef8283055e1ae49969131066e442432d9013225e44b434a831500d21b1469f8803245a14ac38c823a808b1874046804525963ed2046cfbd1ee6187402c8337010f02147d34059811a0abc98492e0808b15e40228f7b00b2023c7df854310f63ef40438f72811f19cc1c791dd0e5a1c242d440599f7a3dcc04681cb066e3e9c18a8d3f00b22cd2022cfbd1ee63eec2a280451f060234043c337010e3e9a022c545008a19a40d880e710ea212c26940899e1601c6847807900d63ed4285908f00f241a47dd807900d63ed42868f6f0cea53547de869323ba1ae43608fc10d460a0c2bd8fa7047201c43ce4087862a34fa042c3150031020e03e804d0145003e0088083080e002c9d0800f007a41a2007c407001d020e003840c80ab13f402a407d812e015203cc4f700a901ce279805480df13c402a406b89de015202fc07f0045005600a805e80d301a4043406780d2021c40288ab062a1a5436286e880b7131c39840598b820152026c09500a9012e0fa808e8087041405d402981260122010c0070051004e02180ab07ca00a2007c00b001b02740244001800202bc060813301a5000600080e90111002e02b801100560084006800b001e004c00184b10682012c0648f8901a9012e141804b018e01e41f18d2f0dce42a2025c25b0506)) (q (ReplayFast.packedGroup 3 0x409a002c019001a01fc0d58004801b0054006401981de041c00381ab003e009401080b72ce6006402180ed1e3e112a012c57900ae009474a8158804b008c003801500b9007e0038023004a005400f805c804b001c01081ab0086007e0d580070026112c02681211d3a384c15f8e98802b007c00395450006012c23e807f0052015c254831100363e24012820b02c604343e1918f002a0182012c01b2a35007e03f80290036007c3f787c51946042200fc0250096000c7c4800708fa01fc1a280290622015c01e96090416014c0b1802f003e3ffc03a807700c602d200dc02b00365514016401b820a1cac84c872b020a) (q (ReplayFast.packedGroup 2 0xe03280230002002c00e40018156008c0018005002e001c00c81ab001a409c0048033000217a4977400d8006001c002802100ca00640d5803d001a00cc00092ef00260694075400d80060064004c051000200ca001c1ab000a082400c805302d2001c010801700ca003400188b90c0e0022006d04700b6) (ReplayFast.packedGroup 1 0x11004600841b280010006005400d9545020e26c4082872b09123efc608840b001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34531 : (runProg 6 (evenMask 217) (s34531,get4 s34531 0) p34531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h64 h72 h80 h102 h103 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u104 (R u103 (R u102 Z2057 102) 103) 104)
  have u112 := (R u104 (R u103 (R u102 Z2058 102) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s34531 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R (R Z7072 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z719 u80 80),(R Z4545 u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1445,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1445,Z1445⟩,⟨(R u45 Z2333 45),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z127 65),Z3741,(R (R Z7416 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z988,(R (R Z4782 u72 72) u126 126),Z988,Z988⟩,⟨(R u29 Z1569 29),Z5327,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2557 113),Z6260,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4024 u72 72),Z7519,(R u103 Z345 103)⟩,⟨Z1135,(R Z4932 u112 112),Z1135,Z1135⟩,⟨Z1838,(R Z5494 u112 112),Z1838,Z1838⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z6488 u24 24),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z538,(R Z4276 u100 100),Z538,Z538⟩,⟨Z1335,Z5058,Z1335,Z1335⟩,⟨Z2205,(R (R Z5645 u112 112) u126 126),Z2205,Z2205⟩,⟨Z3261,Z6766,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3564,(R Z7162 u64 64),(R u65 Z26 65)⟩,⟨Z776,(R (R Z4664 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1474 29),Z5209,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2421 109),Z5988,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z165,Z3794,(R (R Z7435 u16 16) u80 80),Z165⟩,⟨Z1017,(R Z4819 u72 72),Z1017,Z1017⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5375 u100 100),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,(R Z4083 u100 100),(R Z7636 u24 24),Z455⟩,⟨Z1175,Z4959,Z1175,Z1175⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5527 u112 112),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z2970 u60 60),Z6544,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z560,(R Z4361 u126 126),Z560,Z560⟩,⟨Z1360,Z5089,Z1360,Z1360⟩,⟨Z2232,(R Z5691 u126 126),Z2232,Z2232⟩,⟨Z3327,Z6795,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R Z7277 u64 64),(R u1 Z43 1)⟩,⟨Z922,(R (R (R Z4724 u60 60) u124 124) u126 126),Z922,Z922⟩,⟨(R u93 Z1495 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z6092,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3849,(R (R Z7457 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1033,(R (R Z4861 u72 72) u100 100),Z1033,Z1033⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5424,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z6342 u16 16) u80 80),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z495,(R Z4170 u112 112),(R (R Z7677 u24 24) u64 64),Z495⟩,⟨Z1229,(R Z4989 u126 126),Z1229,Z1229⟩,⟨Z2136,(R Z5570 u126 126),Z2136,Z2136⟩,⟨Z3038,(R Z6600 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R Z587 u16 16),Z4427,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1391,Z5114,Z1391,Z1391⟩,⟨Z2257,(R Z5738 u112 112),Z2257,Z2257⟩,⟨Z3392,(R Z6827 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R Z7341 u24 24),(R u1 Z90 1)⟩,⟨Z957,(R Z4750 u72 72),Z957,Z957⟩,⟨(R u93 Z1527 93),(R Z5276 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),Z6196,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3880,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u102 Z293 102)⟩,⟨(R u93 Z1083 93),Z4908,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1787 u39 39),Z5453,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u56 Z2789 56),Z6426,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z511,Z4211,(R Z7781 u64 64),Z511⟩,⟨(R u93 Z1299 93),(R Z5020 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2176,(R Z5603 u112 112),Z2176,Z2176⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6696,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4493 u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1414,(R Z5143 u112 112),Z1414,Z1414⟩,⟨(R u45 Z2304 45),(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3454,(R (R Z6932 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R (R Z7078 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z724,(R Z4563 u100 100),Z724,Z724⟩,⟨Z1453,(R (R Z5191 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z5868 u112 112) u126 126),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z139,Z3760,(R (R Z7421 u16 16) u80 80),Z139⟩,⟨Z993,(R (R Z4789 u72 72) u100 100),Z993,Z993⟩,⟨(R u93 Z1583 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2576 49),Z6280,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4032 u72 72) u112 112),(R Z7568 u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1144,Z4937,Z1144,Z1144⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2927 113),Z6508,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z543,Z4310,Z543,Z543⟩,⟨Z1345,Z5062,Z1345,Z1345⟩,⟨Z2212,(R Z5652 u126 126),Z2212,Z2212⟩,⟨(R (R (R Z3313 u112 112) u124 124) u126 126),(R (R Z6780 u16 16) u80 80),(R (R (R Z3313 u112 112) u124 124) u126 126),(R (R (R Z3313 u112 112) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R (R Z7191 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4684 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1483 29),(R Z5217 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6006,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z181,Z3810,(R (R Z7440 u16 16) u80 80),Z181⟩,⟨Z1021,(R Z4831 u72 72),Z1021,Z1021⟩,⟨Z1641,(R Z5381 u100 100),Z1641,Z1641⟩,⟨(R u113 Z2614 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z466,(R Z4104 u112 112),(R (R Z7642 u24 24) u64 64),Z466⟩,⟨Z1183,Z4965,Z1183,Z1183⟩,⟨(R u103 Z2021 103),(R Z5532 u100 100),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6556,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z564,Z4366,Z564,Z564⟩,⟨Z1370,(R Z5097 u112 112),Z1370,Z1370⟩,⟨Z2238,Z5697,Z2238,Z2238⟩,⟨Z3335,Z6807,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R (R Z7296 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z926,(R Z4729 u126 126),Z926,Z926⟩,⟨(R u93 Z1499 93),(R Z5253 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,Z3856,(R (R Z7468 u16 16) u80 80),Z255⟩,⟨Z1037,(R (R (R Z4886 u60 60) u72 72) u124 124),Z1037,Z1037⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2708 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z499,(R (R Z4180 u60 60) u124 124),(R Z7685 u24 24),Z499⟩,⟨(R Z1249 u120 120),(R (R Z4999 u60 60) u124 124),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2156,Z5576,Z2156,Z2156⟩,⟨Z3044,Z6640,Z3044,Z3044⟩⟩,⟨⟨Z593,(R Z4449 u112 112),Z593,Z593⟩,⟨Z1400,Z5121,Z1400,Z1400⟩,⟨(R Z2266 u60 60),(R (R (R Z5744 u60 60) u112 112) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3399,(R Z6838 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R (R (R Z7399 u16 16) u24 24) u80 80),(R u1 Z100 1)⟩,⟨Z962,(R Z4755 u72 72),Z962,Z962⟩,⟨(R u93 Z1532 93),Z5297,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),Z6216,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z305,Z3884,(R (R (R Z7487 u16 16) u64 64) u80 80),Z305⟩,⟨Z1105,Z4915,Z1105,Z1105⟩,⟨(R u103 Z1808 103),(R (R Z5461 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2813 u39 39),Z6440,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z519,Z4228,(R Z7851 u64 64),Z519⟩,⟨Z1311,(R Z5040 u126 126),Z1311,Z1311⟩,⟨Z2181,(R Z5610 u100 100),Z2181,Z2181⟩,⟨(R Z3182 u64 64),(R Z6708 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4503 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1419,(R Z5150 u100 100),Z1419,Z1419⟩,⟨(R u109 Z2314 109),(R (R Z5788 u100 100) u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3460,(R (R Z6941 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R Z7106 u64 64),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(R (R (R Z4580 u60 60) u100 100) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1463 u124 124),Z5196,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2383 45),Z5968,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z148,Z3764,(R (R (R Z7427 u16 16) u24 24) u80 80),Z148⟩,⟨Z1003,(R Z4798 u72 72),Z1003,Z1003⟩,⟨(R u93 Z1593 93),(R Z5347 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),(R (R Z6293 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z406,(R (R (R Z4040 u60 60) u72 72) u124 124),(R (R Z7577 u24 24) u64 64),Z406⟩,⟨Z1148,(R Z4947 u112 112),Z1148,Z1148⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5507 u60 60) u124 124),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2942,Z6520,Z2942,Z2942⟩⟩,⟨⟨Z547,Z4319,Z547,Z547⟩,⟨Z1350,(R (R Z5070 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2219,(R (R Z5660 u60 60) u124 124),Z2219,Z2219⟩,⟨Z3317,(R (R Z6784 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R Z7197 u16 16) u80 80),Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4692,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1487 93),Z5228,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6020,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R Z191 u100 100),Z3827,(R (R Z7446 u16 16) u80 80),(R Z191 u100 100)⟩,⟨Z1025,(R Z4838 u72 72),Z1025,Z1025⟩,⟨Z1650,(R Z5403 u112 112),Z1650,Z1650⟩,⟨Z2626,(R (R Z6326 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z476,Z4117,(R Z7649 u24 24),Z476⟩,⟨Z1193,Z4973,Z1193,Z1193⟩,⟨(R u45 Z2084 45),(R (R Z5539 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6574,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z569,Z4396,Z569,Z569⟩,⟨Z1380,Z5103,Z1380,Z1380⟩,⟨Z2242,(R (R (R Z5705 u60 60) u124 124) u126 126),Z2242,Z2242⟩,⟨Z3351,(R Z6817 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R (R Z7301 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z931,(R Z4736 u72 72),Z931,Z931⟩,⟨(R u29 Z1503 29),(R Z5258 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2516 113),Z6144,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z264,Z3868,(R (R Z7472 u16 16) u80 80),Z264⟩,⟨(R u29 Z1044 29),(R (R (R (R Z4895 u60 60) u72 72) u112 112) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1736,(R (R Z5440 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u56 Z2736 56),Z6358,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z503,Z4190,(R Z7722 u64 64),Z503⟩,⟨(R (R Z1253 u72 72) u120 120),Z5005,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2164,(R (R (R Z5584 u60 60) u124 124) u126 126),Z2164,Z2164⟩,⟨(R Z3048 u124 124),Z6660,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z600,(R (R Z4458 u60 60) u124 124),Z600,Z600⟩,⟨Z1406,Z5126,Z1406,Z1406⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z5751 u60 60) u124 124),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3422,(R Z6855 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R (R Z7405 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z970,(R (R (R Z4765 u60 60) u72 72) u124 124),Z970,Z970⟩,⟨(R u29 Z1555 29),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),Z6228,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z317,(R Z3983 u72 72),Z7495,Z317⟩,⟨(R Z1119 u24 24),Z4920,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1821,(R Z5467 u100 100),Z1821,Z1821⟩,⟨(R u103 Z2830 103),(R Z6456 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z530,(R (R Z4244 u60 60) u124 124),Z530,Z530⟩,⟨Z1322,(R Z5045 u126 126),Z1322,Z1322⟩,⟨Z2185,(R Z5633 u112 112),Z2185,Z2185⟩,⟨(R Z3234 u64 64),(R (R Z6733 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4512,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1427,(R Z5173 u112 112),Z1427,Z1427⟩,⟨(R u109 Z2320 109),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3465,(R Z6979 u24 24),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R Z7115 u24 24),(R u65 Z22 65)⟩,⟨(R Z771 u80 80),(R Z4588 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5203 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),Z5978,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z161,Z3771,(R (R (R Z7431 u16 16) u24 24) u80 80),Z161⟩,⟨(R Z1010 u24 24),(R (R (R Z4810 u60 60) u72 72) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5360 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2590 49),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4055,(R Z7617 u64 64),(R u65 Z441 65)⟩,⟨(R Z1170 u24 24),Z4952,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u102 Z1969 102),(R (R Z5518 u60 60) u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2956,(R Z6532 u64 64),Z2956,Z2956⟩⟩,⟨⟨Z555,(R Z4332 u100 100),Z555,Z555⟩,⟨Z1356,Z5082,Z1356,Z1356⟩,⟨Z2224,(R Z5666 u100 100),Z2224,Z2224⟩,⟨Z3321,(R (R Z6790 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7227 u24 24),(R u1 Z39 1)⟩,⟨Z906,(R (R (R Z4700 u60 60) u112 112) u124 124),Z906,Z906⟩,⟨(R u93 Z1491 93),(R Z5233 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2496 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3842,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z201 1)⟩,⟨Z1029,(R Z4848 u72 72),Z1029,Z1029⟩,⟨(R Z1656 u80 80),(R Z5411 u112 112),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z6334 u16 16) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z488,Z4134,(R Z7655 u24 24),Z488⟩,⟨Z1198,Z4980,Z1198,Z1198⟩,⟨(R u109 Z2116 109),(R (R Z5546 u100 100) u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3018,Z6584,Z3018,Z3018⟩⟩,⟨⟨Z579,(R (R Z4411 u60 60) u124 124),Z579,Z579⟩,⟨Z1386,Z5109,Z1386,Z1386⟩,⟨Z2249,(R Z5733 u112 112),Z2249,Z2249⟩,⟨Z3372,(R Z6823 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,Z7323,(R u65 Z71 65)⟩,⟨Z936,(R Z4740 u72 72),Z936,Z936⟩,⟨(R u29 Z1507 29),(R Z5266 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2521 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3876,(R (R Z7477 u16 16) u80 80),(R u102 Z283 102)⟩,⟨(R u93 Z1070 93),Z4904,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1757 102),Z5447,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u102 Z2770 102),Z6408,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z507,Z4203,(R Z7740 u64 64),Z507⟩,⟨(R u93 Z1286 93),Z5011,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2172,(R Z5593 u112 112),Z2172,Z2172⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6676,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z607,(R Z4463 u126 126),Z607,Z607⟩,⟨Z1410,(R (R Z5135 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2297 45),(R (R Z5772 u100 100) u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3430,(R Z6873 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R (R (R Z7411 u16 16) u24 24) u80 80),(R u65 Z117 65)⟩,⟨Z983,(R Z4773 u72 72),Z983,Z983⟩,⟨(R u29 Z1565 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),Z6244,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4005 u72 72),(R Z7506 u24 24),(R u103 Z341 103)⟩,⟨Z1127,Z4926,Z1127,Z1127⟩,⟨Z1828,(R Z5489 u112 112),Z1828,Z1828⟩,⟨(R Z2835 u120 120),(R Z6476 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z534,Z4251,Z534,Z534⟩,⟨Z1328,(R Z5050 u112 112),Z1328,Z1328⟩,⟨Z2189,(R (R Z5640 u60 60) u124 124),Z2189,Z2189⟩,⟨Z3246,(R (R Z6749 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R Z693 u16 16),Z4531,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1440,(R Z5178 u112 112),Z1440,Z1440⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z5851 u60 60) u124 124),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3491,(R (R Z7068 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R (R Z7073 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z720 u80 80),(R Z4547 u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1447,(R (R Z5185 u112 112) u126 126),Z1447,Z1447⟩,⟨(R u45 Z2335 45),(R (R Z5861 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z128 65),Z3756,(R (R Z7417 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z989,(R Z4783 u72 72),Z989,Z989⟩,⟨(R u93 Z1580 93),(R Z5330 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),Z6268,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4027 u72 72),(R Z7521 u64 64),(R u103 Z346 103)⟩,⟨Z1136,(R (R Z4934 u60 60) u124 124),Z1136,Z1136⟩,⟨(R Z1840 u40 40),(R (R Z5496 u60 60) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2893,(R (R Z6492 u24 24) u64 64),Z2893,Z2893⟩⟩,⟨⟨Z539,(R Z4296 u112 112),Z539,Z539⟩,⟨Z1336,Z5059,Z1336,Z1336⟩,⟨Z2209,(R Z5646 u112 112),Z2209,Z2209⟩,⟨Z3263,(R Z6767 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,(R Z7166 u64 64),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4667 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1475 29),Z5211,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5992,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z166,Z3797,(R (R Z7437 u16 16) u80 80),Z166⟩,⟨Z1018,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1018,Z1018⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5377 u100 100) u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z4095,(R Z7637 u24 24),Z459⟩,⟨Z1179,(R Z4961 u112 112),Z1179,Z1179⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z5529 u60 60) u124 124),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2982,Z6546,Z2982,Z2982⟩⟩,⟨⟨Z561,(R Z4363 u126 126),Z561,Z561⟩,⟨Z1362,Z5090,Z1362,Z1362⟩,⟨Z2235,Z5692,Z2235,Z2235⟩,⟨Z3328,Z6800,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,Z7280,(R u1 Z44 1)⟩,⟨Z923,(R (R Z4726 u60 60) u124 124),Z923,Z923⟩,⟨(R u93 Z1496 93),(R Z5245 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),Z6096,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z244 u101 101),Z3852,(R (R Z7458 u16 16) u80 80),(R Z244 u101 101)⟩,⟨Z1034,(R (R (R Z4863 u72 72) u100 100) u112 112),Z1034,Z1034⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5425,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z6343 u16 16) u80 80),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z496,(R Z4172 u112 112),(R Z7679 u24 24),Z496⟩,⟨Z1232,Z4991,Z1232,Z1232⟩,⟨Z2150,Z5571,Z2150,Z2150⟩,⟨Z3041,Z6630,Z3041,Z3041⟩⟩,⟨⟨(R Z588 u16 16),(R Z4431 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1394,Z5116,Z1394,Z1394⟩,⟨Z2260,(R (R Z5740 u60 60) u124 124),Z2260,Z2260⟩,⟨Z3393,(R (R Z6828 u24 24) u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R Z7352 u64 64),(R u1 Z91 1)⟩,⟨Z958,(R Z4751 u72 72),Z958,Z958⟩,⟨(R u93 Z1528 93),(R Z5293 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),Z6200,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3881,(R (R Z7484 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z1091,Z4909,Z1091,Z1091⟩,⟨(R Z1788 u39 39),Z5457,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 Z2791 56),Z6428,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z512,(R Z4215 u100 100),(R Z7786 u64 64),Z512⟩,⟨Z1304,Z5036,Z1304,Z1304⟩,⟨Z2177,(R (R Z5605 u60 60) u124 124),Z2177,Z2177⟩,⟨(R Z3179 u64 64),(R Z6700 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z615,(R Z4495 u112 112),Z615,Z615⟩,⟨Z1415,(R (R Z5145 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u45 Z2305 45),(R (R Z5782 u100 100) u112 112),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3455,(R (R (R Z6934 u16 16) u24 24) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3506,(R (R Z7079 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R Z745 u16 16),(R Z4567 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1456,(R Z5192 u126 126),Z1456,Z1456⟩,⟨(R u109 Z2362 109),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z141,Z3761,(R (R (R Z7422 u16 16) u64 64) u80 80),Z141⟩,⟨Z997,(R Z4792 u72 72),Z997,Z997⟩,⟨(R u93 Z1590 93),(R Z5338 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),Z6284,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z4037 u60 60) u72 72) u124 124),(R Z7571 u24 24),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1145,Z4938,Z1145,Z1145⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5501 u112 112) u126 126),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2933 113),Z6510,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z544,Z4312,Z544,Z544⟩,⟨Z1347,Z5066,Z1347,Z1347⟩,⟨Z2214,(R Z5653 u100 100),Z2214,Z2214⟩,⟨(R (R (R Z3314 u112 112) u120 120) u126 126),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R (R Z3314 u112 112) u120 120) u126 126),(R (R (R Z3314 u112 112) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,(R (R Z7192 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4688 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1484 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6008,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R Z188 u72 72),Z3821,(R (R Z7442 u16 16) u80 80),(R Z188 u72 72)⟩,⟨Z1022,(R (R (R Z4835 u60 60) u72 72) u124 124),Z1022,Z1022⟩,⟨Z1643,(R Z5398 u112 112),Z1643,Z1643⟩,⟨(R u113 Z2615 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z471,(R (R Z4110 u60 60) u124 124),(R Z7645 u24 24),Z471⟩,⟨Z1186,Z4968,Z1186,Z1186⟩,⟨(R u103 Z2022 103),Z5535,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6560,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z565,Z4370,Z565,Z565⟩,⟨Z1374,(R (R Z5099 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2239,(R (R (R Z5699 u60 60) u112 112) u124 124),Z2239,Z2239⟩,⟨Z3337,Z6809,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R (R Z7297 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z927,(R Z4733 u72 72),Z927,Z927⟩,⟨Z1500,(R (R Z5255 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u113 Z2513 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z258,Z3857,(R (R Z7469 u16 16) u80 80),Z258⟩,⟨Z1039,(R (R Z4887 u72 72) u126 126),Z1039,Z1039⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2720 113),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,(R Z4182 u126 126),(R (R Z7686 u24 24) u64 64),Z500⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5000 u126 126),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2157,(R (R (R Z5578 u60 60) u112 112) u124 124),Z2157,Z2157⟩,⟨Z3045,Z6648,Z3045,Z3045⟩⟩,⟨⟨Z594,(R Z4450 u112 112),Z594,Z594⟩,⟨Z1401,(R Z5122 u112 112),Z1401,Z1401⟩,⟨Z2272,(R (R Z5745 u112 112) u126 126),Z2272,Z2272⟩,⟨Z3412,Z6845,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,(R (R Z7400 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z967,(R Z4757 u72 72),Z967,Z967⟩,⟨(R u93 Z1534 93),(R Z5298 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),Z6220,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z306,Z3885,(R (R (R Z7488 u16 16) u64 64) u80 80),Z306⟩,⟨Z1114,(R Z4916 u112 112),Z1114,Z1114⟩,⟨(R u103 Z1809 103),(R Z5462 u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2827 103),Z6444,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z522,Z4231,Z522,Z522⟩,⟨Z1316,Z5041,Z1316,Z1316⟩,⟨Z2182,(R (R Z5612 u100 100) u112 112),Z2182,Z2182⟩,⟨Z3211,(R Z6712 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4504 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1421,(R (R (R Z5154 u60 60) u100 100) u124 124),Z1421,Z1421⟩,⟨(R u109 Z2316 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3462,(R (R Z6944 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R Z7108 u24 24),(R u65 Z19 65)⟩,⟨Z750,(R (R Z4584 u100 100) u126 126),Z750,Z750⟩,⟨(R Z1464 u124 124),Z5197,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2385 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z158,Z3765,(R (R (R Z7428 u16 16) u24 24) u80 80),Z158⟩,⟨Z1004,(R Z4800 u72 72),Z1004,Z1004⟩,⟨(R u93 Z1594 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2587 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4041 u72 72) u126 126),Z7582,(R u1 Z408 1)⟩,⟨Z1161,(R (R Z4949 u60 60) u124 124),Z1161,Z1161⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5508 u126 126),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2946,Z6522,Z2946,Z2946⟩⟩,⟨⟨Z548,Z4320,Z548,Z548⟩,⟨Z1353,(R Z5071 u126 126),Z1353,Z1353⟩,⟨Z2220,(R Z5661 u126 126),Z2220,Z2220⟩,⟨Z3318,(R (R Z6786 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R (R Z7199 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z883,(R (R (R Z4697 u60 60) u112 112) u124 124),Z883,Z883⟩,⟨(R u93 Z1488 93),Z5229,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6024,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3829,(R (R Z7447 u16 16) u80 80),(R (R Z192 u72 72) u100 100)⟩,⟨Z1026,(R Z4842 u72 72),Z1026,Z1026⟩,⟨(R Z1653 u80 80),(R (R Z5405 u60 60) u124 124),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2628,(R (R Z6328 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z478,Z4119,(R Z7650 u24 24),Z478⟩,⟨Z1195,(R Z4974 u112 112),Z1195,Z1195⟩,⟨Z2107,(R Z5540 u126 126),Z2107,Z2107⟩,⟨Z2999,Z6576,Z2999,Z2999⟩⟩,⟨⟨Z573,(R Z4402 u112 112),Z573,Z573⟩,⟨Z1381,Z5104,Z1381,Z1381⟩,⟨Z2243,(R (R Z5706 u60 60) u124 124),Z2243,Z2243⟩,⟨Z3352,(R Z6818 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R (R Z7305 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z932,(R Z4737 u72 72),Z932,Z932⟩,⟨(R u29 Z1504 29),Z5261,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),Z6148,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3873,(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z270 u38 38)⟩,⟨(R u29 Z1056 29),(R (R (R (R Z4901 u60 60) u72 72) u124 124) u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1737 u38 38),(R Z5441 u126 126),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2745 56),Z6390,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z504,Z4192,(R Z7726 u64 64),Z504⟩,⟨Z1254,Z5006,Z1254,Z1254⟩,⟨Z2165,(R (R Z5585 u60 60) u124 124),Z2165,Z2165⟩,⟨(R Z3049 u124 124),Z6664,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z601,(R (R Z4459 u60 60) u124 124),Z601,Z601⟩,⟨Z1407,Z5127,Z1407,Z1407⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5752 u126 126),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3424,Z6866,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z113,Z3725,(R (R Z7406 u16 16) u80 80),Z113⟩,⟨Z971,(R (R Z4766 u72 72) u126 126),Z971,Z971⟩,⟨(R u29 Z1556 29),(R (R Z5305 u112 112) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2550 113),(R Z6232 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z3984 u72 72),(R Z7500 u64 64),(R Z323 u39 39)⟩,⟨(R Z1121 u24 24),Z4921,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1822,(R (R (R Z5470 u60 60) u100 100) u124 124),Z1822,Z1822⟩,⟨Z2831,(R Z6460 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z531,(R Z4247 u126 126),Z531,Z531⟩,⟨Z1323,Z5046,Z1323,Z1323⟩,⟨Z2186,(R (R Z5635 u60 60) u124 124),Z2186,Z2186⟩,⟨(R Z3235 u64 64),(R Z6736 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4515 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1430,(R (R Z5175 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u109 Z2321 109),(R (R Z5845 u112 112) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3467,(R Z6991 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R Z7127 u64 64),(R u65 Z23 65)⟩,⟨(R Z772 u80 80),(R Z4656 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z5205 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2398 45),Z5980,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z162,Z3773,(R (R (R Z7432 u16 16) u24 24) u80 80),Z162⟩,⟨(R Z1014 u24 24),(R (R Z4811 u72 72) u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5362,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2591 49),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4071,Z7618,(R u65 Z446 65)⟩,⟨(R Z1171 u24 24),Z4953,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5521,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2963,Z6534,Z2963,Z2963⟩⟩,⟨⟨Z556,(R (R Z4357 u60 60) u124 124),Z556,Z556⟩,⟨Z1357,(R Z5083 u112 112),Z1357,Z1357⟩,⟨Z2225,(R (R (R Z5669 u60 60) u100 100) u124 124),Z2225,Z2225⟩,⟨Z3323,(R (R Z6791 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R Z7235 u24 24),(R u1 Z40 1)⟩,⟨Z907,(R Z4708 u112 112),Z907,Z907⟩,⟨(R u93 Z1492 93),Z5236,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z6052,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3843,(R (R Z7454 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1030,(R (R (R Z4856 u60 60) u72 72) u124 124),Z1030,Z1030⟩,⟨(R Z1657 u80 80),(R (R (R Z5415 u60 60) u124 124) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6336 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z489,Z4143,(R (R Z7659 u24 24) u64 64),Z489⟩,⟨Z1199,(R Z4981 u100 100),Z1199,Z1199⟩,⟨(R u109 Z2121 109),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3020 u60 60),Z6588,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z580,(R Z4414 u126 126),Z580,Z580⟩,⟨Z1388,(R Z5110 u112 112),Z1388,Z1388⟩,⟨Z2251,(R (R Z5735 u60 60) u124 124),Z2251,Z2251⟩,⟨Z3375,(R Z6824 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3651,(R Z7332 u24 24),Z87⟩,⟨Z941,(R Z4744 u72 72),Z941,Z941⟩,⟨(R u29 Z1508 29),Z5267,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,(R (R Z6174 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z290,Z3877,(R (R (R Z7478 u16 16) u64 64) u80 80),Z290⟩,⟨(R u93 Z1076 93),Z4905,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1762 u100 100),(R Z5449 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u102 Z2779 102),Z6412,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z508,Z4206,Z7751,Z508⟩,⟨(R u93 Z1287 93),(R Z5014 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2173,(R (R Z5595 u60 60) u124 124),Z2173,Z2173⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6680,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z611,Z4471,Z611,Z611⟩,⟨Z1411,(R Z5136 u126 126),Z1411,Z1411⟩,⟨(R u45 Z2298 45),(R Z5773 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3434,(R (R Z6886 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R (R Z7412 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z984,(R (R Z4774 u72 72) u100 100),Z984,Z984⟩,⟨(R u29 Z1566 29),(R Z5312 u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2554 113),(R Z6248 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4012 u72 72) u100 100),(R Z7509 u24 24),(R u103 Z342 103)⟩,⟨Z1132,(R Z4927 u100 100),Z1132,Z1132⟩,⟨Z1832,(R (R Z5491 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u56 Z2841 56),(R Z6480 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z535,Z4252,Z535,Z535⟩,⟨Z1329,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1329,Z1329⟩,⟨Z2197,(R Z5641 u126 126),Z2197,Z2197⟩,⟨Z3255,(R Z6752 u24 24),Z3255,Z3255⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4542 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1441,(R (R Z5180 u60 60) u124 124),Z1441,Z1441⟩,⟨Z2329,(R Z5852 u126 126),Z2329,Z2329⟩,⟨Z3493,(R (R Z7069 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R (R Z7075 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z721 u80 80),Z4550,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1450,(R Z5186 u112 112),Z1450,Z1450⟩,⟨(R u45 Z2336 45),(R (R (R (R Z5866 u60 60) u112 112) u124 124) u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3758,(R (R Z7418 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z991,(R Z4785 u72 72),Z991,Z991⟩,⟨(R u93 Z1581 93),Z5333,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2574,Z6272,Z2574,Z2574⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4030 u72 72) u112 112),(R Z7556 u64 64),(R Z347 u72 72)⟩,⟨Z1142,(R Z4935 u126 126),Z1142,Z1142⟩,⟨(R Z1844 u40 40),(R Z5497 u126 126),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2895 49),Z6496,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z541,(R (R Z4302 u60 60) u124 124),Z541,Z541⟩,⟨Z1341,Z5060,Z1341,Z1341⟩,⟨Z2210,(R (R (R Z5650 u60 60) u124 124) u126 126),Z2210,Z2210⟩,⟨(R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126),Z6770,(R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126),(R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7169 u64 64),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4668 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1476 29),Z5215,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5996,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z167,Z3799,(R (R Z7438 u16 16) u80 80),Z167⟩,⟨Z1019,(R Z4827 u72 72),Z1019,Z1019⟩,⟨Z1637,(R (R (R Z5379 u60 60) u100 100) u124 124),Z1637,Z1637⟩,⟨(R u113 Z2612 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z460,Z4099,(R Z7640 u24 24),Z460⟩,⟨Z1180,(R (R Z4963 u60 60) u124 124),Z1180,Z1180⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5530 u126 126),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2992,Z6548,Z2992,Z2992⟩⟩,⟨⟨Z562,(R Z4364 u126 126),Z562,Z562⟩,⟨Z1368,Z5091,Z1368,Z1368⟩,⟨Z2236,(R Z5693 u112 112),Z2236,Z2236⟩,⟨Z3331,(R Z6805 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R (R Z7294 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z924,(R (R Z4727 u60 60) u124 124),Z924,Z924⟩,⟨(R u93 Z1497 93),Z5246,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R Z6100 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3854,(R (R Z7459 u16 16) u80 80),Z247⟩,⟨Z1035,(R (R (R (R Z4865 u60 60) u72 72) u100 100) u124 124),Z1035,Z1035⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5426 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2682 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z497,(R (R Z4178 u60 60) u124 124),(R (R Z7681 u24 24) u64 64),Z497⟩,⟨Z1238,Z4995,Z1238,Z1238⟩,⟨Z2151,(R Z5572 u112 112),Z2151,Z2151⟩,⟨Z3042,Z6632,Z3042,Z3042⟩⟩,⟨⟨(R Z590 u16 16),Z4443,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1395,(R Z5117 u100 100),Z1395,Z1395⟩,⟨(R Z2263 u60 60),(R Z5741 u126 126),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3395,Z6833,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R Z7382 u64 64),(R u1 Z92 1)⟩,⟨Z959,(R Z4752 u72 72),Z959,Z959⟩,⟨(R u93 Z1529 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2527 49),Z6208,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z3882,(R (R (R Z7485 u16 16) u64 64) u80 80),Z300⟩,⟨Z1095,Z4910,Z1095,Z1095⟩,⟨Z1789,Z5458,Z1789,Z1789⟩,⟨(R u56 Z2794 56),Z6432,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z513,(R Z4216 u100 100),(R Z7822 u64 64),Z513⟩,⟨Z1307,(R Z5037 u112 112),Z1307,Z1307⟩,⟨Z2178,(R Z5606 u126 126),Z2178,Z2178⟩,⟨(R Z3180 u64 64),Z6704,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4496 u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1416,(R Z5146 u126 126),Z1416,Z1416⟩,⟨(R u45 Z2312 45),(R (R (R (R Z5786 u60 60) u100 100) u124 124) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3456,(R (R Z6935 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R (R Z7080 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z746 u16 16),(R Z4568 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1461 u124 124),Z5193,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z5960,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨Z146,Z3762,(R (R (R Z7424 u16 16) u24 24) u80 80),Z146⟩,⟨Z998,(R (R (R Z4796 u60 60) u72 72) u124 124),Z998,Z998⟩,⟨(R u93 Z1591 93),Z5341,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),Z6288,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z4038 u60 60) u72 72) u124 124),(R Z7572 u24 24),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1146,(R Z4942 u100 100),Z1146,Z1146⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5502 u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2934 113),Z6512,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z545,Z4314,Z545,Z545⟩,⟨Z1348,Z5067,Z1348,Z1348⟩,⟨Z2217,Z5656,Z2217,Z2217⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R Z6782 u16 16) u80 80),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R (R Z7195 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4689,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1485 93),(R Z5220 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6012,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3823,(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z189 u72 72) u100 100)⟩,⟨Z1023,(R (R Z4836 u72 72) u126 126),Z1023,Z1023⟩,⟨Z1645,(R Z5401 u126 126),Z1645,Z1645⟩,⟨(R u113 Z2616 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z472,(R (R Z4111 u60 60) u124 124),(R Z7647 u24 24),Z472⟩,⟨Z1187,(R Z4969 u100 100),Z1187,Z1187⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5536,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R Z2996 u124 124),Z6564,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z567,Z4374,Z567,Z567⟩,⟨Z1375,(R Z5100 u126 126),Z1375,Z1375⟩,⟨Z2240,(R (R Z5700 u112 112) u126 126),Z2240,Z2240⟩,⟨Z3339,Z6812,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R (R Z7298 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z928,(R Z4734 u72 72),Z928,Z928⟩,⟨(R u29 Z1501 29),(R Z5256 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),Z6132,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z259,Z3861,(R (R Z7470 u16 16) u80 80),Z259⟩,⟨Z1040,(R Z4888 u72 72),Z1040,Z1040⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨(R Z2731 u101 101),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z501,(R Z4184 u126 126),(R Z7717 u64 64),Z501⟩,⟨(R (R Z1251 u72 72) u120 120),Z5001,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2158,(R (R Z5579 u112 112) u126 126),Z2158,Z2158⟩,⟨(R Z3046 u124 124),(R Z6652 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z595,(R Z4451 u112 112),Z595,Z595⟩,⟨Z1403,(R (R Z5124 u60 60) u124 124),Z1403,Z1403⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z5746 u112 112),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3417,(R Z6847 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R (R Z7402 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z968,(R (R Z4758 u72 72) u100 100),Z968,Z968⟩,⟨Z1553,(R (R Z5300 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u49 Z2531 49),Z6222,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z308,Z3886,(R Z7489 u24 24),Z308⟩,⟨(R Z1117 u24 24),(R (R Z4918 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1815 u100 100),Z5463,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2828,(R Z6448 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z524,(R (R Z4242 u60 60) u124 124),Z524,Z524⟩,⟨Z1317,(R Z5042 u112 112),Z1317,Z1317⟩,⟨Z2183,(R (R (R Z5614 u60 60) u100 100) u124 124),Z2183,Z2183⟩,⟨(R Z3232 u64 64),Z6714,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4507 u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1424,(R (R Z5155 u100 100) u126 126),Z1424,Z1424⟩,⟨(R u109 Z2317 109),(R Z5841 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3463,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R Z7109 u24 24),(R u65 Z20 65)⟩,⟨Z767,(R Z4585 u100 100),Z767,Z767⟩,⟨(R Z1465 u124 124),(R Z5198 u100 100),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2386 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z159,Z3767,(R (R (R Z7429 u16 16) u24 24) u80 80),Z159⟩,⟨Z1005,(R Z4801 u72 72),Z1005,Z1005⟩,⟨(R u93 Z1595 93),(R Z5353 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2588 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4044 u72 72) u126 126),Z7583,(R u65 Z434 65)⟩,⟨Z1167,(R Z4950 u126 126),Z1167,Z1167⟩,⟨(R u102 Z1967 102),Z5515,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2952,Z6524,Z2952,Z2952⟩⟩,⟨⟨Z550,Z4325,Z550,Z550⟩,⟨Z1354,Z5072,Z1354,Z1354⟩,⟨Z2222,Z5662,Z2222,Z2222⟩,⟨Z3319,(R (R Z6787 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R (R Z7200 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z894,(R (R (R Z4698 u60 60) u112 112) u124 124),Z894,Z894⟩,⟨(R u93 Z1489 93),(R Z5230 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),(R Z6028 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3830,(R (R Z7450 u16 16) u80 80),(R (R Z193 u72 72) u100 100)⟩,⟨Z1027,(R (R (R Z4846 u60 60) u72 72) u124 124),Z1027,Z1027⟩,⟨Z1654,(R (R (R Z5409 u60 60) u112 112) u124 124),Z1654,Z1654⟩,⟨(R u56 Z2647 56),(R (R Z6330 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z483,Z4123,(R (R Z7651 u24 24) u64 64),Z483⟩,⟨Z1196,(R (R Z4976 u60 60) u124 124),Z1196,Z1196⟩,⟨(R u109 Z2110 109),(R Z5544 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3011,Z6578,Z3011,Z3011⟩⟩,⟨⟨Z574,(R Z4404 u112 112),Z574,Z574⟩,⟨Z1382,(R Z5105 u100 100),Z1382,Z1382⟩,⟨Z2246,(R Z5707 u126 126),Z2246,Z2246⟩,⟨Z3357,(R Z6819 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z933,(R Z4738 u72 72),Z933,Z933⟩,⟨(R u29 Z1505 29),(R Z5263 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),(R Z6168 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z281,Z3874,(R (R Z7474 u16 16) u80 80),Z281⟩,⟨(R u29 Z1057 29),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u102 Z1755 102),Z5442,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u56 Z2749 56),(R Z6400 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z505,Z4194,(R Z7729 u64 64),Z505⟩,⟨(R u29 Z1255 29),(R (R Z5009 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2166,Z5587,Z2166,Z2166⟩,⟨(R Z3050 u124 124),Z6668,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z605,(R (R Z4460 u60 60) u124 124),Z605,Z605⟩,⟨Z1408,Z5132,Z1408,Z1408⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z5768 u100 100),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3427,(R Z6868 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,(R (R Z7409 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z979,(R Z4770 u72 72),Z979,Z979⟩,⟨(R u29 Z1557 29),(R Z5306 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2551 113),(R (R Z6233 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z326 u39 39),(R Z3989 u72 72),(R Z7501 u24 24),(R Z326 u39 39)⟩,⟨Z1122,Z4922,Z1122,Z1122⟩,⟨Z1826,(R Z5472 u100 100),Z1826,Z1826⟩,⟨(R u103 Z2832 103),(R Z6468 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z532,(R Z4248 u126 126),Z532,Z532⟩,⟨Z1325,(R (R (R Z5048 u60 60) u112 112) u124 124),Z1325,Z1325⟩,⟨Z2187,(R Z5636 u126 126),Z2187,Z2187⟩,⟨Z3242,Z6745,Z3242,Z3242⟩⟩,⟨⟨Z671,(R Z4516 u100 100),Z671,Z671⟩,⟨(R Z1437 u60 60),(R Z5176 u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2323 109),(R Z5846 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3488,(R (R Z7053 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,Z7134,(R u65 Z24 65)⟩,⟨(R Z773 u80 80),(R (R Z4662 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1472 29),(R Z5206 u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5984 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z163,Z3774,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z163⟩,⟨(R Z1015 u24 24),(R Z4814 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5363 u100 100),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4075,(R Z7622 u64 64),(R u65 Z447 65)⟩,⟨(R Z1172 u24 24),Z4954,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5525,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2964,Z6536,Z2964,Z2964⟩⟩,⟨⟨Z557,(R (R Z4358 u60 60) u124 124),Z557,Z557⟩,⟨Z1358,(R (R Z5085 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2229,(R Z5688 u112 112),Z2229,Z2229⟩,⟨Z3324,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R Z7237 u24 24) u64 64),(R u1 Z41 1)⟩,⟨Z920,(R (R (R Z4722 u60 60) u124 124) u126 126),Z920,Z920⟩,⟨(R u93 Z1493 93),Z5240,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z6080,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3845,(R (R Z7455 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1031,(R (R Z4857 u72 72) u126 126),Z1031,Z1031⟩,⟨(R Z1658 u80 80),(R (R Z5416 u60 60) u124 124),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z6337 u16 16) u80 80),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z491,(R Z4152 u100 100),(R (R Z7672 u24 24) u64 64),Z491⟩,⟨Z1200,(R Z4986 u112 112),Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R Z5567 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3023 u60 60),Z6592,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z581,(R Z4416 u126 126),Z581,Z581⟩,⟨Z1389,(R (R Z5112 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2253,(R Z5736 u126 126),Z2253,Z2253⟩,⟨Z3385,(R Z6825 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3656,(R Z7333 u24 24),Z88⟩,⟨Z953,(R (R (R Z4748 u60 60) u72 72) u124 124),Z953,Z953⟩,⟨(R u29 Z1509 29),(R Z5270 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),Z6184,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3878,(R (R Z7480 u16 16) u80 80),(R u102 Z291 102)⟩,⟨(R u93 Z1077 93),Z4906,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,(R (R Z5451 u60 60) u124 124),Z1765,Z1765⟩,⟨(R (R Z2782 u120 120) u126 126),Z6416,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z509,Z4208,(R Z7758 u64 64),Z509⟩,⟨(R u93 Z1292 93),(R (R (R Z5018 u60 60) u100 100) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2174,Z5597,Z2174,Z2174⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6688 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4476 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1412,Z5137,Z1412,Z1412⟩,⟨(R u45 Z2301 45),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3451,Z6906,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R (R Z7413 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z985,(R Z4777 u72 72),Z985,Z985⟩,⟨(R u29 Z1567 29),(R Z5322 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),Z6252,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,(R Z4021 u72 72),(R (R Z7511 u24 24) u64 64),Z343⟩,⟨Z1133,Z4930,Z1133,Z1133⟩,⟨Z1833,(R Z5492 u126 126),Z1833,Z1833⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z6482 u24 24),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z536,Z4258,Z536,Z536⟩,⟨Z1330,(R (R Z5055 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2198,Z5642,Z2198,Z2198⟩,⟨Z3258,Z6761,Z3258,Z3258⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4543 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1442,(R Z5181 u126 126),Z1442,Z1442⟩,⟨(R u45 Z2330 45),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3495,(R (R (R Z7070 u16 16) u24 24) u80 80),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3503,(R (R Z7076 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z722,Z4551,Z722,Z722⟩,⟨Z1451,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1451,Z1451⟩,⟨(R u45 Z2339 45),(R (R (R Z5867 u60 60) u112 112) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3759,(R (R Z7419 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z992,(R Z4787 u72 72),Z992,Z992⟩,⟨(R u93 Z1582 93),(R Z5335 u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,Z6276,Z2575,Z2575⟩⟩,⟨⟨Z354,(R (R Z4031 u72 72) u112 112),(R Z7567 u24 24),Z354⟩,⟨Z1143,Z4936,Z1143,Z1143⟩,⟨(R (R Z1894 u38 38) u39 39),Z5498,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u113 Z2921 113),Z6500,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,Z4309,Z542,Z542⟩,⟨Z1344,Z5061,Z1344,Z1344⟩,⟨Z2211,(R (R Z5651 u60 60) u124 124),Z2211,Z2211⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R Z6779 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R (R (R Z7190 u16 16) u24 24) u80 80),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4683 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1477 29),Z5216,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2424 109),Z6004,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z175,Z3800,(R (R Z7439 u16 16) u80 80),Z175⟩,⟨Z1020,(R (R Z4828 u72 72) u100 100),Z1020,Z1020⟩,⟨Z1639,(R (R Z5380 u100 100) u126 126),Z1639,Z1639⟩,⟨(R u113 Z2613 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z465,(R Z4103 u112 112),(R Z7641 u24 24),Z465⟩,⟨Z1181,(R Z4964 u126 126),Z1181,Z1181⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5531,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6552,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z563,Z4365,Z563,Z563⟩,⟨Z1369,Z5096,Z1369,Z1369⟩,⟨Z2237,(R Z5696 u126 126),Z2237,Z2237⟩,⟨Z3333,(R Z6806 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R (R (R Z7295 u16 16) u24 24) u80 80),(R u65 Z62 65)⟩,⟨Z925,(R (R Z4728 u60 60) u124 124),Z925,Z925⟩,⟨(R u93 Z1498 93),Z5251,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),Z6108,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z249,Z3855,(R (R (R Z7460 u16 16) u64 64) u80 80),Z249⟩,⟨Z1036,(R (R (R Z4866 u72 72) u100 100) u126 126),Z1036,Z1036⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5428 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2688 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z498,(R (R Z4179 u60 60) u124 124),(R (R Z7684 u24 24) u64 64),Z498⟩,⟨(R Z1248 u72 72),(R Z4997 u112 112),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2152,(R (R Z5574 u60 60) u124 124),Z2152,Z2152⟩,⟨Z3043,Z6636,Z3043,Z3043⟩⟩,⟨⟨(R Z591 u16 16),Z4444,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1396,Z5120,Z1396,Z1396⟩,⟨(R Z2265 u60 60),Z5742,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3397,Z6834,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3703,(R (R Z7398 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z960,(R Z4753 u72 72),Z960,Z960⟩,⟨(R u93 Z1531 93),(R Z5296 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),Z6212,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z302,Z3883,(R (R Z7486 u16 16) u80 80),Z302⟩,⟨Z1101,(R Z4911 u100 100),Z1101,Z1101⟩,⟨(R Z1791 u39 39),(R Z5459 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 Z2796 56),Z6436,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z518,Z4227,(R Z7845 u64 64),Z518⟩,⟨Z1309,(R (R Z5039 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2180,Z5607,Z2180,Z2180⟩,⟨(R Z3181 u64 64),(R Z6706 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4502 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1418,Z5147,Z1418,Z1418⟩,⟨(R u109 Z2313 109),(R (R (R Z5787 u60 60) u100 100) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3458,(R (R Z6940 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z16 1)⟩,⟨(R Z747 u16 16),(R (R (R Z4579 u60 60) u100 100) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1462 u124 124),Z5195,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2382,Z5964,Z2382,Z2382⟩⟩,⟨⟨Z147,Z3763,(R (R (R Z7425 u16 16) u24 24) u80 80),Z147⟩,⟨Z999,(R (R Z4797 u72 72) u126 126),Z999,Z999⟩,⟨(R u93 Z1592 93),(R Z5342 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),(R Z6292 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z4039 u60 60) u72 72) u124 124),(R Z7576 u24 24),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1147,Z4945,Z1147,Z1147⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2939 113),Z6516,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z546,Z4318,Z546,Z546⟩,⟨Z1349,(R Z5068 u112 112),Z1349,Z1349⟩,⟨Z2218,(R Z5658 u112 112),Z2218,Z2218⟩,⟨(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126),(R (R Z6783 u16 16) u80 80),(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126),(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R (R Z7196 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4691,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1486 93),Z5221,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6016,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3826,(R (R Z7444 u16 16) u80 80),(R (R Z190 u72 72) u100 100)⟩,⟨Z1024,(R Z4837 u72 72),Z1024,Z1024⟩,⟨Z1647,Z5402,Z1647,Z1647⟩,⟨(R u113 Z2617 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z475,(R (R Z4112 u60 60) u124 124),(R Z7648 u24 24),Z475⟩,⟨Z1190,Z4972,Z1190,Z1190⟩,⟨Z2083,(R Z5537 u112 112),Z2083,Z2083⟩,⟨(R Z2997 u126 126),(R Z6568 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z568,Z4378,Z568,Z568⟩,⟨Z1376,Z5101,Z1376,Z1376⟩,⟨Z2241,(R Z5701 u112 112),Z2241,Z2241⟩,⟨Z3349,Z6813,Z3349,Z3349⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R (R Z7300 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z930,(R Z4735 u72 72),Z930,Z930⟩,⟨(R u29 Z1502 29),Z5257,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),Z6136,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3866,(R (R Z7471 u16 16) u80 80),Z261⟩,⟨Z1042,(R (R (R Z4891 u60 60) u72 72) u124 124),Z1042,Z1042⟩,⟨(R Z1735 u38 38),(R Z5438 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2734,Z6350,Z2734,Z2734⟩⟩,⟨⟨Z502,Z4186,Z7718,Z502⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5002 u100 100),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2159,(R Z5580 u112 112),Z2159,Z2159⟩,⟨(R Z3047 u124 124),Z6656,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z599,(R Z4452 u112 112),Z599,Z599⟩,⟨Z1404,(R Z5125 u126 126),Z1404,Z1404⟩,⟨(R (R Z2290 u100 100) u112 112),(R (R (R Z5750 u60 60) u124 124) u126 126),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3420,Z6853,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R (R Z7404 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z969,(R Z4761 u72 72),Z969,Z969⟩,⟨(R u29 Z1554 29),Z5302,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),Z6224,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z314,(R Z3973 u72 72),Z7490,Z314⟩,⟨(R Z1118 u24 24),(R Z4919 u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1820,(R Z5466 u100 100),Z1820,Z1820⟩,⟨(R u103 Z2829 103),(R Z6452 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z525,(R (R Z4243 u60 60) u124 124),Z525,Z525⟩,⟨Z1321,(R (R Z5044 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2184,(R Z5616 u100 100),Z2184,Z2184⟩,⟨(R Z3233 u64 64),(R Z6719 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4510,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1425,(R Z5156 u100 100),Z1425,Z1425⟩,⟨(R u109 Z2318 109),Z5842,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3464,(R Z6959 u24 24),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R Z7111 u24 24),(R u65 Z21 65)⟩,⟨Z768,(R Z4587 u100 100),Z768,Z768⟩,⟨(R u29 Z1468 29),Z5201,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),Z5974,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z160,Z3769,(R (R (R Z7430 u16 16) u24 24) u80 80),Z160⟩,⟨Z1009,(R Z4806 u72 72),Z1009,Z1009⟩,⟨Z1606,(R Z5358 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2589 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4048 u72 72),(R Z7587 u64 64),(R u65 Z440 65)⟩,⟨(R Z1169 u24 24),Z4951,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z1968 102),(R Z5516 u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2953,Z6528,Z2953,Z2953⟩⟩,⟨⟨Z551,Z4327,Z551,Z551⟩,⟨Z1355,(R Z5078 u100 100),Z1355,Z1355⟩,⟨Z2223,(R Z5665 u100 100),Z2223,Z2223⟩,⟨Z3320,(R (R Z6788 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z905,(R (R (R Z4699 u60 60) u112 112) u124 124),Z905,Z905⟩,⟨(R u93 Z1490 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2494 49),Z6036,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3831,(R (R Z7451 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1028,(R (R Z4847 u72 72) u126 126),Z1028,Z1028⟩,⟨(R Z1655 u80 80),(R (R Z5410 u112 112) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2652 u60 60),(R (R Z6332 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z486,Z4132,(R Z7653 u24 24),Z486⟩,⟨Z1197,(R Z4977 u126 126),Z1197,Z1197⟩,⟨(R u109 Z2115 109),(R Z5545 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3012,Z6580,Z3012,Z3012⟩⟩,⟨⟨Z575,(R (R Z4410 u60 60) u124 124),Z575,Z575⟩,⟨Z1383,Z5108,Z1383,Z1383⟩,⟨Z2247,(R (R (R Z5714 u60 60) u100 100) u124 124),Z2247,Z2247⟩,⟨Z3359,(R Z6822 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R Z7320 u24 24),(R u65 Z70 65)⟩,⟨Z934,(R Z4739 u72 72),Z934,Z934⟩,⟨(R u29 Z1506 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2519 113),Z6172,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3875,(R (R Z7476 u16 16) u80 80),(R u102 Z282 102)⟩,⟨Z1065,(R (R Z4903 u72 72) u126 126),Z1065,Z1065⟩,⟨(R u102 Z1756 102),Z5443,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2759 u38 38),Z6406,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z506,Z4198,Z7738,Z506⟩,⟨(R u93 Z1281 93),(R Z5010 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,Z5592,Z2171,Z2171⟩,⟨Z3051,(R Z6672 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z606,(R Z4462 u126 126),Z606,Z606⟩,⟨Z1409,(R Z5133 u112 112),Z1409,Z1409⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z5771 u60 60) u100 100) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3428,Z6869,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z981,(R Z4771 u72 72),Z981,Z981⟩,⟨(R u29 Z1564 29),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,(R Z4002 u72 72),(R Z7505 u24 24),Z340⟩,⟨Z1124,Z4924,Z1124,Z1124⟩,⟨Z1827,Z5488,Z1827,Z1827⟩,⟨(R u103 Z2833 103),(R Z6472 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z533,Z4250,Z533,Z533⟩,⟨Z1327,(R (R Z5049 u112 112) u126 126),Z1327,Z1327⟩,⟨Z2188,(R Z5638 u112 112),Z2188,Z2188⟩,⟨Z3243,(R Z6747 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R Z692 u16 16),Z4527,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1438 u60 60),Z5177,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2324 109),(R (R (R Z5850 u60 60) u124 124) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3489,(R Z7056 u24 24),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7155,(R u65 Z25 65)⟩,⟨(R Z774 u80 80),(R (R Z4663 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1473 29),Z5208,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2420 109),Z5986,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z164,Z3793,(R (R Z7434 u16 16) u80 80),Z164⟩,⟨Z1016,(R Z4815 u72 72),Z1016,Z1016⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5370 u60 60) u124 124),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2603 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4079,(R Z7629 u64 64),(R u65 Z452 65)⟩,⟨(R Z1173 u24 24),Z4955,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5526,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2965,Z6542,Z2965,Z2965⟩⟩,⟨⟨Z559,(R (R Z4360 u60 60) u124 124),Z559,Z559⟩,⟨Z1359,Z5088,Z1359,Z1359⟩,⟨Z2230,(R (R Z5690 u60 60) u124 124),Z2230,Z2230⟩,⟨Z3325,Z6793,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7275,(R u1 Z42 1)⟩,⟨Z921,(R (R (R Z4723 u60 60) u124 124) u126 126),Z921,Z921⟩,⟨(R u93 Z1494 93),(R Z5242 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z6084,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R (R Z7456 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1032,(R Z4858 u72 72),Z1032,Z1032⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5417 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z6341 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z492,Z4164,(R Z7673 u24 24),Z492⟩,⟨Z1228,(R (R Z4988 u60 60) u124 124),Z1228,Z1228⟩,⟨Z2133,(R (R Z5569 u60 60) u124 124),Z2133,Z2133⟩,⟨Z3037,Z6596,Z3037,Z3037⟩⟩,⟨⟨Z585,Z4418,Z585,Z585⟩,⟨Z1390,(R Z5113 u126 126),Z1390,Z1390⟩,⟨Z2255,Z5737,Z2255,Z2255⟩,⟨Z3388,(R Z6826 u24 24),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,(R Z7336 u24 24),(R u1 Z89 1)⟩,⟨Z954,(R (R Z4749 u72 72) u126 126),Z954,Z954⟩,⟨(R u29 Z1510 29),(R (R (R Z5274 u60 60) u100 100) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2524 49),Z6192,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3879,(R (R Z7481 u16 16) u80 80),(R u102 Z292 102)⟩,⟨(R u93 Z1082 93),Z4907,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1785,(R Z5452 u126 126),Z1785,Z1785⟩,⟨Z2787,Z6424,Z2787,Z2787⟩⟩,⟨⟨Z510,Z4210,Z7779,Z510⟩,⟨(R u93 Z1293 93),(R (R Z5019 u100 100) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,(R Z5598 u100 100),Z2175,Z2175⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6692,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z613 u80 80),Z4487,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1413,Z5142,Z1413,Z1413⟩,⟨(R u45 Z2302 45),(R Z5778 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3452,Z6911,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R (R Z7414 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z986,(R (R (R Z4781 u60 60) u72 72) u124 124),Z986,Z986⟩,⟨(R u29 Z1568 29),(R (R Z5324 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2556 113),Z6256,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4023 u72 72),Z7516,(R u103 Z344 103)⟩,⟨Z1134,Z4931,Z1134,Z1134⟩,⟨Z1834,Z5493,Z1834,Z1834⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z6484 u24 24),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z537,Z4270,Z537,Z537⟩,⟨Z1333,(R Z5056 u126 126),Z1333,Z1333⟩,⟨Z2199,(R (R (R Z5644 u60 60) u112 112) u124 124),Z2199,Z2199⟩,⟨Z3260,(R (R Z6764 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4544 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1444,Z5182,Z1444,Z1444⟩,⟨(R u45 Z2332 45),(R (R Z5855 u112 112) u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3496,(R (R Z7071 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34531 ok34531)
