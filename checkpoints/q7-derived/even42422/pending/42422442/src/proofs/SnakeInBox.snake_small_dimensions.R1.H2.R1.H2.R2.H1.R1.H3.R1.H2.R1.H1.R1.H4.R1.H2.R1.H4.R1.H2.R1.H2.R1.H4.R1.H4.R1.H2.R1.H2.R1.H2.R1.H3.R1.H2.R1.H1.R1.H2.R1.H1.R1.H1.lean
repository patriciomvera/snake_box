import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s43313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 57349) (lf 57349)) (node (lf 1286173) (lf 14227767363) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 7822203208151649861676) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 8707655917696434176020) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9740205143286557491204) (lf 3424585) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637733541) (lf 7379508356586416799760) (lf 15637733541) (lf 15637733541)) (node (lf 12027736550504451858498) (lf 1080959575597350958) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 130855843250256) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956871) (lf 3187075) (lf 9731956871) (lf 9731956871)) (node (lf 97318524510375) (lf 8855301930079440338968) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730767) (lf 8855446067257749012544) (lf 16040730767) (lf 16040730767)) (node (lf 1080995317913796782) (lf 9445795912016963928112) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 86321931657349) (lf 107212987531294) (lf 86321931657349) (lf 86321931657349)) (node (lf 29140480991253) (lf 8855337961075482624028) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 107761535320076) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 7986896983))) (node (node (node (lf 1597579) (lf 3490079) (lf 1597579) (lf 1597579)) (node (lf 1288081174635470870) (lf 6641512492847125954576) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 516151) (lf 8264961094718503436332) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 7674638250666331865110) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 3490135) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7181033515) (lf 900799095412162576) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 8855301945472603127860) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145191) (lf 96768029491236) (lf 16175145191) (lf 16175145191))) (node (node (lf 26939175854089) (lf 878296495001272336) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622125) (lf 6420178592157042720796) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 14362001484) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 140750776959046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 11543273516) (lf 1237015) (lf 1237015)) (node (lf 1098981675319459988) (lf 6641602572536254922782) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108007568553951382) (lf 114358605185036) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140753999134952))) (node (node (node (lf 13221568645) (lf 3506477) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 8855139796094808195088) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151792) (lf 7896161321232462676012) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852597349) (lf 96768163708966) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217707533) (lf 3162467) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307651620) (lf 7895909108658213191704) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936859236700815496) (lf 864791189114060854) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 114360350015526) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559503) (lf 774708756306296856) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879702673) (lf 7895981168451274506268) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353681) (lf 96766150443016) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347121) (lf 140753863966836) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 87421443301511) (lf 12080930868) (lf 87421443301511) (lf 87421443301511)) (node (lf 855784546461073558) (lf 8264952079822667284510) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122060556353738) (lf 134149948997646) (lf 122060556353738) (lf 122060556353738)) (lf 8657838145))) (node (node (node (lf 9597689991) (lf 3506491) (lf 9597689991) (lf 9597689991)) (node (lf 125906229436549) (lf 7379472327789397770256) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042054213) (lf 7822239238048180518958) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443547813) (lf 140749300564016) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907278172292) (lf 3309935) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 783709903146827800) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 123157516910646) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833233580) (lf 108863462883376) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14161207443) (lf 810737553593761820) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 8264952078723155656732) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 107761266884616) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16443662547)) (node (node (lf 7896026202252887867526) (lf 13087801408) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 109961766567966) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 9445669792535699652622) (lf 6376054815) (lf 6376054815)) (lf 3391749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072875734867980) (lf 14362894422) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12953559197) (lf 95669054717996) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 129752305074196) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10268778631) (lf 3391821) (lf 10268778631) (lf 10268778631)) (node (lf 11879620745) (lf 7084369458605781860368) (lf 11879620745) (lf 11879620745)) (node (lf 15503794375) (lf 117659421818926) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 1949806) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 3383707) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221903) (lf 8855337958876459368472) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040648847) (lf 963880277192048712) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946257) (lf 114362363281476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235077) (lf 10603749406) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 1008892084881031196) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672326) (lf 127552744914956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 7986667575))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 104464276177038) (lf 8855121781696298680336) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575607) (lf 864785691555921964) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 107762206408726) (lf 1925351) (lf 1925351))) (node (node (lf 5033517067) (lf 3440987) (lf 5033517067) (lf 5033517067)) (node (lf 15772000427) (lf 1008885487811264528) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 109963242962996) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145189) (lf 129753378816036) (lf 16175145189) (lf 16175145189))) (node (node (lf 44531361882121) (lf 900827137522073616) (lf 44531361882121) (lf 44531361882121)) (node (lf 62126769446959) (lf 7379409283991684235292) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750363153) (lf 123159530176596) (lf 53331750363153) (lf 53331750363153)) (node (lf 111225898279994892218925104) (lf 135253889826896) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47830836387863) (lf 864786790262095907) (lf 47830836387863) (lf 47830836387863)) (node (lf 7986405427) (lf 774706002426953758) (lf 7986405427) (lf 7986405427)) (node (lf 778333) (lf 129751768203276) (lf 778333) (lf 778333)) (lf 17181884648))) (node (node (node (lf 11074183301) (lf 3457327) (lf 11074183301) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 6641539514444890226704) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441906352) (lf 117659287601196) (lf 140750441906352) (lf 140750441906352)) (node (lf 7315693605) (lf 130853024677926) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 3342691) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 7084261376612771282968) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249731208) (lf 8855301946572114755638) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1071986469458493610) (lf 129753513033766) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 114910844559497) (lf 819744752580083736) (lf 114910844559497) (lf 114910844559497)) (node (lf 132503030849681) (lf 6715398554930970476572) (lf 132503030849681) (lf 132503030849681)) (node (lf 102158438002440724053245970) (lf 1114120) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 132506789224625)) (node (node (lf 118207768879239) (lf 900819985864613942) (lf 118207768879239) (lf 118207768879239)) (node (lf 1107989974220062870) (lf 7379517371482252951582) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321693) (lf 91268994875406) (lf 6510321693) (lf 6510321693)) (lf 17248952513))) (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 10847144907794593103878) (lf 8855211853688846254096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 100067235512366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 127556503011396) (lf 7986815079) (lf 7986815079))) (node (node (lf 25839664226315) (lf 3441009) (lf 25839664226315) (lf 25839664226315)) (node (lf 61026184060971) (lf 7379508360984463310872) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947140) (lf 8855337980866691924032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211047) (lf 8707800048277673082928) (lf 7584211047) (lf 7584211047))) (node (node (lf 29139004497941) (lf 954852741669879836) (lf 29139004497941) (lf 29139004497941)) (node (lf 92487031301390908245950482) (lf 819740899189112860) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 129751499767816) (lf 134704470319301) (lf 134704470319301)) (lf 1108019665060905138)) (node (node (lf 13745439023113) (lf 13423108168) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 10603823134) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 135249460641806) (lf 15101321375) (lf 15101321375)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 1335429) (lf 1335429)) (node (lf 103364630315148) (lf 15033983072) (lf 103364630315148) (lf 103364630315148)) (node (lf 864795044384964764) (lf 8264952087519248678956) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 942181) (lf 107762206408726) (lf 942181) (lf 942181))) (node (node (lf 9731907717) (lf 3195219) (lf 9731907717) (lf 9731907717)) (node (lf 96768164659336) (lf 8264961079325340647440) (lf 96768164659336) (lf 96768164659336)) (node (lf 14430036103) (lf 7084369478396991160372) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960349040712) (lf 130857453863016) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671480967) (lf 3506559) (lf 10671480967) (lf 10671480967)) (node (lf 131403384938639) (lf 10201169944) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074081079438) (lf 116561655005256) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129856913457) (lf 129755526299716) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136348821) (lf 819749701120606252) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702859460773) (lf 8265096193911231774748) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038389123694614) (lf 135249326424076) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16577781975))) (node (node (node (lf 1409392645) (lf 3211559) (lf 1409392645) (lf 1409392645)) (node (lf 999903581552427150) (lf 6420169578360718196752) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819292319) (lf 8855301941074556616748) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 91270471270436) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 117657408552976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 7896161325630509187124) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974505) (lf 140748495257636) (lf 1974505) (lf 1974505))) (node (node (lf 10035389073414974177288) (lf 1080953530431176720) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 62125695672337) (lf 86871887822876) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948553) (lf 131956428636256) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363561) (lf 8781713142954398154832) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47830836371463) (lf 11677319203) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424633258023) (lf 6715398556030482104350) (lf 65424633258023) (lf 65424633258023)) (node (lf 680011) (lf 7674521152677973508110) (lf 680011) (lf 680011)) (lf 1720445434319454302))) (node (node (node (lf 2617319431) (lf 3424567) (lf 2617319431) (lf 2617319431)) (node (lf 12148121765) (lf 711647911062257680) (lf 12148121765) (lf 12148121765)) (node (lf 614467) (lf 7379508373079091216430) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 108863462883376) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321394720901) (lf 3309929) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915728511117) (lf 6715389545532692463640) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175328511995280900106) (lf 954863182198439990) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13429734148749317144652) (lf 140748629475366) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 936845489248256136) (lf 107212584878104) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751766673) (lf 7822203199355556839452) (lf 106114751766673) (lf 106114751766673)) (node (lf 16309215443) (lf 7231862342004387381256) (lf 16309215443) (lf 16309215443)) (lf 8892402629997261095088)) (node (node (lf 118209782145171) (lf 12214362166) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362526745) (lf 100066161770526) (lf 4362526745) (lf 4362526745)) (node (lf 15101305045) (lf 96766553096206) (lf 15101305045) (lf 15101305045)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 15503581351) (lf 7379481334988652527632) (lf 15503581351) (lf 15503581351)) (node (lf 125908377182341) (lf 8265006131814288850990) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927751) (lf 140750642741316) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603750411) (lf 3228021) (lf 25840603750411) (lf 25840603750411)) (node (lf 25841409253391) (lf 819738700165857304) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 1080969471202000960) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503521126143666995246) (lf 129754184122416) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46731190509573) (lf 878297595452440606) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388627) (lf 864776895462899740) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 78074720927756) (lf 121510330671253) (lf 121510330671253)) (lf 1675403390463279156)) (node (node (lf 1261021641035644936) (lf 116561319460940) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564843) (lf 8855401012569777553438) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 96766955749396) (lf 1843297) (lf 1843297)) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 1335431) (lf 1335431)) (node (lf 990895282651824268) (lf 16107724912) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362592287) (lf 7379517379178834346028) (lf 4362592287) (lf 4362592287)) (node (lf 876611) (lf 130851950936086) (lf 876611) (lf 876611))) (node (node (lf 10268844169) (lf 3539285) (lf 10268844169) (lf 10268844169)) (node (lf 127555161342088) (lf 7822284257551779889168) (lf 127555161342088) (lf 127555161342088)) (node (lf 57729259987013) (lf 864790089602433076) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551800392) (lf 140753327095916) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1187857) (lf 734170311808974864) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 8855446045267516456984) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 963886874261880908) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 140750642741316) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230220957885309074) (lf 1080958479508570156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098981675319574692) (lf 117658213859356) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804653068487) (lf 8707655913298387664908) (lf 135804653068487) (lf 135804653068487)) (lf 17249001717))) (node (node (node (lf 78582687194285503361908741) (lf 3375405) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 352291) (lf 7379400270195359711248) (lf 352291) (lf 352291)) (node (lf 8657575985) (lf 954857684640301100) (lf 8657575985) (lf 8657575985)) (node (lf 1990819) (lf 1343524) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 3473761) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416805) (lf 6346382606463792283672) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035269) (lf 8855446060660679245876) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 9445525690541763067942) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 9664225296) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783085) (lf 7084324429206577840156) (lf 106114751783085) (lf 106114751783085)) (node (lf 16174948497) (lf 81372987424776) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 134156257230956) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546408279848181766) (lf 819754099167117364) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968418967) (lf 8855220868584682405918) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 107761669537806) (lf 1810635) (lf 1810635)) (lf 1720439936224313406))) (node (node (node (lf 4764852231) (lf 3326265) (lf 4764852231) (lf 4764852231)) (node (lf 15369412773) (lf 6420241635954756255760) (lf 15369412773) (lf 15369412773)) (node (lf 1663171) (lf 8855247898978539700270) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 129754184122416) (lf 16443613413) (lf 16443613413))) (node (node (lf 6346382602072256233604) (lf 3244397) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 8264916047727113371672) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 116560447045686) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957302051044) (lf 8560172052492199690288) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10134659219) (lf 13087473688) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 7084360458003596869660) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 7305703361494888349704) (lf 1744981) (lf 1744981)) (lf 7986913395)) (node (node (lf 118209782145159) (lf 1080971125838446656) (lf 118209782145159) (lf 118209782145159)) (node (lf 171528109326360) (lf 8855301933377975222302) (lf 171528109326360) (lf 171528109326360)) (node (lf 6510338135) (lf 107761669537806) (lf 6510338135) (lf 6510338135)) (lf 3260675))) (node (node (node (lf 13745036271623) (lf 3293511) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005875364007) (lf 8855220860888101011472) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 8855337970971087274030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 140750776959046) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387275) (lf 3252619) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957880799342247591950) (lf 7379562404179991855128) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14966988999) (lf 8855392024062220468288) (lf 14966988999) (lf 14966988999)) (node (lf 132507192058031) (lf 140749300564016) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235091) (lf 819741998096760862) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 8855301932278463594524) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 82472767504396) (lf 990909030104334484) (lf 990909030104334484)) (lf 16443547829)) (node (node (lf 10268885140) (lf 1335372) (lf 10268885140) (lf 10268885140)) (node (lf 4362575925) (lf 131951999451166) (lf 4362575925) (lf 4362575925)) (node (lf 12987084341976450695248) (lf 129752305074196) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3408145))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 155655) (lf 155655)) (node (lf 1279055281468375052) (lf 14228676692) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4094009373) (lf 7895990184446622285868) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942032) (lf 107762072190996) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 84122371432583) (lf 3457353) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879637129) (lf 810727102864588816) (lf 11879637129) (lf 11879637129)) (node (lf 12027664485213765386246) (lf 11677564974) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 140751448047696) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938927759) (lf 3219847) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221931) (lf 105563317338136) (lf 131403519221931) (lf 131403519221931)) (node (lf 13624729743) (lf 123158187999296) (lf 13624729743) (lf 13624729743)) (node (lf 1974385) (lf 9445804919216218685488) (lf 1974385) (lf 1974385))) (node (node (lf 99516339658901) (lf 954849988058832926) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557072917) (lf 109961632350236) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 108861046964236) (lf 1761367) (lf 1761367)) (lf 7986896951))) (node (node (node (lf 1335443) (lf 3522847) (lf 1335443) (lf 1335443)) (node (lf 1288081174635470862) (lf 6715299469142098378768) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4228243487) (lf 8855256905078282829868) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 96767089967126) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3539287) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 8855337954478412857360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 105565196386356) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 7305793448880598712356) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898505) (lf 783715955024183312) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189365777) (lf 6641539521041959993372) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395921) (lf 15033172044) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225898279995991999184944) (lf 127557308317776) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 17044108140563) (lf 13087637548) (lf 17044108140563) (lf 17044108140563)) (node (lf 1499191) (lf 6715389548831227346974) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 8781587004781436207116) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140753999134952))) (node (node (node (lf 10000375941) (lf 3522861) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 85771570872336) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 8265096202707324796972) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 107763280150566) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888517) (lf 3195235) (lf 24740957888517) (lf 24740957888517)) (node (lf 90673421184014633310388236) (lf 85772107743256) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8560226109437932765320) (lf 7822284278442500816950) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 8781587019075087368230) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316510998665) (lf 783709901133471768) (lf 97316510998665) (lf 97316510998665)) (node (lf 16174686383) (lf 8855211860285916020764) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069898621072) (lf 107761266884616) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057660081) (lf 8781713156148537688168) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985504407) (lf 12080144436) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220161190) (lf 8855247890182446678046) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 140747018862606) (lf 1810525) (lf 1810525)) (lf 70926084087873))) (node (node (node (lf 10134560903) (lf 3522875) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 774698305845559312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 7896026214343152943150) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 108864805060676) (lf 15369543845) (lf 15369543845))) (node (node (lf 774704907479523460) (lf 3342703) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8707709974640019669132) (lf 8264925054926368129048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 131953610063926) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302001836) (lf 8560181059691454447664) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 945853788350218387) (lf 819740898585133084) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3691421747) (lf 8855247889082935050268) (lf 3691421747) (lf 3691421747)) (node (lf 12544308434414017740820) (lf 108860778528776) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16443662515)) (node (node (lf 7896026205551489900678) (lf 109964249628744) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 954849988058906654) (lf 516139) (lf 516139)) (node (lf 778271) (lf 129751902421006) (lf 778271) (lf 778271)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038557708) (lf 15033172003) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12685058221) (lf 6715425585324827770924) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668560) (lf 134150351650836) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110511187370119) (lf 3440973) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637815461) (lf 7379517363785671557136) (lf 15637815461) (lf 15637815461)) (node (lf 13490512007) (lf 8855446057362144362542) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 1998964) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 3408255) (lf 10671480971) (lf 10671480971)) (node (lf 96218744414351) (lf 109961363914776) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845455) (lf 1080973869248512072) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946225) (lf 8781587035567761784900) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136316053) (lf 13087522846) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 1080949679992700956) (lf 134702322573477) (lf 134702322573477)) (node (lf 12617996332616565440534) (lf 129751768203276) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 13798700558169410289718))) (node (node (node (lf 872488965) (lf 3260709) (lf 872488965) (lf 872488965)) (node (lf 122056462221454) (lf 83572547584016) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953575599) (lf 7822284272944942678060) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 108861718052886) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3473755) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 1080943082922934288) (lf 11745452171) (lf 11745452171)) (node (lf 12101424440460528091144) (lf 954862082686812212) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638241481) (lf 130852890460196) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398541) (lf 79169937760272) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695688721) (lf 711654508132024348) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843385361) (lf 131955623329876) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107241) (lf 140751448047696) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447000599) (lf 864786796906020910) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691307031) (lf 7822194193255813709854) (lf 3691307031) (lf 3691307031)) (node (lf 761939) (lf 9445795892225754628108) (lf 761939) (lf 761939)) (lf 17181868264))) (node (node (node (lf 13221666949) (lf 3506479) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927599370608674) (lf 6715326490739862650896) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1597507) (lf 8855446056262632734764) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 134151559610406) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720907) (lf 3178857) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318390292621) (lf 8264852997332330070040) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 105565330604086) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 130853024677926) (lf 1941613) (lf 1941613))) (node (node (lf 792713258540826760) (lf 819738699561877528) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460909) (lf 7084333436405832597532) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 127552476479496) (lf 14430150867) (lf 14430150867)) (lf 141303419117745)) (node (node (lf 118209782161559) (lf 954863182198366262) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 819741998700740638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 9445480641351349747726) (lf 6241820749) (lf 6241820749)) (lf 17248821441))) (node (node (node (lf 11208351879) (lf 3473729) (lf 11208351879) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 94567664025616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377215173) (lf 864786791067549742) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 129755526299716) (lf 7047274567) (lf 7047274567))) (node (node (lf 17043571204103) (lf 3457393) (lf 17043571204103) (lf 17043571204103)) (node (lf 26941189316623) (lf 8264952076524132401176) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 109964048269376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584210991) (lf 8781587024572645507120) (lf 7584210991) (lf 7584210991))) (node (node (lf 46731190542357) (lf 10940022812) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 7822239228152575868956) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 130851011411976) (lf 117112149942421) (lf 117112149942421)) (lf 2007157)) (node (node (lf 1677910037) (lf 13422362691) (lf 1677910037) (lf 1677910037)) (node (lf 1548467) (lf 8855392005370522796062) (lf 1548467) (lf 1548467)) (node (lf 1827031) (lf 140747018862606) (lf 1827031) (lf 1827031)) (lf 3293449)))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 1597573) (lf 1597573)) (node (lf 120956816359564) (lf 16107044899) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564735) (lf 8855247897879028072492) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 108861718052886) (lf 827459) (lf 827459))) (node (node (lf 10268778629) (lf 3375445) (lf 10268778629) (lf 10268778629)) (node (lf 127555161342116) (lf 100065222246416) (lf 127555161342116) (lf 127555161342116)) (node (lf 8486466154191170060422) (lf 8264961099116549947444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621357445551800420) (lf 134155988795496) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11745222791) (lf 3539327) (lf 11745222791) (lf 11745222791)) (node (lf 7010555477762724118670) (lf 116558433779736) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065159822) (lf 117661166649416) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 70926084202545) (lf 130855037943876) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117110136283269) (lf 864785690750451747) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460757) (lf 8855392004271011168284) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164807) (lf 140746884644876) (lf 135804116164807) (lf 135804116164807)) (lf 16577781943))) (node (node (node (lf 2483134469) (lf 3260711) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 6641530507245635469328) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 105564659515436) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 96768029491236) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 8855446040869469945872) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 116560312827956) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145161) (lf 7674638259462424887334) (lf 16175145161) (lf 16175145161))) (node (node (lf 10035389090457605750796) (lf 1080971122617221136) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 62126769446929) (lf 6420241642551826022428) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027399313) (lf 76974940848136) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074449) (lf 129757942218856) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47832447049751) (lf 11678277678) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258007) (lf 7084333437505344225310) (lf 65424633258007) (lf 65424633258007)) (node (lf 1558297154291384394) (lf 82472901722126) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 1720445434319454270))) (node (node (node (lf 4764803079) (lf 3178809) (lf 4764803079) (lf 4764803079)) (node (lf 11611185285) (lf 7822131135164449013776) (lf 11611185285) (lf 11611185285)) (node (lf 680003) (lf 810743595539005486) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 114361021104176) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 3342697) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812916909) (lf 7084324427007554584600) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925323) (lf 12214435894) (lf 1925323) (lf 1925323)) (node (lf 13429734148749317144620) (lf 7305793455477668479024) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 936845489248239752) (lf 954852741401444376) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132504104607917) (lf 7895990175650529263644) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 8707601867903835865096) (lf 14430134419) (lf 14430134419)) (lf 9445818464107209818288)) (node (node (lf 100615985488007) (lf 13087719478) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362510361) (lf 864777994974527518) (lf 4362510361) (lf 4362510361)) (node (lf 15101304989) (lf 8560081961807954444302) (lf 15101304989) (lf 15101304989)) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 12282290311) (lf 783705505100316688) (lf 12282290311) (lf 12282290311)) (node (lf 1026937276696404162) (lf 8855301942174068244526) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449927719) (lf 114362497499206) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448974183116652550) (lf 3277173) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 8264961083723387158552) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415751) (lf 12885524544) (lf 14027415751) (lf 14027415751)) (node (lf 16175194347) (lf 130853695766576) (lf 16175194347) (lf 16175194347))) (node (node (lf 46732801187861) (lf 810737553727979550) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308953267) (lf 7822284264148849655836) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206549) (lf 81373255860236) (lf 134705007206549) (lf 134705007206549)) (lf 16443662549)) (node (node (lf 84122774184073) (lf 117660831105100) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 117658348077086) (lf 1466539) (lf 1466539)) (node (lf 12987084341976450695248) (lf 114359142055956) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3244303)))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 1597575) (lf 1597575)) (node (lf 1302559) (lf 5756068777307456864272) (lf 1302559) (lf 1302559)) (node (lf 532543) (lf 819749695282135084) (lf 532543) (lf 532543)) (node (lf 942147) (lf 90170020102166) (lf 942147) (lf 942147))) (node (node (lf 110511187435657) (lf 3359063) (lf 110511187435657) (lf 110511187435657)) (node (lf 127555161325704) (lf 8265006115321614434320) (lf 127555161325704) (lf 127555161325704)) (node (lf 40136939708425) (lf 7822284277342989189172) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551784008) (lf 140753461313646) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 9346855575561) (lf 702640711203520528) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 123155503644696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395977) (lf 1008922871206674508) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084186161) (lf 114362497499206) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7822230218758660702340) (lf 1080971124496269356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675319574676) (lf 123155772080156) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116066455) (lf 7674728317161321299980) (lf 135804116066455) (lf 135804116066455)) (lf 16577896681))) (node (node (node (lf 9463472261) (lf 3391789) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 702640711807500304) (lf 417827) (lf 417827)) (node (lf 11806492703664705601584) (lf 1008900880974053420) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 8929278100447367282850) (lf 129753378816036) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932939) (lf 3490145) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926672416781) (lf 6420169582758764707864) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 123157382692916) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960523) (lf 7305793449980110340134) (lf 7449960523) (lf 7449960523))) (node (node (lf 97316511015053) (lf 13087408144) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526737) (lf 7379472334386467536924) (lf 97318524526737) (lf 97318524526737)) (node (lf 132506252353737) (lf 81372987424776) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347177) (lf 140753327095916) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87421443301523) (lf 864790095440904244) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642742935) (lf 95668115193886) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 114358739402766) (lf 1827027) (lf 1827027)) (lf 2105473))) (node (node (node (lf 2617434119) (lf 3359035) (lf 2617434119) (lf 2617434119)) (node (lf 99517413499013) (lf 6641602564839673528336) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 98967723868206) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 130853695766576) (lf 15906676933) (lf 15906676933))) (node (node (lf 702640716170477700) (lf 3162479) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 6936768500368374268044) (lf 8855211858086892765208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 8265105215404137693238) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080994218402152620) (lf 8707746005082144538672) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013707411) (lf 711654507528044572) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 7379508363183486566428) (lf 16174686353) (lf 16174686353)) (node (lf 64327135043605) (lf 96766150443016) (lf 64327135043605) (lf 64327135043605)) (lf 7986896979)) (node (node (lf 6715326495144419672198) (lf 12885426211) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 105563719991326) (lf 516157) (lf 516157)) (node (lf 794719) (lf 108861181181966) (lf 794719) (lf 794719)) (lf 3293443))) (node (node (node (lf 40133315338245) (lf 3342663) (lf 40133315338245) (lf 40133315338245)) (node (lf 8486322024707295297670) (lf 95667175669776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 109962840309806) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 1704016) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956875) (lf 3277175) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 864774696439644184) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730823) (lf 116561118134336) (lf 16040730823) (lf 16040730823)) (node (lf 16175194287) (lf 8707908134668730171440) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339626131) (lf 864780749256523806) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187621) (lf 105563585773596) (lf 3557187621) (lf 3557187621)) (node (lf 1098999269653364884) (lf 90169349013516) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443416757)) (node (node (lf 84122707067016) (lf 622659) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575917) (lf 6641611587432091074604) (lf 4362575917) (lf 4362575917)) (node (lf 1585337444088922192) (lf 130851816718356) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3457297))))) (node (node (node (node (node (lf 155659) (lf 3277079) (lf 155659) (lf 155659)) (node (lf 1279072873654419468) (lf 14362632278) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953559221) (lf 8264925065921484406828) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095056) (lf 114359142055956) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9731907719) (lf 3293515) (lf 9731907719) (lf 9731907719)) (node (lf 15637815463) (lf 7822230214356251344912) (lf 15637815463) (lf 15637815463)) (node (lf 12027736542807803314182) (lf 8855392014166615818286) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 1900648) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671497359) (lf 3416479) (lf 10671497359) (lf 10671497359)) (node (lf 131403519221927) (lf 900803493458673688) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040681615) (lf 131954281152576) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946281) (lf 108864805060676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525703317) (lf 1008913529518686238) (lf 117108525703317) (lf 117108525703317)) (node (lf 7852171301) (lf 954848888547278876) (lf 7852171301) (lf 7852171301)) (node (lf 65426781003799) (lf 114358605185036) (lf 65426781003799) (lf 65426781003799)) (lf 7986798679))) (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777367054) (lf 7084234350616960499728) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 516143) (lf 100067101294636) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 9076590800270807924758) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 109960827043856) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 900818886621462580) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908967) (lf 107763145932836) (lf 1908967) (lf 1908967))) (node (node (lf 44533509398543) (lf 878297594512916496) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695688749) (lf 6715326497336932417564) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418129) (lf 16107044940) (lf 62127843418129) (lf 62127843418129)) (node (lf 111225898279995991998988336) (lf 129756331606096) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 17044108140551) (lf 810743601377476654) (lf 17044108140551) (lf 17044108140551)) (node (lf 3691405351) (lf 7084324430306089467934) (lf 3691405351) (lf 3691405351)) (node (lf 1108007568553853078) (lf 9076734909961325903884) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17181884660))) (node (node (node (lf 11074117765) (lf 3359023) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 6346391609265000529936) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 8855392013067104190508) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 114360350015526) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217674757) (lf 3260771) (lf 42334217674757) (lf 42334217674757)) (node (lf 90673421238059478307651596) (lf 6346391613663047041048) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044945627757707400) (lf 7896071254737473241142) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 9445669805729839185958) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 810737553325326360) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751783057) (lf 94568469331996) (lf 106114751783057) (lf 106114751783057)) (node (lf 1728595) (lf 108860778528776) (lf 1728595) (lf 1728595)) (lf 141303419314385)) (node (node (lf 118208171548823) (lf 864791194952532022) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107989974220161174) (lf 98966650126366) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321749) (lf 90169483231246) (lf 6510321749) (lf 6510321749)) (lf 1729453182927241280))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 7822194185559232315408) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 8264961095818015064110) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074085041038983332) (lf 114362363281476) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 3375473) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 95667712540696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 900825483691229248) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 9445624775231123537968) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 900805692213452828) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 98966515908636) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 114358336749576) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577880243)) (node (node (lf 7896026205551422750854) (lf 954873077803057219) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 1008893184392658974) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 130851414065166) (lf 15101321431) (lf 15101321431)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1138821) (lf 1138821)) (node (lf 103914386137229) (lf 15033720928) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 7084360466799689891884) (lf 12685058205) (lf 12685058205)) (node (lf 140752589652176) (lf 91269531746326) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13490004103) (lf 3457357) (lf 13490004103) (lf 13490004103)) (node (lf 15637717129) (lf 819734302119346192) (lf 15637717129) (lf 15637717129)) (node (lf 118210990497927) (lf 123156980039726) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 2015350) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222795) (lf 3441023) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971407) (lf 954846689524023320) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978771065159878) (lf 13422395464) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 70926084202601) (lf 9076734940747651481668) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 99516339626117) (lf 783720904101576748) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 10469605404) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856248672278) (lf 130851279847436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16577880279))) (node (node (node (lf 2483101701) (lf 3326245) (lf 2483101701) (lf 2483101701)) (node (lf 122058542669974) (lf 5829873768000938803216) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953575583) (lf 7896071249239915102252) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 114359276273686) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3490139) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 9664299024) (lf 15772016811) (lf 15772016811)) (node (lf 99135754491495030974873608) (lf 1080962874132234292) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1908965) (lf 134151425392676) (lf 1908965) (lf 1908965))) (node (node (lf 44533509398537) (lf 107212048007184) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605713) (lf 7822131141761518780444) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192721) (lf 123159664394326) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363565) (lf 8707908152260916215888) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 30238650327059) (lf 878307492130979886) (lf 30238650327059) (lf 30238650327059)) (node (lf 7986405415) (lf 8855211861385427648542) (lf 7986405415) (lf 7986405415)) (node (lf 761931) (lf 82472901722126) (lf 761931) (lf 761931)) (lf 8658018415))) (node (node (node (lf 13221798021) (lf 3178801) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 7084261372214724771856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565315) (lf 123156845821996) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 140748629475366) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 3211625) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 86871619387416) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181279307) (lf 900819986133090358) (lf 7181279307) (lf 7181279307)) (node (lf 62129722662989) (lf 134151559610406) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 936828446616682632) (lf 864774695634100248) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11879686289) (lf 7379481341585722294300) (lf 11879686289) (lf 11879686289)) (node (lf 16309199059) (lf 129751499767816) (lf 16309199059) (lf 16309199059)) (lf 9445818464107210014928)) (node (node (lf 100615985488019) (lf 12214255651) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362526773) (lf 8264961087021922041886) (lf 4362526773) (lf 4362526773)) (node (lf 6241820701) (lf 7305703364793423233038) (lf 6241820701) (lf 6241820701)) (lf 141303419248833))) (node (node (node (lf 13355835527) (lf 3506497) (lf 13355835527) (lf 13355835527)) (node (lf 12282355879) (lf 6715398548333900709904) (lf 12282355879) (lf 12282355879)) (node (lf 117111478853765) (lf 7822284274044454305838) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 130855037943876) (lf 7047274535) (lf 7047274535))) (node (node (lf 25839664226311) (lf 3482023) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026184060967) (lf 98966247473176) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 963875879145537600) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960495) (lf 9445669811227397324848) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801155093) (lf 10469531676) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 8264961085922410414108) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319253) (lf 140746616209416) (lf 134704470319253) (lf 134704470319253)) (lf 64329148440629)) (node (node (lf 1677910025) (lf 13423370312) (lf 1677910025) (lf 1677910025)) (node (lf 1548459) (lf 116558836432926) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 82473304375316) (lf 14967038111) (lf 14967038111)) (lf 3326217)))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 1138823) (lf 1138823)) (node (lf 120958896808084) (lf 16107462768) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362592311) (lf 98967589650476) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 114359276273686) (lf 843843) (lf 843843))) (node (node (lf 110511187370117) (lf 3391829) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044931881714614408) (lf 7379562399781945344016) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1646665) (lf 100067638165556) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 140753058660456) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745353871) (lf 3342721) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651750) (lf 8265105198911463276568) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065127054) (lf 123158724870216) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856716849) (lf 134153572876356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6641530511650192507012) (lf 864785697394393132) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 116558702215196) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 7231916387398939181068) (lf 118211661586583) (lf 118211661586583)) (lf 16577650871))) (node (node (node (lf 2483200005) (lf 3326247) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 6715317483540607893520) (lf 303139) (lf 303139)) (node (lf 864796144030826654) (lf 900814488574951468) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925283) (lf 107763145932836) (lf 1925283) (lf 1925283))) (node (node (lf 909820592747806859) (lf 3408225) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 26941055131661) (lf 123154966773776) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 8265105214304626065460) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908937) (lf 96768163708966) (lf 1908937) (lf 1908937))) (node (node (lf 10035389090457605750792) (lf 9663963152) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11216124826914795126800) (lf 6641602571436743295004) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16175079633) (lf 76974940848136) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363537) (lf 135255500439656) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84023517546408279848181778) (lf 11677491246) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 93696104730988573316399126) (lf 783713201681711134) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827037) (lf 91268994875406) (lf 1827037) (lf 1827037)) (lf 1720445434319323198))) (node (node (node (lf 1543626759) (lf 3211577) (lf 1543626759) (lf 1543626759)) (node (lf 15369347237) (lf 8855148803294062952464) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 7896017207143898185774) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1441840) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293082253) (lf 3391851) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 774702703892070424) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 7896161326730020814902) (lf 1663115) (lf 1663115)) (node (lf 132507057873069) (lf 7674728336952530599984) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675923) (lf 10939990040) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 8855220867485170778140) (lf 132503030833297) (lf 132503030833297)) (node (lf 16309182611) (lf 8707610875103090622472) (lf 16309182611) (lf 16309182611)) (lf 9445818464106941382832)) (node (node (lf 118208171532423) (lf 1008911876090257472) (lf 118208171532423) (lf 118208171532423)) (node (lf 171527438237720) (lf 7896071241543333707806) (lf 171527438237720) (lf 171527438237720)) (node (lf 14832803997) (lf 8707655914397899292686) (lf 14832803997) (lf 14832803997)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503646887) (lf 7822203192758487072784) (lf 15503646887) (lf 15503646887)) (node (lf 954873085387358340) (lf 105564793733166) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986798631) (lf 1622086) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448981879698046982) (lf 3162487) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 91276186993368266130636814) (lf 8855256894083166552088) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040730827) (lf 7896161332227578953792) (lf 16040730827) (lf 16040730827)) (node (lf 132507192090799) (lf 134152230699056) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86321931657363) (lf 810734798842003486) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308920467) (lf 7896071240443822080028) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 8707529812508821061644) (lf 134704470204565) (lf 134704470204565)) (lf 16443662517)) (node (node (lf 84122707067016) (lf 131954482479180) (lf 84122707067016) (lf 84122707067016)) (node (lf 104466222563498) (lf 8855446048566051340318) (lf 104466222563498) (lf 104466222563498)) (node (lf 1585320401457348688) (lf 1212436) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326223)))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 1204363) (lf 1204363)) (node (lf 1288063580368977934) (lf 5829855753602429288464) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228309039) (lf 7822239236948668891180) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 6494001593950499291158) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490069641) (lf 3408215) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 8855301925681393827856) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 7896071253637961613364) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145191) (lf 140753863966836) (lf 16175145191) (lf 16175145191))) (node (node (lf 26939175854093) (lf 878288798419763216) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 131951596797976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 1080980466318344268) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 127556637229126) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822230220957683957892) (lf 11543085091) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 131951865233436) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553951430) (lf 107761535320076) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249001705))) (node (node (node (lf 10000343173) (lf 3440941) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 7822122127965194256400) (lf 1351843) (lf 1351843)) (node (lf 141300197744817) (lf 1080958476085723180) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 134151425392676) (lf 1876069) (lf 1876069))) (node (node (lf 24740957921293) (lf 3514795) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 7084252369413516525592) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 131953475846196) (lf 128106595131529) (lf 128106595131529)) (node (lf 13355938164705535279146) (lf 7674728331454972461094) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 114908697059469) (lf 734172511369134104) (lf 114908697059469) (lf 114908697059469)) (node (lf 132503030849709) (lf 774704902915325980) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085524113) (lf 82472499068936) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057856721) (lf 135255903092846) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100615582834835) (lf 900818886352986164) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 6715425577628246376478) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 1163278) (lf 1827019) (lf 1827019)) (lf 8657969249))) (node (node (node (lf 4764917767) (lf 3391803) (lf 4764917767) (lf 4764917767)) (node (lf 125906229502117) (lf 6715389541134645952528) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 7084369475098456277038) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 134152230699056) (lf 15906676901) (lf 15906676901))) (node (node (lf 774698310208405636) (lf 3211631) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 94568200896536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 8855401025763917086774) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218402152620) (lf 8781532981377116962864) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161191059) (lf 878288799225069596) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607889) (lf 810733699934355484) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308438262509879364) (lf 8560081958509419560968) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7986896947)) (node (node (lf 7895918115861830975622) (lf 12886237248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 900806791993557022) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 114358739402766) (lf 6510338079) (lf 6510338079)) (lf 3326211))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879637157) (lf 6715425569931664982032) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 954858784151928878) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 127557308317776) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 3342711) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122137102) (lf 7822284261949826400280) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027382927) (lf 8855401031261475225664) (lf 14027382927) (lf 14027382927)) (node (lf 16040943791) (lf 8781695110963702595632) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670547) (lf 864777994370547742) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187605) (lf 900805692481929244) (lf 3557187605) (lf 3557187605)) (node (lf 1098995421161226388) (lf 91268860657676) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1103514964915290292)) (node (node (lf 10268885128) (lf 1597516) (lf 10268885128) (lf 10268885128)) (node (lf 4362575901) (lf 7084333445201925619756) (lf 4362575901) (lf 4362575901)) (node (lf 1585337444088905808) (lf 134150351650836) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3490065))))) (node (node (node (node (node (lf 286739) (lf 3326231) (lf 286739) (lf 286739)) (node (lf 1279072875734867988) (lf 14362001475) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12953559213) (lf 8855220876281263800364) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668572) (lf 127553281785876) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110510650499207) (lf 3375437) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637733513) (lf 98965710602256) (lf 15637733513) (lf 15637733513)) (node (lf 14430052551) (lf 116559910174766) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 1933420) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745239183) (lf 3359103) (lf 11745239183) (lf 11745239183)) (node (lf 131404458762415) (lf 7822320290746845429784) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966907023) (lf 954873077803089992) (lf 14966907023) (lf 14966907023)) (node (lf 70926084202605) (lf 9076689904751377694788) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 99516071190661) (lf 10940039198) (lf 99516071190661) (lf 99516071190661)) (node (lf 7852171285) (lf 963856087936237596) (lf 7852171285) (lf 7852171285)) (node (lf 65426780905495) (lf 1146892) (lf 65426780905495) (lf 65426780905495)) (lf 7986798647))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105014031999119) (lf 684626313297985552) (lf 105014031999119) (lf 105014031999119)) (node (lf 516127) (lf 7379562415175108132908) (lf 516127) (lf 516127)) (node (lf 1876131) (lf 9445525681745670045718) (lf 1876131) (lf 1876131))) (node (node (lf 5033287691) (lf 3391835) (lf 5033287691) (lf 5033287691)) (node (lf 11611234443) (lf 954842291477512208) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 7822320306140008218676) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145189) (lf 127554355527716) (lf 16175145189) (lf 16175145189))) (node (node (lf 26939175837705) (lf 864780748316999696) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622097) (lf 7084261378811794538524) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192777) (lf 117661971955796) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991730552880) (lf 134154378182736) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 30238650343447) (lf 878301994572759086) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405335) (lf 7379472335485979164702) (lf 3691405335) (lf 3691405335)) (node (lf 9076798001593970114710) (lf 9445669791436188024844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16510779624))) (node (node (node (lf 13221601413) (lf 3408175) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275589) (lf 6420178585559972954128) (lf 55528894275589) (lf 55528894275589)) (node (lf 140750441922736) (lf 116559775957036) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315693637) (lf 1359910) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 3309923) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 6420178589958019465240) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044949476249747592) (lf 8265006136212335362102) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943787) (lf 127554489745446) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 810731500307120152) (lf 114910844559501) (lf 114910844559501)) (node (lf 132504104607919) (lf 6641611578635998052380) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 114358336749576) (lf 5839167571) (lf 5839167571)) (lf 141303419314353)) (node (node (lf 100615582834823) (lf 864791188510081078) (lf 100615582834823) (lf 100615582834823)) (node (lf 1107986125593821334) (lf 7084369466302363254814) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321741) (lf 7674593210272011567118) (lf 6510321741) (lf 6510321741)) (lf 17248952545))) (node (node (node (lf 13355786375) (lf 3375425) (lf 13355786375) (lf 13355786375)) (node (lf 10847144912193109418018) (lf 8264916043329066860560) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 55530505150469) (lf 8855256906177794457646) (lf 55530505150469) (lf 55530505150469)) (node (lf 7449944167) (lf 1605700) (lf 7449944167) (lf 7449944167))) (node (node (lf 17043571204107) (lf 3408241) (lf 17043571204107) (lf 17043571204107)) (node (lf 1433647) (lf 7084360455804573614104) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 7822320312737077985344) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211051) (lf 8560226095687728234544) (lf 7584211051) (lf 7584211051))) (node (node (lf 46731190509587) (lf 900827138327379996) (lf 46731190509587) (lf 46731190509587)) (node (lf 7717969971) (lf 7084369465202851627036) (lf 7717969971) (lf 7717969971)) (node (lf 12544308438262509764628) (lf 127552476479496) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16309182643)) (node (node (lf 1253401) (lf 1080973874818842696) (lf 1253401) (lf 1253401)) (node (lf 1414164371881738282) (lf 1080950779504328734) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1843423) (lf 134149948997646) (lf 1843423) (lf 1843423)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (node (lf 121506572181645) (lf 15033172035) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 810742496027377708) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 96767089967126) (lf 843877) (lf 843877))) (node (node (lf 84122371432581) (lf 3539277) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637815433) (lf 7822239221555506102288) (lf 15637815433) (lf 15637815433)) (node (lf 15503909063) (lf 131953073193006) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 2097280) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 3473791) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105872015) (lf 963853888912982040) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480043151502) (lf 8855392028460266979400) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856913489) (lf 127556503011396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525670533) (lf 810742501865848876) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996881045) (lf 7896161312436369653788) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248573974) (lf 134149814779916) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16577880247))) (node (node (node (lf 4630585349) (lf 3162407) (lf 4630585349) (lf 4630585349)) (node (lf 122058542669966) (lf 6346382602065745772560) (lf 122058542669966) (lf 122058542669966)) (node (lf 12819292335) (lf 8265006130714777223212) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 134150485868566) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3539291) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 116557896908816) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147973) (lf 12080218164) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 135250937036836) (lf 16175145161) (lf 16175145161))) (node (node (lf 10035244958226898321416) (lf 954842291477438480) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 62126769446957) (lf 8855148809891132719132) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206729) (lf 131955757547606) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107185) (lf 8781695128555888640080) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 47830836371475) (lf 1080959579020197934) (lf 47830836371475) (lf 47830836371475)) (node (lf 7986405399) (lf 94568603549726) (lf 7986405399) (lf 7986405399)) (node (lf 778315) (lf 6493929531958414721038) (lf 778315) (lf 778315)) (lf 8657952863))) (node (node (node (lf 1006706695) (lf 3277107) (lf 1006706695) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 7379409277394614468624) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 581699) (lf 131952938975276) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 107763951239216) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 3260777) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390243469) (lf 6641602569237720039448) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996939) (lf 109963377180726) (lf 5167996939) (lf 5167996939)) (node (lf 62129722466349) (lf 135251071254566) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638247921714299016) (lf 864780748853870616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16174686381) (lf 783712102170083356) (lf 16174686381) (lf 16174686381)) (node (lf 14295916691) (lf 130851011411976) (lf 14295916691) (lf 14295916691)) (lf 9445818464107210014896)) (node (node (lf 118208171532435) (lf 12215148598) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421721) (lf 8855256897381701435422) (lf 3691421721) (lf 3691421721)) (node (lf 6241755165) (lf 7674638246268285353998) (lf 6241755165) (lf 6241755165)) (lf 141303352131776))) (node (node (node (lf 11208417415) (lf 3522881) (lf 11208417415) (lf 11208417415)) (node (lf 11745419399) (lf 7084333429808762830864) (lf 11745419399) (lf 11745419399)) (node (lf 125907571875973) (lf 7896071250339426730030) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986864231) (lf 134153572876356) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603766799) (lf 3195253) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060943) (lf 7084369463003828371480) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 1008911876090331200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927727) (lf 127555160834096) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465157) (lf 13087506460) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308936883) (lf 100066027552796) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 9003074032256896827400) (lf 134705007206597) (lf 134705007206597)) (lf 64328208916533)) (node (node (lf 1677893641) (lf 116553870311491) (lf 1677893641) (lf 1677893641)) (node (lf 1564851) (lf 8265105202209998159902) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 91269397528596) (lf 1826975) (lf 1826975)) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 120958896808076) (lf 16107044931) (lf 120958896808076) (lf 120958896808076)) (node (lf 4362592303) (lf 7084369473998944649260) (lf 4362592303) (lf 4362592303)) (node (lf 942187) (lf 1228822) (lf 942187) (lf 942187))) (node (node (lf 13490004101) (lf 3424597) (lf 13490004101) (lf 13490004101)) (node (lf 127554490237064) (lf 864770298393133072) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535120453701) (lf 7379562419573154644020) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 135255768875116) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 6420178585566483398790) (lf 1335363) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 117657945423896) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978770662473870) (lf 131954818023496) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722695761) (lf 135253084520516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822122132367603810436) (lf 900827139401121836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 846776247694688404) (lf 8855401011470265925660) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116164759) (lf 7674638245168773726220) (lf 135804116164759) (lf 135804116164759)) (lf 1112522164304265398))) (node (node (node (lf 4630814725) (lf 3195179) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 7084252365015470014480) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 109962706092076) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 114360215797796) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 131951059927056) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 117659824472116) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 9076590809066900946982) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605734408) (lf 10939924496) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11879702701) (lf 6715389547731715719196) (lf 11879702701) (lf 11879702701)) (node (lf 15101206673) (lf 78074452492296) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363505) (lf 130857722298476) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84023517546404981246148614) (lf 13087653934) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418983) (lf 8264925058224903012382) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 96766553096206) (lf 1810643) (lf 1810643)) (lf 1720445433782452286))) (node (node (node (lf 2617368583) (lf 3277113) (lf 2617368583) (lf 2617368583)) (node (lf 12148056197) (lf 86871082516496) (lf 12148056197) (lf 12148056197)) (node (lf 1630403) (lf 8264952088618760306734) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 127555160834096) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049477) (lf 3195245) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884133) (lf 7822194189957278826520) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 8855392018564662329398) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823917) (lf 107763951239216) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3422724115) (lf 10201096216) (lf 3422724115) (lf 3422724115)) (node (lf 12953460881) (lf 95667980976156) (lf 12953460881) (lf 12953460881)) (node (lf 8929188018558074372242) (lf 7231916385199915925512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9445818463007429755056)) (node (node (lf 118209782210711) (lf 1080969474624847936) (lf 118209782210711) (lf 118209782210711)) (node (lf 171528109342744) (lf 8265006123018195828766) (lf 171528109342744) (lf 171528109342744)) (node (lf 123160135106716) (lf 9445525677347623534606) (lf 123160135106716) (lf 123160135106716)) (lf 3227907))) (node (node (node (lf 1122313) (lf 3260743) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 8264925050528321617936) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026930679425286276) (lf 7822320302841473335342) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 127556637229126) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365067) (lf 3211639) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169894) (lf 100065759117336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027415695) (lf 8265096213702441074752) (lf 14027415695) (lf 14027415695)) (node (lf 16175194343) (lf 135251742343216) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516071190675) (lf 819744752982736926) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 8265006121918684200988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364932) (lf 6493929530858903093260) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443547861)) (node (node (lf 84122707067016) (lf 622627) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548349) (lf 123155906297886) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922204) (lf 127553281785876) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3375377)))) (node (node (node (node (lf 1335435) (lf 3473695) (lf 1335435) (lf 1335435)) (node (lf 1288081172555022350) (lf 6346364587667236257808) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4228309023) (lf 7896026213243641315372) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 91269531746326) (lf 1892581) (lf 1892581))) (node (node (lf 13490135177) (lf 3424599) (lf 13490135177) (lf 13490135177)) (node (lf 3154485291) (lf 105562780467216) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 8265006135112823734324) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 91270471270436) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361898509) (lf 774708755769425936) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450033) (lf 6346391615862070296604) (lf 1450033) (lf 1450033)) (node (lf 44535388905489) (lf 14227767372) (lf 44535388905489) (lf 44535388905489)) (node (lf 70926084153393) (lf 129755660517446) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7822230220957885309060) (lf 11544059948) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857884217955877012) (lf 6420241643651337650206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 8707745985290935238668) (lf 999917328870719638) (lf 999917328870719638)) (lf 17248985321))) (node (node (node (lf 11074084997) (lf 3457325) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 8264843985735028801552) (lf 1368227) (lf 1368227)) (node (lf 106115624304816) (lf 11543347244) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315726437) (lf 140748495257636) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143965709) (lf 3539297) (lf 42333143965709) (lf 42333143965709)) (node (lf 90671650296583557193433100) (lf 7379400274593406222360) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044949476249747652) (lf 7379562420672666271798) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 107763280150566) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 702645109250031640) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460911) (lf 7822194192156302082076) (lf 12953460911) (lf 12953460911)) (node (lf 132505178546321) (lf 9445408580458776805384) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347153) (lf 140753461313646) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118207768879251) (lf 954862087988478004) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 810734799445983262) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 129751902421006) (lf 1728715) (lf 1728715)) (lf 8657969217))) (node (node (node (lf 4765048839) (lf 3473723) (lf 4765048839) (lf 4765048839)) (node (lf 125905692565637) (lf 7084324422609508073488) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 819750794793762862) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 135251742343216) (lf 16443547845) (lf 16443547845))) (node (node (lf 774704907479523466) (lf 3285391) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707655931444491223180) (lf 7379481339386699038744) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710733) (lf 117659958689846) (lf 59928551710733) (lf 59928551710733)) (node (lf 131957302050988) (lf 9445615768031868780592) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 12013723795) (lf 774708756574732316) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497320592) (lf 7822230220953321111580) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12544200348022960848916) (lf 7674728314962298044424) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16577896691)) (node (node (lf 7896026205551489900690) (lf 12885450816) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 8855337962174994251806) (lf 499755) (lf 499755)) (node (lf 778327) (lf 8781587005880947834894) (lf 778327) (lf 778327)) (lf 3350935))) (node (node (node (lf 9740205138888510980100) (lf 3408201) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 7084360451406527102992) (lf 11208532105) (lf 11208532105)) (node (lf 56630687899719) (lf 1008901980485681198) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257831) (lf 129756331606096) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387271) (lf 3449251) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943849737030778894) (lf 8265006119719660945432) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966988943) (lf 117660629778496) (lf 14966988943) (lf 14966988943)) (node (lf 16040911023) (lf 8781713125362212110384) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283283) (lf 900827138461597726) (lf 117110136283283) (lf 117110136283283)) (node (lf 7852171315) (lf 7822320292945868685340) (lf 7852171315) (lf 7852171315)) (node (lf 9003002017000365523092) (lf 96766418878476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543)) (node (node (lf 10268868744) (lf 14228414548) (lf 10268868744) (lf 10268868744)) (node (lf 4094074925) (lf 783720898263105580) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 140747421515796) (lf 141302345490641) (lf 141302345490641)) (lf 3522833))))))
set_option maxRecDepth 524288 in
private def p43313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeac85850cf807a0282866c6b5014142ae02f90ab216116063ca83c68afb15f42db8580a15742ac41a447988aa11e2865c5d5042543262df85bd0b39431e1f68312a18b10a41e083eb087d20064808800a1870eac13550c18a1e42fe2df859ca17b1154023847690eb08dc43a50bb8c1a418a2c9c5930b8142e60e581fc876f0edc1de83f4a16f240c461861c91eb240447a48758cea21d285ac80f103542ce15683f4a16308dc33b826aa15f0bac13450ab90ca21ec81d42d1809607ea165c2d105960fd243cc87921561a42856c6310e0142a68548696a15722c446850a9a056232a853c2ed04d140be35a84c68b4b115c258902e8b47168c2dd85a4a14b152c2d04f8188aa3e0243bc80510ed1fae45887ea87931a1c0338492878f0f1c1f783c8a14700ec09c905ea04b08d481248f9846e0eb413590310d311fce47c87f2a143003c00581daa13f002c0ee480591be201284ec537204d0e8612b8193073b0e841f5839ca137176c21390998f6a425e7b28220a12b17ac243859ca1271744848c5e50c09423e0e285ed0b4142360c285d50af5422e29a90898bce1822843cca3210b0fe41fd8c1483c707bc6fa41df83c6005c0ef50838832177480c50819bea07ac70b46e38a761f1c30546df8ba21812310c6e30c421b7a41fc8ed107d41fe28a850d0166045a421c871108541f63358696a0f7198c131456b8ad6170283cc0ab01b141de1f490758bd208ba839c10b004d09ee218843304f511ee22a866304c6064423d5071885e0f02837c15903b941b630f86210e0141ae3e5860a9ef73dec17d505d90ca234a41dd05d10751f4634b87d1119541a62168f5f045a419e0ac819aa0cb06441cd50638156045a830c5eb0b81417e05580dc9dcf3ba477587051dcd4176482890aa09b05f4826505b847e4166344827a89e310ac27850558b6a415282bc5e70c0a41562dc850ca0a711542e8847a8c1b17bc116460b8c1a16d4305486392260f9c4388862a0a317b42ce4851921a23fc428504f88aa197c23d85d50aea0852826c5d50429412e16e82e5054e036a824c7c70e023f1e2198fc6a08f10ac38050458bd21812821c0ab01b541062a6876891df240c477503f84820a9c0134875875a09aa3e8c7d110ea121281ec0190c7540ee33b8485889e121281cc3070e0123ce46f88f2a06f0dac1fa5035847e1a1431d503380c24082818cf7d1195225e47f8896a05f010423c4469889a11a2816c44f090140ae4808874849b08d4126502980c602823f7c7ef1051409e2f386048ec31d842e050258706191401a824ea04708dc02d83ab04d220be1ea882f1202214a810c2a50162045a80fd01f025604746dd501f9ae204946c2501d82b2065a071c1c50bda08c206fc0df001a038a80dc52302653e0e2188f82a033404c2fb5017883e069c11050158bf2404e21d88bb117a21b2278c2a506720c62276c4ed0b5a13c2808c5c50be5403e2c6900d8fc62072805c5b5045d112668187bf1a61067e1a3874e83330664007819e888f11241f48446a013012c23a47d58aa613f42cf47d380121f543e95007815e0372802c5f920071edc800cf6311653ffe19c8fa8901323fc4044ffd8caa11ca2b7c3c50b420dac2a5819c8ad315a42b785c0861702c418581168c231e2c30886969ff70dcc1fa4ff98ef61e9a7fbc36b07853fd6025819a9fe7209c42a485791be215a7f8c45508f53fbe32d847a9fd73fac34b48db9202236a7f6c4f309f216542e04feb904e23327f4c663009a11da413c903104d20b60ad83f48fbf1f7c4164fe78f7a313a7f2c253004d1fa641185f90fd222fa7e8c3ed063120667e888189fc71b9418c4fe1916617e27efc23f04f53f760af81da9fb705640ed4fd98ba63d5a7ebc2a5066e0c627eac11506313f4e2078f4a9fa324244594fcf831e05f40134fcd82f206240134f4b8baa3d2a7e5c181004d3f267298db709fa39427e3c5ef022a08ba7e2c23f0d1609ea7e1c40908893f0620384428fdf23e43f748d991f223627dfc5d31719226e484889a9f7b203c45a48a1920a20ea44fc8bd11411f8e3f1889e9f77102410b4fb9867e11027dbc6b509913ed60e281fc9f671ad43d4487390e6240c4664fb186660ca45384faf867e10fa7d6c8eb0e493eae1528314920f1c9c475c907121223923f2c7e511d53ea6203843e9f4f0f2c7d2c3f306393e8e120824307e93e8615282e09f3f1f943fd81329f3b21a4407c905101d1ff643681330fcf1f9c3fe4f9b84a2102c16d4f9987f630da7cbc45908b617027cac5470b193e4e199843a9f230dac7c64f8f87fa2e0a7c6c2a508160fd27c5c40d1f13060c10a4f87842e084c206819a9f0b062c0ff4f83838608b27c0c65f08f13dfe4128f7d920220ba437c7e910dd23063e888c10c393dee7ba87b69ef302247bbc1c703f93dd6487884991da2122422c90910893dce0ac80269ee3152c2bd4f6f84ae0a5a7b6c333083210ec7b5c2231ed3219c7b3c90910313d964888821917a20827b1c909120d3d8621f83eb07853d7e202843e9ebb102c16e4f5b88763d66483890910cd3d5e20782169eab105c1fe8321087602f443682091ea71f9c40a4f51817a08247a7c1331e9b203c48287f89e97061410a4f498b920ff41034f478bba106411045fd813e07fa2fdc5fd0b5217ea7a2c4d30a19) (q (ReplayFast.packedGroup 6 0x1e241b191aea33b10cc8ce51bd884e1ed47b28222a37705a410351b987e60b728dbc54b0aed46d61f882dca367064410a51b1a3261ee28d7c8630f7146b62158444a35710ac18c51a98ba6445a8d3c7890f6946963e5919aa34717943035195a32a13aa8d0c3ff0b96031c8cfc173041546760819074a3371744303519986ae111a8cbc103063146564468812a327227c488519181aa085a8c7c2db231b0aa436c518b80963d428c4c6310db1461e2148f5ea30b109c11287b5230706843bf83c4a30309b4189517f8ba63eea8bec5d3042d45ee2148442a037030407783230446406c8bcc7fb103d45de3279158a21f12dc8875175a2ba0e147f9420f8086067410785c0a2e719544034f7380d23dca134c67704d145c60ad8376a28701ac8a1516f8bda08b23f0c2fb10921f828b6c7eb11a245ae3368696a2d3216c41c82c4a2cf219c21d515f8cc6457a8b2c5ed045d1d8e3b18376a2c722742c45161808e11d2363c663009a3fc2040c6c7056100be0178080a0b305742ab404f8056013c82c515f809a11e22ccc02b0cce04a4387807f8b3201fa7c0c04b1f01217e446885e91f7140c47d50a78ce6429a8aec3850c9a093a8adc36b07893fce7f983d4a2b300cc15b824ca2af225c430507d806e126483e824ea2ab4514466515386d610bc1e251518b6a16828a7c1bf02c541f641388cd20f941862a59060a1cf152c873514d8b761812815d02b104940961c190251fe60f628a5c03f05bd45261f882e09fd740943228feaa28f17ac2ce5145904e093a86dc66d21b520d633b805f05da20d28a1c3110d0b1a147ef5141804e073408b513f88620f1289ec5550eca058a893c6c3224d44ee2148440a27320fc3f051378bee20dc45a513586d60e5a899c2ad0c7544c62dd85bf0a2544be17786f0a25b19443f645758aea3fc2895c47d0a2144a631486d8a24f02b41585125885a1112891c77b0aed44864078f48a1870fb410b405b80b6430a88fc5e70dbd44262e88578a1b7436c3909108a07717c43e7502ba05640ea88ec17f02c5446e4658f7d21bd234e3fa88d28d371a6c07951198082195423b51178812085288ac42d0451444e21882288fe702bc06d47d786da058a34dc7f30fad1a662de86048c1f1a6c3078698a22317a41154f818aea3e02887c067115d3e9e2178fa687970fcc1e5510d8bde08aa885c063118d44268188694a1b7015c86d46958c861a52879c6830925434615a837d0fb121ee3d5875f0f51016602c887a906b20d481d4f518cb611da484c5bb0b7e143a482c42f0785240e26a80269203032c01348ff8f96111a47cc7cd088d23b62e9840d042d237e2e9821290f740ec33b82eb106b21ec41a826891ab409c2f3910091931f2422348c783ba0784462c431117b17bc11748bb8f3e111a458c68b092522be33e8492915b409c2f390f2900f115440348ab8cda23e223dc23d08f522a62018f50914f014448048a580be4342438c7372071092e11a824a849308d4124424f846a093a134c23704d1099e11b8266904721c4411481790e2205a405c87110151ffe43887fe909f22f44274865917a22ea3eec8650fb9216643288588feb21943fa44d1916213423edc8b10fb52236476888c910723b444147fb91da1fea440c8ff11011af648286bc906f241441b47d9920a1f6201cc90500712226482888890bb242442e436991be0da22a4c9030a910a8e48182a28d7b235435e461d91921872448c8c70c392216462861c8b6722bc2d94861915216ca42fc8ab0b65217645285b2909f22b42d94837914e16ca2a4c8910a91134644284d087cf21841f347e190be0f9a3ecc85d07cd0da64278368854720dc15140398fc200e2004c7d900111f5e3eb80088fb71f6c00447dd8fba0022883c5d3208942c602f90b08793115c1e4427b847e09ea83dc23d20f540ee02f903aa01311548044fff88563ffa7f7c4551fdd3ff622a8ffc861701ac18542b184820ac2131c23d04c511d622a84748927115c249437784860dda2abc45b0aad11de22a847688e7115423948d78d0e235a7e2c0731f893fa622a8fe8a1530fcc1f883c2890319ac22790a9090144162a5859ca1d706ec013426b8cda08dc875826aa2070e341fa42e589aa170216fc2df07da0b92880c5b90a2543fe37d8750a1fb05940fc50fb8f2a168287cc195003a036287bc041097d43d62da90f38b72143a7c8c42f1f21205640a83e7117a2182878c8b50be920d64328834a1df16dc2ce50ed8d7e3d12802c5db200943ae81886968fa3190c33587d0a1d316fc2d350e78bd61682872c55d21c722d444ac905112919a611f82968ae305742e0456b8ae215aa308c6690c21438611b82f304d1437e11b826aa18708dc33690c2a0b3046c03f48fd80de08fc1df90588c23234c47e8610a1bb043401350a7846e429a86dc66d215d436605785c0a0bb1b042e047ed8d7e1b622ccc7ed20ba1a522c9c5990b25435e41a861d10ca232247dc5070b81235e22b80710b36124a002c00501e5230e47d88df106621d2403c04b08ed001e33786b90f1623dc47e890310ca230c403861d000e06da28ac90311ad144628885bd0a2924061d6882f10e91fc648087f0a1ab19dc02f823705da1ae413486f1106a2194471485b9212216c1f350af846e42ba869c6b90da5120e2278482a1a3) (ReplayFast.packedGroup 6 0x10247a551198bde4d6a1c6c65d2631056e1c6815a8aeb197c2ba48b1897a4462039c073116141ee026907aa6e3109c7b38f6326d94dbe21692c6a6db178c9b082210efe06842d0536b8b8e14842fc52e58b9e4b929b4c5e90c0d4d9e10a821701563f3a9b2c18f04314d8e1b59064a6c3109c3da507184da41c28d3c5df234d4d7e2e692aaa6bb178c7b38f6304420ebc3da53258b9e4c929adc433022a08c29acc7c126af176c2fb51f7881e47da9aad3510c760dbc7c6535381aa496a9a8c2710df23eaa9a7c8b30bed4c7e1aa86b1263d4d362ec85c90bed444e0eb9112a01f403c11043b19ec61ecc1d8885aa697088c8bc8134a69314d428985b90c054d1e2068f4aa68b17840d48220a68704140a65341866222a299fc5dd0f7a17e480288b30dca3d9c278933d81ca088a99dc5ef2673041411753378bee4cd680087b4a30310bc8c0533388361bac1948faca3f316d42dd877b23f14cc60e1843107814cbe1f983eb265b094416e51d5862a0c6405591d4a373102c8dc532b881609448dcd1b923c94ca62928132a64f01ac82d5325817e0822991c6b10e9d4c863658752a63f035420782511f360a6c1f9808501220e5c0bd903ea6370f9420a931aa63b1054190829f07ce4c6e1d282f4a633011416c8262a62f09ec116415b82b61d8a2bac04b0ae94c56031815903e60782989cb7d017a30d2988c04505354c3e01b864f049940f600d903c8e571944395530da61a28840b58a32a61b05cc0b68a1a88d3190c234530b8d7e1cb4380530989161302002c005036d4c1e0e581f8a60b0eac8ba530394b6031c541448589361212980c6fb06314bfe2f18222a5fb20fc43544bb8cb6010425d8476a5f7115c28652f983962a7297bcaa11472031c53052f58c6a1b8254ec79507891fbe3f792f314be0c9454e52f386420ca453447ef94b229e41978a6e81931fbc06452d380924b4a81ac6bf20694bc611e823f05254bbe29981528e571cac3f652ed8c521b82975c7050d254ba609584e314c52cee5308b3b017e30d203fc0530e3218fc250866b00fd4b9e2ee92b4905320a446c86d2a5cb031c10452e384da0a62970c18b03f54b7e32d86590aed4b762f6879503ae1682362c6c50b8102ce2ea80b30b814b6e2e491baa5b3073c0ea8026a5af176c2e48836a5ab152c2bc52d3872a4a52968c2ab06314b3e21885ed03ae08b2966c5c925554b2e21881c304514b262f681c504554b1e2f681c504594b1621881d304514b0e2e492ab25833ef42fb52bf8b924aac95ecfbd0bf14aee2fd813325731ffc45f52b78b7e16f42d052b584460b2640c85f685870b241ef82c2a5530d0c95452b39ec63d9c213926104461b94958c0e50a2d43a62f590e90a2d4abe2a585eb090e42542cf92ad8efe426e0d0909aa557100c05e8208a55309b418b52a78202124428852a586820542951c5470ac149462139250a54302641ad922ea53f16d42dc9230a53b0fb4944528787f60c84943529b81320d6c0a952998cb21b6c94bc6310ef94a563308262a5271ac43d4529184de0a42947c5b109b2157a18dc5eb0922145a18bc31b07e20c5a946c5eb037e1682945c1852195496e206925aa513041c37d834906314a1e14f82c4a50b09b41e35283830a15e2940c26d24ff42a418a527d839207f293dc65704c549e62e98f8aa4ef0d6447c52758aa6058a939c359119149c62158faea4df1f2c8d1526d88561024935c7cb088549a618f88fea4a7178c213878924a5499e192829f0d9e031c162526591ae22c41e152638dd6498621385e30f6d497e26a80b4a4bb10ac1a2843ea4b7060c10852598a423eb291cc42b247142b631590aca4af174c84e5255864a474a8b8c76522e1214642887b8a4a706cc3dc92519eca08927f1c0e51fc5493692682faa3b7174c8ed524f8856110a926c8211095492e204917aa49310148bd52478f9245ea845c5d3211549162e891a2a48705940ff52418812110a91fc359088d48f62158347088948ee23e8516a4730d147af5237853e0c9416252358ba647ca919c53902a148c629c92309f9702640fe814b03fe056403480f91f9548c637d81070a2548be358829aa45b02640ff522b83421632904c4d5241148a6132877f078d489e13b9070a44b1f6c44852238dae1b5431d522188361ed290fc7c70a6a182a90ec429087d486e0838312a38b464c2c648e79f5a1c942d791c511cd4866128836d072d485e1a98446a1fb068487e520b81a6482a90ac7bb23b9484e08388d4a4230dac907c251072d483637587b6a4170334013520981f602d2903c34d240b0944148520386d60e6a900c65b08f147fe3bf81a1078d47f613983c0a3f721443da45418f8e15028fcc18b0af547de2e98fd9042a010c0678175004d47d632f8476a3e7179c29a8604a3db103c8f651f18df60c528f7c54f02c5226640b88988a83150430551ed8ba646428f5c5d3239547a604481fca3cf060c1cd51e584a20e628d6c407067246b28f1c54b0b3d4786247863aa3bf0d4c46451dd8a6e182a8edc537211147660c5839aa3af174484e51d580d6009a8e9c6eb1f594746044829aa39f155c10751898c4646228e6c5d30f96472e2f38606a387174c8e151c98f9211127d6cfad0f6d471e3e58444a38b222427751c38f9a422a8e0c5e91f0546fe42482f6a35f))) (q (ReplayFast.packedGroup 6 0x3fe42a5854d14154cb65cd8c4d017a0cb41fe8a11141a5154409880f0ff621a421d87bb06861ac43d587790eea0e549a4829b271a1d52621cc4d017a0cb41fe8a11141a4cb414e83430d62516c6218813101e1fec41f886908761eec7aacf550eea4d249cb87550d9614641618137048a01dc14d4f55873a0e6c122836f05861b2c9cb4c43a8b61ac41a18a11141a4aac9af85c31a521dec1cd857b0f4e0fbc1b7854b14171e5c9a482710629038e5cd9293189a02f419683fd0836323414f80e306d603a4406883918864d7c15f94591a511ebe3bd839c81d33d9c4228d1b282e2fda071c41b17364a4c6468f55089231341fe8ce10d6203a4071836597ee346c07793ee81d3313414f8b9b017a0cb41fe841b265a03a4a2e945481c7106c5cd8f550f760fa41b280e31a520e963bd818b0739038e626829f17360cb41fe841b26be20347a988451136216c98e80e5074a0e9c1d480e305ee34b43d78f9486cb0e443d540eda6be34a2074c41b17363d543dd8c4d053e02f419683fd141e282c9969455101a204c7a9884510b61fec41f931d06ca0d9c1d29287057e03a407682f70c921b9437786ed11221d343ed8519005a04da996c0bd265a0afc1228397073a0d843bd885b1a5220349af532d9072210442d8f5306c24d7c1cd877b1a514a4e9498f9125262e6c1fe841b19c24cb46988449066610ec4338f63234e34b4a0d935d17ed4cb6949833d1422283499686d527fa09c49aa532d854a102c99654118d021e5a9aac6d724461dd49aa529388162e6c1fe8a11141a106c646929306d65034a088bf71a36206c4079455241d51a63bf86e50f71519e5fb8d1b27ff519c40d5293a8da32341938b9b07fa106ca34843b08924ffc949546997360ff4a34539188164e441cb547184a251be1a782dea8db32341938b9b07fa106c3dd946b887651a64349467901e51969928d22a8c71abc26354618182348aa2fc1bb20e5517636593f2a7df4fbc40f545b8ef209641ce4f55989a0a7c05e832707fa10ec7aa88690b9a203c4508d2918860afca2cc77b2845515e128839ca8ab05940c582070b9a34a2a29c7750f4d51461cb83f5048a0a7415f544f855a4f42a26c8dd0a2a1b4a9e2d3c50b3d512e97e9286a893121c2605447a7ca4c92a22c77f2455510e12b8396988705940c582070406173405e8c42a88302fc7a7543f87e20b8aa1ec187072d50ee1fe9324a873018403481f6a86f09b41e154358d6a1eaaa19c4870a21402e0c1900b2863024c0ff500b881a10cc92d8f8920be402aa17c1c9091a168aa16c0c10a3e50ae22f84eca3074d848c18220a853024c9ea5427901e0cb4a10542583160db4a015423848a0e72a10c8690875507e12193cea83b09e47d54fe3a4c23f8c97f541b838a4462a0cc3ef072d505e21893310386099417a941581ca08a2a09c5c31f15504621881c3078a4e3ca07c2a907e95036205825d0ef20e6268dc5e31a350ec61d882f6a8171abc3d350eb838243aaa04c1a102ca01dc0fa540784ba1de41ce4f9f9f3e207aa02c6b10e99500e0dd91eea0e7044483954019ed208829ffc6b1069e09449fe91d120b54ff6358834f04a20a4a9fdc54b21194fe62118222a7ef1de431d50dd822643727c6c36d1f194f5608793d4a7eb096c0c3839ca75f03bc21193aea7e74a1c9f8c83f10254fbe410884926394fb6831800b20bd4fae818805aa7d3175c2e053e782f6063401353e59f3a10ea9f1c1c322314f867b4843aa0cb10348324bb7882e10645db53dfa5b208b29eec8fd03f9322e193833319154f6e1f983ed22654f66137808d052d2c5658a81b315954f5e1f983ed07314f56084802699b705dc0134bcd95e6336c0d48bcca7a70dbc3b453d189a61b229e7c36d004d4f363bc87a2a7971abc3a653c981ca04ba9e3c26f021e0c5a9e2c5bf0a194f0610a93c1042d44ce7d1913307e94f0e193832d18094f0602180dca77f085c10a804320bd407e80f8d7f1ca6047c6db53bd825235fa9ddc36f07e94ee622a8457097d346e077822297232e449928d1a873f4e441cf53b787ea3e8c154863aa5f7116497d53b5803a07829d9c35f1cc10ac605882b0a763064410c53678baa4d9a9d7c5e104454eb620c8222a757203c99253a988620fd29d3c34f04a24cbc1cb53a5834207e28d9c40d23654e8e0d985e104414e860c5857ca73f096414d539d81b241e41559180a7370d3c9955399a6920c529cbc34326921d3a9cac6e505ed4e4e31d938f04f20f0a9c8c3f305c54e3e3c787930c754d5619e91e507de4d529c6c51900ee04da9c5c6f30dee18ea89fc36b227d4e262068214a70f14c43aa5385813e4e0e128829aa70317ac289537f88160cf412e82a505b94df624385a2a6931bd437c863aa037108c80d5255884a49522ccc4a90b314cce2f39348a51f1efc99945ad8b5a4a3a83ec64f20f9436e25190da8fa312643e8447b809611ea9b1c77b26c54dee32f8472a41b10949065351867a4d429bcc5d91f294bce19392f2890b014c242528d8aa64a329bbc54b250546f62f191bca3cf10348f351bb880246ea8f2c40b23c942be02b90ae8a93114c2a4436984760da2151c2390545134622884d0a6eb100c97253618bc64d828d3c421234d4c2e340930a84d3017c1345191881e46428d9c5d523654dce2169074a633) (q (ReplayFast.packedGroup 6 0x109414f8323101a204c7a9884510b61fec41f82fb05ea08ec09782c5057e1bbc37680510c9200b412788251efa437c1b3931d13aa23025c8c0e529f2540c64680ef17ee17bc11783e907de44343bd8b91047a004480e839697231dec07281192422313464680ef17ee17bc1178413221a0c8c05e84031722364440788690876340a6c8c77b01be175c7cb95011b1a0bcc3d68d7d11fa3642a81c0e31a0553fe216822ea9f32e6c625d211191a53fc62594eb053e34c421286eb29f20bec42294f0a9f322f4a7c4dab9a62037c3108d230d9e36aa45ec42d117954063bc8775271553fea7d94f8a9fb17b40eb8230a9f710b4a7254f9991a1094a758b9b17ee03bc97f94f79ece53c2a7ac5ef1f0522f607288bc9723100c9af8b90a9e73d4c48854f188065196406946498970cac1918c4aa9df1ac43ab54eda7e20afaa75d211189953a62989462a9cf313405e8b9aa9cb10143e48442a56322243fd84ef0266132c95854e38086412aa70c547201f178480754df854a0cdc16e48e78a4a0cac21286eb11cd53763478296a9b73d3409b54d38b9a534aa6cd0630016410aa6bc1c1221953562e683fd29a705ac10354d180c2019418954cf838e489a1c5c3f307160b72a66d1b50881532e205825b276151fe205825b28fd53260098025032d531e2168442a1331dfc0d09098a98b02fc10254c38b7a530606780b4a97f41cc88654bd89121442a5dc5510f1a1dd49e954b9a4464f4431d54b78f76111a84bc4270bc6425c93054b583f60e543d35417884e505aa59c36b078152c622f8d42a95f036c16d54ad845a01a411754ab8816063406b8210a9533d8c8d354a79c8236dca52c2f31cb5528e8398228a94316d42dc8516a93f018c0ed549d8d4218eaa4dd02120c60b82a4cc4870bd61432a4bc3f305b5525601d80a0a78b17ac9e254939216469aa48c00d022d523e2ab85c0a91b178421391a70366425aa45c42328a152267438e890e0a3a121c4c38907e9521e2958134a90b0aa49e849038bde41cc11885130382240aa2fc5ef045a517c11754838816096c0c68396a9031ad414b547f80760b6aa3ec77f0f71505e15283131f560394372941725fd4c060729300a8f709748dc5479a8a234c2a3bc7bb088551ce00781e0a8bb09e418a5211a4221eeca395211a422340c1a5918728ba2fdc9088d0319c2107ca3987c91a625144646947588560d2c7af4f659eca4832a39d2111a0651b61a58446a8bb4844681834b28b310b47af545585360a4c9f7c06520b51a160328684a7b300f41ce5211886e4844224843727b2323420b92111a62284450680e31636102c1e88ce106d64794a06877527de10c45fb94518dd6346ca0bcf6524c14fbea07863b271e09d41e151fd83a647f29ecc43701c62c6c1e88f9119c14f262ef920c874f0cf415283a6a6ff1b5c9bf43a788660e9a9d8c0d705b54e5e3ca81d707894e360d0822ca6db147c09a53558baa4ec2996c5e3202d4c6e484859ea527069c707524d9a362fda908c40b23a20dac5068a11281a09441a791e527fa09d43ba92230c760aa416e51d181c62c6c1e88ce0a26700f41cb500b83c23f561b68159072d3d56375924c8a9b1dfc8de43a78df63f521b2c3ef06da03a6839822e81c7106c5068a1101c610340c1854d189a0fec196946106ca0dac8f383970ef21dd412280e9191a10bc9c98629226503a614f80e910720afa1b2c11901c61534626832d081a060ca3083fb1422283420d8ce128b647443dd84490d620d941a1900b17ee0e9c3fb88391ea90e9e2f183431ece4bfc11080e503420e9c37d885b062e0a740fd83191f1309fca0c436599c231341fd841b191a0d946268c8d053e3384206818328c20cb41fd925b1f1246cc2da85b91a520e4469692110fee20e415f8245072e0fbc11780e5214604cc14b85191f8a450c286521191363d8c626829f07f6106c2ef87890a8e1ee4372921101ca08ac28b81a108fa1642908c8452636216a8e8c41b0876219c4358f671ec61fec8d38d2d07222fdc2f192ff26c2498411080e50efe1b940d085eb256e07ec9c685128a9b038c5088a0d23a20ccc2a68d30a3a3038c0c1840d2422038c0c1840d1a462844506841b023233848e88d310f9e11242928251072e0fbc1f9836d2526323419b8eed1f36150c06780d70d6a4f6401352939a4614945088a0d0dd64a4c3fb88e50e4a1b2c17180b7019e035c099802701ca03bc5fb81c104514a4e7b38f631a36469c5fb83911a5947465088a0d0a9b060c2068251069e1ac41cb829b23a20fcc1b68093004e033c7cd4391838a07e2071c41b17360ff49498c4d065a038c1c8854d089210ec43393e31ece3d8c5fb85e326c208843bf8c4383424a122a6c39106d6038c2a6826d20e20d0c35881f30531282e2f580728a9b038c1c8842f06d64a4c626832d17360ff420d9465101a204c7b3883f0a9a0fb4136907106864cc418981a117ee039410e454d885e0dac05e94508723038c9498c4d065a2e6c1fe841b19c20e44224843b10ce21a47b38f63101e469c9af8d2d1a52506c2f5854b26da2fda1c8cb9b189a02f419683fd1422283420d932d18860d0c358945b07d20fb42a68813101e1fec434843b0f761eac3ba839126920a6c18c807727911536a2d86b10686284450692ab26be170c694877b0af6) (ReplayFast.packedGroup 6 0x4aa217dc2fd29ce2e6c62691af1a06038c65d82fb108f0f3467042fb9a0610c420d832d0806284450680e319761ac4a0a843b0f760f4c58d81c305f632341a1907104da4b8c1f9837128520c4a17dc0e319760a7c17d88a12aee1f6217dc29f038610c43fc88470452039417d813305ea1b9428c82650e9a4cc43659168a82b10c420180e3197621a4435880f0ff6080c0b281691636070c0fd8077282a04ba8d7cc4d05fa2e6ca738d311a060cb420180e31976112420d924d10ce21a47b1880f2556080c2d48169241a2c6c64693e32ace338287cc04321f10c361b8907081030c3404042fd9736539c07182fd19c255d43e48d31235e3f1c64651af997610048d78c4caaeb55fcaba9573191955d662680e3197610048d7c29f2aea4dbc696841d0dd6177c8d75575883a313414f8cbb06c6100458d8169102a080a17ec0e319762e6c2008c4d29ce56043dd87c91a620cc417e8c8d067e09b4abd95750efe1e743ca8b1b05260a646968169048a01dc2ef8203101a204c7b187fb107e1ec409b8709058556066269573191a544417e957fa47e34c2abec80d1026216c41f957685fb0a7c0718cbb080210b437594f1084a3d8c422885b05ee0d84132939705fa0f0aabdc26d067e10b47b05295807e4a52abcc3c304ca0bdaabbc3e506f60afaabac1c3218955ce19f8446a0831dcc8204301860242a2ab8cf670d3d55be7b38f6323060fcc7f1556d878e160417ec77f1a5a177c3dc42f985fa0f8c17c556b8cae0b7aab4c1cb21cd559e22491a7283634b2ab2c7770f55558e20085cd02e6081a7f1c4271fc54e8e20f93a2aac3152c847555f8cf61e5aaaec80f040d556e3bb863aaab3178c1105557803e004406d5555808a010c1cb5553a65a554685a9374aa9f048c6a042c187f60b02a39d43d28e60372aa6c517090e150aaa5c6c10a2d55260058196aa8f0e6c0248398a87b005400580dca733095ca1e535d88424bfe9ae880ca423178c2138220a3a3109c9ae469f884e4bfa1b3c5310d3e122426140e386ce3f1c0714a9d80fa04d2071c36723a210bc1b595471a06038c58d8bf708324844626832d1422283454e8867249a09b41e187930f1e11241a186b1052609649ed9398953b178c68184191ece4d141108a9d1a594746aa391d11a05551e1b38faf885610147d74a9d83422a72aa2d0a12051550e3108e98aa83121c98dc5eb263554fe32c86e097df06ac0d38beeaa7b1b940728316a44f074c9134261831a09841ce553b80de0c5aa9cc2ab24bd54de120823f0629548e86e9522aa6b134c830553384e20c5aa98c7890f7153cea7987b6aa5f0dac3bc8775272554b637e86ff0c7554aea909078aa533d8ca9486e524c154a620f8f671ec64bfc1d980e510b60a7418c552783a6073401355258c421b22a91c31725a209dc01343b38842178c9b083b3044154860218045073953ae2dc84d5278102060588080a2d30d848b4544ba8964932a21c6b3270d4e562a985c09f2f10340c694429eb33d6492640e98bde3e5c074524d87f610ea425c0c10d9e172c473483d84ca0f023f3c26527290d9e6468367107a4934a9087cf085a103421f831f29d60a7c2f7822f01ca34c421286eb05f6212c3f38d2301824ca2a90d24d107a0d9c2069211191a3134a88829f084a1f2468180e3163646cc6948d230f76484462683fb087621a444a88a10182172c15f824507a233841b592cf07320e5c696951f8ed6059495151e18a26144426991e0a72f10c49cb50658ef64192a8ac77b0baa5452926c83d0f764934a8ecc8d28f31094a3c8bf6a49b20f43dd92112a3a4f0ca8f8bb7189a0fec21d88671ece4934646551faa3a340a8c1c5e3084e460aa88d5111899460e7b38f63230554763e4883caa370e5c330839aaa33188472c55178efe169aa83c4310785230626a8516907b545c41e811924224f0c42088c086cb17bc1b25503881a06341ce80450421210635887aa907b4844a8b93c302322304646836723664844a8b9507189a540c58d8d290ef2340c5088a0d0ed648449e18d230182172c2f795012a32501436586e1250e134c41e88410a26225c3f380e5025e0f440f78ce125464b3c69655198b9614642988d1500fa117c09b87f91112225427585b10ab947f621891fca7530dac9d45507a422545c9e1811917ee23049089517191a109462680ef1a36518414f93c31036207c45087fb109204cc17d85190dca5464a0253c3a786541c63855198d964a1c6815517a47e0d9c20694c724223d566268c8d17ee34c4191829f084a03bc7aa551583223dc27aacf551a35544e3728754aa230c8c646550f8dca24443dc550da8d21e8aa85c293053601947ef5509a2f204baa83c327064630baa82c41b08754c767b193609897037c6c54839a7e20b121b3c36717351bb613283c28763109442283b086cf1bb490894e718964f0c6468437082e0ff49088c4d053e20e47b383791a36216c5fb83610bde4c741f4822f01ca0d9c9ba8d229897312c6814d9180d2076a41cc403101a20e41018d91057d4c762018399073609140b2931ca9f305fc1cd5423853e0afa98ed4ed040536460b2942297231abc3d549d5853e100c3ec881b24991bb65cd811929f248446268c8d06461bb45c888c186be1bbe3e784491cc11bb605e840306f20d9c3bd80ec86cf)))) (q (q (ReplayFast.packedGroup 6 0x4cea17dc0c70d9e0beaaf1c423268957867e681fea67317bc2169338abb7576c22355df8b9e46eaaeec26d2435576e1ab805d1569576632c9297a52e1b62aebc3632b3157560e38277078d574e0c28218aba309d414c4bcd8a0a1d8481e4b15962a2f329bbc5d526ed573e2ea8216a07b261481e863aa9230184a4880a0ab9b09b48549180ab97197413155c980de3f7a6c8c15f07e92fbeae08d90962b2fbc58a55c78c4a1b629d8c2532761571606b90ab830208421dcc4952155057e1dc815eab8735fc6a0811b1b6d570600e8017022d40f681e8021022d56fe2848501097d56f6131804903fd057e0af87658eca0ddaaddc113062d467e200919eab733f1c1af519f8b9a467aadbc5b7212956d60de830ca71b17bc9c655b38ef647629efc1c900c207f26d5c5ed27bd27564ea8dab041556c60d0877f01ca1b9495b954ca6cb175420780d726c9536e05f94db264956be216860cab5b1b94a33c42128cd56ae077934a9a37109468d55a9880e45eaab7c42f2add51963ca81dc9d730bcc75c516782be1d8a02ec05d22cd435e02482da9edb17ac9b8405d81c632ec02e94651a620ccc13683f91eda3f1c5fb4237846e435c1335465a8ca459e8b3805c98af315c1e68c64aa3b56943be546580ba038c65d84370892322c20d83f90876219ca8e843128ca3232ad3c04720bd56963c685510b39568e3c68791244556862ea9060ab3f50f4a4a54d7a0e6535c013405d80ba48fc681559d8a3e04da951c16d2545566e3dc877f2ae1566614f83ff0fb144962049124ab2b187c32e950aaa9b17acaa693809eab003400e819a80bb0174aca8f551a054266217826d084e178c838909907853d56a36805d0812493c7aa46ed9036207c3ec884906c21bb417a55978ec21df2acacd032b271024a6355918c423a64ac7cd23189a1b3c698558d8e1a395aac2c25505255276354949caa631ac414c535185b61afc32e86d8997316a41034985803e006408b483d87ca0d8441e82f48ecf42d48dd46f5901e46ea377c04303290c463b3855306ed03b63dd91ac80bb03b402e95312b0a0c4437780ed0dea038cac68cba8deb0cdc35892f104da10bcac58bf505264d4437a898504aa18ec9c78bd786e60f0a377c311066e038c3778cb917ae56345fac33704da10bca0b4bd797ae0ccc5fa4cb9993e0ccc65c431181c6112465d8a112b220cdc35892f10f76563c188829304aa21ec9a455918df60cdc35892f10f761d3c18b86d50dae09c443d863aab1f562cac6cce1079a340a880c5b52201562e19b826d085e3eaaac4c4b5014115562aa876890a3108442883b4ab0f0a4c866d0cd052156167e3805cab070dd41fa5581803a003c06d557f803a036aabecf671ec63f8aabcc11509e154c602e8fff01d951e637287b0a6530cac99454678bbe54c202ecc8d01c632eca3c805d17362edc1fc9466a8f301740768c8d1a0653f41a588c928f153f61a594b6a88f101c0dcc34b243906d61fe9446800706e400181b4a8d7121c26348778eae14043a7405d90ee01748b3c0e31dcb211c65d4877a9fa340a17cc45f1da90176a7e805d191a109417c88769c4f094c049829a90ef1eec0718b9b1976340c200946a80bb459ca7e80ed00ba1ac443b81c3086228445068ee50eae389c3a74ee58daa1b5c9c787a89c4f14041144b198f2a1ea243bc0e319762c6c241c3d31a050be61938d0280bb10c41d194fd1632070c64694fd1632079c224821b2af2389c69886eb1e0608a407285090a023b94776805d0a5642ac17c8849121e4f242418877037155e6645832b1a012c6607186ef19162c641958c70a2cf32340718cbb29fa1094076834f08922e6c18f84310802340ca32916696332c6465c5575885a3f02ab8c3e506c255e2ab6c03b01b5544630f8700a9fb53c407654f7885a10faa78c34b29cf10b47d454dd86e20f12a32c425108a3d8c698946506561baca7e81d701ca55b413282f8a8cb34c49e48d2ca73b3d9c7b1869f24c203949ce541580ee0914a6e540582e635ca9ffc6b30ead4a56149929505313db620d85e30f7e3db421d80e510ce3d9c7b1822126c249840d0877f0dca3e9a9cec6e506392c6668083d316314c0628c86cb28094b961f583c4a2733d8c9064dab87060df489c82be93ab0ffcabe42fba46e4fc497240ed85f6539c5cd8c4d01da36ac68189d5191a539c6268d03065a0d0c6bf80e319760464358884704da0a6401d939c93ab2fdc19680e313aa32ea6d5cc4d1736539c6d5842b06b22fdc3e494f70d3e4c041f6923c9b5731340718cbb17ee3234a8889d588460a7c2018d1b13aa206c40788a104060e061c082be81db03b462694e7023211243e78daa8dff09b47d340ed85f62fdc5cd8c4d29e2323419f842b080649fc67080ed2a525192076cc4d29e2323493f8ce1067e10ac20187bb08820fb49ff84270bc62844506869f274608840728d2d03420c6437286ff0dfa50543bf878d0f7218ec48586ad101e1eac3bb80eca82b17ac3d485a10d5a1544a96527f884e178c19f842b04da505493f88210f76244422083eb07da0f0ca348314a9e303bcab894f0aacf0d64a5b54298d6a0a6293fc42f04da0cfca0a882112224d84930877f0dca49faa0ac33f084e178c34f822101ca06848b4d169230146be372874ea2d30fcc83842fd8df6) (q (ReplayFast.packedGroup 6 0xe7c28c85310e9613fc39f874509fa13dc3e4877b2a424d54b23830b00a60434242405381ca2e7c14d8fe900a50e7e0158703073e1d043a391b30b310e7e015817f0ef646cca9593bd01ca1eecb23960883271724521417f805617bc3bd817f03264bec3a5873f2655064e205839f07320e74121819306c90e7e2058111021608f412d9073283e53e20bfc02b022204542f7817f0e961d1414c96611ff105fe2f792fb00561dec0888115073e597c3a38669074241cc0bf839d1fd215f2b2fc5ef0d621d447fc92ed2cbe0a621cfc02b23661c0c35784c709921224236839f0e8216621cfc75125ea0e7c14c56558a4614a45be5355881a4d5288ec54f223958f62538f08805700ac1a7802b2c6f1ac49c14929925a146c49455f9a7ce08521c5c40b04b64fd41c58396abe30ff41045079a0f23c3c24d8f1ca2ab090416e448580fe121402380daa0f312842538f049caf060c0ff4a4f8cba1b823e8c6b10ea116661bc8e7b1a923a14254915504ae09f483c859880571ac4015874b0e7e13f414d825720be01fa185c5dd0bf24acc459402b86164fdc35895fd0f9203943dd87030fa21d041a18a4f27da00acb1b8e56949f17bc52793f70d2a00aa527c0df20be1034a758f971ede14341b58fc48fa30c2c9fb86b12bfa1f2407287bb2c620a6414d875104ae0964976905f0dc24ef43e895f91cfa351c73284a72be2293aafcd5fd01ca395eb2a851b149e4ad454a47d18bde0e7c7a240539a82393c72b8fc900a61f42a90d52120bd21ce20693e7283e57e234ad6412c7911a614c875125da3f7a015ce811a8e36147328e7d1cfe00ac27384a70cce1a544398468ac13176c2fb88b3116a3d9c4079608a29f154c8a74b39acea2ce41938b32aceb0cb41918b4aacab57c452856378a52148caf88bdcac17171c2e28aa6ac131a7cb2e55f1884e4b9aa29c0df277a35fc7278e531a82129497b53f79fd211cc804865f0739408e33990228caf194c32b8398a5d3595406f873b2be24ba28fdd61b152d141eb3784748a07195423c430b8d6614c418584c6877b171467d43b5884247ec1da430bac120d0c3a086b30a62121c244806d0a0e115c26483bd03fe07f40c3830b1f8a58dc14b810b047a43aa185c1fd1f06514c4c2830b11fa4f443d3877527ed0ef603685070a06115c1de8fc50d8e0a5a1dec36b28a608fc13e83bd0f4e1dd43bc863b0d920fb405883f106160e5c1e2804b2a4d0ef61b5879911fa0ef41cc839d045a103402595c1032d45567428d491d0e38e4307863f22a9514e7b78297047a0964b0593d10c764e3ca29560b87e202c4b05567381be361a8aac02d22a95826359829b0a625822b38c5db0bee22cc7b3869f14ad0e7e283845700d604548399317039a3f12026c04d073d0e2e205838aa66f176c99b566f881a0634b0fc04704214ef6b0f93bcacdb1034a0f839b073208f49f3566b86b60542b34c8fd0b39599e209966583420b22b31c423059119a611e8668acbb597452256618d12597e47e9316ac6308f4b18565d945a4dd4528565b817e2c7ab2cc32114e1595e06f8e571afe394c6a084a902524bdab2ac0df1caa352473d8d871d0a587c25492f6aca711dc008863a9247594c4918321123d594e196832713195946aaa80e0a23b0db488e52f58c4e4bd28a7c36d229d593e675851b19e54bb630f92ecac9b106421d564b808211dab24cdb7024204946a356478b92171c5c656458b8e2ab2b21c00d0016045ab20c51b0a522ab2b1fc52319c958f655285231a194ede20593b6ac7722542ae5639837e07e2b1bc1ff03fa05dc0f256358b9217145ca50db9caa39ec7238e851b7a436c733563399964e8c67f4cdb8086336ab18c23f052158be4079374ac5b1acc26486c7053558ae78d8f2309423592335ce850cd639d2b14c65b08e519c6090811d1a65121673a8d491d0e3a247428e670ce21284242863f10f1589e1fe83fb1689589608f81231a65553e40c8220915736f47238057115536de6db954f1ca50b262ee82c90441588e06080bd16554c1671c8e471b0e3a2c70b8033260958860c3817720e50e7e205804700960e7a2cccd871d0a39ec7448e471d0e352431f80510b31582e11e827d228252ca5cfcb9f2c15587eb0f8d85024e351ab0fc12b025a34ca9dece53277a3502974ce871caa361c73d8e6705764ba2b0ec4bf0cb61b82b0dca730642298ab0cc0bf1671585e2e38be8ac2b152c83084f30b3d584e2e38cf2915739ec7338e471d0a3a3425188aaac2314a4686560f881a4f3e7d193cf07e9583643285f8ac172e945d9832314993b2e17782eb1d95582636384c8ac0f148c61f4b9fac0e2e7c1938a44ac0f0c841968a46ac0b177420c96038bf22064111407f9cea352472a8d871d0e3a14015812700fd580621192e6abff105c9268baeabfb171c2e28d1eabf714e406a8152abf3086401385b702c54ad62ee8419256957de2df8516abeb0fec53555f380fa14a425555f18d663ff2af7c5d90b114ed600a93b49fab09447ea4fe39ec63d9c152833b085e3f8aaf6c5d5232157ae2db8768abd3041496442258bc206cc112555b8ee6556aaf3d3751f3a493241dd23710764832952c09925490dee20b85e30f7e0cbc14f920d12162284acc837b058148a62f18f671ec6211411087b905ee068491455e58862) (ReplayFast.packedGroup 6 0x1f3c74755c7ab8e3a1239ec73d2db33a1422a96d72b8f1264733473d8e7a571a975c66725d55b5e22b8e74adab3b5c24d8ee0ada7438c2af56d1905623cc3b856cf805a4572414c647006e0ae4414969cad9b0d0408395ccad971ef450c56c994321ef450856c7875a20baae3c6332b8d5b1622b84552d87399c73a849b1a9111ee2ee841f08f537b65048959004a006c4c581dd035237b2b60c433045d4bee2f392fa9eff3dfc8ae56bf86d6102c90756bd847208ec3ec56bb880a5a5ab5cc34d04a20b7ab5bc3330e4d5ad629996aea32b02fc8ca56b388ae1154b58c6b5013e1312b57c45708b217bc082850e888b101422256ad9dee161c711523d881248f2769ce551a9204846de4d579da6355ab55c40926cd5aa62bc91f50af5544635f95110db14ee635793b8ad4f13846925251a6c2178c92842cf808a0b3c09d905ead4b1f3c3d1402f894e00ba975c63f25d55a8e3c8859c846f0bb435c8236ad4319dc857969f9efe4c3ab4ec2b904995a6e32f9520ad331f0491056978f9248f2b4acab70d9e2ab2b49c40904215a4603984f320c15a3e2038353088959ae04c966aad1b1bac802568b8832177480a56898bd210b41164d6d9ada3c82b43c79d1d1d5a162808f3e905f20bc8584d6d9ada126c78c56839efe2292b40c061014159fe1c282b9049559f67548f392cf700dc8ae56798f2a332ab3bc3851e2959d69f28f48ace70e14543565f8f7a3452b2cc5dd0f7a595e2fc900126c1594620495ceac9316fc2dc85769a1717948f14aa39a162a8c28d8aaa9a1714a42918d0aac6f10144928440a5d3176c9744aa18a4e14b455041498292111aaa4c0172a91533620394ccac5b10144928442ac130814afbcfbd0be954e687185f49b5710b46d5552b834e107c16455218ba23dc2a80c7c917215316006800b012a578282ed2df20ba1b62a3dd1bb216a4d12a29c52f204d513e197924ca3b30dac8ec4863853e218c906541f8802081a76cc425266d3b4e76c84a709423b4aa01c5cf29894a0e2ea9282a73f0ff4a294225883e08929b1c17928054cfe2069362a5b7100496d5311821a54e22aac3750aa94ace37e944ea4cb00b471b5233884e4cfa8c2c5e323094756a9b91d4a283178c959512780d24502827c07124c9400e2108c5c877704140a8402b80560eec1aa96368fa3194ca3d43bb87761cdc37d87310dca00ac3dd866905324e7c14d82570fa2041408080fb2286449c206904f26c657f48015127805603ec39b853901c2054a827c36b0de654049c7938b0aaa009a801c469084e25c621289708fa348cc1dd44698bb6400c2fb43bb80560d6c015853902a203ec080810702a654ac22b87d1081a0344b36941f0f3e413c3a884c9224e4bb497a95210926009c2a98163053211a41dd960e8fa300ac29c815101f6054c3e8873b262154ae015853902a6144407d81012a561cec82a92f526224e249f395c38c4a18cc3705311a6220382a95c02b0a721f42a90d2f527ce594283cd0792c5653e66b084a31acd37961cc8f81072d3746a528dc91bca0bb46e854a59d96529475a54eb8b9225baa5ec403041152e61f483c4a4671cdc9195453880630ca919d23300554fe60c3825b072d453e0bb914e9b6f197c7f848d181de5802455c41926890ede0398510809f03bc9fc402b809e0d3c02783b7009e00ac9c1840b0e8a1cec3f59131073e115c33e86a70f3a1e7ca2947eb8e8a1cc4288468b8bd6167a338c57527ad16ee2dd95f689f301c4249447baa9e17e203fc5dd101a203c7b388b5044604942fc404f80561c0c3e4807f0e621cd437d873708f646cc027447b825a58b46a48e7b1d0a39542548a612cb22a5203fc02b08f61dec35886710a621d2c39f91b301be1a2c03f8fe909f213cc2b5839c8ce311ec35891b300561c0c027447b805611ec298874b0e8a4fdc3454127ab8619c469b81271ae11a2e6a48dbd1d0a39547338121094e2a9223dc02b0e0611ec358804f9a9239ec74284a91a9236f4742860f11a21fac027967288f700ac288840d0d6211ec38193f71b6e1a2c34388aa88f7440420682172712010c28894bd0d5e1324243847b1fe215d431187a707320dac3cb4db7a202085c28894eb287a4e04249412d9b6e592469b812d1b75516615786c89dc7232c35c88db225d3b6676c849b1dc509763bc825ca8a74f4c6ae404d809a11d212ec25d0cc9357631d82a9297135661fe90149aaf35746ab84991ab14e6e30f8492a6ab16fc2dc857aa66b100c10350bfa17e176c98bd60d12214ba699a85f8a2ab176c80a50bf8bb648825e6c4d50a1d24961f783e9073124867e2911300e5166685f85168a9b007400780dc890b139c6c2430b82ba065a015c02b0e6e0c2c1dbc73127050e7e11e9154861700ac39b86f70a121bec39a873101ca0c2c1cf87c923661eec26396571ff215345cf439fa8b2044408591b301be4ef42858509098e58c414c829b04ae450c98b8fe92a4e514c4f0892506422482185c02b0e6e1bcc37b86fb0e620c2c28585f1073e175c14c939f22862f3481e878f0f4d0e7e9f68081081a084414c829b22860e541db87a6861700ac39b87350e620c2c9748509098d0c2e01580810e6e1cc420693a902ff450c14c405388364012015c05300561cec3a09382805700ac3bd939b00a705fc01587bb0e06))) (q (q (ReplayFast.packedGroup 6 0x22cc7b187b7084a10844d3472d8e5a0f6c48e80132d263eec2ea95930bde1cdc834472d9b6237ac4f1897f07b6004c01080db1d061cb4818491d9b62278c2ed86e5123936c6b628deb13c625fc22b802500361164010893b12b2262cb688117136e143c07785eb1b615b4637d83daad8b10b43dd8deb13c625fc1ed968f0026008406e86330c4a1b848184deb9bd65a84a7556c18f9248f248ed049123a17e26f5c6e513c641244bf9005084e37aa4d6c9ad0bf125c64f185db0dca4c5c93089710f6d5ace3e0805293c75accb60805f13c55b06b59851b13d95ace4bf93b907b55abe3e4968ead5b0d641ed49299252148c29489e2ad431eec8cc49ad87b61b944598f6313595a76202913a92ff0f6c39c873512fe111c4f0567d8bb61ec24bfc4372cfa1464372904912fd5a162109004acff265c96d567da9d60f6c39c8735088d59de131829aac13040cb6054e786a6539aa75c7c113c126b63db841b084a1bec4d654c9a77227b29d5c419289d45ae73f91239432268c36789fca0631154242c48513f925be4c5896f127537b620b843a890b39942428e7e93eb1ef4213846893e7026c0a84267a2d640c413349f18a4e146c4fa49e782ca02dc10249d9881249c24c0d2bd26e90bee20182fa92ff014c4f0491d91663d8c48e496f94124ebc4db49519f3e088a1edc3092d921b94319862d0e020f6c7e383091422176c48e8911104221944a8895d8b8e17da4a8c3091422176c22b845508b62604213822103421a2c4f9934512a24a0c4f889338b8a17da48ed26113150f6e319862d0e023f1c1848a110dca53ac4bf896f2d9224b4319862d0e023f1c37294eb0bb640142fc83db084e22d448e895d27562602496c92d1266148c4fa497f8612284402f89e712fe278c3de84270a4240124b7c45b08aa18b43198701020e115c29990f50982026c89185791f8e116428785eb12de27646f65123804a004c22a845b2992448c0ca55ab881210fa7c9c41907fa3e4a496c521125953362e48f9ca83303bc6d64db183ba28240d48db0a74317241fe968aa5f757dcab15177ad661cca551caa31543148455050d5911a22e2869c8191155429eb1788b4a093171c4fe4f9d8bea3ef496d4819903217d279ec4232b553b3ea0c84409d9b10c40e1915a9d5f1dec9d04ead84da0a4a755d563113322642b04ea9880a480a6a5c49b1a953a8604d81fe9d3f3e741034e0b8a723a0a6f5d6af1315378e21483c0932f3ef42fd496792ce278c06389969407278c29089e6925b14b449649d9940605ac4ac499b884a11a2479c1a10efe168a471c09b1cad229629185f890eb06847a348338bb65a623fac16b2c110c2690f87331066179c3fa86330c4a115c00d801308b21154010852f28a6130428792fb0b86174c07286d901b6229408b830910ea0a3416f48a58c6614bc30592fb0c5a412243aca19127627f44b789a30a4a4d02419c5e70c6618b422b84590a6e143c97d81070e0120a63678d8a8feb017c4f6845708aa14bc25f473d8efa1eaa399c05f13d919deb568ee08c8f10b48b24617a88e3f7a225c35d119103ce47187f501e5092e21c8e4e846f17a40a4c5d30c0d017e22a8e672dae017c24b8e7a80bf3a8411b96c52db20a34147873d2dae092c02f8ea91d621c6c21c81490e6643547554149888e276202fd6d70496017c75082370e7a11540a48f191e765b44b4e88251bd63df4853968482933a8411b96c52db20a34147873d0872052415c871b0d622764a66899a82933a8421c96d70496017c0a496c52db21cf424a801b00261154788879b1d2e21d41d688311066209c42b917707ae36a40f396e284973a8411b96c52db20a1c39e8ec91da21c6c21c828f088e1ac44ec41499d4208dcb6296d9050e0a3439e845502923afc74f8ec91d9a3b44323838508961c6c415882911e6185c3b841499d4208dcb6296d90e7a5b5c02f8677049620c485781491e79092e1468455104e112c758824b1149112e705844b1bc52296754871b1431092e41384550e061ccc12588a521aa3aa2452c8271c1622946f1d67b1e2122964138e0b0c9a145415c90d284973c4c75596d11e6d0526b6c86b12d0e5b5c33b8ea1215e017c85382372d8a5b64146873d092a006c0098455087222940a480a1049637142808eaa8497079c6f183d910aa209c705864d22ba092c01b82b91e21382e78a96d11e71378e1c183851c1607cc7174149827e05246f1871b13b13a86b6296d90c930a3c72a4237ad8a5b64143828d051e5b5c22a879f0f3a08dc76b8ea11d6a3bd477b803700be59f211bd6d90f3a1e7cb628287051a1cf4b6b84551d9e59dc02f96a11e7a20c441382371d4a3c54225c6492cfd08deb6296d9050e1e74b6b873d051a1e7c76786772cee017c79e8831104e1154b50844b0c8e5b446e28ead1d5e1d641d68501046e3aaab68c2b9261d3cf685388751e7a14046f456a19e223aa474b8f39006e59f67bf8874acef5b5c39e96c52db20a34143879f0f3a3b3c33b8455215e20c441396772cfa3c42b3bd6d70e7a5b14b6c828d050e1e7c3ce8ecf0cee42bc418882708aa5a8432482b904965a74b3b56a1ad8a5b641468e38ad3b0ae4b504ecf88aa3afc74f8ec91d9a3b3c32780372d3a0e143ac96d0adc7051405056e18e321a4ab6fc5011e255b762da8214adb7) (ReplayFast.packedGroup 6 0x1f3c730569988be399ab46c43329d559b622f84aaaca74dc44335621a63614440d086e5212d422695c813490b3146484443d790b20f5aabcc4090ba645f4abc8214ac1f17bcb06c22f295a448aafcc5d9126557862a981cf0b41570e00e80172771568e2e49358aaf35a24a629372aab71774027554f817a20e4966542787fa02f4a1394bc9d6f1f0475b50e3890e1a2a2b0c5470bea438c2b04959854a0c4c7d0895905b554be15280cf021a497a079c0f30de154b622f84e8aa4f3d9c7a35523816e3f62a75c5e920ea004c11654d78a5e182a6d9d4911b65226644c82069d6f106c99b4eab8b9a05cc75548f583525382166c2cd05ae0fd2412d15d0eb2209447a878a9c4b0ebc1d58eb69c3b38941d68e1ca99302540458026a2db242484a40518f2a072c2d1402f8c8601448b6802ea98b02ac0218012a97f08bca53c3e9042d40fe314836b0c56187c81f54a38d7e1a0c31d45698ec215a43be51b18836177c8d88590825f04bc7a68208a93b1f1c399545f8a8e17642c5505f8bca44127b9c5dd2a9e17d209ec13d20bd004e0098f72a7cf004cb554dab802636aa9edc01329894f560099652a79f004cafc53b9802659b29dbc013276d35760098d5c90e7004c4395393802658829c7c0132bc14e2e00993cea6cf004cb074cdb8026336a9a4c01327cd4cbe009955aa63f004ca9352d98026535a875c01321d548be00995a2a44b004ca5f52238026548a907c0132a5d482e009952c9207004c48151e1802647828fbc0132715475600994a2a32f004ca2f436580260d9286ec01321b941ce0099072a2ef004c9ea512780264f6a891c01326cd448600991d4a06b004c81a509f80264c7a828c01323ed41260099222a07f004c9c9503d80264d22818c013271d3f9600992d89f9b004c7e64fcf80263f3a7e5c01324153d960098fca9d9f004c8934deb802640fa31dc0130c75009e00980269b5310147674d9d808211d26abccaf182a1b3c65e4a19802658c4a4e4a11ad064572504c145292927b601e806303e6028203fc41907fa1724104880f00fe50824f0c16b0409274e199852d202926de00982e105ba02ac7f249a3891e43a24c5c3f307da0e5a480c01301a224024acc0130cba40d2273c00f213d13864ac84e71b4213846ce44e789ca139c78449599e4a36a42718f10927714cc26446378306483a242c1651e91116e18f956e88af161c73a4455846a193c01b922486130cb4926405f8a325832009d17700250096152863680430dac8c14013804a004c18494eb1421004e009848480370ccc3944013804a278402f893b0836004c4d1832d249a21b443285fb0a3214b429494c91431004e009832708aa26dc010958b12b2176c4598f632d321dfc7b389d308ae116c8d39017141241444c54013802626dc00d895888ab41249ac401b80420f44ac589d28027412420d805f08ae006c009845526b211a445986eb1ece286468d898b1bd602844f686b1069e355a765c5190a1925be89088b4925b0a9419d831891e73d9c7b18f4711e65a6236ec31f063118de21991968c671e54942462da56a420c17784688c4b149c30bd3172419017e02f84850c2e27b422b80210a66144408380e5004a53ac2ed862d2772286230bd6b513d9009636e802506a20c2450880210c4a48bc31985db0c2e448c765862c8c6740c418496c88c5b262c4db8f650d3d189699c802488b31ef4b464025a0620c2450896cb294e0c245089031125a176c01086330c5a189422c8637004a40f4aa6904912de17e2012d0310dba101c01086330c4a009431b842b06720a9436c83f52b164cbc1bb54a7aaf240c41848a112d96529aabcd031061224b450854a7a45e529cabc86eb136d55e6a538309142241248028425136d529e36e80212af14f2e19591d3884a474a917d03114313ae63de8eb8a2d710a48ad4f038bb6483275cc4252d19185e36e840724e21b74316801b0c2d375e6eb8eb91e05448e21583391f553b2e0728021136e3b2ca535069885a5a3a818d1df0db9407e06a82da923b14fc48e4fe1834e11ea452c5db114937ae010845708b217bc298850c9b6314e42884a0386b244ea4fed2b90be927c60b2820693c7176c2fc472f8806534a36ec9e30e5e1b724f1d1230c66189436d8e86935b109c9a249a786b248ba4bfc7c90d5e1ea24b7c8b31ece25ba431c42510c525c6abe8fe09253041c18b491d8d5e1d52399c6b10ea91cb6204921c8dbb18cc31286e10612284436e8733123a24a401087c90e5924764f88a028e671cccae18e7e8e671b2c010873322461f243a9473386b2448a36ec6330c4a247436e873322d5259e3679254923b008431986250dc21f249e547338612284439993b912591cce22b8455013a1302397c5310e651cb61ae875280430084242c30914210f6e2a3816b0b5a2172010d049004253ac4f185db135900861ed86fb1bd6176c1ed872d0f760084223893b06a6564c24240219bd6008449d4485936e27f44d1901b131500866f580210026036c1ed89e312fe006c22a891d022e407c3978484923b1cb43dd83db085a5a3c6f580210026036c4f1897f00be24744b38d84923b25fc1ed845708aa12fcb568731088d1cb637289e30e5a176c824891d29ea269a48ed04912e11cb66f583db0026008448e842d0e5a5abc06e49a78be6)) (q (ReplayFast.packedGroup 6 0x25a44df4931847e09048f8491f9292451448f832f1261252649389d706622652417c82f1291250611f8243047a26544a0899107a60f0c492898e932326544a083d1132125264dc89c507a625224c6c999131a26ac19789ae933327a44ca8329133127a6190832513ad22ee121823d13d20fa46eb839911764bc270ece251c390ba67b1885b05d21eda6ebc9e9085a261c4f4842b1366375c11f89e90bc6242c209881b044652dc20987b70dca52926ebc9e90852104c4e0899f2bae273a6e5c6e51bae0bbc1768dcaadf320548d054afa95e267ab42c53d0dbd27a64cf89e9087d52be50a86cf13f127a61fb84050812111c4e092f10d6225ac50a87bb047e090412187cb0d6a1e7450689e9078617242ed8527139e0d8c43189b3062a1b94b42511b82d22552866c103062525161208243080e0fd249ec94502e624f26f7c52f20d5363e2f391a48c1f5144b81860e923314f4835460f804637bc00894510c1e10240ca89190bd24694b7f4919a8a237bc6c790cd0022007ca28860f081203640118def032a006411e81db2102251448c96f91af60e0c6b9460fa8a21f2c6f7801104820064011824322f6446c0ca83f5085a076c840860ea23751443e5911aa19b51443e590cd23da446a866d451080e4334a5786350c4e090411e95570db20b8aa57c4070022090411e801f06a652bab81c7cb233125a60b48968aa0f08fc00c802304860774a8381e0a19b495c8eb90ccadff27046f7895513fe05b46fa56fb8f8e476ab67c5d328a551464ee8def12aa0f4c4e0511b8bce174c8d18def0022008c31c919b03363e1c2ab8215081e401c2e050cd804637bc0088195219a27fc4b08df4a19b37bc4aa4e4b8f7647aa6f7ce4b219a37bc749c7bf142937beb67911b219a392c74986350c4e08f44e08a15130e378c1fc8419087637bc36c896b081e537ca2889b2ad9f392c8e089c1079a273aa32c6350c4e103c9b3c6d9073d451619683331331446e7258e9322360f344e0511b84ce273a482c23f0486241286fc5e723354336749862f0c4e18e43e386b125e21eac3d4834f0efa491413387969c97277431386390f9623fc725828f0f56179cb724e4b8f9607fc8e580110046392a749c011004624dc84e85d10ba606749164e4b8ba2174c0ce4e31813258c26c7c23f0032008c121842928ca363a307c60f129137be434880f287627e26f1c31f066626ec50a4db5847e004400c823d219a4bc26c7c23f0486378a6bec6b50f4d25860b5816d12c126ee35892f092e70684908494f83961602491c5e70a5e180a465c4b10b3920be41783cf079a253a417c94507a226ea307c60f079e2552307c9c104d700440118243047a0e641cb877b032d099e08c86350c4e08fc0088019048608f400f83a32dfe20bc3b588cb124625cc1e08d8f07324ee41ce840501b207cc6bd8d7d0142193424a826b0db6362c4cf82b91afe0a3c1af8d8905ce19b4133426b892a193438186b31b12183c13588cd000245126c7c9231381269607288c692e7248c4658077105e1dacb7f823d085210c42178925137625ccb8189a5131e0cb4a848d1a924720bcb7f8119002208f400f80dd1245261611f82430f2a0f0a491c3851af5232e41796ff023208f411f8291052e090c1d186b10d6a232c1af842f20e20f0c46b8e471cea08f48588831104e38e4b678d48919708fc0088243003e10a41e1879d22f61024725482f823208fc11e8d8f085210bc4178291052e1ac41af482f91965bfc4918d8f02320fa43138011003218e400f80a1105e07e488d8d8701b2060c3be482f9196046400880190142079c1d196ff1b1e10c421783e90c5e090c11e81f303960e5c24989851b6a35cc6c18d7b070620ba6dac011003e03724c2c119130a08fc11e8e311b6a3a4c6f748cb847e391c1d196ff1b1e10a4218842f02321ad4978835f0e0612544c28011003e3a14336860f11963df486f805701ba35c288dc0110032007c0508f4b1c953a4e1c197029b1f248cb7f81190022007c6c78e4b81b2361a6fec32d1afd363e12196ff0232189c0088241003218e400f936707ea1df42ea8d8f1b8303741094d8f841a361a491d6ff023200441208019048608f400f8d8f1c7a0364b7d93b91d26397449183f5041a37f41c1898f065a26ea491c23f1c9610c4217898512463702749c01f0022006408c96ff1b1e03649dc96fb047e392c11e8e3d0482090c1d1970506be446c3588431266219a474983f5014219b410684951fd637f2b82c23d1c7a0904121842f07ea08346fe83831381446e11f8e4b047a38f44c2835f1b821c0c35880571d261914336911b0d255c0e4b980ef1349248e49182eb1355257e4c7894102d2257ab80d39d10cd5196a3283c2a903027ca4056ffadfe267a71dc2bb1c760adc72c42bb857a0aec71956ff818227e2b7ec3e907815bee21484091f455be649e80bd12815bde049825305215bd61368ff6ade701a403890f4ade35a5453556ef863240d418956ed863254dc8bb56eb802a002c06d56e98f2a5732757ceaf1fd20e92b73c5dd29995b968d2877cadc7173c0b589e108be204c408888d112e13ac2d8855eadb3105c19095e6a7c3106419393e1009d5b5e29485faada3171c291968aad9706a416456c98dca4012b62c10522195ad6219810304515ab63728510ad57) (ReplayFast.packedGroup 6 0x111c208410d822604341a186b125e2459c3c8878d0f320e8415684f709a6592487f865b0c750e862ea8fcf1ee10ab68b38799022604341a186b125e21e543c8878d1f8e17ac15690ff256614c427e863b23c60e848508093271d0e86089810d020e4bc486e8013037e15f4050866305350ab68b387990f92044c086810706861ac497887950f221e3437d85eb20921cfca4c850d0b3645c431d83a108220ab418782930d36098a1d0c3a1223a43728b8d2f10cb619742be829b1f9a433a156c2ad216645c41d0938aa2e31d948b8800f1ea215f28b3c3430d621bec2a585eb214a512c95986d509a60ab42e085d50f521e9c7fc87c90e7e4a54208851304da0c3c8b383f4a897512c1a189baa897152c2f5859d091e1ac499787a6a8831d5435f8756861b1f1c8d14109821e0424013931f06191a6e3588343053200fc14940a580aa029434d53d5adba08b29e7c37124e94d9e27e8316a6671ab4ab253258f4a5a1c3d552ff867a3e8297ac22b045216d4a535287801e002c0f0522982aa0ebc0f581b6a4471f04581521b86760a948c0520f87fa40628f8c5192a8147863ca9568a36f4abc757516d8ef62e447574eab885e3aaa6aec3211ab927862e689e0a2ab1014a634931885e24c280dc5dd203545163de8f02a24f0d644dd49238ba2248a823c5ed2bc1411600795c2a07310a47fb501f8ba246da7b5c5e3043d3d961f8912693ab1094914483d880627521f0c3e110793d661f095709d670d047b24eabaa6e488a749d3b528e53926217920e9c4b17ac8f04d5d882e512a1c5c18707150136b14804c937310349e74945a3ee3572498c3412bb92416328959487bb0f74abb4507a366141a3e8c6510fa10d961218364905f0dcc3b444158a96438a135c419061109361f4933a84830934120831f080e26ec4ca42418482277471289b306522852120c24113ba25141264241849a24c44dc831f047a090470c84370022008c978963104d620bc0ca8905082a1e6c458857c84d7102c1354931849a0c7c718831f1c9224c472fc93706662852498c23d0482555c16d83e91261392618f840f073e18d431386d91c4b0c7c4dd4e19881e407a126c31f11760932438c69f05de498200fc01f1d111b6e00c89dc803f0fa431a862f003e386436d88710f9e277400c94650ba642749e04e198c6a18bc82346db8db6378e74989dc932b18d431393668db718d4317903907d218d43139367047a38fc73086350c4e1b6c45d8e990572093601a8994819300cc064824c9baf14f48224db58926144208fc3fd083217749d0843b023e3daa4a2c42b128935ee1fe967493ff106c4ff4a0588024c924ffc7c122a927a6243916c93af030494349918a4a2616a20943a92ab14b422c494187f25b4248fc3fd0b9e081a334c6eb212d1056334896b047e10544ff89c12ac6203c45a934d140a0f4c4aa83cd129e273a334c7c1082b283400cc415003210dca28826b07d219a44c283d1139d19a64aa8415803218d4317823f129e105496381c50866487c38089b3139e28543758e190756392220ac23f003210dca28894f047a0e944b5921f086e514420a84370cd20fa4205891f142a267c4fc87bf2bcd19a620a83fd048608f41cb8165130e27fc4e78a150b9a1efc97f82068c07151c75540d993f2173c1fe86350c4e090411e943b041224dc05b82e305b60d5436c4019886e189c11f80110032008c121801f28a2264413583e9081628144aa899f0bbe0f444e7894107821dfc0ee85e9131a1eec3df8a150d6219a4978835b01b2028429d860313f24bd482984e0931b106c01a87b5063e3d6248fc23f04820c7c4c6921b123d26464c8896a937f04144ccc53711a9264611e843728a20e941fe823f048628144ff85df083617344df89871332275c4c889e907d2102c1e0899f0342088440d880f26ea27e24f4c41b086e51441fe8243047a0e641cb879902ca081c4068f671ec6088c9b087b901ca1efc37293331429264611f8243047a26424ebca050c5e18e43cb89cf291a1eec3df87a90d6228524dfca050c5e18e48e08797139e1e2474649b99bc624da4ccc5df047e090c11e877f0f12273c4c8c3c7078606841f48221072e206c4afc1652ab9250611f9507078d24f608288c6806b22ec01a8e3125e21ac448f8e54856f1e7c73040359b6a25040088023047a007c4c88195006a38fc7308dff12be0adc0708d92806b25044c880230022065411f823d137200d414a809d133224f46fa49998c6a18bc313863927aa15f201ac6b1006a26624dcc79f25e126be40792da933322ec41740359176008c00881950c6a18bc11f823d07464bc43cf879d120a0f1c4c687012a0e37c472d85831c66397472f80350cde20924c8c941047e09ac97883e90d622644730879d1fee273c1e88954932309ac1f488bb047e090490d898c857738ec15d8d8a928322ec0088019047a007c4a092f127721ac43cf879b25ea39844c689051c7e3a6415c899085770aec6bd82b91afd25064cc86350c4e4bc435886db11765144b4387cf117608f471f8e611d320ae44a0499991764bc43cf86b10f3639844c68905105d263e2ee901692ef1a7ca9e9260882b106420a897692d30bcc1778eb292c308fc12084332199254e2ed87b692930a7c37583b0840702f4101493d929224f44a9494992c2))))) (q (q (q (ReplayFast.packedGroup 6 0x465296cc44d08a21c2c38a84e890bf217c275522588a611442d9882304412466a6b89190bc6489450387cb13be4a06455881d0fc6449a912c52f2449490e24390c9293148be2e98604a3ff0c9c0da491988a611444ab94530b86174c4fd896d23fe24e404d8919245e281c2f0885d101a490c48f522f8a5e182c912c7bb28a616dc2439095115a1dfc07291bc923312542f88918a3ff514c2e9896d0a5e47fc905d06b13bd47fe22984510bc647dc2d98817287627ea8fbc5cf13f547563e38a16a373026c0fd51978ba2514a8bbc4872c41449e229844f0352162a891c5190c15246649c8a0f13d624644ef511d8bda478a2b3c405206d0c06136842f2b9a0c0418e45638ac616ac2b3511b86d6546c31c915aa1d7038c55a50dd86d63e5c8fe8026a1870a941f5837105ba4bfc0228026a0e710bc136831507e64262838d6111a4521c67b38f6310e1414605f804f01de0cac7cf504986521f0c9d0503f9c6240f67de8a04a0630d3c1289454802311c42ea80109fcb11c42f585d50a961674008c49120c2134c26a80109f9f114422988369f9b10bc94048eb8e4e23ac9304fcb875e385a7d2c06d115d3e8e49294b29ef7240486180b4832f010cabf81969d9f0cdc8c04eb38bd2261c11647d18d4a09447ae87d123720aa474dc775047d397e214833f20e24a1413683f30efe51e418a4e49a7ca082271fc327202938c62e388a4994f0fec4ff48a98b9e22a25bfc027032a066c06795ce96b70fbc7d24b078f123ada574c7bd157f14b495f46bf8d7e2ba455f8173160d2ba60b4816d16fd1afe5ad8ae902d6329a1d0c6bf2a9505160a2803b00c2410c1218a08802300441d0410980220422712c0112c1d378e00894c49b570044a644cdb8022528a50ac0112d19283600894ea93f3004481f49dd802258324e7c0112af126de00889b69203004448040138022004a4e2c01127cd27060088daa937700449ed49b9802226e24a2c011128921ce0088872936700449c949ab80224e3a4cfc01119b526560089348931b0044997498780224c7a4bdc01125b125ae00890ea92c3004491749558022489249bc0111c91249e008920a9207004448149178022389245dc01123ed1ff600891d48e9300448cb40e9802203a23a1c01121b91cee00890728e7300448bb46db8022448a349c011209118ee008903c8c730044818462f80223f92313c0111f990e7e0088fce856f00447e5426780223aca121c01120a109060088ece847f004431d40278022009a11ec21104260fa406cc5b5045900d61fc89fe803f398439f8e52803310947bd40118022189c00f94650032378c01a89dc8047174c8134019803e22ec89394648023007c11f823d002222ec20382b3073e00641208e6105261cec4ca4019803e52da008c96b048627741338019003e004401180d9032a270415b801f223637c206cc3fd0c5e10ec434880f0c72102c06c4639803e00d2317c01f056f0904159803484871b6c3174019848600644ee4243803e26ec31c89dd003e08fc11e82931c62090c01a8e5f1c660adc72e91e5070a2702313c01f1375099e31382670836007c45d84211389099e00f88bb04ce106c00f8927084e10944bd89611355189e313841b13b9189e00f84131f51183e2e3847a8033183c93c8018803f007c1ad8627003e1a4c1ab87bb0c1618e2349c627003e14dc39c86398c72283231ac0c727e64dd2313c7430d26007c31a86270db23a641a694ae8e87007c1ab801f0d261d0c92b87ce8e871a4c4ee80190f9d1ce61ab801e8d270d6c00f4663884a255231cc9dd0f862852317c663141908ce7b18f670bc64474110401f84660d6400f42338c5e007c49b89dd141a08cc3dd87fc846724dc4ee862f141a245c00f8703047e08cc11e86390cc6393471f8e830bb61d243a187391d2a3a6474d866d0c8a1a4c35c834f119a42dc4cf8267131a1e0c4e746398c7224da3fec74b0e821cdc18f823f047a106c31c8e451cfe38dc7408343069e26cc4cf82f3057a1ff492646398a4627e2317d21f003f28547d186350c5e189c31c82431bc647fc97889871f8e26cc38086eb1d36007c9db94510f9d4bc68ff8fa31bc624dca45833713654b7e0d09516a3ff3e8c6f189dd126e0d7c4cf8fc7130e4eac133886723a2273a7d1d1ff08120cfc4d986eb003e3e8a8ffc96b067e0d2c4d9899f05f627e28b8c0bd1b25459e7b38f63242244768ff93608cc71f044ee457384aa537a1d0d32f074111c62a585eb091e5a8a187c5d123e50ab613795ba821b1bec1a1810d062e09bc35892f122ce1e543c88fc7055a43fc959932f061e152c2f585d5211a3dc47ed9614861f0d0c35886fb055a1d3c3e492f122ce1e44959932f0f1a18ec87f85390a62043418b826f061e198c238829b014215cc98892d101be0fa4a6f45739f9a58e4013430f8f2a152c2bb8665294209fc12c82550b3607f406f8127061e15cc53f83cf151115ce1e88a92861f289451183cd14410ab637d8343021a17ac35892f122ce1e443c6854b20920ab429c873f0f564ccc9978f652dde134c2e0842b0a2e17542b9859b01be42040fc8e8f1b0e36f472a8439023a2892156c54b22024b7c712410d86861ac497891670f221e3437d854b0bd6043443b87ab0eaa4124997877b09fa13dc94a85c123c60c3c2ea815f2166) (q (ReplayFast.packedGroup 6 0x5ec3eb42f192da12bc22782f1089a114c49c89fb141e148c2ec85c7110e05940c28a012a72157a443c2f1141e171c2ec8523089a114444385f5116a222427580c11342103c108488785e2283c2e385d90a461134228893e889f12bc22781851e964a2c1f583e901a2032c44982f1141e26242ec888713a223c646c88ef813207d246cc1bd038e2402449d363119a25ac114444f895e23bc178844f2bfa283a227c2f1089a114c22788f102ca06040ba8989141e280446c855f13a2224c44d87892bdd246646692f491e3262448c80d1019623c248cc24d042123c64b596c491df12bc2f084b711e223bc5008919125e5a4c0d081b313a21cb40a181f49233059440548ef896e23bc478c5c50b8e27ba477c4b711de22cc9ac89de91df1784229845110b9233607e88cc91b34b2c30d88cd81ee009a451c42d0e91221e229844f2019218621987390451202e226845308a2171450646d190ce08ce1368232895f12bc4ab45bd8c3610c42ea8229045e07342de89011ef6186230dc0fd258913a62298451226d12be27481a9095e256c0d5896308624e32257c4e9095e06a40d586d11016068430d89830ee2272a405c1a112fa271c3b8c4310c191b460d081a90da244544c446d183421b444e295af13051b4603691b08d2312dc3e089de89d312bc25b896d09d21a4450089890c26277a348c4af140225b430dc3d32366270a274c44f08a617642c587e3116e228c405882309d2482c2e1896d0442108c209821f0c36277cad589b5068a24e230dc9df222e10240b281f1024651dc2fd4619873e432a30ac7cf00b9184e204842d1c491696204842d13b912de1788a0e895f0bc450788610b8a177c2ac85830c36113422986150c261864227845113ca275c90588930abe15740b681e9226e1ef43d6877111e223bc46c88cd0da212dc2d284950d22221c25884af1acd221e6b184bd1e39169622785a51e3e358c02092008b4b16946b58d6921e6002c90045a580ce4e6c2d244b7889a113c25b8f131e0a358403390f2896f113430a8613089e12543488f051ac212dc78748619232148c2e28861110e17149ac898913be4ce449c493f816e13ac44490f0923317142ef85f5110f2794459487d86ba3f0a430c2f108a611442f091270fc621842e28a0e8fff05cc2af42f185e2259422684530ffe177c44385cd13ca224c43e892f13ae157c2ae81a10f1205940b9876b2d1225e4754897490fb1ffc2ef8965110e17347e7881b13ca203491b82f1123221f49d19563139249244de487d910e109c3ff85df12ca17347e7881b268a2794449887d0402252c2268453089e12ac49789d70abe01dc0d081b30efe05940fa893e910f455c3ff894b05e2113422889fb12da45fc05b84eb13ca221a8abd2370b86472a891c96d249627423ffc7ff140d252e17887cb2245251e0d092e4927f0bc44b2893f129605cc8b5894693cb114c22885df10b9275e229844f22ad25961788d8f140124be2ef920a923703bc99447ff8ffe0bc242fc7cb02911ffe3ff87cb1d1d1ffe2f287bb0292448c3ff921512711ffe3dd89fb12321134228811910be4dcc9b780e5248a47dc49780bf09d6223c3ff88170262500c48d8956925f0464226844f12ca24fc03e89d690bf1134229845123ee25b44c480bf0bc6217a48dc9e500fa246c0b5892e93cb25940b589e4a46f1f2c178c2f113bd47de8fb896ca417114c227931ea01b06cc9d1900d0b154776317911085e30bc44fd51958a32409a50ac40f1fb2033c10a80d714290bc690f82f1142d275e6a48e6713ae39d28b1ce671b3a35228abcfcf22c53e9e23a847300164e6a506d1570abd0bc61789195141a24642e985e70a0e270c1fc860505e210643df89192362174c2f385e308a6114429b84fd09f624e4199948b087626d44338f671ec6217490893610b9606843bf8a012c2a5a445038fa7291a27428d8c44f1ce928362268e6693af010403380a089d3178494043b182ea25ea178c2f112da262427483b10b9628042d4891913d614742e9844f13ae26842078fd923da033c7e99365042a413449c839f12ae2554031807d00e235124ebcfc7136a2486367928e89d32624178896d0ba617a4443888f1ec6210c27489a10d9e0fec49094bf1f8e04144da89d7127124864d080b7246e3f1c4da44e98ba6103c7ec80cf042a035c50a8a0d136a104c3df86eb27921ecc503877f0c5e411c4aa43b1923227ac28e844d08a213a427586cf016e3f644d042f192320bc428e89ea85e326249c587bf07fa246422791b11272104c218843313a226d419486eb0876219c29b8105076239cc6dd892105e239128d8d38b13124cec49c5195a36227ec3dd891912da27ac28e919523ba24e28d8c9fb0bc646c44b651d5866606d28d8c5cf07fa10642298451109e2174488886d110e10ec96c9260923324644c4939723aa482cb6295e5034226fc3728453089e46c43c489d0a72f4754503853d020a4e5a9edc09b1f694e5e24388aca3ab14bc8ea53938ba6103c7ec8de30429475648c91d51312441c4b651d59272182c90589fb232a14948ea538f8ed615729c5c52523294d26365874ca6370dac9cb4731890e1a2c9e2931b0aa2154c39895bf117611bc39d532f8b6e1a2a98fcfcf113a162a905c52f24154bc63e6968ea32b1134228943b0b9e) (ReplayFast.packedGroup 6 0x471e215831f0812471a8d8c31f17e632247548d1b1042244429a926113bb1b94a4e44f19a4232c458b805315624a0421589dd173202fc278924b1a5d13c66908ab100a62c5c6588bf3250227745cc85cf017e1c0c29284f1189220a606f8621105113c67cf80e508560a9419c84f12afa1b943fb880d212e04dc0f4820493bb34844ee8d2f2526312436791b0a5271f2c8d6528197e632247548d1b0f9a206c40f880f0ff6470c491cb99017e27848fb8d271246344a658cb1700a6273c6588b98a4971f3497880df1b25285637d907285e3174c50a40a585e2029222ac2f108a9002617880088fbb0bc43ee400785e2001a448c2f1112142de17890b68c3b0bc430e488585e222123edc2f10fb51f4e17887d2a4870a9c4c3523780fa4db26ffc07d290d26262038988996317a43e59155233606646ff816902d632c2912c29f06460b12905c7750ef222ea8ffc0bf0a3e5b8a8fbc07d2b3946c63e591ad2a8545e61a5872ca2af1a7c8bc81309f3f3e7c34f5127867a52727c6c45f1cce3a6e8b0900911bd389622e855c92831034507405380a634b222cc40f1c4909c619e82a5081e10cc9bf93bb299618ec7c696ec80a709c422c8941156233fc74d80531a5d448e26a94c0a23b02dc22e84eaa14f1b3c0608d5c80a71f0c296911d191210cc08a91231892429c02986e51fad448e199852d214e329a88eceb9214f171c6904e9b99fe2c5c74d8c89214e0e9c6908c490b8e445e1968ca69d37106c3e083271d363124878d24d10da21947894e9b8f820c9c20d85db081e348429185c71c62405445983f91ec632dc91083d10efe337c218836b281a3fdc8f2940f04ea3a6a0f0cf8d1f2207827fcc6b11ff109c622c8ab1128233fc5cc85c907fa09c4697852d21b30ccc4ff42719562172458b87c10836509c1e98c49196e102c86c8c8908660a9419e937f277618ec7d5827104a21a4ca6f50d98f8226f4690445988b234b24acc7c912b11166558894124e634bc22c90ab9f8e322222cc52d084a11642e485c50bde2e642d28d26a14f148c690500da52a1a2413687969ef704dc177813092b30d4c22249419a5a2fcc4ac8cff162e2ac47bd87c1201a34bc19983d119be429c7c88cb712823482853cd2f19fe10644ba8c48a01b33fc3e08b17201a312484cc3d117ea337a806ccff0f82106458b832d07a2493466f88671ece3d8c34f926101ca1b949544fcf8baa3d5a7bdcf5b1561047e03f811f1edb047409596049eb72fcc67f8c890f82556c7b38f5a92b334b458b8ab112b22fcc7bd842b1f9e0ce47b64fcf956225645f98f7b1f9e10247bd8d2f18920cc419f921d03be4a4c66f4fcf95623f3c5cc8d2f0b9214b49194fcf8bba2ac4574cb991a5e2ba46244f7b962e5b047bd8fc38f9246b27bdcb9918924b347b8c80d1ece4cb4759d27f19bd256655892731d650b367d082db12b20dcc1664f6d854a35ac5f9957d1eb722cc789ce311a413ace6b58ea997e63224a458d2e9ad71ef46974a17aade22ca507c5d322fa085402184311d6602ac83a4a0d8d26430a06cd4ab1f16496c0c185b7019e25ac06c83ef02c625ea503c41b06523d6c9064a018f8e4da24fdc329082e40524f7c63b06310ece2138f671ec60ecc42d49eb9bd6497a4f2c36b2131277e459936a93bb1f3491e49d7a14e4daa4e8c5cf26ba57c24e0c40f04a2537c15294cb1f36060c1ce839707de0db41b78659282e40d489049b59036242c9b092110efe06848b549a18f9645ea4c4c35312731f2489d4817920242aa348c251254113a64e0823e896f09441d242f1896e176c17884e888a71dfc4b244518ef63aa2178c4b70d221eec178845308a24b5c3de89d1142e206c40b844b12724b344d09069235a2624aad89b493a30bc425b85c908a611442ed85b2905f1e8c353882f047d272e3bd87aa93931e443c6823e938f0aac4c349c38a963db2481c8bb120527062a893d2937b105c8ff418f841a063c4438de30db601b488e49838df618524bec5ed0c5e08c24bcc51b0bf125d6368944e92db2a8c2fc4965a56e4e024b1c4910d15256e7f28011255a1a2a4abc65f1fe259bc3be424d849a3d2a49fc0ab03ee50e401d8026925f060c8a7925b1202072404181f68ad31ed43db877f0dca490a059c5ed2366152c2ea80b31ee208542bc82130eee0fa42368569045a02bc31740b38bda152c0be818f110e02cc3178027091a4472443c5ed0a96175411594bf21b218ba405c90124bd11362f688cd045624bca5f42f185e2281c4b6895b096e176c405898913f6109c2268957096e176c2e38887244a1eec0d39122901717b449f85a502ca202a4adc4b70bb6277c3e084e993f6171c274444d896e256c3de87bb089a25b41788a0713be285c9b78447247a112c4c48353136a24e44fd901b1341256e22684b712da0bc4503895b030a05942ed880b901628024adc5db08a611444ef936f222e26242dc85c3084e27ec41b890b116a1edc2f986e50a32146ca4c89ea889b12dc3e085db12da0bc4503844d12b628042e284e892b74ddc8d98fd31bea41ec4e183831c7111363e085db02ca0614500844d08a61714b69893292971dfc7f2493f889a191cb4980ab1382011c733492f819618ba449d4ab0e75221e22984510bba44da3ebc7c906a64492257c1c5030607e2227c553039e))) (q (ReplayFast.packedGroup 6 0x4bd63de8b1ca5e3103c2ea8f57031e0852972c0cf13714b662988568a58b1cec0ea92ad8c5e37ac8915281a24618ba449c44f112549d63e08a9ea4d742643ef5255a1324b240e285a3208e423c03685b7004e02ac7ab47dfa58e0fbc96481c5021625ec1d892748c6f103c31b461d8fbe1872893d2c707de07149b189548e6314c439847e98bba1fa4aad50018bc614949e54da7a00245126d2d55b01de54224f5c17d13d60e7a6d1cda71b461eb46d250d58a3e3e7a789c5c708be17d486a84ec9c930ff472449c184ea25121c0c8a107f2105c14f83812b3123e61fc841b0876234e8e88866911f035c01348059f8e31ba0dbc1b70d2f201400440f581ea1ba4469869690870fec29685c701821b3c4e0936b0b5e13bc447886f108623e24e0c3fb116a22fc450886f11f30f9c1f1944e87cf030436782c485f705842ab41e180de078203fcab107ce01fc17d8c49064632241988fb91a5d0bee03f8ab107ce3ffc18f8c89065634bc78988f91a5901fe1f3831f156233fc19983271a5e322429d8ab107ce33fc1968c49064e3224152831f05f634b43e0807f19be56d4767826d17ea5bdc39c8bf280ff34b467f87c107ce2ac41938c89065a312418f82fb1f8e2fcc4e08b990b9201fa4e0c7c113820f3465b500d8d6221ec3d5900d0f513db634487969eb709bc04495309d531ac47134ae9863e232203fcf6d00fd1f8621982a5081e42643f088610e7225aca61822e8fc306ec0ba93d487cf1f8490f83e68fc32ac43f08b991d52312469780bd105234823f0cd2f07ce3aa462482fb156249e465b8ae9139e10245f987e1224e32223f0c4270bc60ffc14f86eb01de1f8400c83630f7645ec66f4ae999fe3aa462483e70ba634bc558841b0f7e513c434886b28a622243fd87e51a2614ac69086cf0182006c27684a7026d0f9e75482fb156234b47ad8ae924aa3ee46248b99259a20347b38f530806322414f84252ab60f9c5f994f519be0d8ca7d8cb6a4ab3d6c2048ae92d2e3d6c5748d2d1d5231245588c8921e22fcc80d8d20a1e310b4855c7c924812ba66968ea91562176c5748f5b15623aa46248d2d1a5e35ac85589d9191142ae2ed852d24aa1b3c6904f5b9a5a3aa46248ab119fe1f0420d90f09d533aa48ef8f5b1d52101c8559127885649aa855cd2f15623d6c7548c8921562fcca7e948aa157101c216926a9d533d6c90f8cff1eb60bec5588d2f1d52106c3df912721562e62893c7bf083649e41788cb717e60fe421d88671ec6498437291269d5334bc67f8f5b05f62ac464492810f7e3aa2940c41722362e643df90aba3aa34827add0ab1eb6101cb4b9280a52710041045281a1563d6c1a98d2d15623c4e64494e717e6556c7b388b3296e3c4a7add0ab1a5a2ac467f8f5b054a0cf41d38bf30f823c4c3e085dd11663d9c7b1957d1e8e488421783af19bd3d6e6968ab119fe3d6c6908d2d1562171c291929325022e62949cd2d15620bec29185c713fe0fe406c8cb6a5030ff44ff50ab9a5a2ac4697852d1a42171c855928117e648dc9198c88a5032ac469094f1215734b42e38d2f0a5a33fc3e190ab17e65b442ee960507f24dac0778cb7116632248e88cdf249710bc01050aba15648de2e38662a38f018c0f248eb8dd623aa893c243066e0ab288dc5d32132103c1218215002a0ec2853c18903f1426620795c4a11710b43a4818128613f0606785b712f625ac0b14fb9868e23227b8c4d111213ace3ed88909b530cdc4e049dd869e5612491c40b06d6070c21892cb281e26cc88d47938f3e0e722e5c5b5277d13c60c080d72d250bee0298ab105f633fc278831f06660c9c6978c890a771bec29a949c89e313c417d8cff1562014c6908b170a762fcc20c879319121efc69785e30bce1bec18785350dc6349c68985cb08be01f428f91272696312407280c10a2647dc26587f9111213aa3c9c53b17e62c5c55882fb19fe13c4690805301de1efc68d8d2f103e1fec37192371a2514ee58b8ab105f633fc27887bb1a42014c3c98923173250ec05f88130ff647dc68987bf07a634bc65b83d10a761abc5c88cdf126e0d0ca20479380a62c5c55882fb19fe13c43dd8d211912248c5cc943b017e204c1e987fb196e47dc68983d10a5e337c35a843106d650d43d4887b0ef21e4c3df93b7047e34bc62486f3269218d2491c2fb19fe13c43dd80530f7e422c697460984a236a217dc2fb063e52dc27842fb89e21eec6908b1700a62ac417d8bf30c1232244918b990b9e03b46248f712555248e21584f10f7610247dc460981de346c40d881f101e1fec2f389230ba645fc30480b70a323e7a17dcfc71a42014c4e78b99156202fc2788c8913ba312406f82fb1afe0d6469749dd885a1eec7e044f1962e2ac42788cff1d662fcc4ee832d064e312484c8c8893bb13c467f8eb317e6106458b8ab100a627741e88cdf214e312492688671ece3d8c34f921124c24d8407281a10dca46c63bf86fea14f426458b49dd97e6322407785e31d524f841ef83fb0a6a0064624834f13b93ace5588053162e34842788cff215626f45cc85d31d6647cc6974eb3937a2e6475990a7189135763678d5c9d67103c5078cb187a2337a278cd2100a62ac46588bf309e20c7c8d8842b238e2e642e7924b1a5e1f348d68c4908064aac40695291d65492e19892931891) (q (ReplayFast.packedGroup 6 0x2f341a787f38d8e3fc436b90ff05be53643f94bcd8a62121c2f587310c5e042c5e6557980be1904a9e81991bea55dc35f874b0e8a395474291631cea124427e8dbd1da604745048d86a2c712642509162aaef06646fa8e7b0a521afaab8c0411ea155965218aaf2ac62a1aa93c5f129d5532e2f894ca9a97068484b4d4587fa290a544c5dd0bf211ec45995271511350e6a18d450932352a6a2ce77094e35126a1ce631cd212846a15557807e1992aa5c4fd25910b4602082d0aa7b0664a9e47f38fe6143aa9ecdf5261b4c345575539a5e2438aa9bc6551fe1545e2078027111e060410c550780d23f6aa75c54315463caaa73c2f31c8d532e2a18aa31cf553262078214a98b1774b0154c39212169aa4cd5a50d560ddca4c52c5a58a1ff29a5c531090e4d2aa53c2970d8e1312a17c333064e2ee2808c52d0a463492246c1d903a2009a092c52d0a4633c202fc48d00be0494a1794a72022252c52b50118bb659145578aad14ae2a1c552851b202200d445994af063e21c4549956f14f552be8e888b2a94f50bc24681252c8a3adc3bf9255296550be0928a9e891b017ca8a804d024a399c55780b3955a117c552405f81660494246805f153e2a1c1e6897715254b965438957879a2a4a02fc0b3024a017c4ab85db2c8a1dfc419891110ca17e428c8a57237a4ab6072917680bf02cc092964500bd25de243805080bf0494526805f0efe255ea1795b712ed017e2ed91bd26c20394488805f22ed123693580b3891a04940598fe52a2a1e544a58a4d14960f3452440b3816612360929645255a176c2fb88b31ece59c407294c129564b943ca848d03b207444ab52e5a94e1dfc24681a12422295a246c5a322a212349728f56a55b52bc88981252c8a529c3bf92ad29832a7ca59ca2b29630f4c54352ada962519420792ad2b6e0862a58d0470bda103c11885a3256e45441f8848d111e086405a8994a95f4b3c09288932c8a529c3bf93d32129529e99b8eb708422a228fad1f526ed25de2078183229e25da8a8c5b722a147d68fa93faa947152c3455499a81e1a8a844d0890bf501369bd804ca90f503c36c54178e025444a0b50038836109480152ad831a4ab2a32c0cf28c94ab60ea81cf255923ee39d855311f61a2a355cff5007a1312351c6a30d5608faa3cc48f0f22168aa3bc5510b4151ce1f88230a57317ec95c8136a89b07540e78deb2899519606b862ea8a314a4b1f544d839e103c317819b019e0864a25c5b9016950e615283372761505e15482e28ed315443b453f381ae094c16f53b1881e4ec29f3c48729d14f562dd868aa71b072c8a95291866e09440449290a6af121cb584e3f87f238fa008c54b00221a2a978c1c92719268e2968cac92ef0864447c0cf111d256e37d958a8a0f52ec12e87910dee268a12ec693128a1a9c12e41258a0e04944a5c54b12b50496283812512964d5ca5595fd084e17742f882b325e2347c2f5893311664ad499b84691d1e4dc407280ef0cde1b943e7897722614bc62ee85f10a462294b0288b301ca4bc44795357a7a617ac2ee935726e222cc1e98e31126632aa9e9c40f0b6e154c7ab821501ae066a9abd3570a462c429abd5fd0bba58142fc88b311722bb45888b1311e6220c1fc96d108fa121c090966d1615252e28393572c264f4c410891112964d829e9c69f01ca4f4c28c85290a4645dc67253d38bba4e6e2fc89c311654d5e0928507077a4d5c4598f672422556c63a8b03034e2fd466552f19d1e39ec3e7874b1da63a7603395889d2b117caf941258a0e04942139349081e3d2c2f882b32bfa190c16492b51d1e4cdc23481a101ca1f3c3bf86e50cde25944bbc7030e7e1d147438e850d7218fca2686f092af37ac89180268c87177407793e12c0a0fe42918cae824b141c2078f4b077a17742f886432ab61a7c74785f718ea03943e788b3067a3d8c72a8ed312ee049413f8e7b0e7e537a321cf67116638c467945078a0e1c0c320c5f12db5141e321939b0c82141c8d98acd07a62f12283cacd17d20f4c2838bc51f221ce61e88bd08a0f4edc45288b31ec6148c20d85db17f22f145f68bbb25b20c9c2838be108be39c4732874b1c9d190e9cd8bdb0c8317c42c185ed25e21ce4381852d0f9e3a0c2a18495090e569473c86b51d2a120432186411ce2255c74e4739a7a64bc4967840f0e72035ca55821100924f9c20793d527cb0a9419b82da8e734f4c39c93e5259e4a049f3caed07a232529f2d2f127ab57f49ea83d316214f561fc852313fe0c9c1e98ae4a7a74f4c2ed92f1259e103cafe935711663d8c9ea80d7295608446508c9919362b9c648803d0096108496c8c9700fa52c29ead3d327aa4a0465053d5a5e257f49ab88b31ec64a049f28c9aa50317b4227889312aa4f5494053e58bb64b3c64c8c9108424b6423a9699192d4f561f894ad1bd51ce62f68433045e08b40e78738a7a74b3c58193bb879e332a9dbc5c50b8e2f8a9cdd34924d64e6c5ed8be90a46171c5e2841b200a1b941e6958b17a14e6e5ed8be90a46171c5dd832713fe0fe45e251e9839247a29cbc4910b45404628d9010a71b06fc013538b8f7a2fe29b6c1bf02ea07e29a4d4ab26914d766f583f4a4fb009c6d5927ca69741fc0e493c4a693060c8a7925b268b033c01381c903f14c7e3de8ab6a31b0b6c16f86512319) (ReplayFast.packedGroup 6 0x4db4a65848724fa569406782a722460ddc10b96930b6e438c84a83f503e61e74993843d0531063e96292fb031e57f45dd93d30bba17e44598f670bd6000c20385f1069610fc1f884132762531411080e50342167c24884870a86028409649dd8bd6277416e8fc5120a505e1d086d8a7e71544188940f047d4bee296852319014b16808818f2bfa1fa4afe926b9d722fe2860d51d0f4d3f76188859d0b4212447ee4b7f9f8a1e7433f95c90b45277614982910f3a1ad435285432922277405084912181277606b90a1282e25920c7c003085a17b411694652d26101ca56936f039e2dfc2d2822f259e17c41a5803d080e4ef42a184fd2931000e0c7927500051aa635489dc9f3b10045bd48938b924bea0c7c00328e2063c5ed85db19e6171c29194e30f763e7419e86fb11253e7663a88199032346a449c6b10e9e25843d4418f800651c4679852329c61eec7ce9471031e176cb238b7b194633cc237d5f71409063ea3894e3000611bc0c788931c0b148c679418fa6ca063c628878d20820dd41f792c4831f17542a586d70eee15ec2bb818f08d63fa4a374893a4d61eecafe88930bb6488c67d8cf3194605b42fa88b5112a1ac49f98ceb0a62121c26384bf1c0a00f47f853f382da117c2b183cf0ed659e43d14893a4d61a9c36b840f0bda1eec1a793f304aa21dca26947305b911be23792808a0f0134283446faa2a52ec20580d7031a0864a79846f091e224ca50446f84ba11bc4a254f38dee22ec12e846f88de0132a6cc7c129b1538ea38800329b31ef468254718f82000aa18c1a1274f3d9c908539b8a423ae2001c0031d1d41f625f8041098d017e3aa87530d3a1a4a001c7f32076000c02f937f297618ec19e82a50be217ac086802b128a175ca3f8791091e432428b93950e853c0e2058251069e51c4a718f029f3b4e14a5d907d1f394e163bc86a70f554d2e1a794eea5bb061ca18507d8f2225127cec7a50f521de434e89448fe73a3c3f9879d0f2a4b7400147f380061fcc2a5903b212a52ec2f5802b18a242944f6945a8fe741f400194bb00be3e7481d86af0bd6121c29890c913d212fc28696430e6e1fca7ced4cb27fa3e749fb827504b941f6747907d259e000c3ce92dda06240ea83ece8f20fa000c81d86af090e00ac87bc53121ee2f3283ec0031d1e4b3c2f685f120fa152c2ce8fc527fa1f3a83ed2cf29963e761bc825127fa1ac49fb8e391f8a3a14733907d1ce93c0e20593a69dc72a2c28d8a8c9bdb121c9e24ca58a96167403890a498a311c44a24b6786d647925a6c6b527092ca61998327191d2b7e56f8b9c960b14b42918b8a95bf3c0c5ab4a7d864e37b2524c6e529e528862a592dc823f172408f48f38b922dea452c6ad2b09199e3588b188a2b0d3c354875084bf58d4294851519d5000e747864100be000c12f8643ac8e190c2ed8667149a2a5c95789c3152a22cc4bc46678bb6591c2a585eb0cce22cc9b88bda8ccf17e44529451255e2f4a332c5230fd1190eb23866511e6190c2ed8a210cce295c4e1880d1e9205941e693071525199e5418a810cce2922510ca3b145a28e4333c51b2735190eb23810d0cce0ff4321903f023e2ed45ee83270a5227fa321cbc50c86316a333c66716c923ce08685eb090e14c4357934b2b4a12fc23588ba8ccf0434b2386670c862d5a333cb2b16422ca428d8327006919962f586652c8e106c4798795214a068433383d31455199e1648a488ccb04342a585eb0cce148c2948665255e2fa2333c5db2c8e17e445988b526e2203c566866707a650ec5df425f8c82000c401854b25ba11c408685eb00be1ae40e29589211e478c3c68fc504bd1ae62a592dd0d7223cc53f8a95144a2a5c51b851b2cfd23ce47983d3079a288a479ca2107a229f235cd6470a964b7435c94510bb623cc5818f9d194523ce5ac8b67079e2af2401c4870a621abc5e6846d097d1ae6b2385db0cca14a42fc88b5101e199ca1d83fd13fe0c9c641466795860f4c5b24665ac8e3e3c3328523160a0f4c65246658bb617e44ff88b5064e203c56f8b4d2376314228acbe1023e2e0a001c05f0006536432086650a2a17c42eb96350e0617ac40185db28a233ac2fc88b9110633ec73d874b0e7e1d1439a8e551d0e3a1474486b922c6199c73a84f309fa17046de8545225e048489b88e10956029c22f84d0900758d438185db0da614643a5873f0e8a5acc2fc88b3116a3d8c40788330cde200c4798b3128762fa2401c4fd1d0a3a1c72a8dbd1dc64baa398cd0d1706281465446d3aaf239ea332c5eb090e14c435794e9097e02543f9833d0e6e4d2a12fc9dd1289000e32094d92b12071402f85f10bae1454001874b0e7e1cd4aa594790e6217acad285a30d1625143cc85bb11f6097c16f91610cc914562ed96350bee22d440795648007017c32094d92b1207143989479074e58d42ed800328a231d42fc8425116640147b186e50f6a1dfc84785510d260d3c3a840038bb60714a3c821b03ce58d438182b30b06106cabc85f92d6622cc7b187b50efe38b484787a7075e000c2a285510efa200c89b86930c7a145435d86d31e4956260e294790f3a1a9c8478551128955e62f895789be706649868df32966146c54b55798a4641c26a3ce731cfa12642508e650082351aa6cc6410bd6017cabc84870a621abca7484bf0082)))) (q (q (ReplayFast.packedGroup 6 0x183cad086b88c1f025c3a3812d2076097c3a281110bd6190c9938fdf0c3e4302240ce751d0e1204742425f825a044404b903b04be450c369425f8e8e17ac28685bf012e418c39b412d8e8e025c2f587bb00b2370412f812d0a321cd428b85bb09aa167c0d0954521420374093964515122e7c9858a4c825b1d1c6e080970bd61eec28889090dca167caa2812d2c8a183a12fcdc10e8e025c2f580590be2150c551825f121204b4aa2859e9b831d1c04b85f1221a1f3c0ea87eb1b821cd42dd8e149d034e7c1044e15a0c6190a6e0d10d03aa17ac11785f10f9e1d1c04b85110dee09ec3694d478d5e43dca744a81a0f613123a3c491090e3f1404b87378be21f3c369c6b10c8500be253802e8c870a4c14c803f0141183e4cd8a7a84bf18843f796f11dd1025e12f805906be1d1c3a587370e8217ac04b94bb00560a2414180610c863d14286860f20fe08fc2df84d528b6167c01e862e8c8752ec243848f014200f4a2d898b27a208fa04bc05906be097c3a3874b0e6e1d042f585830c8614342df84d50b3e2fbc31780970da65904abc8ee3152a0f345404097812e53a2369ce7d1cfe39cc6a384808c8701641af874b090e1b4ca60425f84be0fa41f7805906be1cdc3a58511092250cc321802b051244cc050464384be01641af843507d217ac39b874b0a26135488094330f764f0435c95772a79097e02c835f0e6e1d2c288848f092217ac28984d32866097ca5d802b047e028401e945a84bf01641af85eb0e6e1d2c28984d50a2212447e2910128661eec3a3874104be104411786430d2a39f47228e7f1d0238549f592ea8c8742847ed8dc084bf01641af91652782190c12f8df39be62a9212fc25f1cf54c2e84289fe941b0a94506405980063ffc02c50638bd60dde7e283770d1501669d880030f920162819c6e52865241601f803d131651fa41aceb914f51e460208ff08ecb171c9cd468d8dd6266a31fc5271d7116663b2935c86ef3f14b34405980b24ec2046cab724c6295a02cc0030696101c90e863f00060d2c2038059011a01aca4d94171fbd023631f805900060d2cace8061011a125424383770a0220d21bbc4870bd61662046c0030696016431f903300c2418c7cd84072b0a0a34a4d89050bd617c42a18599154617c42a18003080e526cae080e50f76023428496450db218c41bb940f0826531473e8e531d021c4452a45998696101ca4d930b20fd0166a4c80591f8a1a149f785eb0b31183e3c8868c80b3183c24a80030696121c02c4701890e1c02307c63f0f76000c1a5808d0be2150c5518dbb1ca639141758a6d0756183aa4cc0030696532cace8b7f29315676001834b2852532a523c5431cf5183e5398a470c1e29b231fd4f10005120631f8480ab2b109c7b955899bd60b6aac2d02120c60b6a3edc0eb01ce1f6a506c27707ea0dcc13c8a0caaff36ac4d548359caa391c73a88351d1155ae3bf86e52cf955962e487f4aa971944ab546718d8e19c2a8ec25113163e6a8f1c54b29c6478c05040b5854e02d2a71c041007a15e28f1c06300ce478aa37c8fd0b3d4fce24390f4a79f07449e747018bd6144428790c909a61c02985c9050fd91c0634087008af71e642bd5281a1425bac94047a18bd608b40e7873a8d07152c3aa87a10d065a8a3d0c757288225844c687a0811b02349d84ded9bda1eaa940d57f03b544a683694a0a09719648c74f318b6e16d4b514ded897e0c2c2634db78f524a043d549dd8be2597c68b430b808236da154c7bd1a55063e0358061053102360018fff011902be0f18d48811b51bc001808d06961ad404f94e2811b000c1a5946f031e101c057921d0006277404b808d080e0d2c798834b0d6a5134149825504a203943dd84070bd6121c9be90e328f2478c4e485b70aa60c2c9f99635055223ec4db8413261642046f68acd0a3253124eec40706963cc435a829900d64874a2640afa8de000c0c7951d012e101c1a5921d0d6a1f24057950b20961b1630f9128815f000c0c7946f2c8e121c2f595a50be2547404b808d080e0d2c90e87c90f760944aa586c5087e14641f8841313ba55b405796c92a99552e203842d0452073c1bb935caa3b1ad41a594e38532526614d85eb090e1314363854b23c623f484a50d78086435a798c43f243a10b45f74f2f9bea3a2c2ad8e669e5b571c73a4ee79dce1c6479687111e611c6638587191e5d463e8c782dea8e71b049c0547184a24f5e9eb8f9aa8df000c3e494caa89b3f1482d85a2a82f241489453d38b8e2c429a4c5eb0d5e14c424387550eae569437b8692831f063c8ef80029033177440c473d90f61cf2962c4f50b811b1624385eb0d894a0633089c8831f063c3dd93b093bb1974a0b82e08d8b27a49e9851112121e443628700831f4b14001818f088d016672a8e471cea01646de418f8be2000c0c792c5289a101c21f83ef07e24874a3a94ab25024d2412891e513ba1e649cb544d880e10fc1f88f9aa72f418c0349396a7a716dc24390e3212a43d43ca8bee8cbb0b8432e82da831f063c9d8d2c5088e000a962c34b000541362a593d2831f000c7ff818e9fcb09dc0ec85809f770c441fa418f8006063c203904d0baa3eec44780111fca01bc031879d06960a6293ec027111e02d2891c5c7190506e61539122831f000c20381b90bd6000c203818f09e2) (q (ReplayFast.packedGroup 6 0x88c07285eb017659e485240bba9b214e42f581a10f76332c67d879526fa33ac22f85630ed602ec37986f705f2328c0b6855f0a8a20ba2b1c1a10aba158c2a281e90b4e11f425542f98f2a52ec45d86a70f4502ee3ca8964800702042c182f917de02ec5728bbb07a6316c6419515224642fc3bf96b30dca10642ee85f911663d9c11096050342405c45f886f1172220c7b180e518d2321c1b5915b07e2000c604944f191e07b496c90e914b231ea001c77f0dca039400180d5290643a4904849110e502ee89180bb1776177420c85f9116622d47b3880f04422bec5ab40bb81762b1a34bc5c90b8e2d3a05dc4190bba2b844a18abb0b8e42fc2fc9605116622d47b3880f04423d24af8815500aa48a401880bb0d2d2fbe63a82f981020be4512d6170e6f591c4a595fc85f31cdc20b8a250102176cb5990bf1d7217e4372877f116622e445f8f671ec6220c4378a4d07a6377cb0287e910e2405c11080e527425a2c0d081ed17de0be46578b6512964b648748cb31952296623e966c85f3176c2fc88bf10de29344598f63082e3854b138c3f14b254541ad92d90a72311c61b93f705f1385600183550a72394a5f7cce3011a313c5ce8cbd22b609441a68bee9bbf0f4c5fc8bc51bbe2ebc6f0d09f0005377e2ed85f9116a2ebc5988dc18816203ca6a8f4907a205945e892030ef62fb257dc1eb1e911cde04087370b92171c1de8bd312962dc239bc5db0bf222cc7b38425200a4ba4372877f0e6e53143f4921101ca068466d8a9f159314e44b2446588ca118c7594a25810228949e98417159a1774b0287e90bf2039445988bf1ece21bc1108a4d034228ac56e96b31d7221c43728b1d006a4e843178aed158654542834a258102176c57d8ac90bd6171c2128eb9200a17e4a6287e916021b9445980e5144a14e4898937085d703942888fc512d20baa6ddc1550149326e57d901719812f36b0985dd0bf222cc7b38b031007405c665473781022f6a317c5332865020604087c118ea0204679862f24ea536402c8b031866176c19187368c5f02043e08803010253640828bcd2d8a18bc0e781d512012f362ed8c3319e6584c5bd95f726e9200eb09808129b204143dd880319462c0c2ed85f5116a203c96d8b7b01aa18ba401c3550a7217b4a5d86b918a21a9c34140819b76200c02c8081224629ec88b8c08810336ec401805901022966b2295f514b229aa401cdbb020a444c4018c6907a22b92401c8031b7604148898bcd0a72370422790850e6a57f464d4dc1ac8e589c64d4bcd900636ec08285f10f9e2f3422790850e6a370cafe96b305de27fa5e6d6472c4e3ae452c8c4e90072f346dd81052226370429c83551bbe152c8318de1100615dc37296b29bbf14e45e6810522261ae4b598c9b0dca0fe41fe910123222d926e0cdc1179a36ec08291131d722a226e0cbcd1c2a36ea2bbc4710a964e0488084d3131a15dc9aa917323161d4235cc539020a52ec35c85112866123c6e046b9a9760d5429c86f729e622ec12e86930d4e11d435c875685d7377c775851105d63f147614e15820a444c57b8eb9163a14e464d83cd07fa2bb42278ac29b7731d4b098dbb00b2176c2128eb90bf2341445988b91ec61fec96c8b0317fb33cc54f8c3317fa33aa6ddd613020a444c70a853926765b146dd841303aa025c80282f31c892606b098cf316f630cc2ed89809c3333cc5bd8cfb1866176c3fa4e15ac26336a6f0cde11d8a0bac7764dc1809a097266dceb91a0902069678080961b171c2e28b0c99375acc4ff86e505da0bbc2888fc51b8d1fd62e387f48da70a7c3694bfd864603048fb4bef87e238625e6d6472bda57f25a3c3d118d12a261e88ce2949b105c5264a59864227fa526c321249924665a483cd168d1fd606387f4910f05ac64d47eb8a7e4ffa3a3c2b71f351cd62ea85ed110e0344a5f462f8bda08bc115831107d218bc108803d06b6052a227c5ed089e1cd406880cb119a18bc11547358bda113c0c689190c5e233418846d388060d8cb7c418d881a063410846b9890e14e40828bcd0fd641f2307d1f70b8e1fe43fd8889117213bc2d785f48103183c04086b900b2183c61940818c1e020436985db16061cdc39a4745916a4ac445c47378182171c4fe813723ee01dc9f38cea8e6b183c67946d380b230ca35cc32318e9183e02c860f065a0c9c604460f80b2183c2e38ca715ba0f44612460f962214361e88cd289af1ef4678408180b2020426b841506be536473044d7a9b2016404081172765120655586eb14e5105620a8c7306622ff220ac32b064630c2208d37514b10c4611783f1289652fa12fd4bb0ef208fa096c4d728b1045e19992f3065a301a04bcfc51fbe1bdc2884081812e0204096848720761abc29884bf022e1054a3c86c72a15045e2438d470a621abca5d8bef022e50cc12c88ba825b02042f58311025a40ec01595452922097a188c09700b2160c0968dc1022240ec3698b7f1fbe4bb42388e751d0a458c240425f8b3e242439a85ba831f41b466d412d812e3f1424887368103025c02c8747010240ec35794e90a62351c25f907b0082045c5f78061289a561a08bd45513d102063a380970bd60164096903b04be4fb4ae0964317de10d42cf85b70b7e152c1888f8708220fd404080b10a1a045c3a2818e84bf04b412f84f70f76) (ReplayFast.packedGroup 6 0x22e47b187fb25b22ab46e594ff224a343483880e5063e2a726e5c4410d062ab44688be898a7000c341805908822ab461f8b8d0f9201645a7c0df22e127d63ca897e8d0711043418c82928f101c379c35124391a0e00193390de6585c37985c50d0611046929145122221942fd85270e891bce212800326721a0c22086f317ce1bac23446f38d06110469286eb13e91a0e220800326721bcc5708bb522461a0a43ed13b0f2a251a379c00326722894001933908822fa400187c90a720d7437947459a3e4abc68646f3884a176cb0084690bee039437288b31b9614446e78fc48d071a0ca958c5e8d071f241ae84291b9e5a7443e880d18a646ec5a74441888214842918683156e1a0c220852314f61a0c22085230a3614642e38425154a1bcc0408a568d07110429086830e8a323a7eec4870d5e1faca20961c8e8b1a0c22085210a3614642e38003084a4ce468b808117f11a0e22580028c1f1a0c3538c5129761e343b98fdd0ed111062e390f722c647ec22080c115ca323c19886cf0c1e31ec71888b90fca17ac24387450e4911068b1844114f547ee8b1844100b230228b1d0f70882000c02c85c70bb63ae455b87e917f217b462786b98b8e17e445c87fb0646030435c50f780061f24220805921ee29ec2ed8e3111663d9c60492bf15ca2d5c2048359227644946349017177544ce8698d92a1ef000c220913322c610b42fd88b90ff622d440788b31ec6176c21292d92156171c87b9165a5560c8c0608ac323ee2e0a87bc42d00b2539487b5163885a42ac02c915b94d617ec45a880f21d144ce2fd88b90ff622cc7b1844100b2171c8ad87e90bb6109496c9133175d456e22080030bf622cc7b387c90bb628ac52b901715260d646e751338646030456691f717c143de5a2903f182943a69ba8a42a1a70304b2d50c19cf61d2c74750bf890e20ba831c5332a81371e1c687508883371c001844126722eea6e3c5c70882371c2e385dd0bf222cc001842923060fac705c3572439373e214913b07d6460a220c4411b9e000c99c90628883373c22085fb11663d9c2e38eb919c64cb458e4dcf80061f24705444180061e5496784411b9e418e2e3926a9b9f000c1ab800308521e542e3966303420f141f5921c888310a42e387c906ba5a7443e844107d60f140d0966320c5371e572952b18d125a6572967f18b50bb64b48dcf05da371a83fc08502a141f66de94e71d11412e12882b72d72412ca385063959a40ee5e2967f166140b63678adc9f3b1b3c5d74f998d9e30927adc3571ebd3786a37859c905f3d8c7b385eb2282484441793609483176c2fc88b31ece17ac8a09659242220be2df92de8fe729049ba8a688e8b1b943a246b982660394a7f4577975a4dd45974411882228c2226c5210a4628a2001c82f0f823e64417857700063d6c22695fd1296585a226c41b26b211a445f886f07a6320c65786eb149a34946f08c3e8007000c2bb8f99089a3d6c41783d32af22ab42278cae889b3e640018519105e15dc2f886f3089a1f3c3f986b927652f765f3852717b93e6641787c11f3220bc2bb89092c8e3d6c20d8f9d07a240b43ca9359116a203c8198b4f0c5a2caa819c3d329aa081c0f582c917c63fe45df496f83d625ba816c41b179618b462f4f9d905e15dc7ad92cf0a193e6641785770c821f0c6924f8f9716149c5be4f5b8aee2c42503cdeb24f922a63e090be87cf0cc41f348178f7e281a38cc00f102d05160a290a28ac30cb445443b183020ec220ac5d90ac1045e20a8119022d063e856818e8a2b1c7438c438f8dae14521c4c38f07113d1620592189ddb0d0c7ad4ea9869e3aa229dc3430a753bae3e38b908acf10a42b34449a9b21122767c3f91f393b1602c807e9d870a947674e53885e5bd24fcc42f13f139162f596148ac317142b04ba78806553a4b2c5e121a51cd62e485f48d73045c8fd4577905e1f04001882f12ca15dc70a8e530a36148c552841b18f6146c2e39359117e21bc52686b9174e3e6431646b987a61ae484f8ca88d733e3c3168be08aef259400185230a3620bc7228e53154a106c2e3851b0a32041435c85771d861cd463d96d917053b0e28d8c368aef04141aa85770dca11a235cc1052226176c35c8c7b1f32171c80c83d10642306235cc6b91d670f4c6544e538a362c2a722c965000638562908d478a36345a4b2c003105e25946a3841b0b8e176c96c89111bbf21949ac4d478836148428c870101ca2fe42ee8223104224442b449658a321bcc29085230a321c04082805914f229a420d8a4d0bb625944334bef87f6420a52cc0fb020226e24b2cf630ad1250e02c8a6292130ff45c648799216206c9b0926124221a7c3bf86e5034203944b2482f99e6000c41788738a3633aa226c5ed020a5b149f994bf039e0344226482f890e125400185190b0620bc38186af29d20be425f87910c7a39d43358e8510f240b2417c5f10f9e536474746f3890e1abc17c8d471bd9158e21385628b4f17aca614563890e17ac7b38f630446088407281a128662424372947d0b4d0206973846901ca40ca001c0030f8231d400187c1010102ee2e385c51a39020600180811606584c2ed8cf301762f6a17cc54b0bd6121c29886af212a569425f846b139222ec7a240bb88463dcc40c85f50342069c93a88b3116a22e47b388951106))) (q (q (ReplayFast.packedGroup 6 0x141e17e85c70a0e1d4c4f1c9e30a46295a401ca2d018e29123a9c50705fa016406f88b51756203c5ed965d0f9244ca283c5c70bba141c2fb4739946a030459b450780060bf47dc85dd11663d9c80b88bf10de22d44078f63084e4d8490885070efe068428c85231526454c08692d91be5141e2ee8f67202e016421392110a0e589c57d843b063e55bc549832d166d141e02c810d1c310bf639c85070be2112417e87390a0e2c8c00185dd06921eec2e385f50a32197637d873285fb1ce428385f108921ce417e850716461f0432e46e180ee053a32ec8b31ece177480b800319961eec32e83490bd61bec29c92310eaa1d4c26986a70dc11ce66e78c5110061ce287fc251178919761a4842f081e0a9406a8fa10cba3fec349863b2839373e40192ec92bb03e407f80269007171c2ee85f718a225742ee82fd000622cc45f8f6710de405c671880327560f4c61285dd11663d9c80b80d506760a947cd8c949007314428385dd11663d9c40143cb84da0f2c8c042cd885e103c15280d506760b3449640c5818a0292628c00315931e54b66495d8a0e000c4ae8ac90b8e17742fb88b31ece177480b88b5111204347b192610dca177420c8f67044603941a485c70a72158c9c086b1099643fc3658ccf19b2146ca964ac98bba171c3ca85f711663d9c6218f4692bb17742e385f70bba22cc7b3901719961e544598f631ece484434f9261034203943728ac885fb257428382fd16471f045ed42fda9b21f045bd80031646177461982fd26e92c8e3e0800316f62c8c65185dd25b60bf617e880c96470d243dd937f18a1257628380031646373c4ae88b5101e3fe65989375175d2eae2e388b3116a3d8c40788330efe2cc4a6a937522e23fe45d54dcf8b8e177494e92b10bee177445988b5117e3d9c407886f202e3d1c0d08afb1b9e4bac93e932da7562cda975c79522a54ac62ee85c70bee2dec45a9247901e4dd461942fd9ece405c17e8cca96474bac9238b230bb64dac5fc4b23a48e4cb459183d3166222d46e083d117792c8e9969247000622d495883d31f222c8a996d24725db141c5ed52478a0e000c2ee85c70bee48a492352eb8006141c94e89af25d525762ed895ca5d71ce45ed52df87fa2cc2958c80f0b8e46ec7c88bc4a53b17742e382fd0bee491e2ee88b3116a3d9c407901719963d1c57d8b6ea4533f8c4594dcf87a62cd49d58b6292630a9449849af85fa000a43ec3fb163d0bf608382fc8a0f000c4ec85068c5f041c3174507800626bc283938b10fa29e63de8b9c90fb0d1421585dd0f7611143de8cbd25b620347b39017242221f467145078a0e2cc42838003135e10ac1a287bb088a2f1420092db101a29e45e8842106c6216c14e92889a230faca1b4507884e000c4d785c70a0e043468845078b8e26bc2138506944b46ec9ba8c14935f000c51283451b9e2cc42ed8bf9248e4daca3a88b5135e2f126e7c42b2452373c1f985dd173a4dac4598f672306405c5b752298bba10ac94e8f672afa405c1f982a5230648a294ec5dd0b8e203445991bb26ea4dac65e9475189d28960018a251662176cb5d8bc525b6203c45a8933021a2fb2512c003144a171c53c952b16dd28962ee87c92d760d142e3929d054a17dc45a962f14494a762159288a4fb22cc7b3901719c549ae3728928a48f2fe44eb8baea45330944eb8ce2a2e346ec9ba8ba0a1ef041c37d862e9b9f17742e3957d269d29e61a2842b253a24e2512c8b3116a3d9c40790172376373c60544418a42148c53c40038006110487b82f98f7a323a001c44105f2171c3dd80032bfa591ca8a8409144a1ef465796171a4a466402c9645187e346c40d868322770d6489d8cd29f671b3c5ce4c538812491a41cd375018e20e2628d4bb0a72314462947f58a365b9a17cc4410f7a1fd4692917100b21fd42128003155a30fc14f8fb319a60be45f4842d2452000c2168059187e2ab41ff8363102a42ac5c64815902a4aaa914d4e5195d0be622087f522e22ab42ed87bb0be2346c7b388b305f241c42fa4fb38f2a1bb49678be88ddb10a414f8323084a346c077881f0dda21241ff82f5195e099481c46f7a8821bdc4c647f58882000c87b917100b210942ed87bd0f762c7498f8c4f0a46406c0608323053e4e2c4fe8d171f6650d4ac98795173a338c9ba84030fea203442d8d2b06c61dec65e52198a363dca8fdd1250bb617d44598f671fba406c060832313fa2f827eeca57265a2a4a17cc2f91fb945c600196a1088127f64fe91f6a2c7146c2918a60a24b146c2918aa4a1ef000cab384409fbb121c35785311bd934462ed87bb06ba14e47ee8d1116622ebc5f08bed0a361fd2688c5db1a22183c28d85f51ee622d40d3880f1b972dbc9ba8c249a2310a43ca969d12720fac1e281a124223dcc40d851b101e2e0c68895631951183e5c18c372aa6333a283c5db0f76160c7628351131214e49a4860f18a6141c5988be1178a2fb428d88928a0f141c28d8ccf079e32a2629d3492976013402f86f704b9141e2ed8f730bea06840d388b316de3d9ca66869f192a0394283460f8bd6183a341c4252bad11062208683190528962f68c528d07000c34185eb2c8e2894629c5a52bf91a0e2208b110d06110421284690dd6349254ec6631a491a0e21285db00061f2462985eb0d0611042f885f71166) (ReplayFast.packedGroup 6 0x1bd62ed8bf30dea0d146978a1726d51bd62e386f506a234bc290936b1d7222d45a9962f18051bd62e391871a5e14849b58eb9116a2d4c37a8c54945b171c2f988b31ec6469c3ee8bd117760d148c3903a93f31b9488049f784564c540a54213886208bc11485b5042516f68d38cca8427186c2de81cd12023e1c0a5803d04250e7e2e380030896176c1cf8cff0bee22cc7b191a7135f5794665439f8b8e33fc0bec7dd17b5021e9b2821902fa021c1cf8deb2411021e0808087029d0f8e29c83e292df1f748d38b2491ef2dd459387dd884e5b2a3adc35d0f922624b4e91708a1b2fcc4598f6709af405c66f400380f22c443ee80790eb614344b781a30be21f3c47b80590c42000c26b82610eb63a641e98d5692df000c3ca86fb06863f3247bc0790eb6000c564850c906f149c2fd42618f2a10bc20689f906d652ec8a98fe5216608fc0e889372a36098401383990a930aac1c444d789ae1f0426b854900f220dc51d8059167a000c47b8fc7165523de2ee83d104d62da4433886d0f2a3d9c4328f47126606848738b84906f135c3e080790a92135c001862f1f8e172402c8a5117521d1620d942689af068c2a4805901be01e40018b71152e30a42e492ab017a20347b3874509ae3f1c5e944d7834601e400185dd1936135c3ca8e8d0f5a1bec6c6474596e21724955880f1f8e2f4c2ee8745257d15262a487dd8f821d6a2a4c75b0a92000c081911300f21432317c5c90bba10642fb896f059115262a48079171915263ad81a30c5e000c03c850d0be21f3c1e987950a92188474c8e531aad15262e4833b0a924d6239bc52719c918be0018079034618bc679810322261432317c9af2c8e01e43ad89090c5e106c9ac93370efe1cda3adc079034633ca39bc41b116a203c819462f87a22da22a4c54907a622d49148dc1177d152621782a516e22f4cabe880d23763e4464c446187f60ff459e41a380f22c440018fc70fba01e4568807917d201e43ee862f1a4a2ab439b852d084e176c2c185f12cb24014a628a410bf21b9437486e701ca11f424388b51172553444184cb2a560b2441b81a30eb61e2c47b854913ee343485b84612be51d1628c88788e5f2aac9558c3c8c5f000c4ec807917d2000c03c842b0fba0d145688107145a2b4c57785190a4e21e44078af50dca24b43178c351f1e1cbc3a24af5a12e06840d3906319992bbe56996470bb617e44598f67202e334a569d6470bb655bc9a74ad18f7a3492516c7dd00f234921f1c7c907c5278e1a1932281031b3c1978080929b1b3c682494b865e579a32ec54510b918ce0608fb31b1501e60018fc700f10f8e1a4865c81030fecaf383e3107101e60408079159911c6238898c818b117c7884081818a01e497a80c500f2488c04080c48a0f2b749ba8ac2818b01e42e386330a0e031422680591799031631980790006310c4598f6324c21b94062851b0a4218bc58440c580f218cc62188b31ec64d843bf92610dca3d9c34f80e5242222fc43784270232141c2ee800305ce278c5168ad306022b44367944f129a2bbc0d6894b0c5e2bf457c80c51e252b468e88ad095a722fc43788b5101e22cc2138af515a62ae49d094af063e55bc5684af5a6ea513c55e4a2d91663d9c34f80e5117e21bc2138adb1602493418f94af2dd22bd24f1c0790c66310c45980031fc6278a283c63300f2141c22680790c66141c02c85dd0b8e17c42fc88b3145a188458e902d1cfd141e2ee8c431166141c28c851b0a42158c5844507988622cc001842b068a55f415285dd2b56141c56e4c438bba171c00185f926d6146428d8b09020e45da392c32d07f65b42319c0790fba18cc02c85c70e4a2f362ee85f9160622fc4378a2b04d62b72319c07900062f3428d8632979b000c1a485dd0b8e17e4459956f13c752bc57b47dd9f72000a392c523145518ce87b8b0a8a0f171c2fc88b501eb58bc561407981ea01e42838b2281eb141c07a80790006148c2e387c1084e3dcc0d081a70c66332a37cc7c1186518461a186f92a65141e03c8003067e52da17ec7bd19c50206040800281eb01e417e80f524e913be98681991ae503d603c82fd263e000c03c80818f760d1c22340798a0e0bf404080790a42148c52a40798102141c00182fd14ae171c2ed85f911721f943fd88b5111222841738bf90c2203043678331058604dc8fb84ef02661c94394864500f2133c07a461185fa01645d741a58836513a040c50705fa171c0d285191546109c04041a58bba171c2fc88b30a0e0bf400185f1179a06943e789e2834b171c2ee85f911663d9c34f80e71ec648440d181a526c2405c45c87e50ff622d444488a10b0631440608c430d9e0cc42768729058647dc3088235006e1f72628c5c70bba17e44598f670d3e3d8c93093610cde1b940729211034617c451690171172220c02c8583105e55342b1847d099621743ad878b11ee152474a927f1831310e93f927c979b171c2ee85f9116617c417e8507145a016431096f11cfd28b685f854293c742fca93450785fa171c51689e3145a141c17e8059000622fc4378a572d822ebc5d5cbdb15f7106c1844a2d8b8e17742fb85dd0a0e0bf402c8003116622fc7b3886f202e5b04516852315f62f3420d830918492bee3ca8c43242128b67b38427153e57d421d831f2ade3f723a9c42f206d)) (q (ReplayFast.packedGroup 6 0x1ca471883d30b8e148c4548789192a22d4407943b16ca25945e288950bb60c9c22c8cb30a8e44dc46280e52576422426e81ef0abd1ca6ac58c5a8a933f345fd429d82fa52cc0be85c700060a741e98eb70f121f745e295e51929021e2ea80d5081e0d54043429d87a632da0bec17d053a19020f0c0c10d9e0cc439482c3282a04da0bec741100a103400181e1053a01fc3eb8e3111663d8c8d3817d0b8e1f745ed8ccb08620dac45e90b3244e24dcaa3839b073215249dc48bd8b8e1f745ed8e3111663d8c8d38ccb23660dac45c87fb113631d42128ed908d21dfc372913f0342073467d8bfd1f2e517c298873b225522de7cb90dd0e762302402c00303c20a7403f87d702fa38c44598f63234e171c3ee8bdb1996328c4028109868609b434d81092302271c8b4480598ea38c445a88a1084a30cc060832307bb0f74acc47d783c20a7454f474182fa171c0f0829d0bb617dc45a880f0dfe148c4c046ff94be4dd451b417d8006078414e807f153e38c44598f63234e332c3eb800303c20a740be8a9f0dfe1d0463a943902123b0a3a0c5c70cc634120bec00300fe2a7c71888b31ec6469c665817d06d64cfca41940d1fe20dac9fe91e504ea1dd412e417d800601fc54f8e3111663d8c8d38ccb0006171c0be840f08621d04152833d021f043c7fd86d70d2618eca2e474180062a7c2e3817d08b210c471888b71012148c20785ef045e08b4a56810b03420734120888f042205947fa803d03e201f467585311d064ef43a084e0821f0cf41528431081e4bfc0678a0d07ea0c4c08790c288b310c422c47d7853a190400181e1053a01fc2ed86ff0b8e17dc4598f63234e2a7c3eb8ccb081610c41b5940d281e18e47fb8f0323ca09d43ba86928faf328c81f8b7a8dff171c0bec17d00fd1bd621686b9869656aa30bc7c91b2511462168958853b078414e845087cf22cc7b191a715250e7e3c491c4853b185c1cf829d1f8e43c429185c707ce030435c8c8f066222f495d46b98a46176c35c43e7989e3ae4604429d873e185c291800300fe171c2ed85f711663d8c8d387dd08122f4421486f517f23ae45dd829d06d642cc49b92032a8e0e641c482ab277209dc1e182590c710a7629185c70bee22d44508baf178a030419883ff25760f9c072833f053a460237ac5c7000601fc3ee85db0bee22cc7b191a718a62f421cfc39f1f8e0e7c30b8523000601fc2e385db0bee22cc7b191a70fae45e437f439f800601fc2e385db0bee22cc7b191a70fba0e7c5e8863386721cb21cfc00300fe185c1cf85c70fba2eec001807f0fba198c5fc439f80060e7c03f4617800601fc2e385db0bee22cc7b191a70812185c2908ab70f9245ec54946178b8e000c03f87dd14ae185c55b8eb91f8e29ea30bc5db0b8e17dc4598f63234e314c54944d7912a203c2e3854702d6278496b84dd0abd11460f084d70bb6171c2fb88b508a2148c286ca43101e4dd4535445183c2143426b80df22b6114430b86210c662d1235cc5ef0d71185e26b80df1f72456c5ab87c90b8e176c2fb88b90ff622d440788b31ec6109476c87b70efe1b945a280c122ca14c46d144518b8e176c2fb88b31ec6469c45a880f017e2894a0192bf13c205946128451188d135e26b86170a42148c55b46178a1a176c2e385f311663d8c8d384d70c2e20145498b6f28ea1bd2402c5c70dff338c75c8c688c2f101c30b83392439185e26b86170bb6171c2f988b31ec62b7c2ed85c70be622d440780bf280640fc4f081650dfe11446958eb9190d1bfe4b486631979185e2ed86ff28ea185c52146ff8b8e20d455b46f5a07e325230bd4cd150d0b8617082df07e60a9c12989870789135e1a9840709ae10b48e4450d800601fa26bc5db0b8e000c03f87dd0bee22d440784d701be59748698d8689af000c03f839f0b8e1f742e38bf90a423ae47ff8bba873f101c2e385db0bee22cc7b191a70fba0d4c49c8bd083c307841cf85c70006176c26b86ff0dea23dc29086170be622cc7b19145234e143230bc8050a42176c2e3861691ef338c67e91a70f120f3c0d5890d19421f8c8d98f9519f11bd62ed85c70dea148447b87dd0be62f1ca5488b291ef2f547f08cc48dff135c1cf80032bca171c37a817d0a42176c2e38bd5084e59649b58eb9298a40143bf88b318de03943728f672422068437f46f597b21f7467e44d783c20e7c99c85db0b8e000c37a88f726d622cc7b38f6309ae1f748d38bd089af000c5f985db09ad23de2e38ce3084234bc3c493368deb102400188f70dea14842e38eb912de1f745dd4a2d86ae1cb24b7c5210b8e3ae464448f78006171c69787dd17f11bce20486f288f70944a3889e7073907860f0847b073e4ce42ec85c70bee22cc7b191a72bca33248a2850d9f8e31720f0c47b073e171c00185db0a1a33f45ba852113ae17e475c8c2d116a31bc19d880f0866040cb5a82a523760c4c0f08c9c8a1b4ce423dc0030bb60e7c2e3847b0fba2f6c2e387dd0bee22cc45a8f63101e469c286896f179e275c8dd85211d722e8c5de9475176114362e385f7116a203c3ee850d0a423ae451646f5868a4872286cb2f0aee46ec1a89187178511ee2ed85c708f623dc67e8bd513ae14849b58eb9185a22cc6378f671fc6405c662447b8bb61bd423d8bf10a1a4daa23dc5c719be069c23d85211a5d) (ReplayFast.packedGroup 6 0x135e2d98ca30f76171c1aa84d70bea146c67586af123a482c3d544d78b66328c45988b51ec6226c26b8cfb0ef6121466587890356519c2c786e508fa04146d84485881610c41b592032a8e0e64a07940d071218e424245b3a5b653340b488110a32148c4049275079e17bc0828355199610c411881a103a607340f882b70dc1136628c93ff2249021e00185db003e1eec2e385f1100a103c41a94fd164606a421389ad24323dcc40d8821104633ac28c8523112a244493a80d506aa1fac48e80870dae1b9445d8cfb28ce1ee42a38ccb0efe16cc1b984d90b5a15740b2876b2bd6086245ec7bb0b8e06a421389ad1ee6208428c8523224a244454986af2a26519a41ac053233233fa402c003003e1eec2e38835117a2dec59189ad0352109c40d921928f6135c6758805194522f600f87bb242d22de4d6881b101e109c2e381a924322dbc66784d723761abc66c89cb192922167b389ad17a20f3c5e248358bb6171c2f8805319fe2e645f983511312109c66f81a7202e486440d88211a26203c48886af123a46ec3728cb70f721dfc90587a2900b1abc3f7c9cb19f51f5e1948327156d1d060d58bd08e5317642fb457f87f615de290832f2d15045e08b87ee8a930ca45a1441186763e6a1c7d24716f50bae0d581a914950a769ba8c0884eb0aac3a942138baa086488e857e83df0dac12883972a3e47920bec0d5081e52ac108861b02f60e3a012c0d5069a09447cd898b054e26540428273240d007e0be85c7000607bc01281190a4601fc45491170f12007c1098c25000605f40f78025003e084c08c807f1c6222cc44d85c70a465acc37288a90efe445c4b2836b175e4cfc89f8f970bde311c0d081cd130e1ceca2f84d52475084e2e385232d661b9408c807f11521e244b2821304ea31a414e8bd084eb38c445f886f116621142e385232d661b9408c807f11521e2420d8a7d0cc60c9c1ef8ce305ce09441a793fd0d620a6c1328065120a028417a853105d5084e08c807f0b8e148c4b2821306d622a43bf8f91281a2eec1b59483081a10c489f940f1fee07340e98deb1ff609d411f42138b8e148c454877f0cc60c9c208821317f110461b59483081a1ca21c7cdeb2751084e1a78e54803f05f40128e31116a203ca1d8003023201fc2e3852311521e243bf911712ca07bc00f8b37163e0dac2188e5323fa0f0c89f8b3304ca073471888bf10de22cc422841b14fa0c9c1ef89a505e9007e0be8025023238c445a880f2876000c03f85c70a4622a43c48b6f02fa009471888b5101e50ec2e3852303de007c454877f0fad007e71888b5101e50ec2e385230232198c1938b9d069e007c781402583de05f42e38025071e4d64109841107ce171c9ac88bf10de3adc3bf8549149a394c53d45498b8e4d64459889b083611a43728eb70efe1f74522933f227e29940d081cd28be11f41b585ef116d10462e39359116a203c75b87890fba59742088a5d26ea28d2208c5c726b222fc43788b5101e3adc3bf84310a92293472984108a93171c9ac88bf10de22d44078eb70efe106c21b8a2f07fa135c7a48ff7087629940b2877b073a394c140827f0fde00ac3d1421382fa171c1c79359117e21bc20d84690dca3adc3c487dd004a07bc0018549042615dc526924d063e2f445a393c70866040cb0492d10b6a26e22bbc5c71d6e1e24612421383de000c0be8025071e15242e39359117e21bc75b877f0fba106c2bb8a4d249a0c7c729836b17763e5c1094577804a0e3c2e387dd2bca2eba2a4c5c726b222d44078eb70f12372c2e39359117e21bc45a880f1d6e1dfc20d85490aee2934a2793751ca62d522bbc74106d6171c9ac88b5101e22cc7b18eb70efe1f7421b85f1228a2d0c2bb84d71e9210c4622816507861dec1ce82812d4915262e39359117e21bc45a880f1d6e1dfc2a48a4d26ea1f5e7298b568e83171c75b877f1ca630222a4c5c726b222d43ee8549168a135c62345498a72171c1b5841b08d21b9475b877f0ef62ebc218913f020a35f4827851088f70da4442438f804a05f40018cb103de05f400185c70a920e3c2e38eb70efe394c644438f949a3122170c25127c900960be85c700060e3c170802500fe3adc3c48a92804b106c2e38cb10fba3adc23487890dca0d3467185211d722f440128c6885c30e3c0f785c705c22adc7c8852110690b860f7836b02fa0e3c20585c7000611ec3ee8eb70efe0b8406a940d29061d041a6918e8e83102c1bc90ff0e534ea4242d243227d0b861a685c726b222d4407841b08d21b941b5840b05c20944ac58397090a2d5a170d359116a203c4598f631d6e1dfc3ee836b081645145ce8bf907fa0824218940d016e503c36c82e088f7171c69785211d7224c4644438f83de05f42e38003071e3adc3c4872915260d5484f85c726b222d44078eb70f122dbc26b847b0ef63362109d13f039a2334109472986d650349fe872923c90e3e558838f196115266ef886c871f171c2a4836b0816106c2ed890b116a1edc2fc86e50a3209441c7839927fa1ca63ba89c08a93427c407836b081609441cb81651e922e6214ec11508663f5a0f7c17d053a38c445f886f07a6171c29196b30dca000c08c807f11521e243bf911703de4214605930b14fa0c7c2a441ef82fa0a741e985c70a465acc3728003023201fc4548789192a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1444083964483df007c0438ad10451021e001801f03de3484afe85ab0b52021c1188cf30f820f4c657933f19a60b168d381ab073d08c60f7801f010e16acafe82310c262fa2118c003003e34840d48427201e1e24669933f195e0f4c67987c9058907be0f787c10f76021c00f800319e6348416294fb2d76112c5f4823119062ab40d4842713124cfc61f8d1f0dda1dfca7042c5803e32bc20483cf227507be1628087003e000c1f1840d088a34843948eb7116a22fc3c4889510de334c99f8d1f021207bc61f8459949a320a222c01f0453000c1148d2087c7007c1aec3d3195d0b16043801f0006348439488b31ec6469c3ee82c5198243c45e542c598a633ca043d647010e1f04043801f00062e346908729117e21bc1e888b5101e46eca6a82c519a632bc1ae8c3f149a0424641435d890a1dec68f42c58c5e2fa2043d64706ba0b1400f808719e61eec8aa43dba4161d32043c35d010e0b1400f8cf3003e2e343dd85d90be232bc20092db299a204c28c883f079e334c2258989155a30fc83880bd0d5e0d64084875719061b2c912435d858a007c1ae94fb19e50f0654680bd18350e3661f92ab15590d760438729116a203c00f8b8d237632ba162d647003e2fa41ae8087058a1eec00f8cf3249208c63dd8231135a14644108cd31222519c37283590e650d7600f8be9010e007c5c6842728f632ba162c087003e591c114c7dd17d1021e0018d21003f007c3e0801f010e08a4a6c42718a423412114c229003e09c43dd959284e3007c3de801f010e08a41ae80031ad617645ce82c504e10d762919339263d09c63dd915504e10b16a7e801e84e3171c2fa88b5101e53349ba8c128453021c00f85f108921eec114852323324c7a114c01f2716000c6b581a90b8e5652109c7bb247905f64ca8218821f06ac0d48bc6810f007c2e38003010e043c0be90f10bb60b1467f827124ea148c2fa88b3116a226c4448229081a171c66581ab0f124de42c68cfb0b6215143bd8191042508a699f8431021233ec2a385c724ea148c2fa88b90ff622cc44d86f9018231d41918bfd10ba17bc099853109960394287822908fa0684a2f42718006043c0be90f1058a09c467f91b319f6332c0d5878926f21f8c48694670dca0bfe08285392d8a440428893b5271201c44ca42c783561e247ca42c5858a043c0be90f12776328a162c01f010e043c0be90f10bb6171c37c8ca307fe09c493a85230bea22cc45a88b9108a22843fd86b1021249d437c852301821eec63a8bfd084a0c8c14f8531057e04dc162824500ee1b2c14b87e70e9909c6af2817c83e31bec755417d810e043c0be8003003e171c0f8807f24ea2c8c2918231835256520f8c003003e021c087817d19fe2c8c0d487bb0b8e109c90c8f7319d61464357835b013a1faca208a4f053505f6001801f02fa07c411881df089608c4b5d85c706b222f45dd8bd114ae2ebc8fd83230356148c2988e2083e3000c0f8801e8463102411841f182fa10242ed87bb0b8e07c41188885116617d42918a87079e2a4a118c7bb140507c61ae844682fb5a8403f410f810e007c001810f02fa176c5bd8cff0df2171c06384030412203c45a85f50a32146c291927503e2204444b880d0f7633ac35783db0fdd07c608285ef018e171c20182091022202465181690f760f3c6758ccb0d5e10c411881a103e201dc1ad87eb05360e340a7417d803e000c99c807f0bb210b40be94e50f76171c1ac86b107c617642e3880d101e3d8c45a85f50a32148c3aa95ad152505f6a7d80df0b8e05f45218b450a4603042fa88b5101e0d640848b57064627f46cb85310e6105f621687bb0b8e28944068811101e202445a85f50a32148c8928a6b150e1abc201816902fa06840f88077134e0d6426c9441149d05f642282292232039453d8425053e216c1b083e107820c7c13294430dca0bfa087c087003e000c08786f916f633fc1388b22821f007c00185db0b8e043c03f817d0bea148c52b8a4314d609c6aa889ac821f176c3dd85c706ba043c0be85f50a3609c4b5d84452d3a0fbc2098459175e2cc45f08bbb018e24743f5829f0d96482c20184052c6e0e6c1228165040a204c41f82c688b30d744d688b70c1e20843c4950f123909c62e3817d0bea146c28c835d0f76116413884d7103626b45f086af0fd65104a9f44d78ed6203c44a8a2516ca2e0c95186af123a1bdc5ca4459910a20341f1ca2516ca0f3c5b742718b8e05f42fa851b06ba1eec1388b310eb62f8440686af123a0f8c7b187a30dca2eec3bf84250f7109c621389ad103620844078911144a2e0c357950d123905f645988b51ece203c4d68ff8821f0d746248bf317324dd4213880d1ece3d8c908898f0342337c49c84292d3a0fac1e28cb70efe1ee4372891d0fea344a043c003003e021cab38cff0bb61eec2e384d7021e328c138817d24ea148c2fa88b3116a226c44a845919961e240d58f9519f61ac4818877b0f451166207933f03de33ea0bec40f01aa0d540be818d042246440bd85b5119a27da087c58f24ea0d3c2e385230bea22cc1e78ccb116a22547b187bb021e31d4212845919f6151c0b692a30abe1dac22f86b119d61e8ca349442821f10c420782a5021d163e1e789ae89af2dec2d98ca309ae2a7c2918735017e22d4ab2880f19f6500c3bd816528ad) (q (ReplayFast.packedGroup 6 0x25a6342823e92cb041c1804959a37e243a161c2c3149905c60aa8171014906de0b381b685830a7c52692fd0581252e26a897c879710bc1e548859182023c4424939813607f248ec34901321ac497143bb8a720eea07bc0f701321d1c0fa438186420ff44078381041523de12292a091b30d6c04c9530918b0d048b447f58fea340a45bc099116d1fd63fa80d711b20d3404c888517ed1fd606b88c51a6211243fa87eb19c20f34a468cbb106a34b23fac6212b1e1fd2462c0d71a62178c46c88c501aa103c108817521320264473c34d029608ec472c101004d23663e784492b210a9e15381771e8923165cd83fd102e3232428c53302a10f962f1842503661e24a338851121e0f948df47ff8a8e1ffa26fc53313e5136e26d84df251d230699d96c507e206ec0e0896b056e482245ec8d903f922de1a68885ad8a04140dd81c1056e052a41ec5cf1c9120d68a782a690471ab412a829a901304ec0a39100900b4a2c0c288f08f9b0d3404c880482075ad408181bb03820adc3e647eb867609b4ada87eb1d8520163e893828feb0d0472c832f18991fbe04180268fd703fc07c96f7004d1f9e75787dd81363e12153c33b054a0a9a112c81b04491f3604c834102951d6e28e942a8e8f05dc0c38026854f4a443a3423b854e482211cc2390476216a3abc5e1280210ea353c52f0d4d1cce2e9926e8e631bac22f8f0a8d4f121c317d05521210c362e9830c86d343d4b7990f284b7096c013400986d2002229dd6c5020a5bcc88090f321e90d4e367837a861f031c41d40f5820241fa06bc0d716360c3c07a8fc3162214ec1a98acc89df3e9428943538f9a0d4c35391c30bc613ba304caf70f122c5a29dc7cd20d113be5158ac315ca013c40d880f140a500c57681650c1103d61878b1b01ea035a1f1c5e9234903d629d8b110d4e470c06f83e301ea18bc2778ae48c5f2ae456285e929f646940cc862e89df13bc19183591afd13be50e85e929f6469427740f595ca178c56e80f514551a9e3e6919881eb013c07a881a861f2c6c06b853b061d1a16217826d0c722f5a32ec5e30cba4dc21cfc6a70dae1d5a187cb031636035c18785350d620d3c3e3934b293a510436b834f073d017e45d805e873f1cc457b8685073d1cc635887c70e5318e43d446858d624ff434293828e4f106c406880f10e25082187cb1b01ae14ec18742ab87da0aac9e0417b881a4e240bd8901042d0f6e8b082ba861f2c6c06b872716222b945818add246a0f8c06f8417053e0c845158729158614d431a86ed0d962bb418787311dd61abc1ed473196262c2c9fb851f08be366a394c7bb036a2b0a393cb1b0a82035a38fc0c729da4dd237bc0e52d591bb62e780c71079184e06086cf0c2620ea370c6e10e265632370ce5b0e3e3a42317cacf280a2b5a309c5a911cd183e2e795f08b670cbc1998a1e8b6313cc2c945ab8d8e0b8a22acabd15fa05cc57342c38766219a06bcb1b0586035a1f1c3e3018202fc55c43e39436031c50f42c38f962c74588919914560f8c3108add205a03042d58acd0586115457245ab939e312a22ac42b248246645158b1d07c62b741988b11018240b431080df067e36621f1d19914562c7458891ad15ca0b0c56689cf26e6455456180e515da02fc9948f4d14090b0e19585250bc603bc8288f9f158602dc8bf40d789b20f8c58e8b1116062c6c1618a2b01ae0ccc2d58acd141e103c22a45ab94560ccc292841b0bc6522c57285ab15ba40b4060944f1f5a3e7c43386e501ca3d9c7b1921126c206848d845ab9456522c2d542c38ba62c448f68621205a514c29b8b0b0a3a39fa06bcaf716062c44515833305862b3406b84558c4240b4adc8e5881af28ac29285d305e23d5c57280d70dd611547b193c900fe519447d911088ab174c7ab80cf016e0ccc3fb88e5026e04cc1e6872700ee0394576868f222209444dc806f052d0b0e51583331622149457b841b0bc6523403f85b115ba40b4060826b1f5a3e7c43388690dd21b9c07580e71ece3d8c450888924224d8416184ed035a1e0c22a45b18bce522c5728b110a4a2bdc20785b1054a0ccc3fb88e5079a2bb419b82511f36537c05b86cb026e006c03b868f270516c6417849126e2154c4478fd887c713641f18b1d16222c0c5618b1b08360ff48ea8a2b12962b742d88acd233a4b3c572858f162d16c62f188170b572fd4572458f8bbe205a2c6d2111b761a7a26ccb1d0f7e2c0a1f1cb1107c62c745818a2b1586106c8ea43e387c62c745818ac31636106c1fe85cf233a2b94b6c881706522b742ef843b162e21a429b880f2126081c589817309b22bb2170c40b05c11366b6281d5039e0adc29b9093020a46744df87012a22013427043e396222b341f18427163a2c0c51591d515850f8e1f18acc89af2b34222cb170823523457b43e387c62bdc58e8b031586178c1fe89d1102e02dc0638ae515ba0a9420843e395ee2c0c1cfc3cd15d90d76a6a8d1e831b06344664231a5f629ca114c22916ba05b45c2422982d205ac65541ef8a5a2942043c01f010e07bcb0995fd2c8e46cc1ae41ef810e57f4b23861303dd021e0f7801f010e2b440018d210e5222cc7b18d25228a3f1c64141ef803e021c56885db000607bc2d596171a4a34840d489ad212e20747b386e50dd61f8c4598c830b1617ec23e85190a5a) (ReplayFast.packedGroup 6 0x4de4a0194091ef512be93a86f9259a203c45a8e050e6900ae02982cf01b200ac02c807f12461724257489d8816062ca12877b2b66501c9fa8eaf07de0dbc2988902895f332c3c48ed88057014c54f84af005630cc04f889c895f30cc21285db259a2924257489d8bb6514495f44af853e4afc1919301174d036606c8365a5ba228a06ccb7b24b612bc06c854d00fe060c9c485b51f0610347a58cfb19e6496c6658789113a0d9401d81fe913b27843b585472c26496c0c1840d2aaa25542fe81a119d64de422f963b113916f6212836b25963b3499880e50efe09943da8f7505e911364598f630b790b3e029844d059e289e0438b02859f021c56181a3085a56ac20285ef29fe08b4a56810b132a5a4c1679135201511460439222889b1134029808726722c0a226c44d010e000c03f85d91456021c97a85c924462c442288523017e2b74a5e880f116a1cd24e0c5290be911360298087089a28ac2ed92c3138111362e48b1d0cc63ae42268a26890b1dec2424b018cc62c724cbc52d132e4b324e0cb0308a22b7204bc529257d014e04b8c5b00a62c0404b89c10f822c1c5b281c1820a17bc99d96c507d206ec0e089010e320c444bd4b0787fa176c40b8cad2db222dc60949c180a60bcc580447ba6760fc4b629343241227020abc15708f52c0604b8ade95fb176c37586cf24b12b7e0438aec812f025c0298adf15ea3224068869701ee2c1c634429d853a320a57ac08715c92b7e0b1800294e7102c56f40918122054a07bd2cb0386186c07b496b8f862c72304cb112db22b722a4c3210a91113e1908329189d0eee1fd8321284503f68a28ce3234e2e5a04bc7c101fa014c04b82ff88164cec46083ef27f1025e0298097010e0bfa04bc0fd00a6176c1fe8817010e2c741aa83bb020a5794b62853900c6025c9fe42ff9586113c8d98b13162e5794b628af70c12068453940fd8f8203f2179c105134d03f602982f305fe03467c5925b01a2032c07e42ff80a60bfc179416382c6061c0b181c5011e07da17fc10505fe589c2ed8817134e313a17fd6472c4e105c1908a4d10ce3d8c08285ef2d8a07044a989ff0dca146428984d50e8e25ac04781fe85e7014c21b85f115ea46cc57e86e5089e0414af296c505fe1f3c6e182f31c9a3f1403794a102f52bf6afe841708d12bd657a8af9810e2b0a57acaf5010e2b7257ad6d915df021c5884ae78326290480c83fb145d2266b1a8b8511322cfa569c76b1c492b3e3c48a73a34e464c9bc49e1a3ce540c1b248998a46445a1d2c5c90f821d12029c053074a22645438c5b246e32ba44cc8991d8a016420580d90bb21c0c21b85f10f9e106c56f963514e629ec4f08a4294e71f0c29689d30bf20ff4459913916ad22663818437022e0d7c3e185f12d550e960298a7318b61f0456780d91d8a102c5ab85c907fa106c12883a5190e151c99b88990f1231a2567c7c114f63024196841b249a21b44328e31190529ce0298a731d8a2b4c54387c1159e53d445994a919292b7e3bd95b323b21eac3d2836f2abd2b4e569805314e6036421b927503263b1420b93370efe1e247668a9295a71f04569469d8ef656cc8ec87a50f560dbc34e879695a7014c53980d91d8a01645698327082e2e740da8d2495a7102cb238ad303161dec75791f92b6647649aa940b06de1dfc3cb941111521a1c7654ad3864e176420b96351db229043bf87891d9a2dba539ca73150e29cc21b927500a62b4c0c184af081a4e2403f8f4b0b6a3e0cb2295f5082e2b7c1908a6507ce57e256fc5d920312b5e8d38a8e95a72b4c1908a6a95a729ac20b95f5087621a4407819314865b641c64a7394e61f0421b908714fa21b44328acf9c6232ba539c053064e10dc2f88a7329b22ae61af96aa94e729cc03f8ab9081a3d2c7c595fd0b6a3e0c5648c250f12581c4544ac98f82176c193841707f64062562cf63234e334255cc7c10bb60c9c20b96272c8e29f480a88670a463d8c8d388330efe3b346694a738f82176c19384170bda0714257962714fa219c434886d1ec6203c43288331c621dfc8529635202a14a496c8d072caa4d7c61a4a4f87f6205a525c3fb15b9014e04387c10be228ac5768ae5082e0c9c2ed8a4b08620dac98d8053149e2c4c2e2854714824cdc80c8ac30efe0fec7fb83c5226e2b740e6806f0996520c39d8a06949f46cc3bd8ac3090a1724a138adc949728ac588800327a6148c30488a89483172490743b58bc606cc3c483b4946f0a6414886ad2b79289629f84c8943f4b4c3d34a1d83fe4b4c3d54a1b8a7e131a50cc1bd29b91fd607283e089070d5c65d835b09061fd2501d4f91ac927f683d8fb693ef0d341ad8620858f0b1c8c9946693e71a0411f49e187fa205a2d5d6290b55267e0e3899e939708fc50c95d0938f06f44be499f837a0ada115c09b25dd058e964914f119903f64b585b70b6a08b411583ef01fa23344cf81629383023c4b541b788060a7c526886707661734201886710d23d9c407869f242257c41038055018602e40db42c78bbe0b1a4d3c5392cd5269629f815092530d2437d8928931f0d6ca7740f981f24b424c5c3eb2df90dc61b8817923dd261e264907b05350f2e2138f671ec61a7c90880e503424aa4a3483ca93031a0c485497d813207f24b7c40324cd22662e6836b226a0e640b2876b1131))) (q (ReplayFast.packedGroup 6 0x4e14161892f071e2dec16184230df24dd4406853911763d9c99e89168587016493a901b0df106de0c585c717b619940db8a9f05860e3e34880028587171c3328a9f0a720e3c43c41b78b8e1994001892f153d062e67987c119e6000c5f488f112462ae40c585390d22242420b800303ce0b0c43c96bd187e06dc68f42c3967a2da414f82c283171dec757818b0d5e026c29f91b92816166c263492391e2000c8db892291e3000c497951510fa57f4478492b8ac6219a491c5dd0006079c02c846127c228ec5538943125606da478c8d12c362fbc4a1487da6a63b120bfc17f0ea91f3629488188e03108c31644d38b922cc2260d019148221f205dd4d9017634bc05d807f096a00ac5f9870119fe13042698b988e0301fc67f870126a6496c05b89228e03021c58b44d38652108c1fe90491af610ec290852702ca219c4f08d088983021c5608b0f0a42412205dc4b500561304682800317f202ec57e8ec50e020c7c18dc40b229e52ec04c87cd11e2412c41186d9206a01ac269831a8e03591c2ee870110da21942fb4afd805612d42608d0501762fe422796272c8e420a05dcbf9000617c4a8a892f01760164979835f0c421f3c78096f120221fa24f0c09b1ece21d40fd4701882e10ec1fe8b9c898312d401587010652000c4f08afd2c8e26c459284c10a1e3aba260cb09000613045aa8b070a4224225aad64706525a2c5a3c521164f149c6864b2580b20d7cb789518960f58d475c4afd93c2000c194892f2a2a0164afe89b12bea5a2c2908aac93c327841948417160d2786001892f00b22bf44f041ef8bf24dac0f74b098bba589c40b4b0795fa4b7c21d4afd90ce3d8c8a249e1949a2eba380c4b500562f6c4f0961315f913062f5914f2976121c2998701013613042638101289215d435182b70d8e43b49c84afd95fa1cdc75c4afd8006121c299809b205d292635687a68983121c29987010136130408080fb0d8e1d1c1ce49e1ac262a7c4d8c52d0fd1143e2a585eb090e14cc04d84c108da54e426a80fb0a1d1cde2908736924731246ae8d2091b706cc7b944b598b606c657a802b036212d48ef84b5136217242ed8bbb1246251c17c8c69295e236a491cec505f2248a4d8c4b517760be44f089b11d8a4d4c5ab49e196ae4c6464349b18b8a248e213948d05924cdc0d0877f22d631a2220c16513c108c62208230896b49cc5dd84b51812323c17c85dd13ae320a25acb570bba3e2c0c193192d2616d42dc8c830c42321c60482f9191e02dc367852126d6268c73f88b318f6450425a81fe8abb1dac232855c91e3026490344b7831617f4757429d830623c492d41b183620a7463a889d15ea00ac5dd84b70d22321c9a98b570bba26c408c88db02e3172420c85dd116622d47b3880f02e1236e647936b190505c67a3822302e23d221b2d537098d0a760d88af500560d949a3809925c206845dd8c7516ae3d1c40d880f05390d9663a87c106c916f63578a1a86cb00ac57a8365177606c463a841916ae321c2ee89230232079c2de870314920e8c55c8c890a8e4ad45208eb708d244dc3c286bb07aa44bc46d885295731e540e580990d6252d49504a498bba31a4a5785f68b7b31d420c8c09136217742de8c8f10ce21a41978f67101e35ec7a3822302e305c4af849a38a363c4a1b2cc750f8206c457a802b177631d420c83650306268c16441b195ea00ac524840b00b206c40c5877b2b66480c1b681f9238e3e120d8c02b03622ae45dd41b194923b142ec840b15ea00ac0c189b1177631d453d8c8706ca320c20c85470a4617d47b988b3116a06cc0d781b11ece3d8c44a8c690446480c3e080e70ed64d84234855d10ba19bc3c086bb08c92ae644e8c7514f6047c5ab4a4980562eec53d8c7518120fec19687c12da2320a4f0c2211347068447749238b9217145a8489d8f8231d22decc75191e4eac60444af822e2ae21b2c5c5190d0b3e599832f16a9014e2ec87bd00a64c5c8d340538a4231aa015c05300560b3c62d836518e90b3e0158af481a33ef4966402b80564ce42de402b80560b3c068805329e229fa167c0d10056014c16787bb095e55d44d144af8f7641a465142cf81a20164257805300560b3ca788ca1193a176c2969145113a24445ac88650b9217e244ecfd3077a326429185f329ea22cca548c9081a300ac543802b00a6227416789230bde268c216822f182a2d9465e80e50b9203424d1c7bd1941248e3dd80532b26328a44ec4af0b7a4dbc015807f0bb20b3c8458b65113a240e29189a2913b172495f8eb918251f9e05f80bd181d16f601580531945144e3de8cbc895f00ac56f42ff885a56aa167c053005649cc65140f7916a57e2068c52d268100ae02982cf00564ce417981630bb603dc06885f10fce04142f7933b2d8a0bfc1f783e9037616f4257851908f6555407084d50a2642b42ab93e88b7b0bcca6c44af877a12bc98b9145234e3322257c42519fa33b461680d9864a2bf2015c2cf06ca0b3c029802b29b212bc02c807f1246036454f84250b92198c6648789024a4ba2257d4d9022e036454f84250bb617243318c31053e4b3495f85bd101a14642948cc91ec633a48d3856900fd00ae167805301b217242ed802b095e0164491889d00fe332c93a8cfb0f1233cc05f85230bea22cc45a88b91ec6226c40787fb28ce) (q (ReplayFast.packedGroup 6 0x5af40b840b98d461e9a010cfc7017200845d743a98136286a15ac8b3295e55bc59b402181720084b1a8b4514d6311c91c8c33056a313c1a485dd0bee22cca57956f18490ad64ce8a6b0bba0b9c0b881070bf24d3441b8519189245dc61b40b99f8e02e4598840301720084b1a8fc714ae48e45ed93591d6e106c0b388b3116a1dfc40794bd1ca60ad45e883a910b5059e2ed841b098102e6010963502ce02e42ee85f711663d9c521923906922dec95a8f4701ca06848b494af16dd00262ee85f7116a22cc16492e72d7a216c02a8008817358d42ee85f7116a203c99a94bd0172030c20188b31ece0de40db81e707662f6420c92b51e8e01540aa94af07aa2154b5e87d297b348e42ee8bcd8bee22d4407937519e50eceb1a85dd0bee059c01082e7155e24d4b5d8171153d059eb1a85dd0bee22fc437802102ce290c5ce923927562dea0b3d6350bba17dc45a880f11663d9c01082e7297a4cd406183b3155e24d40b380a4876717742fb88bf10de48e41d98cfb275634aa1d9c5dd0bee22d4407933502ce48e4a5e80c3080622fc43788b31ece0b9c5e6908327560c7c15a956f0766338a5e6c9db0149286e2439462871b1abc04d8487143501e603c838c9757027c0fe4af1956e275c556402180422eac2ee96350bee22cc7b38af1084e4cdc908877f0342454c7e58b3695e32eac2ee96350bee22cc08c8bcd00fe492c2ee8af10bed2f365d580210bba58d42fb88b306f206dc5ea91d1184900865d585dd2c6a17dc45f886f04d64b0c4598f6702322f3403f8b7b274610ac0108b6e979b2eac1bc81b717aa1774961963516de107c16481a11f964cda5d5cbcd1f8e2cc45d596bb1f8e265e4cb8bf8975758d47e38b312556203c4348baa97af106c9264bd58f2a4e325e6cfc7175d029690880a50d3d2f262e48b449787037c9884bbda1a6588c5d44bb186d6533c13a8746974f01a4a9d4a8b9792306465f826b15152e8e97392b5083e332a5cbc39322052c368d38cd893df0d0c4f74ab9a34e330237fc5c52bf2151c87246098dfe2a5a283c0bf0781135e5498609257e30920dbc50d036e021c26b94752445135e0db83790a1a3e445864445888a021c0db83790a1a03b49114445836e0de42868f91010e06dc02c84d6836f11140db808706f21434b5d9222888b1114586933f1572021c566836b06f214342179183101a141c5884b0d810e000c26bcab909ad11160438b0d06f214340018ab90bb6021c2fb88b31ec62b3421382c926c206843bf915308892e163e08cfa93bf430472a41b7957206dc3f4c0870fd22c5c2ec93d3163a2b3456e8b0316220fec19784190a4240520dbc087163a021c97a8ab9162e2d642ec83790a1a10ac0438b11036e277a5acc087159906de7b393a300422bda05dc087000602ec0db4b17810e000c58b4b5597324e8c5b747358f8233aa068c0d10e6902163e08b7a80eb02141378074964b557445a4b0f893e3c7249bd0b3126d2c261f983ed2a8d2c1e12b93d8960b100c2e4820695e322d440788b31ec6172495591a718492b06202924e95730de47e3850c953b1764296931727911436286927315392a9e311861f0f2d2a7625a8a4b810e2c743b28b109073100c41c49f1a30622ca4f0c5c91585266e58e852d1455250ea468cd88c13338c2968a928a1b289c3e08a27010e006425a89e10a1a1deca468af7267e2b0c1fe87271e920594901840b0c11143620b85d916261714a46899b256a234457b82ef1456250c012850c93c3021c4dac02b159925ae35a829a9287290456147e992d62c0a286c5d90b8a292c80c40bba91a2bc200cc0bb0a1a0064225807e8e5f026472b450d896a006469787651a410c6e40789f111dd006605d9273003101e640690e8803302ec00c84b50e5e01e43dd831b23324c7c80d8fe686372a9c02c4079896a1cbc05d801900f200ac286805906a20c6a286c0790a1a24bc3b28b9d189e0a7c9ba8403101a203c1d989b519c514362e386650bba01e42f88ab900b2143445a936b156d1cbe00c84b5005612063b28bf88033000c4f080bb096a006493996a100b21fa44a196470e5e12024a1cf8b0b862a723f4c7bd15551cbe2ee804f1036203c331872e890328ec3318b8a8033006493980ba8033000c4f084b50032349449796470dd63ae484b8527034207f404d8d0c888322d440788b31ece100c22082068033000c4f084b500562b04b2380590bba1fa4555848112860a7c1928eb9003214649568aa28fd3177402787e91362206c582880f0e5d2bf652189b117392b0602c85f115733e2c0c185b924b64fb4aa686e51a9607e2553c351088d27860158be88fdf023c3f7463f97f218fc5f049239bc607f243ecbf914ae2ebc4cb8b308e3f2fe43318a5683171a345fc40bb896a00ac05d818b00fe33fc43e8bf312462784348962718920a7c1908b9911ee1c7a4f0c92326a631242e383fb06421f048414923803e2c5a43ec18b1a4121e6b6c8b98836f021c587418b817612d401581b70f82062a1c7c6910df1062e0db818b10f20e3c43e85c7082e23c6b13862c90fb171c3328003125e21f453585dd0b8e29341908ca710ce14642b1912490f321e41c7c38f00b121e6001887916625b645d74879925e01645cf95ff058721b44328e3114ad06de0c580032976176c0db87bb1646) (ReplayFast.packedGroup 6 0x7143ef800f030224fc11e43e7a9ea00ac1f38549089a14b42918d2521e233ca226c02b0a92176c2e285f3116611347b1842d234e42ac6348a9d19c50f9ea7a83e7155a2a4c8928acf0342443408583b10bf90f9e2ed85c507ce17ca2a4c5db0b8a002420d9085079a40641968c248383070407e436199fe1b4c69040fd8a9216b443c936f1f8e00ac07e85db207e0d846158c6d259a4afc212880d0a3214a47b1856919cd0d861d28c3881fb16b47e3802b080221e49b7854901fa29d45328a99084a293414f83cd10d21f64547836108624be243cc5ad0a9203f47e3802b10f201fca7a903f188e4b34562880c90f33f1c015854901fa29d45588a5514c916b62a480fd147a16b49b7889916e516b62a48b3f00122d7c5c78fc716a253d45b58981234d15262a485db0316558c40788b512651526a7a85490b5a4dbc5bd45ad8b8a03f42ed85f711663d8c03f91a716dd15262f78f830bb63f1c015841b07f210dc07e8549167210ec436886510ce3d8c2d6807f0b8a40544e085190ad22e0a2d6c5c50bb20fe421b9019167215261e68a3481fb57942d68fc701fa4ce4af4802b0a9233541e68cf48a9315241e68c1d18c25b6466845ad9f8e00ac07e95e516d60f3456b40fd8b8a3f1c01580fd2ac620344078f6310d222d42d695f9005623344788878919b071496485db24421dfc82381fd011e233243cc3cd18c6293460f40fda6723f1c2e295e92bca03f45ba8b53168221e45c345499f8e57946368cc30a92524a56bd33916e516b699c85ac8da7322462484250896036469745ad801216b456b8fc7267657a4af2841319da30b463786d319892b5e015941b193916b62ec8547031605ccaf296c503422b3c6608c1723422034408880f10ba225c45a85ad0be503f60c585d9020a4cecb628413034203f445985f30a322b5c290966b19c60f345bc40fd8b063d8c44d91a712a6517c5a486e508fa36c407e4ad796e20f345b44a55a9ea2a3c4c08ad693e32e742968a428e3f1c7c5b748f1838625f22a4cc2b0d06330a167c549059d1c7e8d38b988c232fe42908be889af041c0a541b191663d8c8d38af683173f1c01540f181b22e32010c1b3159d0026078800906f20084015961681e3062c078800906f2008400c85d9005606c42fb88bf10de29345ed418b80120de4010802b0362135c225818a89af00241bc8021005606c4939871e81e300241bc802100562eba004c379036e0024a0984d701e20de40db8009004206c400c85d90b0623442fb88bf10de293454f829d0c21135e1bc81b70012060c01081b10846234416481a111de29aa078c379036e00240c180210362006493981ff01e2110621182c903661a3467140f183061034396828922690026b2388f106f200840d880190882135c1d185d90bee22fc4378a4d16f617642fb88b5101e0a7c9cf8e810186108c16481af25ce03c40048ed889af0de401081b1003223c422084230bb20b242fb81b3117e21bc5268cca88830084220842906d60de400c85d913e217da220c379004206c4211801911a20b240d9844108962a4a220c379004200642ec85f70362108c16481b311e206dc26b844116dd23c652a8afb06f200840d8842311e230ca57dc36b06f206dc0108019080a56cc57d95f9188d2bee214836b13e129862fe8a6094ab0de40108bd90031286ea0996348777293497e83ba80131e0400449ef99fe06cc665402186f206dc25b802092db591c4b644d789ae2dba255d2b3047d00861bc81b700421cbc255499d91663d8c4c9cbd1234e2fca3c3d5f917d912ae7e384ab0f0e264c4ce93b726b1267645f886f15f6295a4c9cfc709562eba3c3cfc709563ebc5ed46a39f2e009a308c78319fd12ae1bc81b7004212ac351929f1f1512ae0108379036e504c01086a306f206dc93989370c2201fc255878307f617742fb9083065a0f9a3c1d48d199518461bc81b70d460084a098379036e52ec939893703061034a2d8ba301ca184432e8f6503f6599c4f744ab80420de40db84ab00fe24dc5ec44ab80421a8c4ce94bb06f206dc0c1893724e612ac20c8379036e060c20692b5059203940d081fb0cbb0d0ca2d86111eca18ec4f78f89062d12ae6158a5f182e17ac20f89930bba17dc16492e7266e11a445988b9034201540d680e70efe1e1c3c1865d105e220c0fd937d0d7611f4614945100ee309c23284aa8d470de40db802114aa1a8c49b8f8b0b862ff46018a1b1a5d300e1fd8379036e3e2c2e1832f21052ff66248c2506f206dc7c585c3083206cc1644bfb8c421f3c74c8c49291a338c7cc8c1a94370fec20c82c9210606cc50d4937830610341b5842f126e480a5ecd48d18491a8e52a84370be20de40db8021125e52ec3e78bd92bfa0fec351968b065a0cbc55b4bd994aa10dc2f880210f9e26745ec46a38a321884551848725661a8c6f64bd986f206dc4978183083217c416481a103f6027ca754a5586f206dc0108183245a008452a807f06f206dca0985dd1f5e2f64afc85f919f214b454c4bd991663d9c9d189e5199529567d783bd153e17742f881250bf222cc7b38f63084e48443db92e92b621a7a22dc3fb0bba17dc8418a5508b622ca52ac3fb0bba17dc84194af14370cbc671499d8b8a311a260d375101e22d4ad1416797ce0cbc0b343b394a2020452a4171916a)))) (q (q (ReplayFast.packedGroup 6 0x203c1d9c4b52ac631b21d2c5c70cc90dc65bd80c387660f041d285dd0186039420c82231ece206c4078f4902ca22cc08f83710012296c1e68a5d260e113a1d9c3a506e20f042ee80c301ca10641118f6710ce206c4078f4902ca07fc08f8009149a2a1c40083cd01262a4c53d81bd0e850e960298371078200241d28ba9174240fc52243a580a60f041b880df0b920e9422c880f10d20ecc5cf8bd688b34aacb2e43b38686295c05e8dfc874b014c1d283b2889f4d3403f43718782172406180e506e2177420c96050446206c7b38867020e11642278009187e146c04c86b1254230dc83d893a889f177420c822310363d9c433845907fa113a22cc80f26ea1162227c43b089e30221b8c2cf00a60f04061810717765b645f441bd837a0dc21e0c0c301ca00242b8860f0bba10641118f671042219c4888745145e2cd41fc83cd08762cdc18f83c116711d1620c826b149a49345198a31063e0f341e08a348ae3030c30785dd01ca10641118f6710ce041c5a28a4d16ad0f0693086e520e50ad61ad85712535030e029800901860ad41e085c90e8a2e9452f8c29181a18262ee85230c111d1602980c3056a0f0406f8bdb0bba2a7c05e92bf1ae2514404f962487832dec15ac05300120ad41e0811f0e8a2ea481f8ba08e8b17243a243c1856a172406188430bba0f044308a630bf2146c44c8f4902ca29821e0c7f30186210c15a8009150e172443c831f079a2264af8937507822854b0d47f39086177415a80c30fe6298c534886126d51fce42182b50186172443c832f11321fcc55548998bba4b0243cc3fd0b92420a421c0530186295a15ac0c300a621e406f88430012226459a8b3d07f2171c33296d11c622ccc18f82b49133591c44c484396562c7c5de8523065a364c6bf8d8510861d2c5974899865a2fba43cc0c31485218645988b51ece203c7a390fd1e9121360298a5690032034ab18aae898330cc2e485db17990bbe960937482cf5814b4582ef2d65030e4d381671a0a13040b380c3100105562ee85c90bee1a3405240c3986617744eb8cf2814b22cc7b39211116a203c2e48403160a52f406181551ece109c11c80a4838f071c0fd480182ce2dea3f8c1c912c51306029816717b50c6e0298be8859f014c5d74167ac8e059c18d82ce82cf014c269860f02ce2eb42608be682cf014c5d7860f00a602040b3444d8ae211322b1cc970ac6327219ad1a127e225ba002c3fd08321774ab18173101a203c3938d7b1ece474445a8f47044657e419a8055000a2132272c91d19b10c6e1fe85c90832177416485f703420c6c45a43bb91ee0c841dd84e505811f7e04c89fd254115fe45a85f6859f0b3c0048b6316ba15fc59a40058fe22004002477784da50a234bc0091829185e04d89a48c1f014c59845ad80a600245e24571a5421ac46e345698d1a0292167c4190bba0fe484185f7059222fc0d083cd10de0b3a257c0b7089b02641ad814e859f0b3c462932d19c50f8605b929281fb15c40ce4095abaa10bc50c802680a703f404a805300fe152c0e289632592042c31381f70126449a1b0c1850baa42342bc87772179025604a80fd00a603a6945943d1e960fac9b183e90baa03a4006803b135502561b080fd001212bc1f085690a4614a459e8c0f186a17bc2d6844d085a228ca56800d012a26aa2d6c3cd0b5a306a2b4c05314c6458c93980fd0012014c52d8a5f079a16b452e43e1895e014c06f83610ad2100c30780bd259a148c1d2880d0c2e21147b18ab9038610c49f192cb18d60394212829f06460f8442d460f86c249cc2b4805301fa183c9ba880d1ec6469c54981c308624b2c1b8810b02221ff4313809303f5183e2ec805300122a0c54b841b079a2a349f1961b15cd15a6257805301fa15a434b860f2ca91a5e51d851b1472183e4dd88a28ad312bc07e80090ad2148cb2a8b5d16e20f345b485ad83864b2c1b8810b022255fa257c36124e616b425783610b92014c0048c15080229ac226903f079a27fc60d832702122ffa304d03d0bf116b65a284af86c249cc2ec85ad257e172402980090c1e17e445a880f0c122c1425794bc8c1f4afc2e48a8314fe031c95e860e8b5b0d8493985692c8e445c5bd456980a6290a2a4c957153d12be1ff841b21a2329a226c009185240fc60644218a5a17241fe90d88703027c35a82971f8a13121b0c0fd00a617bc7e38361085a228ca56800d012626aa1b0c5f1095d0936430817903f1070628c815080a7014c47881c1084209346698fc706c21522126c053038210842ed824d0701108647895e9183d0e0622681c191e2014c612805303821764478824d1f8e334c6348361884a0364671844b199509362e488f108363f1c0158c69064229346ac88690a320e0405b847a838303f412688f116dd014e029836103820f340c5436180a6176c0c5842101fa0f347e385490d06242c3da877f2ac20d822a4d5e91911113607e824d2bd22e62029c0fd049a014c173802b089a0f3499c8c32889b469c48580fd049a014c17386830055014e7e3869703160f34029844b18e9014e0c583cd1f8e4ce402943e781320d5c9ee8a36838331249b78c3280a7014c63940fd81fa422c0e083e71f8e321c01594f5089a30ac1e68c1c889b57f45648cfa83830f9c0e08aae87cf070407e8fc707ce01fc07e823da592) (q (ReplayFast.packedGroup 6 0x3a1c049929924023a2cb3d8e6680b7016c049827f051a098cae58e471d0a18f4743866d2dc1016e0ff81fd009206fc0ce402f886e079c1ec885510a6209c7be802f1c7200b4141828f1c8e3a1402d90251c2e07cc6fa402d83fe07f46a481bf005a0674127804b0c9e399a017d07b04fa0a241458e671c8e35240178e848883002403f85d916ca4b0c54343e78136248c75043db86ae28da1e5cea1127205940d08b05274e203218dc80f16de558c66c42ef8bba2c942fb415580220c6c1778155001228b48cc8357013228dc91683e716fe287c14d43bb97d2176c229431b82aa0044004831b23320d5c04c8a3712fa48b40df819d008601240a5829b020e2dfa18dd0b903961e544a7805108524c1c04d808f1432282c2b742c3864a25220aac0110896055400882c3063634bc6958021145a338a0aac31b0bba05542e385210be622cc7b1801105860bbc51683cb07762c321e5c6d300210eee00882ef0b8e28b4220802118d10c6e16181550022014c2ed845305df102492e42c3801200440aa862100a60eec18d82ef1f662e741e582ef0b8e148416183da86370c6c2ec8bf286372cc42e3861106362fb2229c61117f2259c5dd43bb978a2d94177c5dd0b8e0bba18dd2bd23410556008844b02aa0c6c69095fd1a3e00441dd872d068a34943468c828777008466941558022112c18d83bb0bba58d408c8b8d0bee22d4407956302aa34aa1edc427085217745c185270c4a17cc5ab88b3068a49747b38f6307d60fb48c2895301ca1b948d543cb8bba58d41e585f7116622d47b1880f2ac62c3469343cb97322dbc0108b9487770c6c08c800916ca055465e41e1992a523465b40f382b20792061c5431b6900460088c33018603cc2e3801100a62f6c54f85dd0a4617e445981e123a2332a0f0c5dd0b8e2a7c29185f911721f943fd88b5114222cc3328c7504da0784682838d86860f2a061c0110186114c22d8cfb0186114c22d83bb01e600441c6800919d6146c22f90c11cf6399c747873f20f60f6a229c0c30022114c1dd80f30b8e00440048ca319fe0e1c22e845f19d6026c267c6af14490e1eafc88b5112a151c37f83870abd114e1d48cfa877703cc00886210be225343e78e988753061491642c38a663c92079ccf3002300441618c3f0b8e17742fb8009210a0b0c2ee801101e630fc34b83cd083222cc45f8f6710de3d1c111843b0342039418f8c250b8e29ac3329169181103ce00880f307760ea404d90b9089f0f3461243a987520b0c0088c370b8e177428d84e4877700240088c1481e70b0c1d480f30136171c20c966503f903ce0088c490186004416183a90d2e171c08c841901e6061426840f3986e146c1dd8703001242142ee83cd184a171c2fc88b32d160c7c07981672ade3002079c5c7001242142ee80f28777146c2ee85c70bf222cc7b18009210a5a2c18f8621083217c45fd87cf1d32254c0b3956f0e16301a1d4c011187d0b0e0298011175d099e37284528023004416184190bba099c2e383bb0752219c4368f6710ca3d1c11185f9034203948f8912487530b0c20c924d063e0ea41e68a4d04ce0044004844f0e4a014c35884cf0a32146c1b88a71142a2a2a267c5dd0b8e17e453d8a1715250ea61618267002200243928a868587099c00883bb00a616b41618a4d079a2f440e58795250a2eea133c0110776030c00484cf075202644be936d217206840e48f4712023d9c1e6826710ce293463443a98b8e0fec2bb85dd197a0ea4272c5f911663d9c43a897c8753146428d83a91951133e4be800900a62f141dd81cb00a615c2260c1850a960d84865401181860eec26784c100a62fa4556826b10ce3d9c7a381a10021133eafe84c100a60eec5f485dd155a445c135851912561a52260c3bb0186116c0298be92bfa347c20c85dd07f61c0495a89330592039464194af03422314669445b830a4ddc8658047019647d497891b8889f1c942e383fb0aee2ada1ddc3bb00a6030c2ed8119089e116c20c826b10ce3d9c11180e51e8e068443688651ec6061493085fb0dca146434a81fb22621444258928288b7106c184886d10ca38c45f4444f8776046403f832d00a60fec227826b2da221b443295f91a3d113e2ed93b7065a0fec20d901887770eec426964508b60fec227445b8012152454343bb8776030c004880508b632dc1e68cde88b7116c06188051e960fb41f48641099e171c26044cfa91a133c9448c6889a34e9416444c1a91a334a22dc0c300a600243a243bb8bb6130422d84d11a4257f41fd84e519120eec0b344e5abfa0d242fb88b3295e55bc66f44d1abfa1c0c1fd84d1291a03cc26784e5190d133e20c83fb0c5903ce20c95f90a8e22cc42e862d256a11a475b82c9099a133c02a866f01e51346afe870307f6347c20c95f90a8e22cc42e8701256a11a475b80a70cde116222dc4c10bb657f420c83fb09a215dc316845b191d13462fb88bf10de4eac526845b190113060298009098213443c3c78717e5134629c84d08983014c9db85db09821fce30885f88e8b20145e28571879a2f42268c8b31ec6106c4a986e505691306459899d1ec62fe420d8833228a254c3bf8bbb0dca259222cc6bb0de21344470444f8832420c3169359063e285c53d4371813e261a061c0c309820dc21e0c5dd0b9253142fc8423116a) (ReplayFast.packedGroup 6 0x17742e4852126d6531445a80e5101e0f840a7445b8a7e026c30b815301ca02dc11190b52525114e46080d308f50ad62ed85c912e100b6008802d06aa0ad404c95fa889b4a84128844c87b71d1c7a242e9884a0ba215ac02d002217c429c80cd06aa026434888d91d52208c07a966b056a009c4d5850b1176450c28285d70f1e1d842aa404d9d5e0132016c011005a0d442038453173a00b4008840706a20f6c229c09901aa08442788441829605d420ac0cd11c90f6e5c6876516ae0044016840724b90f2e2a99538805b0f2c5bd8b9d005a0f6cb2385dd07f210545ab8441014910560088415088314845c64415ac0a03941e6921b16dd0f6e00888b7166100b65ce802d171a171c2908b6507b63ae425a43db8bba4dac45980111ece3f8c41a8b54805b00440168b308797004484c80d5081e08440ba809911ce0042160c32105810eee08c8506870f17144e043718f7a1a3218dd1610b550b162ef82c481ff1494828407581fe01d213ec99b01ad08ee311868483830ccc4c841b7810e27820bcd3d301ad01e6159807882070de428640f986f206da00cc37900310336066823a810f079c04340d98d56066a052c7c313f5025e9b289ea811b1f04a5740538f86274a016c1030055004603c802d0022014c98c8bc9011a025c0048b45175e29ac3048c14812f01e461f408d8022112c03c8c3f189e01e40298011005a4c645d7842717921d942909005298a1b9407280a5181101e6008808d01b225fc3bf809704fa01e418d92cc80f3004404680d912fe1dfc225827d012e1724016931926c2242c7b1880f00f1036613e809701b2177496185dd15e1036613e80970796023204bc011005a023413e931901b2025c4bf877f26c2244443280f19c622e3204bc097002200b498c827d01b202345ce948b16ae4abc03f948d24fe2dba06cc097002200b498c8a42814b10ac1a28fd124b9025e01680110896023404d8ea102f226ec13e9319173a109c078837116ad0236046827d01f203642ee8aa50d2a4afa046c08d04fa177407c85c9005a004400487c9264a0d6435887a9252a1dfc344898d28821464b2b408d84fa177407c809704fa03e42e485dd01b22adc55085f911663d8c029808d014903e6008802d26322e0c008802d04fa036407c93190f92290c29486b10f521dfc213964725d103e6008802d04fa036498c800916ca0ffc98c8a43173a1774a458b5708560cfc93f8b6f2a5222cc4b640d98022112c008827d0bba00b4029800906ae026406c83f712fa48b40d0816501f21724103880d101e3d9c45a821f0bf203940e040f9805a004404c800906ae28dc4be806f135648b402980d907d20fac13e931917060e1c14d868f0d5a1a94b439041047e03e45ce93190a4e2d5c19288ea870f41ec0c4828111ae350a13ec01124e609f21c0d29b1bc659aa13ec05317f2014c13e83870bb60e021c3c011005a4c643074381957e295a13ec01100120e041ab86b504f90e0604c801106ae4664016931900a600241ed897d245a134c06c806f07d60fa4313838105361e7435686a5208208fc16780f98dfa03e21c0d22d12fa02641ed907b0502062446b8d4317c10dc61a2895d10a10b3e31f8bba857336ac7bb802683130a0450f40d9a4ba46641ab80991c1628dc4be922d00de06240bc81e51fbe2dfc30f9676805b00b406c8c46833f17742e485f711663d9c2b440d9857200b462782cf005a03640cf80110b8a29ac4d889d918110bbe7b3921108fa161c417807e859f00b4627802d01b217740cf80110812497461f85210b8a17cc6d38c0884fb14cc1b8419f805a036434b8b4502ab100417740d9859e00b6008927302aa067c016801101b234aca4589d9190d067e016805317d905560168155155d0366016815500a62abc5f685dd25862e52016c0d9005a004400495010f921abc39e865f0cc2067c204923d22f60e020cfc02d01b20044a8087c900121abc39e86610cbe19640aa827d00fe27d41c086fb033d0d1e598903f17d109f600480530022055401680d912fe1dfc1a385d9258609f21a3ca5714862a1cab1831ba63a203206cc31b005a0eec2e28155068e036420a8a13070e01fc85f88b31c6234921c3c5c5084e17742a3838711a24b9c99b8469059244dc07380eb0cde1e0435d81af08ca116220ac0d90bba171429685f911663d9c04f897303f90f661c28383082903660088ab7084e276453d80d915590d1e0088009150e32f44d883468777014c1dd801113b20c6e18d83d908820ffc17785c5063617740088155005a27c457e85f916ae22cc7b390bf24fe2d52220c5dd00124b0c5b243d98012055418d8a8707fe0bbc521431b80a6055452b899716610bbe2e2817305dd00b60089273005a171418d80111a2e1a341ec431b80a600440aa802d088217142ed85f711663d8c046831a888317c42948a4687b3276463d434793b212d218dc9d914f500b601682b9a4e6004213ed5f911663d9c00885c502aa014c59893a316de290c4688b57068e55ba017c73916d100b600885c502aa014c01683ff005e176c5988afd16ae10ac19f83ff005e17142fb8b31116622d457e8b572ade54a418d402f8b8a05cc177887c805b05542208011086e0024017802c80b73c44704855b1e7100b60f38e5507b2215442b8827119e016c71c82b9005a))) (q (q (ReplayFast.packedGroup 6 0x559c042829f06aa0c8c1ff84250f82559c2e492ab102a20341b18f67108a556c5918ccb0862070c3fa92ca875301f479e438f8bb227021aac16f2ace49d21a4c5d52ba50bce7a79292803f2ab400f8a2a85db14b42918be6805f0eec017417f867a3eaa0b7d6a129b205bc0bf800284cf0394133417f8f7605bc33385390f760d6c358809902fd05be0b787c119fd05be3dd919902de5362174c41f11b50b3e1f594b8814b0294103416fad4205ba15ac455033e221a0bfc17f2cd509c63e08ca282df05bc22842098df624a408383b682df1f040b780850f7633cc104916d170a09c49ba838e84e3203c45a8811112e05bc04285c90bb21eec2a385f50a32146c39a86af01362e4456984c8841305bc04282f31646328c1388ecf0bb20d542e484270412146c22d8734841314e42e485f5116622d47b3880f0446082407284ae84e305bc04285c90bb21be49ba880f116a17d428c851b0fbe1cd20cfc16902da2dca0b8c08725e905be0b787bb233253620b7c16f010e112c911416f8f8205bc29f86af0136132426881850bf905be1d4844b19e61cd45c2845f0a3614e494d91611cc9053e1b0928a811b0d2429c8929020e1bec288861700e500b6046816f029e27640468345005a021c0028b110bba05c45618add13ae2c720b8c42b0bba0a94abe88b326d62c720b7c005010e053c57280051495053e225808d829e0014043808d005a086c58b84110fd22fd4016414f811a0d240028003020e24a437d85390a22054404e8072811b00140438b03000a021c07c8aed000a021c0bc802d011a0fe4380408d800a2bd2016c005010e2b3499c808d1f8e001404389b5010e5794016408d800a2d6203acfc7159900b657b83cd16050016008800506a2101c225925d003200b40468d0d18f61d9468b402d813201d42ee802d0b92001400883510bf222d44078407087e104ca6280e503fe279c0a540a582ca48b2046c51b0a4e349203ac00500220d4400c840708964974a7b802d0b920b3a00cc4df07ce08aa002c01100ea0cec0528005033e00b400c800500ea004419d808d014a17c43e781710136041c299814f016e125415282b5085e05ba0b8c011054a05c415a83e919f633cc675831b08be3c620b7c01900ea004400285dd005a17242fc82a70bba172445988b5101e4a4c648948d0ac502360088075011a026c19d85330a1e02940028019005a17c43e78d0519e629cc21383e11945023600880750676029400280190bba00b42e481710bf222cc7f18f67138658ca03ac08d00ea14cc04d8011069a1132046c075000a0064046816f033f09c4679416f8be201d400c808d0f9e14cc795408d8022033404d84cf0b7a11b423584890916251431380270ee615543bf909b227901d60b78005005a006403a964f0bd6109c2ee85c90bf20f0480288b3116a03943729371101e44c41d9853919b501d600280190bba00b403a8519033e3d9c908808d13dd067e2e4934e80eb0064213816f000a177401685c9002204642fc83c1200a22cc45a80e51ece203c90883b300ea341437283550a720edc17641718e6e33c428d8ce882df001400c802d023205bc39b85dd0b9217e44598f67138601d4908416f800a34140168019000a177429c816f02e2270c67985c9116621cc2fc41718bba17242fb842711663d9c4f7822082df17742e491e1269e02362138f671ec6459c111926100e61bda03ac5dd0b9217e445a880f11663d8c93184b5135231bca0f9293035e05bc0cf40058032119403a80110676001404d853308990016008833b054a0b9c0168119000a02342ee817126d620dc686408d8bba347c290936b056a02342178cd8800b004419d80a505d234ac0088f91005a01e40f38119000a32f2174c0110676029401685c905d20b9c01685dd0b9204642fb817188320ff40b842e98bba335c68e8d0f011a25e203ac4650032004419d8107019a00b42e482e9013614cc0a780b72be220347b38f47034246e4313848b00e90ba6008833b014a12045a382e889030ba46a38d2488cb0064232802d09020ff42ee8d25102e320a240c01905d2148401684650902026c1fe80110be21f3c64787271e9205941a686b528521ea447e91b8890338545938d2488cb0ba428c801106aa1194240809b08991206232870305d200b41fe85c900f2079c08c8701096a001463b851b18f9119600880cd08ca0ba4240802d0b92134e1fe8700890331ec28d8c82889b208c4b58fb704a63fc2174c5dd005a172443085f8803300441a68019002222145ed401980320ba42ed802d0b92026c0838533029e02dcaf8880f116a004405288850fe50ba62ed80110032029444284d3005a041c15285c90be217e445a880f2be202dc3e7841b200a4ba4372877f062e24b41f482db05021ea2052c1070a721bec2264019802222145ed802d002222141748481177618445fc8bed082e029419485d91af600640b98bc489a72f7428d852117bd1206008888517d22fb42ed848117c2026c26784d18d8e4a82240c02d0022146c449869117890ba6008888505d22eec2408be885d300b400880cd17760ba4232c09b099e16f4236848b004e06f47e288d885d3176c5f483fd0b922f84757851b178a17e44ff88b3116a0ba4407837d1e9102961fe85c9014a2fe21edc37d05d1007600e83da87c3) (ReplayFast.packedGroup 6 0x52345ab8c69023e262463a4155814e013c0088ec5004203ac1d2948d009e00440278cd3171a262408f8cf2814f29ec01080a701d502ee2ee804f0afd029e0c9804f00223b14a468a43152626242698a9e804300840538af5009e00447629123017652342ea804f0022103c0c28219190631a471881bd1166223c13991668177013c008840f0baa061410c8ec50bba523453681bd111e071c0329167269d029e13a80a70176013c1d2801115dd02ee053804f04e1029e01080eb009e029c98c898902aa0e9405d415581d6029c4c480212632013c043948d1445029e010804f010e029c51583a51621029e0278087081e108c2ee8349016e0554aad83a501de207c7b391bd291a212445996d7014e0c9c9f08da507be0fe445382f4814f103c1a480cf030a33040538ce482ab103c1a48185009e5914a468a9f02aa0d842a7888f02ce0fe41184167809e52340b38ee30112071a118ca93267e2a1a0aac04f291a103c1a48185152606f404f81c7111d029e0de888f1b56071a010c0a70042321c25a815516ad0086118802084eb000c03f402194f62abc053804f01d60084138c011003d008621385dd009e3b14afc8021116621c40278a93148626245208a9e814f03ac0538087000601fc1188ae5009e1c0c03c801123be57f464384b5084e177402781210a8e44dc97382c9266e11a463a86bb035e1e143c080388463013cafe88d0814f03ac0278a7b003e00448ef8aaf009e0044207800300fe5234213960b0bba57e42a388b5226e4b9c1648ed908d2225405386bb00aa06bc3c287810462060c5568935152615749014231ac16013c54f870107f22a1a0f7c04f010e12d4570903f157503ae0f780eb17f107be0f785db046203ac13896170cc509c60278087096a2b1c5da85c7207e091c5909319176507be2ed804f01d64edc0f788b31ec6013c9068bba848f106c029423181d6295a090c4270bba013c2e28547266e4b9c23491370f0a039c22c411dab4201fa075c27104ea320c001807f009e38c44598f67242208c421385c7298a4014974866f010e1e042c28ae5009e171c2ee8e31116644dc2668f67242206bca4684b5207e01e4008803918ea2d5c8bc8c688073039c075804f1c6222d42e384270bba0fe480c80532d7a0474090912f11ba1f4c85b82a308ce091c3ec837d0071014e1fc805284eb013c1d2948b1a4909c653d8ab70eca2ab212dc40b04ea2ec41b59135299e096a122c04f150e047c5b24213950e32bca1d8b6482ab013c0aa418b865a0ccc5d64171809e0434008416f97b62c0c63a83a919d503de40780f681d316cc514832d15b5000e027800300b20042068cb6f140a334a042c02d009f0214074804f03162c8a042c0e929b202140b8852301d2084a042c0e9009e09c4154816f02e21114122807f17aa0d5420f82131d8a1be4a5d85c70bba03442fa8f73010a22cc0d0840d03063d9c0fd822301ca1972122c2a901d2084c2e3804f04e2177412285f50df222cc7b38f91076d0aa607482130b8e013c0b88819096909162c1816f02e203a40278271088a17743dd80d1010a103449b869d06aa286c174417181d205bc93a40e981d2559c3dd817122aa4e2a0b8c0e92ace05bc98f804f0f7611140b8805928ea29cc25a8a1b0f9a27741a58b4c82e303a4ab387bb1fce2b040b79567263e013c25a901b15a103a6ab38513009f03a4a6c804f01d205c2027c0e902de1eec98f804f2632490422395930552104c215938b05f21774aad80ef103e3d9c42488b3070e2774122946d1fcd091618f82b3053e0bd42fe943504ca4b4ca40404f8f7655cc07487bb088e0c7c53c84010b9205bc98f82f9009e10b49b794c71ad6101c7f3829f017a4b344068813101e53d42f78845107e22d417e822f057e0e3c20e80e5048a277417a826529010c4619f8776809f03a49c585dd02de4c7c17c804f1036203c5028ad0821b0c440ba83b1021a00544474311a1321d241f7840f04223f0410a410d8bde06040ba83b10e760c42076d619185103a6ab3845101da03a41bc87bb07761abc1a1809f286a043439e43bb81da559c5c2816f24ea03a43dd87350df63f1c4f18b2304261b2c2ee89a3070e030445986f91ece3b14ac583b7a7460d52086c66112d503b608680ed08a10d563e08cca81db03b42ea80e906aa0cf42078349019e0edc1b0854f1dda545a1dbc7bb07650d5607680e906f205bc3dd8355076e01fc9bb93fb20f6197c3b9863b0d620a6c4f184bb0ea90ede1aa80e906f21eec2c1900c86ab0d0c07442138f8233ca086c0e9042603b63e0810d01da0214479816f24ea3b14074833d0f7633cc502880f116a0e3c1d9873481db03b4074410d82de03a40869567010a05bc93a86f9259a203c45a88f301d21eec1c787350d5e0d0c1aa410d821a01fa1d9c6af06ab1bec9c340e9aace22741d987c102de03a476285d92ace0d543dd83b7081e3f4c5c283bd19e6148c40c85f5164622cc7b1889b213253d4665878928ce4de474686e503421ac41a789550e9e51540ba82d904210edeab3816f01d23b142ec8355010a23cc679852308dd03a6ab3889d2ace1be407483b3aace1142074c7c10766559c1aa816f19e6584c29180c120362c8c074823d170a176c14f832307fe05bc03f85f5116a22841ec82be8767559c22895670df2)) (q (ReplayFast.packedGroup 6 0x1e408489f10bf622cc7b1801f009e0454136957b2ad60c5a03cd27f166100ae015803880eb007c1528003009e290c598957d116603c201cc01f009e176c01c80790b9201d42e485db009e17dc45a880f25b62c0a03cc0790073176c00f804f0072172403a804f007203dc02785c90bb6007c54f807588363adc520807508d100e600f804f0022000c7678087014e106c01c80b917ea042459840b980062e72053c00316f502560e190a7049900e6027852d007217ea043c003148501e60018087036e01e455e40859cbe5114abd407988360fe42ed801f009e3adc234901900eb1dfc3728053863e3f3201cc333202500d620383392afa53dc4c9402b809e021400f4003810e00e407c8aed000600ac01c83cd15ed000e01c8b0300065b0400f402b80a600d420d80390056013c56e830910da21947188b1080a7007c0aa800380722c7401c8003005614b458b85db009e05e40d885f8806b00e4581801f00ea49fc00f4003807203e40158119003e05e413e80032d662b7c37280352b1603a2001c05300f200e4015801f00ea18840bc804f0bb6046413e85f911663d8c001801f085e17c421394c526c249848b3918301ca1dfc372827704f20dcc95980c3131a02e2029c01f054a00e40bc804f0bb600ac08c827d0bf222cc2178053144d01e601c8179005603e403c8b0315be03ac58e4079807205e402785db0056046413e85f91166007c217807902f2013c08c827d0bf222e43fd801f15de2c745898add205a0cc406089a3026e2c2c03b831080f300e400f804f054a014e19c82ff2afa2b3201cc02b0072014c00f804f00221f84010961700f2022e045852317d1022e20d804f25d21e245e8407980f2007c02780110fc20a942078753178901e6029801f009e00443f09617079a2f4400f815505da106c00f804f200a1b94ac54053803e013c00887e1014e2f6a01cc021009e00ac01c85c7291a334c00f804f17ea004201cc0210bb2007c0278011054a103c173948d017622540298703067a022c04a80792d6622a4b0285f900721b94337878101ca039c45983191ece0fbc908858510ba1aec22c86f111ba32544e6818320ca42dc1cd894308c64e3a03cc08b0042013ca46852319a500e60278021291a176403c801f05ce5acc45496050bf219bc3c088b31ece334c90881af0b0a00e435d885c812b022c0278011003e00847ff87828117013c008801f02aa014e010804f291a004400f809500a6338c0758da91929014e04a804f0022046400f805301163e44481408b803e10bc01085d9009e004415280590be25acc45496050bf21b943bf80e511660c747b3827704f248440d0858510ba2864265952f0186059c50340538232025400f842f009e109c01085d900220a9417380530116049429181211a39049600f804f2d66581401a86e501ca1b7204ac021009e5234008801f012a338c29692330f0502560108427009e176400f8011054a046402c85f1085e18cc09285f9298a4ba480288b301ca1dfc3728f67273a484413b8279034254bc0618a19012a059e6d5818103f50556207815482070a942178ffb0c76040a0aad52f0df6040e19e842f141a05fa053c04f010b3ffc008402b810a28ac00f804f00221f8452b8021009e523400f80111ffe00ac5438f91152500ae027801f00221f84015408b809e00442078349019e4d940c285d5003e0a9421781bd012a545c3bf81c725d25344045833d154500ae52b804f0022007c5fa85488043013c00880051d89007e0818021003e00ac02780a7207e320a053c0a700422d5a081c04f005a040a053c087014d040e0108a7a81d7176c12340a78042007c0b88ae48043021c0538103003e03ac21680210056013c0aa8167207e1f2408c96af169e2b520b3c0a700422b0a0aac0a7020600844f08b00814f007c05380ea820703ac00f9339145603ac00f93390042013c00880eb23be064c1b88ab681d703ac010804f084a176c00f802b02060fe419396472031040e027801f00562dec07bd03f19e503ae01080eb009e00b451540eb809e00140c985db003e00ac0758a9f0a92290c96581c3037a03dc088810b0bf2189c34a8dab03f503de1fc8425116622d445f880f10de507c1ed843a81d7013c00280111d8a290c557804f01d5008607b801f004205c40bc86630232040c03f804f16222c747188c530361008607b801f02e200ac0bc85db16062c44291802082074dbc0d140f7803e013c2f7808501ee10b4a7f822d295a042c51581bb004e13c400840f7803e00ac027802d0a9253d451540eb81ee558a053c04f29e20042010c04f082e38fa00fc04f005a007c5dd80a70206008400f804f14ae0d1c5e240a7809e004402c8021003e03ac52b80a716622fa481f89bd178a2f6c3e48a72814f03ac00f8021009e00447628a57014e22cc7b191a716622fa45e889bd13122f6a053c04f1c6257e45f14021803e2d64010801f01d6013c0088ec5084a029c98c961717d22f6c291832725d200d43c48bc5267e2f42053c04f0022103c02c8ec50bb64edc5f6878717d2151c45985231ec6264c4c48bdb064e00d45e2885d0306480c89a876b0eea1b1c37f825d08be13745f092b900ee0d9a010ca57003f0084053801f03de029c027801f074a2bba00fc01f014f0084075804f00223b140538155009e) (ReplayFast.packedGroup 6 0x20bc9b092610d3e4dc42ca826681e3000c62640eb940603ac79184a51e1d03ae254963c81cf039c074c0032785039e0018a9b14ce0c8453b4087802e01fc03a936d23be13c498c946d069647a43e58087111e1b1c9ab80210a86395473d812b1b0d038e0018c8d17ee34c48008d22819f05d40df81f6810f103c6f5888f05b501d600b807f00ea47a4121407580ea4264a978003002e01fc978936d03fa1d0c01380670042260c9ea4075821a005c03f80750f2a10d484c840f010e4f7cae08598810f426400b807f03724bc403a879503f207f404480868173000c0714075802e01fc207925500ea57049cb80b91eae40848a881cb01ce10d406740e78006005c03f925500ea4e5c7ec80e38c2a008203ac01700fe426420781b925e2168c95b9151042a124403a40d180063452067c3f50ec61ac43d340bb8006322a05cc1c900da168a053c0031dc9021e207818102ea166203ac18102ea281a00fc7d714f5005e00b92790069005e00f807524da01d42e991f3010e029c00b801f0b0602e465e8c150f7e106c7e38bc504d61b440f040b9810e2a1a00bc0750ba647cc03a801f05e2021c5e285831fa6174c65e87bf204e005c0f040a79946021e03a801f24da01d42e991f300ea47ac03a8087003e160c05c80a71f8e02ec74d80c30c420f346718ccf184a334c66c86cf0189030e3108ceb011633cc0628cfa81770614945943d11be07e42a681e4817301d4121808900ea090c0fe806f00d2174c00f82a50f76021c19b829906262e9c34784130dca02e48ca85df0f6e243c3f283cd19c65adc54940b99da62a7a053d6cf00e9021e03a91eb003e10bc03a85d30b061eec2ef8087030a3f4c7a5928b03f207fc15583eb07ee02dc03b90a32d9e053c82785bb204e09b48c086e50a320f0c18f877f0f62243c48987fb10de541409b8a9e8117341461986cf19e5021e00f8075010e174c81385e70b06005c31092b30115021e46f917d262206040ba8086811701d42e9801f055610bc2c1854d011607fc0c0820d200e3fec8e7408b8076401c11d948e802f179c21785d3081e0a941218ffb07ea005c13b81130aae4b145ad4087804e0faca674079ae0210ea03ac003197601d44ec801e80eb000c00f8011156a18544238059868656d4136869b03e1013e3df841b12e9007e02c9279003e316c02c91cd00f201642e99279003e013c9b48a012236421c60a87bb197a184c657404f80f2016493c801f0b06013c0438bc5194601d43dd81e0809f01e402c9279003e2f146519087009d021e93c82431fb242640678017016e0ae45e28ca3195e32a4077832721a901e602c9279003e2a1a03ac0591fb202dc19384170ba61784077885912a1016600f802d006b000c875402d800632ea015c00301c5007e00f802b005a47044e78c69079a31d2016c003191a00ae015801f005a47044e785d326d228043dd91070a3200d488d85df079a338c612892119a500d668285df279633cc4a6810d186500b6001802b003e00b4a7a8846805b000c6819319085a43c469492411a621eec0868c4d1096348a015c02b0042007c8e089568057007c01089cf153d00860018ab4803f00ac91a8003191a007c91a802a803f000c00f841700560fe455a8bf7064e17849f093af079a1eec40d8ce1005a3134a308020805b1ac401686d50dae1ca2016c003069e1ac4077934b0e9e21dc28c853109f6374c79e8d1509423732015c003003e0fe42c1841b0056323453d8c8f17760ccc2f083cd18d21efc21d88672d9e459c7b1807324420bbc73a402b803e0fe4015802d0bbe00d45fc87bf079a2f447bc8243175e184c5f4404f8bc200d672593e0805b007c1fc802b14ae2adc1e68a931ef2090c535969506f500ae0018ab517ee1784001805d0f764f8200fc003003e00ac01691c3191900b600f802b2386000c2048ab517ee03bc8ef8c4d0f9245ec6708683044900ae00f91cd0006007c2ef8d23156a34c45fb8c8d00ba1bac1958525084e03bc3dd92531f5a33848bc958e804322841ee401f803e000c91a8d02803f00445ed8a9f18ea33cc68280ef0656007c7e9928b0c420d7c9f68c330d9e375200fcd050dd603bc67985d319f65b3c6758e9b08be409cb6f8dd88023000c68140098006576a002d4f51525000e00f8fc7009e004400480f9003e51d4002802100061724016802b17b6022c52b402d802203e4010804f000a002400f9475291a3e44665811f152500ae00f804f00223e44004400380062cc40278011001203e400f8003004252347c88b6e8023013c016802b15be00d400f804f00223f0c0278011006a00ac001801f194609141d38bc4806b00ac00f804f006a172403a85db197a2a1c2968abf182a48cc02c4075806a00ac03a8cbd0842328a03ac02b150d01667e38bc4806b00ac0018b648057013c016804f005600d42ed80590b9217dc45a880f25b6176c02785c90bee22cc7b18a2b15ee4b0c8d38ec515b90166015803500062be201ac01f009e00440108059054a01d49a688b31ec601e4215803480f3013c0108075269a22cc7b191a7116a203c00180d10a9101d603c804f0022101c00f8339085653dc03a407980062dec01cc3cd16dd00ae01c802b00f2172402785db0bee22d440792db003e28ac9618fff15b901e601c801f067e00e4001801f009e))))) (q (q (q (ReplayFast.packedGroup 6 0x33aa003c0031a0617945ed80c5153e125404581b7035e2dec0f08007160601f402a860119e6173c05f91ff19f6478c6998e45034203dc94040558006031454f8b0316f6340c92281b119f5001e5ed81e1036e125404581af084e178c5bd80c5153e33cc05f8d050a3207bc93087b5000e0684110881b103e203c44487fb140a500c65181651d5e07fc67d8077038e1d6a003c0030efe1b9c37484270bc6031454f8cf3017e173c68181e7092a17942c189db0b4642942d0847d19f6151422f81f1194628140b9880d102620447b38883111a225c90882230eb6159402a86cd0e0a1d6400384ad112206b403d87da83e31dfc9c6804d19960ebc70841ef818a2a7c4858911101e2084a0190fd242107865ed81b7035e2dec682851918ea33cc00180c5153e340c2e780bf01fe246c2d787f9101e2224a0184eb02ca117422f8cfb0ba24b520d7c003018a2a7c68181b9160601f4045840f0ba6341424a85e5291631d41528cf3035e078467d831b2d3107862c185190a9604744e191e320ba13d43fb8d4f1a9a071e3858136835f000ca918d028117000c68185350006031454f8d03035e33ec0e38b7b03722c0c03e85e50ba212548f18621011635320e3cc33018a2a7c10080bd036e06ee06280df0c42022c6c541b7800614d468141af8006031454f8d03035e2c0c0dc8b7b0a6a06da0dcc5d31f16030a0dbcd051866031454f85cd255602f4409888d19e6022c3ad41af818a2a7c0d78b7b036347fc67941af8006156424a8d031f1a33ca048c34d0121043626a856a818b000c6818541021a03146758cf31a0a147473d410d800614dc68140f79f22328c3b39210818b000c68180c50a7a06e484840c599fe000c0db8d051a0614f40628bdb035e244430587bb279249840868c74818b000c0628b03036e3414681853d0bd2467436f8c7519f61bac16389ae818b000c0db8d051a0614f40d8860b0ba61eec5bd80f717b6467463a93db19fe11ec06280b718664e7c04585df107503de0d880f7037233fa07bc0031a0614f430587bb036e34140d881af1222498c93080f718e906e600185b71a0614f49f990e3212a0394082860b03421dfc5ed87bb24a106de00186e31a0506c60018d030a7a409a0d7c821035e26b458141af800606bc67d85471a0614f444f8f531042177c04d81b11ed603940a681b719961e242c8847d115906de05b88bd16f607f40ff85cd133e05949cf820a836306840fe41af8006340c29e911e805f046401741a387d245220c9c067092506161a7840b1c4e0e2c9cc86a106de1a4a0bcd1df28da3ffca78817902e105fe0018c8c82f3000c3dd8c8d0006522c5fb4171800634c20b3c087002e18dc0c1807f06da496c84c934482ab126c815930e829f174c9c441258022044e00181130e0601e42418449197634b45cd83f90836177c0928bf7102e029c646956f10ce513c3f58c4c824b000c69685df07f21c0c4428fc71a46563c626830f1919048614f86ec823f000c65a8bc1291a324a089c079014b000c6988539245a0e044be407980f2029408f81130f7e0cbc20d95e71a41044e3df83fb0a82177c09085e70a6e427436f85c3024a044c1e6815511e2334c66c833518d104961598bc5195e355c8ce80c71076316a090c7bf2756219c7b38f630d3e498407286e51331047e2a0811f17f232f447883cd19c5047e2a08d2526ea2034a18897c814b02940908b30814b14dc2a08b65173a044c5ab8353171901e608f8079014a049462480c517e5049629b83fd0bc6205c6448113820e4a92052c5411a5d01e6052811f00f217a4b62853708f6427429d81bb0dbe16dc2dc820f0bf901e60898baf0f7e177c20d83fd029e14dc083812511aa0c7c1838303060a01e20a7c3fd102e3022089c14f02262f148eb909d0b8605565f487bf0bbe2eec5f693c90a8e242c488884f101e136c8cf41138f7e177ca4691d7029e179c29b909d0b6e16e41fe8817022631a20a7c33b0a6e049684e810721ea235426f8151010643ca052c0a50a82049406288f10a820f346114125818a304a052c11f014a04942a083cd189e1fac67140a5a42a150469283fd0a82173c5fc8c8f0e4e0292092c54119790486478803980722d9208fcb65168a0f345b785e70a6e427436f85b70b72044e9168099069a271c1078152821b1b9429b921281f3115c74640f7820e27e2062c53708a5030e00b807f0186175408693fa8187031400b807f01860c3400840c38006021c06286152d9e3a6c06140c581ee5b3c00b807f09823a6c11e85e50ba6181c3e3808701f218845f48bed17f22f847ce80c481f303dc00b807f0bca174c30387c7010e1eec07c8419210a30546278333291610ec60488670466113a07cc01700fe03dc2f285d30c0e1eec135886911125b3c3e3808701f232cc6548caf1aae50b207cc01700fe03dc2f285d30c0e1eec3e396cf010e0cb407c811311f2338a089c113079a3362089c26b10d2222419688f9199e334c7cc942c81f3005c03f80f70bca174c30387bb04d6409c43587fb065a1f1c04386210a3242e44a7807704fe0a0c71d813681ef005c03f823d002e01fc07b80a700061eec333861481ef021c00b807f0006106c30a810901f203dc28c80f1065a277a086d53508e104260018bf681f3000c1848c4c81ef17ac4338f671ec6) (q (ReplayFast.packedGroup 6 0x23ec2e1816500ee03940b983fd064e0b74097805d017a02fc13d81ac82e74b2408581c503f226cc0888627258e104c9b781bb044a0a5c1b181ef06de09ec0b9436f88020a7c05e885b101a467a16ece9f14f909ee0e2947925920444963827b07e20fa42f682dd0d520d3c4db89450f1a4a3202fc39f00bd0956062825486db469c3758906852f058c12a87030555058e7e3933900221c0c0b1831d0f7e5aaa0b1c70326721f3c008834d05720db411883d103620c3404d81630d6a21ec3d48a1d1eda0a5a1b6c34102fe0ae499c8011069a03c41fd931b0b1e08621b3c34d1f510d9624e8d6686c312a458743558b6e45321a9c7590c390d461f4943e86930d2471e864b1c690d26327864d1cdd07a66fa8d4903d2385a1a3cd1f123e2e52196c5e306590cee3ce909485a70b4ca4343398b721a6219ad151204d0cb61fe84190442206c4af81fe865349e406b416d997a05b45c943198812268213cc1710f963412139c31902e60ca413941e183c209e41e781ae863b0044194817e86330c9419780aa861b1c0c1869339003a11243e783178546550a189c79f12490c46b6a8d5a861f356c77084a11ddd0c1618280d7061e57941e88cce861f4ce46754305abd2034429b8304861b14dcaf48304858f4ce416343078a6e1b7a163c2c701ae03141e8830686131eec8d14307a33a579463442c78e0614dcaf482c7060b14ec84e42c78a6e11ec082919d1bae026c880906d245a3edc0219052832330e40b580d6829f313c0788c490bbe053c5a29627102e30240c88baf058e467453542c78f7e106c8ea8c3e8323177c40b8c090f7e52344f28c24829f31243df814f01e249e456e91b3188e151c1628c25128227945d7414f81e20b1c0c8814e858f49e46248add18124f241638911175e2084af142c7881a283c6248c471812309437582c686071f2c8ed42ff8f96455217ec52529b50be619f817f05fe0bf41ab834b06b20cfc8e682f88603005c399807e85f30be44148c8285ff0d2c19f8c08823735346c5811b1b7d0bf61ac833f191d0be653d82f196ae02f460442679f3a2fa2108cb431f662e2a0e9c1a903562f3a02ec7bb00ba1efc13340138026273c99c80208027074c0098647139e04540bf41d38dea10b400986470f42074c01e803b2d25074e17f8013139e102408c8647277e16dc173936f01ae17b42d28359054618840e984870d6a3784a5341d39a9a01f40684013a67201fc00b81d32b5e4ed437a82f1081217bc749801304210bc60e9933900fe005c2168409250e44542e5822c83a710b4306933900fe005c0e681d3118e07340e989cf05e25a4c4478c5305eb0a8c179c6211d0d0bc6216840908861f248bc82f11bc64ce40e689cf0c420a8c6c58e7f004204a46a6803d0e750bc60e989c5267201fc00b81cd139e314c2a1810b09fa265435a80d8802710b4a7f801304590bb62ef91d2830b02fc2e7852505e504961958f3c81eb188477440d580ba0082047c25909d10076176808f069a0354092834d0132023c17682f1240a01cc068801d009a1f3c2248d6c803b14e40c2815101ea007420a42f1813203343ee85331d421d1c0c3848b06ca4c22177ce1d0461023e04c81fd019a4bc404782ef0572061c0ff42ef819a0724978808f01a6072c0a9814b0a72041c0ff804905be1b147ef96f685db0bb41a88407087e0fc4066897d245a435c97842eda67204244a3823104320d4422387bb2919035684c809901aa103c220821085d3145477387150e423d0a16ec96128ee1a4a16ac3eb292d0b2648f825c857f12f4020847880030eb43ac88250f160004461400380062eda15cc0030905035e00180d68557000c30a42a980062c5202ec00300b90a8e001958e852b000c62b427d80062b2a13cc00315b109d60018a9084e7000c602427180062b8a133c003156509760018d2284b7000c5cd425580062a6a126c0031551091e00187c4848b000c632424380062db211dc003192508ce0018cc68463000c6704225800633da111c0031a5108660018d2c841b000c5f2420380062bfa0f8c00319dd07be0018d0083c3000c60841c780062baa0ddc003193d06de0018af28363000c58d41af800630820d6c003187505ce0018c2e82df000c5bb410380062e2207fc00316c103de0018a3e81b7000c63f40ab800631c2045c403040501ee7e38c59137a32b2029cb7b017e33ca022c0452b160cdc4ad80530cf2552c896808a80a70114ac5833712b6014c03d82d704aa0fac136842f07861a04045d2b312d101ee19b8eac808b0114217840f054a3fec19b958b04da2294493404584da011416a83371d860a4402ac0ab027255b2022cec301560cdcac582a5085e015403d82dd0ae6011431d80db2b06257203dc6d70205015619b958b1d8609b4152810701565bacac090432ada26dc12987ed0ca20a52029c2a526a23e82003c00317b6031454f8d030a32001c67f805519d614d46798d0500f61e0c02980e501162c0c00b8b7b017e3b0c0dd408b884e17844d681a91042425c48886e50f6a1dfc1804053818a2a7c34f91bd1036207c410877f101e1fec48892610dca022c58180531bfd022e21780c5153e005c5bd8a1926ea2814619825b194501ee5ed85e1018a2a7c63a832b01fe05bc00b8b7a80ab000c2978d02800f000c68180070a5e) (ReplayFast.packedGroup 6 0xac06142b5a2be379203ad1ed24f201d213dc4772d3611d20bcc01d02f2008213cc0ef0211095e21289590f7105be2e988df042a5254030907681ff05bc0dd83fd01fd05be1fc840102dd030608c80c0814b05c405292730056029c00841b383660862052c02104ae02940d841ad81be35fc060c1c5018206b212bc17104ae48fc13a425784ae09d611883d10021095e3e48170811f097c047839884ab05a405e8df121f235fa126d62b06c20d946b14243a336066211bc34511fe09b411b877f08560d1490e8447218a0fb43dd81a1230243340729251021108ee77d87091df908de2178d1124b9089e0b1810883c7004402c81d58362040e01580f787a600b202cc05905550306060824d018e03da060c0c1017a040a08ac2b3022a4bdc05e8b7c838319cc870419f956e05b63df8a9e821701ec0e085110a6a14bc29b94a10bda145c0cf800d021610b421983e907de00e406b910d03aa468c86483090f321e740b6954704f2066413d80ae83ab45f4a3293c08383070408582270072073e84080d6838301ec08586a7044e04140cf842d08660fa401e804b008645f49e285a30d1616dc8e587bb03825a1c6a141c180f614d434585b723961eec13c419f833e01ec2f6851709aa47720cfc10b044e1cec0aac5530d15042e08587a1021617b44a5851681db071407680bd16e1042e03d862f1f8e01ec08585ed045a41d429a86a72676073c01c8155033e07042e99393061218840f141c180f6042c29a86a726763f1c1f5803904f2345c0e0840b03321afc6fd870d0e0e1c4c6fb8df91be21ab416941c1822e0d7c3108e590e0e396a0cfc013080a101c0cc86bf0c42037c0cf8d73022a4c4a0cfc0df2de24bdc6ba415583aa01ec08585ed0a6a073c1f6803901ae05540098405080e066431093d1033e0104057419f8a6a18840cf95a5047e1ab4aab8d42833f56940e096e482ab075403d810b0bda08b483a84f70a6a4cec0e78237008256940aa819f0efa07063298f2c833f0fb412f840b2a49055601c807b0d4e14d44f6800b292a237c02080d7047609d407280d71bea08a49868155033e2d940e082b4833f0f4c0cf423b807201ec7e386a70a6a27b4005949511be1eac06b828f160e37d4986823b1ca908de005807b0bda1a9c99d81cf0072035c12a823d046e02bc02482430331095601c80d704aa1e7c057804b1a850956967800b1f8e07547ef807b021617b4116907509ee14d41f683eb0c021704ad28597149208fc364862105a60b5c14841d580f617b4116907509ee075479885c10b2e1a943d341e384f24e4c08b835f1cb2075e68b8d0d0d9e30da0eacf31039e01ec353861f08e6042c2f6907509ee14d499d8fc7001600341f6803901ae095c3dd959713720bfc5cb827504f1073e03d837120ea13dc849416da03e012ca90410b80f6042c83a4155997a05a40b64115838a4bda085c07b06de14d4297853722de07540e781d702aa0fcc01c85ed0216045439d84f704aa0dc40f1823d05ba045401c932701ae02bc0cc8f6f0f362c2216ec9ed292a00fc1cb844306e600fc13d828f231a0ac608b8e5484f7010479641e380f613dc1b88537021609540e7873b022a14d429781d503ae00e43dd87cb03c63f7c5bf861f0c521b1423982b104f2350c141829484f32a9468682dd19d63ec420d81b51705078e1f981e30a6a14bc29b89ed292a00fc1bd803f00821f2c06b82751bea3cb4733822908be0a3c8c68621022e09e413d8d7e86f70e5c1b9c6bf1be9078e06b8d4906e606640f1437396121e7c7b743718ba241821b7c62f00f50b765c08ce9137a31e214bc32b066631b211dcb2904762dec1958d2523fe33e214ad495229509ee0e28d1e84f35bc49868e0082ab01ec0aa827920aa1804221427980f605543e5825780f617b430342558ba64e4c9e0415580f618bc03d90750bda1e8435394ad26764b3c7e383f50072035c29a825720be167411e8fbb27ee055412a8274800319d40004275815e2c1c3cf8f2c82ab035c0aa80af007e2c1c3cf827482ab417c9fb838902b61e9c5bf815484af01ec2f6822d20ea13dc29a87a10d4e52b499d8fc707ea00e40af85972cc217042e893f704ae090c0aa839d0f3609d671c8df51d0a19ac7f54155a19e0a441af82b31cea352471c8e6702aa391a121d3f70486095686796c284870e743cd8f2c847b43bc303423b969631b48ff8c6a844b0f441e9823a83f7106c21280aa83e302bc06b41ef83e20c9c06d41c5817e03045a2407b80f600b401c80d7259e04461e7823080f700d499c811904aa0414889803904620f440d8405da01211d402081fa807357a4a0d81c526de17b496792c9258e08f40fe81f90216044420981650c4e26cc01e897b11f6154c1e585c30d161f54284805d0c16015480487c700722adc972807a82e70f34543407b952a2a5c5378a990a3a1cc201cc7bb007201ec097827900a633cc2928da0825f0ff416e407b98ea31a41fe8207101e21a421d83cd066601ea01cc03916f5017696481c503f226cc11e92cf26de01740b780ff079a090a02ec1c5259207f40fc803d11f6170c0b2807701ca4b3caf4941b26de05cc13a8233048a0ff419382dd025e017405e827b035d05ce96481c503f226cc967941b26de05cc14a80aa82e757a401092c9038a07f40fc803d2bd2))) (q (q (ReplayFast.packedGroup 6 0x5ac5b242ff8f96492215ac5b50b6e43ea157d1611b3a054a139c13905fd09861828e6684b33a3c30084031d0905f6210817d1cd20ebc73b417d87820eec7314101ad3a0c7473040fb827610341b594bb04c205f413980fb0732551c822844d04fe0ad42488259277103ee13082730a7252ec3bc920b254e245c07d8101132a4f3a080d4bb04c209cc29c87792416245c07d810084e704ec8c3827282030dac08084910d4504063ca82af03b204042d342af86d61a8a0bec7950bd614cc243937d03b207444f4859d120203ec2db817c84b3240412c89cb055e4822139c7cf004a0e041398170856b103499f836b056a14e41cc9547208a113413f86b106dd11363ca8581215207642468901241109de29c842f020e24a437d92d104ee44044dc4449889a0b2412d80f1021227940bf96d904b90b261648449089b579401a444babca0082224c25b005a09741e980d7003a4f8c01089bd02fd1116016844387a606c2164c2c9008a05fa164c10904b60ff412e89bd0e4e0084164801d02ca06c41e996bf005909ce151862104e63c02001c00304b60ff40848219063a1d5a101c16905b906ee0e5897c836f06dc0dd82028883058c219c109034e08c2216c1b1084f044401644219ce639941d88e7c87c33bbc76b83b11dc10f5e1f490c6848f029412383a307ae24521cbc0210182037c1cb874b1b250e5e0d68020846700ac06141d7ad2659440cd41bb836e08cc1e781ba817749a402cc0bb00b205c419881d681772ba402cc05901761c0c0528011064e0f8202cc05900220ccc0524017802e01fa0abc299053601cc1cb41278232037c06093bd024e34cc2a184fd0d62055a1c4cf3507623c5a1c3c38903390bde1958c74817702ec0b8832b0155055e6c183bf1b11051e2108157028304ec2f4922f0276174c2f48147028252fa0abc357018a055c21042c3827617a41869685070d055e1a68461027617a418f8b8d02ae035c186968505831ad41c341578dd6109440b843b0b5e16a4433886910d60f4c61f8f63108a0b0c11c880f0fca0a7c16087b305ee4cd439186bd10b619143ae867502ad108620f8be906ae0d3406285e308c2205a20fd25702750f9637583e486d317942e886070a9654842bc865f0f3205844658368882333fc3df8d2e86d311dc7c094e302c10ae62e98017234601fa113c7ab0f5210443aa418d8a5e121c25f417b97f22e7420c95e682770d0412e81f5086e04ec0c682b9069a089c0bd841e844f07d40bf8421031a042452688671ec6498c1ad817083eb0d5c0624183844e029209dc2b9031a0d5c21080d1018a05c412e823107a206c404c842724b63e2c0c1892f11c604ec0a3880906d207d2213c08104b510861a680f0883f03140bf80f12db2096a0e6cf63108a566c42d418d86b60e020bdc4310c3605ec2da822d045e073409d818c883b0a7c37289d5082720349ba825c88231d7c4f9440f8b9e0c143ff4405965a294c5f591d517c50c2606f830887ff0ffc74244039cce0f0473d43ff9cea0ec473343f5a8a614bc9f943ef8ba25aa21f3d0f301f626621f0c05902fd0ade1a682b687bf03e403f404f895a013a1eec4a7009d0f6e28f804e87b314ac02743cb894a013a1e0c4a3009d0efe250804e877b127c02743bb893a013a1dbc49b009d0ec624c804e875f125c02743a988fe013a104c36b1bc90696009810880a7014c1d241138f7e0692069c437022502460698090838314e4104405780ae0702061c11901850e9e0058718874b031454f42bf8caa0afa163c2c702c50e362f1838c8623174c46f803d1f0d0c3e02783111ffa0c3a1cfc0bf04b908962be88b103fd06de11281b6873709443104397a2be0dba1c7c65727990e2e32a880702c10e1e29e809b03fa3a8412684c90d8e012c2ba8ff10f4e166c55383bf29010e06004817081f303e470b4361854a101c21583f4868b004c399831903bd08f62f2823c80fb01f402743098c420c246c582e984ce2fe2071c2a301c508ee1748ee704763b9c38787171dfd0bfe6f180ae83ef0dbc284875483e30d141b0416183fe07c20aec15d02c207dc17f42b7856e5622075c0eb0992013a1bec51d009d07ae0f581ed1a750dee38e96a683bb002c007893d03b902d62df8553016a009a1b8c06709e60dc424940098e0611243dd870300110dce8cc8020838f01bc1e141b7836e0f340e3424d898e0934027436f898641e402743659a86013a182c45f009d0a9e2f186eb24c6218c192890f10923d620bec40d02f9075e0bc80f081a31c0c052404f81a2013a08ad5810ddd03460688305088e0d5c1a582a7022a037c31081d71b15034693b80d0860b1f2c06842a781a247ac3e5804f99d60344027921f1a2d06e62d48816809f0c145c183651a1a10dc06882a70372035c0278be107a2333c4a08eb286cb0a9c55243058f7e0a9c20d8aa523aa3432153c373186e0c141b28ccf07a2035c15383cd19510d96498830586ca0dbc1fe83050bc6205c63d4305860a2f821b9c3650f7e0dbc0408d0c86df034492b8b8286cb345c2a080d086c328cc0e28b5c868b1f9c9814309977a200c52842ff83d2035a08ac11516750b76015802c809f1064199804f01ae0b745c187bf0369013e20c87bf29160f448ea8c7b199e2e0c759870304c23e44027814e85bb10dc16bc1190372) (ReplayFast.packedGroup 6 0x178c043411581fe14c429c85350042035c03e8519016e0474055c0ab004103a629c853501fe008406b853100fa146408a80e9016e02ac08ec0ef22ad03a629a85390152175401080d70a6201f407f85191eae02ac07480ef010e34dc2f084f70239045601a80d70042096c0fa8d39022a34cc06080bf069e07bc6a040ff8a7214d401085310e061bec07f8343055a0484093958b0149048629c85350042035c0fa825b0a62433ca4a839f1ae503feb6085390a6a00d40db85350a72078c01040f78a72008402c8233072d02ae1388103015502e69bb8016810f01f479e4085a4f2021a03dc0852672021403d94f524e6004c06b825b086205c4045c035005a008421f840701e20cc412a407b80f602140108a210432004c12d835905f20e040b894f501ae4f240fa890b101e022c1a580f0810b02e40088fc7010a0256078832102fd02167e381fb012a035c00880b900f603c412e80852bce096c8d980f6810b021403d8a210432177c05c8fc702fe00440fd809508621eec07f91b3088903fe078829f07f6097412d93750dda20e4406802d0d961ac401a81cd00d246ba05cc09500f6121406b80f70021025604a807b038606f404284311d521ff204ac07b11e200d4510801704b6008402c809503f600b4078817f0242097204ac09500f502160b88163017101ee07f817102c602e4a7a807b01fe05c40b180d700fe088c009817102c6096c01082dd0802177c1c094d30a8e20347b1889b279202140bf40ff8896046493980a9806a00b400884430e06029401a8223005a07540fd80350042030c12d80ff00b21734ab1880d1022203c44d8239112e21a4358801108761eec333807f0a8e05fc2ef885d0c061dac3b7876d06fe50d43d1885b0efe02a41508589081e0ea47b841d5a7c600d401081d50212088c016825b0e06558c4068f671a3602940f1817e83ab004401080c303aa008215ec2bd00420b04161839d06160582160c2bd00420b04161c5750f9658b2160c7af057b3fa401091970d8d0a2e17f802084cf15b482c423b85c61964169420387f200420c1c21b2bca060a0a6c6c5029907d6101825a827f01a409f850903e90886034815283eb1d4411d817083bb3c4479983b11e3d071e1ec83db1a4905ee7f684f882d70a3c14383ed07d20c5428083d6829f1c2c79f414d87d246d20a1cd491cce0edc73a41419e1235941db8f1a82773b6c6ca8edd057a1c1c62741138c02170207ace33051e3542079c9251eb5038618180c50a6e447c2e9945301c2174c8c880691d3603cc690837d060a3b541978c4881e71c0c6208d19065e1b3c1be80f481c35bec69740698276179c29b86df03ea04ec2a080f301c2349c07080f308360d3420f806906ae0c7cb138411087621a440794d31731038609d8541027642741a686211d0e16dc09d92570282044c2f280e106ae0d3418f8267042207d420c939f2ca610ea0a0d2150275044e1ab80c50276495c5ce80e102822fe43dd811300d21eec69594d5101a0f447b38ce324222c640d082850b0105061a680e1063e05ec6924113a48a04ea079c35b029a04ec079814311da044c1a682f281e7160c0a08069035205ac0794113829a05042c18069069a07d410888ab029e206c7b3880f10ce4dd40898d2482d701a4070816b1c2e079c038906f015d05ae09d853d205d03ce0a68069028206a42c181e701c204ec079831d049a05ac0ef836b0516182c057879f0f3a41bc49281c681e704ec29b80f301d619f427c8e291c5a0f2c69e40f381e604ea0b5ce2b1c5a0ef469e414d80d2050408c834d06ae0e944558f6707a6219c65e8113182905060a0841f01c22cc20a0c06901c205040fa814d02ca05ac5f6877b00d20e7414480ae829b0d041a680e1029a0d341ab939f01c2081c5fc81b917750536407886917f2044c5d7414181c207d45e283d300d101e61b28f51028101a6034807902760ca406b80991f0a0b0409d897d034248b40b28f790e8e02647c290b906b60f9c4fb831d03ba182c3dd814c80f3035c03481f5013204ec85c925700f105ee0bd8c4e82833ccc78f83bf1ad103ce8eb8fa680d3050406b809900d203840fe816100e203ca034c14101ae026409d80e103fa05840ac81e500d20c7445641418282035a105cd691e220f7479941dda012051a0a6c0e1069a0c7c0fa82e90422589c20c843b10ce21a47b3880f197208820a0c31d0281051e6b48f11076e3c7a0a0c34d06b604ec310809903fa06840b085e50b060d0484990910046182c1aa85c306ee0b04804814105161e743cf81471d2e3c940a68d551aa600046b7414d87963c420a3c09906b603841a681f505d20cb4108414182c2402407541059c6e499401b8d5e81c304ec2a0810501c204ec1ab834d1a4a173caf28141163a02649168fb5273e059462780c7041620347b1831d0c161eec69791a719c50506af280e1151207d2082c0e106b605045ce40e1863a04ec08296cf01c1041618e813b0bd21b7c0a687032676035caf28105058e07d47e3834d063e18843058605220e26643dd906d08e607740a383d304b2355c145831283bb105c0ee83d116dd077641e80b709c105360ee830c81c304ecaf281052d8a02741fa814d01c2077635a82c281c30d340ee93b501c10c7629b813a842308445a286cf171905a65ca81691966)) (q (ReplayFast.packedGroup 6 0x84062829d003a11243dd83810242011c04a800d004200740788121008e00d40bf404780d20ecc0e04035801a09740108539053a096c008810900d218d420e93208013003401080c50836004408480a50462002413a81b1003a03c4469944e80570044084838d0825004e0348041008d004600681830041003600992730021002e006800b00761862008c011002600ac3dd870305ba080c05283a300b2178c0f193e102fd00ae01581b102060042015c0350026046405488410ef6030c01586b10f524ccc31c86d501be03046c3403581a2004a015c0130d620464054887b266600ac009806b006a1d32035c8bb002500ae03d80d0802700ac0d8808b055605e412d806b0556096cad5842b00260e04071408b855605e41518621023208040608c4a810b01f41ec813680b30164084402b80560aaa036c82d032a012402182d4805700ac16e8109079e016603d8230805700ac02c842904b6079c0b8811900da0c7c045406d85ba096c08c806d05f210fc20381ac80db086c0b8838105ce03bc0c280da80b30aac02c872c805700ac2134059863e016408c80ad22fe02dc04b807f00da021417c406d80da02b403580d7012e45fc02c801301620c6408c807f03be033c3a087cb1a7d033e1a581192b3d02c6056806b00da025c1a580d7023201fc8bf80590812004c3dd917b068a567c3a08d3c812f1ccc056408581de54249d7406dad9e02b2035c0ad02320c0202cc0850232016400b80d700fe004c03581a9021101ae067801300b2046400b806b09ce025c042833f005602c49f6806c81635a4cb28906680d702c421483a3010a046402c8017002601ac067c72d0163021408c8059002e025c015840901620784198832302e25a5c0bf40b18026021408c8059002e025c05880ad86b20be405681a4816300ac0ef82a901ae01f406780b1023d033e03b81190f760e0429886b31c42048c0948daf1aee569c0fb40b18222035a04bd273010a004c084808502e20e0408c8059002e035c03f85e10352025c072821f104224448d3920d24c21b94118958b02fd025e08c8059002e035c03e8077069650a4411809708563f5ca97813306c1025e042811900b2005c06b807f0352004c35c842903be50640bf4059810a01dc08c84090026016404b80b103ce49c4b2180af02c60764120802b0db63d5205dc2910532012493d40b180b201dc08c814701ad025e02c808500ee04640098097028e09f4396835905f202b61c0948b02e1025e02c80850232025c62980d4812f01f40f38059010a01dc009872d015e058c01581d103b201b4826888f012e121c84a879d01b101b61ac82a30c4201b46df4059815a016403b80b10176004ca8381608163058c06b40ad823202140db805901ae01f429880d50bd601dc009843d02c2058c0ac90a103b600ac0cd81d7194a50f40af82ca80b306dc2f5808500ee0464204931900b205e401580cf24e603542a182a30c42396421e85fd03fa060497884d5015a085c08d85b70162364484a40ad815a3eec10741b7810a01dc2049273036e4c640bc82a30c4206ec0e38e7e837751aca2486551fe20604b0f41b78232021493980d500ee004c06b807d28d6512432a81b71fe2428402581e8836f152c19d40bb80ee3b4a042c1b701ae046403b80170ba6409c15c8147017617fc8bf91a900860214803931924f210240fe92f1015a514c0898fed1f7610f418741b7a0d614bc03e416383da385a0a3d0b9002d00d601a810881b70834a4580da826704cc1ba8926826750e4137802680db09e417c406b80d2008401582f9034a03bc21182e706b205c418f8dad043a5704b21881f03ae1fec05b90bb026601ac03683d91c1a0ee470941278cb61e42090c97700b9007e594801e823b1efc67940ff85ee3412074c37d038e2ada02ec0f703960144ab48d0b212617442d8405181ee4c1c85c8093039601740dd85eb03ce0e8c028894f0f2a4a3490f82b5234603a4a3c928504fe0a1c95b83350f961e9c27d80ff033a15bc1bc825f07e21b2431082b3022b399c71c8ff3261d03fe03a82b081ef03fc0dd80f681ff03fc214843f07d64be207fc0e9217103de01082ab23c202a2074c283129d031e0108d8f018e2a4c07b927300421f2c08a80e92b524a64b7880ff02ca07fc185811c81ff045401092730f9656a4b7880f701d24a6410080ff0aea047610080df155a008455780871b3e535c182411581ee49cc1008199261a03fe01087cb22f6101c06f96f10c42021c6ba40f785162a4c063c0210f96437c55780c700422ab447f82bd24ee0d2cb7886211bde0c1407b40c7818e00843e594d701d200843e58559155a0c149bd946d004249dcb78862101ef080406f80871b3d03a6010927711fe1f2c3d587a5051e07fc0fe8def22e6235ca3696f101cf18840a340c781ae0f3c5434047808e054a055d441044d021e5568a43018e29aa01ac0350156232201ac5350a72008404380590a321c0c01a80c304b602940f180e6815702ac19e85390a6a00841ac808700b2146401a80c304b6039e008817f04ba03bc4c240ab8a7214d40108359010e079c28c8703046603dc12d8343048e03c40bf825d01de1582043d27301fe14e429a802101ae086c29880a901d2524408a80ab01de021c6b880e703de02fc7e7825a810f14e401085310a32) (ReplayFast.packedGroup 6 0x15497880a30692361c7338e7b1caa38e409584e30191060606580c3012e07fc09387bb02ea025c05481ff03f2032c09384bf0b361e9c021929682ff012c7f741799de63bc43838ef882c733e41828d248227528c2a581f302c5000e089800281c30384001417584b2000a0b8c369000505be15c800282c70fbc001415fa212000a0aecdef0005055e1888002829b0dc4001414b847a000a0a4d057000501d603a8002828f09ec00140238046000a0a2c243000504fe0b78002827b0cd4001413387c6000a094c3550005048e19c800282432664001411f8d4e000a08dce9b0005046642f8002822305240014109828a000a081c9bf0005040682f800281f7469400140f7a0d6000a079d279000503c68d1800281cf491400140e3a336000a06dd1ed0005036647f800281ab235400140d391be000a068c8ad0005033e84e80028197424c00140c3a04e000a060c6df000502ee7df80028163179400140ad8bce000a055c5d1000502a63e38002814f17a400140a58a5e000a04dc7cb0005025e3058002812b181c001408d8c0a000a045c6010005020e2ff800280f7174c00140798a82000a037c307000501b629a800280bf14dc001405989e64322021c6510cb21e9a006c00d01ad00d62cd8010805b0634001402b89f64d9a012d21f000500862b984aa803b2f6c3df8bf88033071c0748aac802313141b2400d82c63522004d453000700940068021002208dc0048427000500460bf800d04ba0044084803502e20e04931890b101e002401680250032000c0f3802100f61bccaef825a80130024006802100d2461c01a8f5f0056006400e8251029a542a015cfaf0049006601a82f4800700940018035001a0084034840901ae0e9c98c817905461884ad583f1005605d4021800d0042035c034801880870074006802108ea082c0ee80830fde04fc405402b801a0084204872f074e5a4c75082150196010c978802a80871024006802124ba4c64034921d074e05e400e8035001a008403480990086055c14d8fc5027a44a41314003800606c4012800d004201a490e83f702f208dc2148035070205c4008810901e2017c0bf85e3053e1bac153877f04ae0994021400380b206c400e800d004201a404c829904ca01b40018179006a05c400881090462086402f83e502fd000e001806d804a00340108069003a026414c8265247200d41c08011021208c410c802d06c60ed202cc1b100b20094006802100d205e400e8099245a47a44be8043053601240c4905b0b3648e4540807880b300d401281790545010e00e800d004201a404c8298803b007406b804300b200b2021c043022101660128059050200340108069088e1e7c079406b846a19341a9915c8087003401080690086461c021805904da00d41c08171001a0084034808d0201010e012800d004228b412d842900b209b4143801d006a0e040b8801100d202543ce8043021200b4035817f08020a9c0d081eb01e20b3c1e283f300d9010e0d8801d808603dc02c82870d6a01cc356800d004248b401a800d0042007440382a301cd010e02c867f002200340108069004a022c3cf879d245a25f4356815900de07947ef842b24e20fac1f68769012e010c4939120812f016400680210cfe25f40378fdf00d20a1c26b408b801a00848cc802480b300340108059051a022c04b802500d2026422383670f3e24942164097a88e0092045c02501160256006837281171e74006802100d2022c04684291ec1023601a87ce811701640068021013206c40088109006a05c400680210882016404c879d051a1e7c04680950116017a04ac00d004201a4177408d8022018c7ed839d0859000e0018011021206cc1184003806a0e040b88011001a008400180c4811700d41c0800d004201a4935909680d700d41c08171002201ac084407b806a0e040b88011021206c4219806b8cd205fa02fc03502e203c4192817e80b3009402f8059006a188202cc00d004201a4223829100be00440bc82d904a6511c3ce81530296105427f80d702c205740ac85a100b1017e006802100d201ac223803500be0a8c3ce8e9702c202ec7d790391cb201ec1d68ec880f700d40b881af064a0912035c0350f9e017c01a8381062d017e006802100d21f44012894702f210b202cc163055234f2023c06902a100d69398024805700344778020804b003401080c50012029c0068021018a01a40128539005600d400e825d01ee023404a88050446011c18282af1dad011e034809b117a08aa01ac1b1001a0024016802107a60312015c00d004200240628445001a008409080d2804b003401080c500d205c41c087cf00560b24012402b8f9e00241c08171001a00b410180110212178c01080c500d2205c0bf8107059a0096078832f1cc1002600680110212178c01080c5001200ac0b88381089200944f280f1149e05fa015c00d006a06c40088021018a002408485e30a7200ac3dd844901f64cfc10c8223135a06a42a3881d212e1f8c372858b08fa144482a8a58805700340108539006a0024062841b00d2016402f80f1008e00ac13b825a80b31e3c3ba87a4808f00340bf80210a7206c41b58011018a042403480f1012a0a7c023825b01f6103499f8219044623d43bf838f0d6202aa023c00d004214e44c786cb1072097201ac009001a)))) (q (q (ReplayFast.packedGroup 6 0x30c011879d02e9008e00680c32ae21eec0ba80270032003404780670d8a064c01180a1007e38dc01486510f3e0a1c36c86b700d5023e006957101d1003601380190c4205848c5800d01d619443ce879f0e561b6435b816123160164047812301d602b406184ef00f6008c8a88197203a0664014825327ae38dc142806a801b05848c586c50116050c0bd81fd001902466a48e8507ba399a037cd49077e39d2013c05f01e6009c05680ed0f76033c0ba81290f3a1684059402781361b1407980ed0f7613e406781750ca2009c08380b8804f1b1403480cf031e4404072862101b603b4056806f09f2008c06b80f500e20684066827302a6009caec8199012212348018f2f17da087440d880f018a05a41a340f59f8e063c08140f381da03a6074817c81db004c7a840e98e560522013c40b120a3f5401340b98db21fb4a39406b9e523c9c760867500d502d605880ab23c501660a080591ac20ebc6b140b380d2443c7d28150811f02ac06140898a060afc02581fe80bb02b4071405982820ef41e58f0480af2cc45ed8be907fa0ccc17e404f8712015c7018ebf009e3a9202bc3b11d4e381c763804f87065b1a024d683049d00be015809f0126051c0248474805700e4086806d021a015c0158093016202640f3802f0566059c027805909e63fb42c981f901fa0de41288e8d1f96045202cc02b00b1013e027810d005600bc02b805b013e017404587a907fe13ec27e859b0112023c7478dbd003a047437080ef060a0cdc643408f9a4a0c14695408981123a3c7088db9003a03bc682824b05060cdc72183ab18cd02267478e690e1a39b2027c099021a00ac04f805700b62adc0b68175009d015e04f809300ae044a027c099156e2ab4086802b013e00bc047812704a2024c044914f1bd6102c086802b0a32027c03b80b305b63d7405b86cb09da222c7278881009e1c4473684fb07fd02ce0498089229e009c6f5810d0056016c04f805d066e10d405987a7172e07e47f68f0481671354015809f0b260ffa047c0b1013200bc0b38093011e1e9c05181f9033a03f42798154814702c4978859705c9023e05880950132027c017816701261e64946819d03f2021e7f683fe805f026404f805b00ba188401780f305ae02e455696f11cd60c140598a99079a2a12017c6210132027c02d805d01be00bc26a931106be045c1f084fb09fa123c7e2812d24be542c1f983ed1b6e022c2c987a7011e4a52017c0b10132027c02e808901264bc40138553229e0554279800301be361c74781f1033e03b41e6802e80b702c404c811924e603641a582f900b2037c27e8dbd0612361c077808680b3027c1ff4057813e02c42a5815f03e64294343814c80a7168c345879d0b6e03c2015c287051e0434029802b1ce9014e14780d90d620a1c146858300a61e743cf8e8d00ae026407f40579c6639040008e5c80a7014c14780d90d620a1c146810d0a32027c04c807702de039c02d8059121e1fec747819f01d238cc7208fc91cb604dca52805701460bc202cc05b01ce014c14780d90d62043404f8099016a03a402c8e7881d3067c21c80e902c60c1408e40b580b604343588053051e0364728805989fa016202dc0f10b6e039c029828f01b21ac4356810d013e02c404c84fb0fda16742cf8e511cf21e6c0f9805b033d016604f80f10072039c02e9003050e0a3414781e72942374402c877f0f36166c747801d0bc61ee405a8e331c8239747078385204502d621c871302c501667468e8f0f5a3a22029c10d00a61e6c3cf814b09f639b474687ad1ce1014e7378077013e1a3c0868519009e21fc407828f01b2026407a805902de03c43d285c31cc6166c0fc81651ce2092c5bd805304090166058828f0d96043404f80890f3a016400180930f7601dc3478519009e2204474887f1112036435880990072188400d84ed016e02d427e8e62803714645568d250036001a07ac6ad0d4a0a1c146810d0112024c09e828f01b21ac414686ad021a026403b816f0f4a2724959817f025a5214ab681171dbe04ec07a417f89f6398a09ec0b10b06022c3ce8059272a009c0018551047e04b427d8ea31d760004783410d812e027c04c810d1cf504ae3dd8174821b02a400c410581361ea2059c0b3151d03fe00f80ff0749016e07483051a4a1c6c02d40e9852e3214193816281930cdc5e140a385665a7a024c54b01621fc4086862680630ff4b26402d80621632011c02d019605fc01180eb03e6025c3dd80c3175605d2011c0970152188407b802d019604a401186510f3a1b6409e908f0d8606fc0e580a300920b641c380c925e1028e04b879d027a06fc01681f3025202c484780cb0246008c051820f033a088404b80a90ca21b64318872b0c42025c3cf80a90d6a245cb218337277a2ab40748e372ce63c9a051c0970f3a04f40e581bf005a07cc09480b10b3a01c405486510db218c4395862105661b14065817f03ce0de40c3840b056e028c556944901d2245c3a181051c6e3f7c124882b10ae04ac093c305155d028e065817f012e02a4a2481c71cf500b604b80a30f3e032c0ff8127005904ae7868ebd075a0f52016c0970f76030c016817481934c4421a40a38146025c1ce80a90735028e0ff81f90196049c04b80230152188415995d903021944395828d0db218c448b8093051e) (q (ReplayFast.packedGroup 6 0x124048404f815a0004027405b8316562ca17405580022ab40f380251a4a0ccc2c180a500fa35240148e17210239540d483d3219e0a3c1418289177e019c1ff898b0411014e5b8841b2ab22caa025c16502c101267fe937b0f55011e3dd80e28087000400696f11d0d006e00d910c807b0a54050403b81563fb408040139a561efc67d400180f2000402f80131f6e0274000401380be000405680c100263fc401d84b101a20524083906c8077017c00980ad01823fc432a86c700d20a6a01bc01101ad00ce007803b02ad007600e83ff051e036200ec0d7000200a41ff8287051a01fc01983c7007a1e743cd801d1e323ac47908ed11e8200dc508403d87460f1c7158e291c36387c3cd803721623dfc7174033800201fc1ff8287051a0a3c0ef80331c5638a47118e1b1c3e0ea4327803d1062209c8ac930f1af20accacf403d800209a485782e71b6500ce000807f021e00cc7198ee11dae3ad432783d3006e012200dc071003500ce0d481ab178e014c19982ea805f55248674027802e01b4035802f004e1eec056801101ae2fa48aa8133028a08a46fa402f8022035c0368d2500be2ab428c87bb0bc6029403e81251906004406b8ac124fe32bc1e78cd2804f1eec0568110802f1eec04b400383fa027c04c8027006611f4033802f002e01cc0c988af079218ac30f80ad078e1e9c0fc803d04ce010c3be80ab00060302021c15b002200940bb839507261d1c14980c906be10d46f582cb047500ce01980430f3a02642d183de808700cc00680ad004a0ffc02382d108ea3fa423b84b70cbe3a2c71c81f90ad60e1427a94891979009eb62910d014e08b41f4802700f6059c9df40358022009401a4027a21a015404f8033004a0044053935b045a003401c807f004e00d61af828906a1009e019800d03f2443403080a726b608b4a7a8011004a068c08b80271f8a598433b4027804a004408b8583004e1e748878676804f004401282931fd24b4c01383c90f4d00ce04b80a5006a00cc05680e31b3a0ffc1e487a88067025c012808f015a025401a910f00fe05bc01981e701f21e6c356828d050e05ac02194a10fda537c06f93048087023c146828702de079c02a93048067023c0198035805e03c423e932e806707e403f809f00960f24021807f006a027c02581f90746024c0b781e70d5a1e6c14682871d1638e47d180ad100e45d4071803700660674ac08d80806b01fc01a804b8f52443c07c404387fe3e043d540358022027c1e4802503f22a9c40383ff0cf61e6c147828d0f2e3a2c72a8e39215a462408b83852656010c65e401181ee029401a80d9051e004201ac011006a012c1ff83c90209012e056801101f63672008c0d9006a01a400b805b0022002405280ab01d6093424581ff03fa056402588a3033a079433885668023016c04d81050f5607fc0fe857511ae004202dc05b011205740a1408981ee12e41c5405b80b612cc07b405b8cfa00d427c81fc806b00d407b80d900b613ec27e828520fa0be202dc03501b20a3c0ae805b0112050a02dc0b101f500d601a809b26de03dc05987ab0616016a059c02f08fa02c4055854b01ce4414a5181f30af500d60fe81ff016605740829009006902ce0fe81c9016202ac2a582e5135501be0378e848153026c223834b0002037c0e28d34809f026c088804e814704fc01e89ed2d024432041c0b51b3901ae08e8d24808f011c73a4059a9920374069405383a633740d38bf080a3038403f401d89b206a400e404f818e290a001c4f30005011e74283bb1cf50006056800100be01a406082ae8003017c0348051012e04a4000805902a2088405980b10f3a16846f181608003000409c805f012e0034270805100d20a3415d82df187d000602f809700a2011c02780b3051a1e7c2c18dc5050e1e746f38dc9000237a2028c05f012e04ac067404780be0144132804700d2039486d4047808e0144034828d00d6443c2c1808f0f3e1e740298ef71dea0004719405380f2014c072808302421cac1bd8e86811f017c04b408380be011c035910f0b060a340288ea5012e1e7c3ce8f1500023c5a035c0e500be0342023c0e5008d0146028805380be39ea028ce6707823a140728047050e391a023c05f008d013e6ec8ddb075e3772021c17900863cec3898f3680871c6c0a7402b816202ac2a5800380060252006c0a9001900a62739028804f045c1af83e0803713f47f688c6801b009c00695710052006c1ff879d00a60f7a011c5a30f3a0ffa00dc00d00c6009c4f680290046020cab89189003600ac050800f221613dc00185570afa1e7c1ff402b8036009c00689ed0046020c8c4802b0ca21e7c11286d90d820bec001402b801a00a4ab883fe8037009c00680290046022c041809b0f7601ac4f6817100a206fcab8802b0c42059c1c881e700c6068403b86c5012637ac05180430db20e8407281090e863f7c00d828f0512013a00dd003086a451c0b880190c421b2ca8e95d91f761e9c1fb868f1e5e2fb410e881f1ece1fec3f2886700362abc09880bf19f629f448c406b801a00a4ab8806b050e0ffa035c023001a018c5048027014200fc3109571005201ac16a800f0c8646343ce872b07d2042c1e1949e80d70a3c1ff40298046022c013800d2ae21b1423e8193005605ec03390cf039d008e00695710f76) (ReplayFast.packedGroup 5 0x484440d8f67101e219c1358b4500220fe410984b7009a09845ca4011804a00149088f6710ce59341998b9c801b002c5c6802f19e602b40028025001634940048095001a242419980111f8e54144338f67002a000c0d0801da4222fa200ac005004a349419989092a0a21ac3fd80d7010a02f405b807d187e0cdc1528d410346534401b40118016320c056802500020014692832b05ce002400c8095001a00bc008816502c2005403b8e5519e624240498a7d10d61fec09b8135016e03bc01a874900ad0056056802500020014004801102ca0584692832b011a025406b9081001e018c01480a102e2020c01f82290f26021a008cb8d004a34940178cf3000a0ff40dc812e801f02b400080d7011a058484080630142003c020801b0c920ffa005c009000a02b400080250022035c011802b00a200b400596810142028c00a806700ca018c02c8e8f001a030400e804322e6592c2b585750c46187c27a87a7154e262c9e0802120fa52245dc402d807a0012015c001000a004407380cb005602d401d84f30f3a01ba011c0ad00020014008802d0012046c04a808d008a00cc74e80a100c6008a022c005001200f600880d700fa3522016c02d00120014000801101ae014403e8043007a2fb2016c0ad00120234002801100a2035c0168043800a000403e821b035235240148e16805b000400280510022035c2a382c500fa046c016803d81463522016c02f04c22f2c02a8bd2800b00bc1d28025000200f4557804701ae00b401c8ab10a8e086c0028437156e05b48d385df0f12243400187e3245500f6000804701ae00b410d8005096e05ca016c04701ae00f40008a430002295c0128001086e067c0008419155a173c021804510ce21a44078207005a57c2022c02500022ab455b8081006229ac00f804515260f3454382e1016e2742023c001009e2abc1e88a93008e290c99f94b0808f009400083d11526011c0278aaf155a2adc1e98081150e29ac3bd8b66808f02b4000804f008e2aba027c025000210dc0cf802500022adc556804f29aa203c43483fd01020f445358a93008a007ca82404f8002290c000807b0ab22ab400483050236399a016c001004a3d8c7b38ab7047200b2002c001000a295a021c0011a8900b6931802c803713f400d403b8076439a015c02b019500ce00580328023004416b403d8002004403a802502de0b5c03d8009008500de000803c805f02b404d80e302ba02b4000803701360444008805f005e02b404d8e8f0222009c027807d0151017e04d805f006e02bc147844680bf026c02483ff000202b4082809b0222004402f802f11ae420401b405f8136))) (q (q (ReplayFast.packedGroup 4 0x94002841b066602ac03d800b07fa4754a828869101e535463e948b0809002e03d800c8007001c055807b000606840058009001b0084598400b800a000c0d0841b06660ff48ea950510ce3d9c00e4009800a0ccc004805312123da4a824009800a0ccc5988b950022484484b83f707f2589c41086e516ca0a944888f910e3e047c182831b066e393a003c025000a0004056800b001a00bc0048015000e006c0108b31011a2d5c00f8b9d0dd6008c06b800f00fa0f445b78771086227b411785011a9d008e0008025001600bc004800d002a001c00d8b9d003e2d5c0108b310032000c01c94f500fe2dbc176878906da0f341088e8d0d1e2d9446b804d07fd0086012800516ae522c5ce401b800a009420d89bd23aa323a003c0ad011a2dec00d821b000d006e0128d05015a00940028001003202345ed8c7506561bac21280211ec64f243d9807f0efe00e4823803b001e006caa490cf2012050a010c005017e1fdc4068137280601dc0254015815a02340178fc7000e3f1c00a8021000a009420d91d517f1008600280252876203c434880d017e3e4c018831f13a255bc67140159f8e2cc400a80d7004a2e74002833307a22dbc217802117ea589a010c001002259340d081a910ce420403f918313860dac0cc40158002001400480030342) (ReplayFast.packedGroup 3 0x50ec0da880d1ece3d8c007807f0bbe469c3db86e501aa03949d6805b179d0026000802500320022007c005015a009469285b7287620349b88bf8801b0094682400b804a34140128fc700f62e7400280251a4a26f46474003800a002c67980050002001c199841b00063f1c00683fd23aa541443388691ec6003c06b803929ea01fc8d393c918bd003e40780ab06b9003600380bb000a002e003852500133a3c0458e7a8007000400380ab00f6000c06b800b001a00240d08b31034e06a45b782b500fd003600280d70016106c19980ab0b8601ec1fe91d5284e5414434880f040e5354114819107a23e44668400b8002)) (q (ReplayFast.packedGroup 1 0x143dd805d0f7601240178003004d001600080a5002d000e13080250025000601780070006002c0068009004a029403d8b9d00020094002841b1a4a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43313 : (runProg 6 (evenMask 217) (s43313,get4 s43313 0) p43313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h44 h62 h63 h80 h84 h92 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u28 := (R (R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92) u108 108)
  have good : Claims4 f s43313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z671,(R (R Z4667 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1506 29),Z5424,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,Z7233,Z2475,Z2475⟩⟩,⟨⟨(R Z165 u20 20),Z3654,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1019 84),Z4828,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1786 u39 39),(R Z5555 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3866,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1175,Z5008,Z1175,Z1175⟩,⟨(R u103 Z2013 103),Z5743,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2835 u127 127),Z7681,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z496,(R Z4220 u102 102),Z496,Z496⟩,⟨Z1315,Z5153,Z1315,Z1315⟩,⟨(R Z2188 u108 108),(R (R Z6936 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u63 Z3011 63)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4738,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5449,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2507 113),Z7335,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z3722,Z189,Z189⟩,⟨(R u29 Z1057 29),(R Z4859 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,Z5604,Z1828,Z1828⟩,⟨(R u84 Z2661 84),(R (R Z7505 u44 44) u108 108),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z359,Z3992,Z359,Z359⟩,⟨Z1203,Z5059,Z1203,Z1203⟩,⟨Z2044,(R (R (R Z5805 u62 62) u102 102) u126 126),Z2044,Z2044⟩,⟨Z2859,(R (R Z7781 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z512,(R (R Z4363 u62 62) u126 126),Z512,Z512⟩,⟨(R Z1359 u92 92),Z5209,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2238 u108 108),(R (R Z7009 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4764,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u92 92),Z5488,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2524 49),(R (R Z7411 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z263,Z3765,Z263,Z263⟩,⟨Z1117,Z4915,Z1117,Z1117⟩,⟨(R Z1866 u108 108),(R Z5654 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2713 113),(R (R Z7605 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z389,Z4062,Z389,Z389⟩,⟨(R u84 Z1233 84),Z5096,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2076,(R (R Z6781 u16 16) u80 80),Z2076,Z2076⟩,⟨Z2881,(R (R Z7831 u44 44) u108 108),Z2881,Z2881⟩⟩,⟨⟨Z543,(R (R Z4462 u62 62) u126 126),Z543,Z543⟩,⟨(R Z1407 u92 92),Z5242,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7079 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z929,Z4803,Z929,Z929⟩,⟨Z1726,Z5525,Z1726,Z1726⟩,⟨(R u113 Z2557 113),(R (R Z7433 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3824,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1145,(R Z4970 u102 102),Z1145,Z1145⟩,⟨Z1936,(R (R Z5700 u62 62) u126 126),Z1936,Z1936⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7653 u44 44) u108 108),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,Z5122,Z1254,Z1254⟩,⟨(R Z2159 u44 44),(R (R Z6841 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u113 Z2927 113)⟩,⟨⟨Z562,(R (R Z4548 u62 62) u126 126),Z562,Z562⟩,⟨(R u29 Z1473 29),(R (R Z5275 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),Z7151,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z695 u13 13) u16 16),(R (R Z4688 u62 62) u126 126),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2485 u80 80),(R (R Z7273 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u84 Z175 84),Z3672,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1027 84),Z4838,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z1797 103),(R (R Z5575 u62 62) u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2616 113),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,Z3881,Z340,Z340⟩,⟨Z1184,Z5017,Z1184,Z1184⟩,⟨(R u103 Z2022 103),(R Z5755 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2843,(R (R Z7741 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z500,(R (R Z4247 u62 62) u126 126),Z500,Z500⟩,⟨Z1341,(R Z5160 u102 102),Z1341,Z1341⟩,⟨(R Z2210 u44 44),(R (R Z6940 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3018 63)⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨(R (R Z771 u77 77) u80 80),Z4747,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),(R Z5455 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),(R (R Z7355 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u93 Z1077 93),(R Z4871 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,(R (R Z5615 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u84 Z2667 84),(R (R Z7547 u44 44) u108 108),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z366,Z4012,Z366,Z366⟩,⟨Z1210,Z5063,Z1210,Z1210⟩,⟨Z2048,(R (R Z5845 u62 62) u126 126),Z2048,Z2048⟩,⟨Z2866,(R (R Z7801 u44 44) u108 108),Z2866,Z2866⟩⟩,⟨⟨Z519,Z4377,Z519,Z519⟩,⟨(R u28 Z1364 28),(R Z5213 u102 102),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u45 Z2297 45),(R (R Z7017 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z904 u20 20),Z4771,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z5497 u62 62) u126 126),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2529 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3774,Z270,Z270⟩,⟨Z1121,Z4926,Z1121,Z1121⟩,⟨(R Z1870 u108 108),Z5659,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2731 u125 125),(R (R Z7613 u44 44) u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z398,Z4074,Z398,Z398⟩,⟨Z1237,Z5103,Z1237,Z1237⟩,⟨Z2107,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z2107,Z2107⟩,Z2885⟩,⟨⟨Z547,Z4475,Z547,Z547⟩,⟨(R Z1411 u92 92),Z5248,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2333 45),(R (R Z7100 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z959 u20 20),Z4809,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1735,(R (R Z5530 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u49 Z2577 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z303,Z3828,Z303,Z303⟩,⟨Z1152,Z4981,Z1152,Z1152⟩,⟨Z1945,Z5713,Z1945,Z1945⟩,⟨(R u63 Z2792 63),Z7662,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z471,Z4162,Z471,Z471⟩,⟨Z1278,(R Z5129 u102 102),Z1278,Z1278⟩,⟨Z2170,(R (R Z6864 u44 44) u108 108),Z2170,Z2170⟩,(R Z2942 u125 125)⟩,⟨⟨Z567,(R (R Z4582 u62 62) u126 126),Z567,Z567⟩,⟨(R u93 Z1484 93),(R (R (R Z5283 u62 62) u102 102) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),(R (R Z7156 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z718 u77 77) u80 80),(R (R Z4704 u62 62) u126 126),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R Z1552 u126 126),Z5438,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2492 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3699,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4844,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u103 Z1809 103),Z5587,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2649 u60 60),(R (R Z7475 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z3885,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1193,(R (R (R Z5027 u62 62) u102 102) u126 126),Z1193,Z1193⟩,⟨(R u103 Z2026 103),(R (R Z5772 u62 62) u126 126),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2847,(R (R Z7749 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z504,Z4322,Z504,Z504⟩,⟨Z1351,Z5173,Z1351,Z1351⟩,⟨Z2215,(R (R Z6944 u16 16) u80 80),Z2215,Z2215⟩,(R u124 Z3033 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z776 u77 77),Z4754,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1591 93),Z5460,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,(R (R Z4892 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1848,Z5632,Z1848,Z1848⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z7551 u44 44) u108 108),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4034,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1217,(R (R Z5071 u62 62) u126 126),Z1217,Z1217⟩,⟨(R u103 Z2062 103),(R (R Z5864 u62 62) u126 126),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2871,Z7808,Z2871,Z2871⟩⟩,⟨⟨Z530,(R (R Z4413 u62 62) u126 126),Z530,Z530⟩,⟨Z1375,Z5223,Z1375,Z1375⟩,⟨(R u45 Z2306 45),Z7060,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u63 (R Z3232 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z920 84),(R Z4775 u102 102),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5511,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z284,Z3799,Z284,Z284⟩,⟨Z1135,Z4954,Z1135,Z1135⟩,⟨(R Z1894 u39 39),(R Z5673 u102 102),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2755 u62 62),(R (R Z7617 u44 44) u108 108),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4088 u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1241,Z5108,Z1241,Z1241⟩,⟨(R u109 Z2121 109),Z6796,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2889⟩,⟨⟨Z554,(R (R Z4507 u62 62) u126 126),Z554,Z554⟩,⟨(R u28 Z1419 28),(R (R Z5256 u62 62) u126 126),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u109 Z2356 109),(R (R Z7111 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z969 84),Z4816,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1758,Z5537,Z1758,Z1758⟩,⟨(R u49 Z2587 49),(R (R Z7452 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z314,Z3845,Z314,Z314⟩,⟨Z1160,(R Z4993 u102 102),Z1160,Z1160⟩,⟨Z1950,(R Z5721 u102 102),Z1950,Z1950⟩,⟨(R Z2810 u39 39),(R (R Z7668 u44 44) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z477,Z4200,Z477,Z477⟩,⟨(R u93 Z1292 93),(R Z5139 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,(R (R Z6886 u16 16) u80 80),Z2180,Z2180⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4596 u102 102),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1490 93),Z5299,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R (R Z7190 u16 16) u80 80),Z2435,Z2435⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z722 u77 77),(R (R Z4716 u62 62) u126 126),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1556 29),Z5444,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2500 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3715,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4852,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1821,(R Z5599 u102 102),Z1821,Z1821⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z7482 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z353,Z3974,Z353,Z353⟩,⟨Z1198,Z5047,Z1198,Z1198⟩,⟨Z2030,(R Z5796 u102 102),Z2030,Z2030⟩,⟨Z2853,(R (R Z7753 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z508,Z4354,Z508,Z508⟩,⟨(R Z1355 u92 92),(R (R Z5181 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2232,Z6977,Z2232,Z2232⟩,(R u124 Z3079 124)⟩⟩,⟨⟨⟨Z61,Z3527,Z61,Z61⟩,⟨(R u49 (R u1 Z849 1) 49),Z4758,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u28 Z1624 28),(R Z5474 u102 102),(R u28 Z1624 28),(R u28 Z1624 28)⟩,⟨(R u113 Z2519 113),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z255,Z3761,Z255,Z255⟩,⟨Z1108,Z4906,Z1108,Z1108⟩,⟨Z1856,Z5643,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z7577,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,(R (R Z4043 u62 62) u126 126),Z380,Z380⟩,⟨Z1229,Z5091,Z1229,Z1229⟩,⟨(R u103 Z2066 103),(R (R Z6749 u16 16) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2876,(R (R Z7824 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨Z537,Z4422,Z537,Z537⟩,⟨Z1402,Z5231,Z1402,Z1402⟩,⟨(R u109 Z2315 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3587,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z924 84),Z4799,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5517,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z294,Z3813,Z294,Z294⟩,⟨Z1140,Z4961,Z1140,Z1140⟩,⟨Z1925,(R (R Z5691 u62 62) u126 126),Z1925,Z1925⟩,⟨(R (R Z2781 u102 102) u126 126),Z7646,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4116 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1245 84),Z5116,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2136,Z6820,Z2136,Z2136⟩,(R u49 Z2895 49)⟩,⟨⟨Z558,Z4540,Z558,Z558⟩,⟨(R (R u28 (R Z1439 u20 20) 28) u60 60),Z5264,(R (R u28 (R Z1439 u20 20) 28) u60 60),(R (R u28 (R Z1439 u20 20) 28) u60 60)⟩,⟨(R u45 Z2383 45),(R (R Z7130 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3323⟩⟩,⟨⟨⟨Z146,Z3649,Z146,Z146⟩,⟨Z980,Z4822,Z980,Z980⟩,⟨Z1762,Z5547,Z1762,Z1762⟩,⟨(R u113 Z2602 113),(R (R Z7460 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z329,Z3854,Z329,Z329⟩,⟨Z1171,Z5002,Z1171,Z1171⟩,⟨(R u103 Z2008 103),Z5734,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2820,(R (R Z7672 u44 44) u108 108),Z2820,Z2820⟩⟩,⟨⟨Z489,Z4207,Z489,Z489⟩,⟨Z1307,Z5144,Z1307,Z1307⟩,⟨(R Z2184 u108 108),(R (R Z6925 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z4614 u62 62) u102 102) u126 126),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1501 29),(R (R Z5308 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2459 u16 16),(R (R Z7197 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z692 u13 13) u16 16),(R (R Z4668 u62 62) u126 126),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),Z5425,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u108 108),(R (R Z7250 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z172,Z3656,Z172,Z172⟩,⟨(R u84 Z1021 84),(R Z4829 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1787 u39 39),(R (R (R Z5557 u62 62) u102 102) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),(R (R Z7467 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨Z1178,(R (R Z5010 u62 62) u126 126),Z1178,Z1178⟩,⟨(R u103 Z2016 103),(R (R Z5745 u62 62) u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2840,Z7684,Z2840,Z2840⟩⟩,⟨⟨Z497,Z4227,Z497,Z497⟩,⟨(R u28 Z1321 28),(R (R Z5155 u62 62) u126 126),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2189,(R (R Z6937 u16 16) u80 80),Z2189,Z2189⟩,(R u63 Z3012 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4739,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),Z5450,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),(R (R Z7336 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3724,Z194,Z194⟩,⟨Z1065,Z4864,Z1065,Z1065⟩,⟨Z1830,(R (R Z5606 u62 62) u126 126),Z1830,Z1830⟩,⟨(R u124 Z2662 124),Z7522,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z360,Z3994,Z360,Z360⟩,⟨Z1204,Z5060,Z1204,Z1204⟩,⟨Z2045,(R (R (R Z5809 u62 62) u102 102) u126 126),Z2045,Z2045⟩,⟨Z2862,(R (R Z7797 u44 44) u108 108),Z2862,Z2862⟩⟩,⟨⟨Z513,(R (R Z4364 u62 62) u126 126),Z513,Z513⟩,⟨Z1360,Z5210,Z1360,Z1360⟩,⟨(R Z2239 u108 108),Z7012,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3534,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4766 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5489,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2525 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z264,Z3767,Z264,Z264⟩,⟨Z1118,(R (R Z4919 u62 62) u126 126),Z1118,Z1118⟩,⟨Z1867,Z5656,Z1867,Z1867⟩,⟨(R u113 Z2714 113),Z7608,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z391,Z4065,Z391,Z391⟩,⟨(R u84 Z1234 84),Z5098,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2082 u102 102),(R (R Z6783 u16 16) u80 80),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2882,Z7833,Z2882,Z2882⟩⟩,⟨⟨Z544,(R (R Z4463 u62 62) u126 126),Z544,Z544⟩,⟨(R Z1408 u92 92),Z5243,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2329,(R (R Z7081 u16 16) u80 80),Z2329,Z2329⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,(R Z4804 u102 102),Z934,Z934⟩,⟨Z1729,Z5526,Z1729,Z1729⟩,⟨(R u113 Z2558 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3825,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1146,Z4974,Z1146,Z1146⟩,⟨Z1937,(R (R Z5703 u62 62) u126 126),Z1937,Z1937⟩,⟨(R (R Z2786 u102 102) u126 126),Z7654,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z455 u77 77),Z4143,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1255 29),Z5123,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2160 u44 44),(R (R Z6849 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u113 Z2928 113)⟩,⟨⟨Z563,(R Z4556 u102 102),Z563,Z563⟩,⟨(R u29 Z1474 29),(R Z5278 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7153 u44 44) u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z696 u13 13),(R (R Z4701 u62 62) u126 126),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1531 93),Z5431,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7275 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z176,Z3674,Z176,Z176⟩,⟨(R u84 Z1028 84),Z4839,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 Z1798 103),Z5577,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2617 113),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3882,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1186,(R (R Z5019 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2023 103),(R Z5757 u102 102),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2844,Z7744,Z2844,Z2844⟩⟩,⟨⟨Z501,(R (R Z4248 u62 62) u126 126),Z501,Z501⟩,⟨Z1342,(R Z5161 u102 102),Z1342,Z1342⟩,⟨(R Z2211 u44 44),(R (R Z6941 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R Z4749 u62 62) u126 126),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),Z5457,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R (R Z7363 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3738,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R Z4872 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1840 u44 44),(R Z5618 u102 102),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u124 Z2668 124),(R (R Z7548 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z369,(R Z4013 u102 102),Z369,Z369⟩,⟨Z1211,(R Z5064 u102 102),Z1211,Z1211⟩,⟨Z2049,(R (R Z5848 u62 62) u126 126),Z2049,Z2049⟩,⟨Z2867,(R (R Z7802 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨Z522,Z4378,Z522,Z522⟩,⟨(R u28 Z1368 28),Z5215,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u45 Z2298 45),Z7030,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z905 u20 20),Z4772,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1659,Z5499,Z1659,Z1659⟩,⟨(R u49 Z2530 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z275,Z3793,Z275,Z275⟩,⟨Z1124,Z4932,Z1124,Z1124⟩,⟨Z1871,(R (R Z5661 u62 62) u126 126),Z1871,Z1871⟩,⟨Z2734,(R (R Z7614 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R Z400 u80 80),Z4075,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1238 84),Z5104,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2110 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2886⟩,⟨⟨Z548,Z4487,Z548,Z548⟩,⟨Z1412,(R Z5249 u102 102),Z1412,Z1412⟩,⟨(R u45 Z2334 45),Z7106,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z960 u20 20),(R (R Z4811 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1752,(R Z5533 u102 102),Z1752,Z1752⟩,⟨(R u49 Z2578 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z305,Z3829,Z305,Z305⟩,⟨Z1154,Z4986,Z1154,Z1154⟩,⟨Z1946,(R (R Z5715 u62 62) u126 126),Z1946,Z1946⟩,⟨(R u63 Z2796 63),Z7663,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z472,(R (R Z4182 u62 62) u126 126),Z472,Z472⟩,⟨(R u93 Z1281 93),Z5131,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R (R Z6865 u44 44) u108 108),Z2171,Z2171⟩,Z2946⟩,⟨⟨(R u28 Z568 28),(R (R Z4583 u62 62) u126 126),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u93 Z1485 93),Z5294,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7157 u44 44) u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z719 u77 77) u80 80),(R (R Z4713 u62 62) u126 126),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1553,Z5439,Z1553,Z1553⟩,⟨(R u49 Z2493 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3707,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R Z4847 u62 62) u126 126),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1815,Z5593,Z1815,Z1815⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7476 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3886,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1195,(R (R Z5040 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u103 Z2027 103),(R (R Z5777 u62 62) u126 126),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2849,(R (R Z7750 u44 44) u108 108),Z2849,Z2849⟩⟩,⟨⟨Z505,Z4325,Z505,Z505⟩,⟨Z1352,Z5174,Z1352,Z1352⟩,⟨Z2229,(R (R Z6945 u16 16) u80 80),Z2229,Z2229⟩,(R u124 Z3034 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z830,Z4755,Z830,Z830⟩,⟨(R u93 Z1593 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z4894,Z1095,Z1095⟩,⟨Z1850,(R (R Z5636 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u84 Z2673 84),Z7570,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z377 u16 16),Z4036,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1221,Z5088,Z1221,Z1221⟩,⟨(R u103 Z2063 103),(R (R Z6716 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2872,(R (R Z7818 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨Z531,(R (R Z4414 u62 62) u126 126),Z531,Z531⟩,⟨Z1376,Z5224,Z1376,Z1376⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7061 u44 44) u108 108),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,(R u63 (R Z3233 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3581,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z921 84),Z4777,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5512 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,Z3800,Z285,Z285⟩,⟨Z1136,Z4955,Z1136,Z1136⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5678 u62 62) u102 102) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2756 u62 62),Z7643,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z405 u80 80),Z4094,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1242,Z5109,Z1242,Z1242⟩,⟨(R u109 Z2122 109),Z6801,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2890⟩,⟨⟨Z555,(R (R Z4508 u62 62) u126 126),Z555,Z555⟩,⟨(R u28 Z1425 28),(R Z5259 u102 102),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u109 Z2359 109),Z7112,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z970 84),(R Z4817 u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1759 u102 102),Z5538,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2588 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3847,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1167,Z4997,Z1167,Z1167⟩,⟨(R u103 Z2004 103),(R (R (R Z5723 u62 62) u102 102) u126 126),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2816 103),(R (R Z7669 u44 44) u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z478,Z4202,Z478,Z478⟩,⟨(R u93 Z1293 93),Z5141,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2181,(R (R Z6902 u16 16) u80 80),Z2181,Z2181⟩,(R u124 Z2975 124)⟩,⟨⟨Z593,(R Z4600 u102 102),Z593,Z593⟩,⟨(R u93 Z1493 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2456 u44 44),(R (R Z7194 u16 16) u80 80),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z724,Z4733,Z724,Z724⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5445 u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2502 49),(R (R Z7313 u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z185,Z3716,Z185,Z185⟩,⟨(R (R u84 Z1041 84) u92 92),Z4854,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1822,Z5601,Z1822,Z1822⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z7485 u16 16) u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z354,Z3979,Z354,Z354⟩,⟨Z1199,(R (R Z5049 u62 62) u126 126),Z1199,Z1199⟩,⟨Z2041,(R Z5797 u102 102),Z2041,Z2041⟩,⟨Z2855,(R (R Z7769 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z509,Z4356,Z509,Z509⟩,⟨(R Z1356 u92 92),(R (R Z5185 u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2235,Z6993,Z2235,Z2235⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4759 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1630 u16 16),(R Z5476 u102 102),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2521 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z256,Z3762,Z256,Z256⟩,⟨Z1111,Z4907,Z1111,Z1111⟩,⟨Z1857,(R (R Z5645 u62 62) u126 126),Z1857,Z1857⟩,⟨(R u49 Z2693 49),Z7588,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z382,(R (R Z4044 u62 62) u126 126),Z382,Z382⟩,⟨Z1230,Z5092,Z1230,Z1230⟩,⟨Z2073,(R (R Z6757 u44 44) u108 108),Z2073,Z2073⟩,⟨Z2877,(R (R Z7826 u44 44) u108 108),Z2877,Z2877⟩⟩,⟨⟨Z539,Z4426,Z539,Z539⟩,⟨Z1403,(R (R Z5233 u62 62) u126 126),Z1403,Z1403⟩,⟨(R u109 Z2318 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z926,Z4800,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5519 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3818,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1142,Z4962,Z1142,Z1142⟩,⟨Z1928,Z5693,Z1928,Z1928⟩,⟨(R Z2782 u126 126),Z7647,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4123,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1246 84),Z5117,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2156,(R (R Z6822 u44 44) u108 108),Z2156,Z2156⟩,(R u49 Z2907 49)⟩,⟨⟨Z559,(R (R Z4545 u62 62) u126 126),Z559,Z559⟩,⟨(R u29 Z1468 29),(R (R Z5266 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7138 u44 44) u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3325⟩⟩,⟨⟨⟨Z154,Z3651,Z154,Z154⟩,⟨Z988,(R (R Z4824 u62 62) u126 126),Z988,Z988⟩,⟨(R Z1763 u102 102),(R (R Z5549 u62 62) u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2603 113),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3855,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1172,(R Z5003 u102 102),Z1172,Z1172⟩,⟨(R u103 Z2009 103),(R (R Z5736 u62 62) u126 126),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2823 103),Z7673,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z491,Z4210,Z491,Z491⟩,⟨(R u28 Z1309 28),(R (R Z5146 u62 62) u126 126),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R Z2185 u108 108),(R (R Z6932 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z2988 124)⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R (R Z4615 u62 62) u102 102) u126 126),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1502 29),Z5418,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7198 u16 16) u80 80),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3427,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z693 u13 13) u16 16),(R (R Z4686 u62 62) u126 126),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),Z5426,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7265 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z173 84),Z3668,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1022 84),Z4831,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1788 u39 39),Z5568,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3875,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1181,(R Z5012 u102 102),Z1181,Z1181⟩,⟨(R u103 Z2019 103),(R (R Z5748 u62 62) u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2841,(R (R Z7734 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z498,Z4236,Z498,Z498⟩,⟨(R u28 Z1322 28),(R Z5158 u102 102),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2205,(R (R Z6938 u16 16) u80 80),Z2205,Z2205⟩,(R u63 Z3016 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z750 u13 13),Z4740,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5452 u62 62) u126 126),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2509 113),Z7341,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R (R Z4866 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R Z5608 u102 102),Z1831,Z1831⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7524 u44 44) u108 108),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z363,Z3996,Z363,Z363⟩,⟨Z1205,Z5061,Z1205,Z1205⟩,⟨Z2046,(R (R (R Z5812 u62 62) u102 102) u126 126),Z2046,Z2046⟩,⟨Z2864,(R (R Z7798 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z517,Z4370,Z517,Z517⟩,⟨(R u28 Z1362 28),Z5211,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R Z2240 u108 108),Z7014,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,Z4769,Z883,Z883⟩,⟨(R Z1656 u80 80),Z5490,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z266,Z3771,Z266,Z266⟩,⟨Z1119,Z4922,Z1119,Z1119⟩,⟨(R Z1868 u108 108),Z5657,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2719 113),Z7611,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,Z4070,Z392,Z392⟩,⟨Z1235,(R (R Z5100 u62 62) u126 126),Z1235,Z1235⟩,⟨Z2083,(R (R Z6784 u16 16) u80 80),Z2083,Z2083⟩,Z2883⟩,⟨⟨Z545,Z4470,Z545,Z545⟩,⟨(R Z1409 u92 92),(R (R Z5245 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2330 45),(R (R Z7088 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3290 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,Z4806,Z936,Z936⟩,⟨Z1730,Z5527,Z1730,Z1730⟩,⟨Z2574,(R (R Z7445 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z300,Z3826,Z300,Z300⟩,⟨Z1147,(R (R Z4977 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1940,(R Z5708 u102 102),Z1940,Z1940⟩,⟨Z2787,Z7659,Z2787,Z2787⟩⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,⟨(R u29 Z1266 29),(R (R Z5125 u62 62) u126 126),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2161,(R (R Z6856 u44 44) u108 108),Z2161,Z2161⟩,(R u113 Z2934 113)⟩,⟨⟨Z564,Z4563,Z564,Z564⟩,⟨(R u29 Z1477 29),(R Z5280 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R (R Z7154 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z714,(R (R Z4702 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1532 93),Z5432,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7294 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z177 84),Z3675,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1031 84),(R Z4840 u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1800,(R (R Z5579 u62 62) u126 126),Z1800,Z1800⟩,⟨Z2626,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u103 Z342 103),Z3883,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1190,(R Z5022 u102 102),Z1190,Z1190⟩,⟨(R u103 Z2024 103),(R (R (R Z5759 u62 62) u102 102) u126 126),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2845,Z7746,Z2845,Z2845⟩⟩,⟨⟨Z502,Z4314,Z502,Z502⟩,⟨Z1343,(R (R (R Z5163 u62 62) u102 102) u126 126),Z1343,Z1343⟩,⟨(R Z2212 u44 44),(R (R Z6942 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3028 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z773 u77 77) u80 80),Z4751,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),Z5458,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4874 u62 62) u102 102) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1841,(R Z5621 u102 102),Z1841,Z1841⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7549 u44 44) u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z372,(R Z4016 u102 102),Z372,Z372⟩,⟨Z1215,Z5066,Z1215,Z1215⟩,⟨Z2050,(R (R Z5855 u62 62) u126 126),Z2050,Z2050⟩,⟨Z2868,Z7803,Z2868,Z2868⟩⟩,⟨⟨Z524,Z4380,Z524,Z524⟩,⟨(R u28 Z1369 28),Z5218,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2299 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u63 Z3216 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z906 u20 20),Z4773,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5501 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3794,Z276,Z276⟩,⟨Z1128,(R (R Z4935 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u45 Z1879 45),(R Z5663 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2746,(R (R Z7615 u44 44) u108 108),Z2746,Z2746⟩⟩,⟨⟨(R Z401 u80 80),Z4077,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u84 Z1239 84),Z5105,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2115 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2887⟩,⟨⟨Z550,(R (R Z4505 u62 62) u126 126),Z550,Z550⟩,⟨(R u28 Z1414 28),Z5253,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2336 45),Z7109,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z967 84),Z4814,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1753,Z5535,Z1753,Z1753⟩,⟨(R u49 Z2579 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z306,Z3830,Z306,Z306⟩,⟨Z1155,(R (R Z4989 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1947,(R Z5719 u102 102),Z1947,Z1947⟩,⟨(R u63 Z2802 63),Z7666,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z475,(R (R Z4183 u62 62) u126 126),Z475,Z475⟩,⟨(R u93 Z1286 93),Z5133,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2172,(R (R Z6868 u44 44) u108 108),Z2172,Z2172⟩,Z2956⟩,⟨⟨(R u28 Z573 28),(R (R Z4584 u62 62) u126 126),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u93 Z1486 93),(R (R Z5296 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z720 u77 77) u80 80),(R (R Z4714 u62 62) u126 126),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z182,Z3708,Z182,Z182⟩,⟨(R u84 Z1038 84),Z4849,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1818,(R (R Z5596 u62 62) u126 126),Z1818,Z1818⟩,⟨(R Z2651 u20 20),(R (R Z7478 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u103 Z346 103),Z3892,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1196,Z5042,Z1196,Z1196⟩,⟨(R u103 Z2028 103),(R (R Z5781 u62 62) u126 126),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2850,(R (R Z7751 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z506,Z4326,Z506,Z506⟩,⟨Z1353,(R (R Z5176 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2230,Z6972,Z2230,Z2230⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4756,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u127 127),(R Z5464 u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2517 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3759,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1098,(R (R Z4896 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1851,Z5638,Z1851,Z1851⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7571 u44 44) u108 108),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4041 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1224 u20 20),Z5089,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2064 103),(R (R Z6724 u44 44) u108 108),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2874,(R (R Z7821 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨Z535,(R (R Z4415 u62 62) u126 126),Z535,Z535⟩,⟨Z1386,(R Z5226 u102 102),Z1386,Z1386⟩,⟨(R u109 Z2313 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3582,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z922 84),Z4780,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5515,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z287,Z3803,Z287,Z287⟩,⟨Z1138,(R Z4957 u102 102),Z1138,Z1138⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5687,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2764,Z7644,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4114 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1243,Z5111,Z1243,Z1243⟩,⟨(R u109 Z2128 109),Z6813,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2891⟩,⟨⟨Z556,Z4535,Z556,Z556⟩,⟨(R (R u28 (R Z1437 u20 20) 28) u60 60),Z5262,(R (R u28 (R Z1437 u20 20) 28) u60 60),(R (R u28 (R Z1437 u20 20) 28) u60 60)⟩,⟨(R u109 Z2362 109),Z7113,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3320⟩⟩,⟨⟨⟨Z139,Z3642,Z139,Z139⟩,⟨(R u84 Z971 84),Z4819,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1760 u102 102),(R (R Z5540 u62 62) u126 126),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2590 49),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3850,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1169,Z4998,Z1169,Z1169⟩,⟨(R u103 Z2006 103),Z5732,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2817,(R (R Z7670 u44 44) u108 108),Z2817,Z2817⟩⟩,⟨⟨Z486,Z4203,Z486,Z486⟩,⟨(R u93 Z1299 93),Z5142,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,Z6912,Z2182,Z2182⟩,(R u124 Z2976 124)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4608 u102 102),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5303,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4734,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),Z5447,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z7320,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3718,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1042,Z4855,Z1042,Z1042⟩,⟨Z1824,Z5602,Z1824,Z1824⟩,⟨(R u124 Z2659 124),(R (R Z7487 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z356,Z3984,Z356,Z356⟩,⟨Z1200,(R (R Z5052 u62 62) u126 126),Z1200,Z1200⟩,⟨Z2042,(R Z5798 u102 102),Z2042,Z2042⟩,⟨Z2856,(R (R Z7776 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨Z510,(R (R Z4361 u62 62) u126 126),Z510,Z510⟩,⟨(R Z1357 u92 92),(R (R Z5188 u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2236 u108 108),(R (R Z6994 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3083 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4761,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1641,(R Z5477 u102 102),Z1641,Z1641⟩,⟨Z2522,(R (R Z7408 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z261,Z3763,Z261,Z261⟩,⟨Z1114,Z4910,Z1114,Z1114⟩,⟨Z1860,(R (R Z5648 u62 62) u126 126),Z1860,Z1860⟩,⟨(R Z2705 u61 61),Z7589,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z383,Z4050,Z383,Z383⟩,⟨Z1231,(R Z5093 u102 102),Z1231,Z1231⟩,⟨Z2074,(R (R Z6772 u44 44) u108 108),Z2074,Z2074⟩,⟨Z2878,(R (R Z7828 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z541,Z4431,Z541,Z541⟩,⟨Z1404,Z5235,Z1404,Z1404⟩,⟨(R u109 Z2319 109),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z927,Z4801,Z927,Z927⟩,⟨Z1712,Z5521,Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R (R Z7431 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3820,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1143,(R (R Z4964 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1931,Z5694,Z1931,Z1931⟩,⟨(R Z2783 u102 102),Z7648,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1247,(R Z5118 u102 102),Z1247,Z1247⟩,⟨(R Z2157 u44 44),Z6823,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u49 Z2908 49)⟩,⟨⟨Z560,(R (R Z4546 u62 62) u126 126),Z560,Z560⟩,⟨(R u29 Z1469 29),(R Z5268 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),(R (R Z7145 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3327⟩⟩,⟨⟨⟨Z159,Z3652,Z159,Z159⟩,⟨(R u84 Z1016 84),Z4826,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1765,(R Z5552 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z3857,Z331,Z331⟩,⟨Z1173,Z5005,Z1173,Z1173⟩,⟨(R u103 Z2010 103),Z5739,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2829 103),Z7674,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z492,Z4211,Z492,Z492⟩,⟨(R u28 Z1310 28),(R Z5148 u102 102),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R Z2186 u108 108),(R (R Z6933 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z2997 u126 126)⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z4616 u62 62) u102 102) u126 126),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1503 29),Z5420,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z7199 u16 16) u80 80),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3430,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z694 u13 13) u16 16),(R (R Z4687 u62 62) u126 126),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),Z5427,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7272 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z174,Z3671,Z174,Z174⟩,⟨(R u84 Z1025 84),(R (R Z4836 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1796 103),(R (R Z5570 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3880,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1183,Z5014,Z1183,Z1183⟩,⟨(R u103 Z2021 103),(R Z5754 u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2842,Z7739,Z2842,Z2842⟩⟩,⟨⟨Z499,(R (R Z4246 u62 62) u126 126),Z499,Z499⟩,⟨(R u28 Z1323 28),(R Z5159 u102 102),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2209,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z2209,Z2209⟩,(R u63 Z3017 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z767,(R Z4742 u102 102),Z767,Z767⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5454,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2510 113),Z7342,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3735,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1076 93),(R Z4869 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5610,Z1834,Z1834⟩,⟨(R u124 Z2665 124),(R (R Z7546 u44 44) u108 108),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z365,Z4006,Z365,Z365⟩,⟨Z1209,Z5062,Z1209,Z1209⟩,⟨Z2047,(R (R Z5841 u62 62) u126 126),Z2047,Z2047⟩,⟨Z2865,(R (R Z7800 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨Z518,Z4376,Z518,Z518⟩,⟨(R u28 Z1363 28),Z5212,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨Z2241,Z7015,Z2241,Z2241⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z903,Z4770,Z903,Z903⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z5492 u62 62) u126 126),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2528 49),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,Z3773,Z267,Z267⟩,⟨Z1120,Z4923,Z1120,Z1120⟩,⟨(R Z1869 u108 108),Z5658,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,Z4071,Z395,Z395⟩,⟨Z1236,Z5102,Z1236,Z1236⟩,⟨(R u45 Z2084 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2884⟩,⟨⟨Z546,Z4471,Z546,Z546⟩,⟨(R Z1410 u92 92),Z5247,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2331 45),Z7099,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z958 u20 20),Z4808,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1731,Z5528,Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z302,Z3827,Z302,Z302⟩,⟨Z1148,Z4980,Z1148,Z1148⟩,⟨Z1943,Z5710,Z1943,Z1943⟩,⟨(R u63 Z2789 63),Z7661,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z466,Z4152,Z466,Z466⟩,⟨(R u29 Z1267 29),Z5127,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2162 u44 44),(R (R Z6863 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u113 Z2939 113)⟩,⟨⟨Z565,Z4576,Z565,Z565⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5281 u102 102),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7155 u44 44) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z715,(R (R Z4703 u62 62) u126 126),Z715,Z715⟩,⟨(R u93 Z1534 93),(R Z5434 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z178,Z3679,Z178,Z178⟩,⟨(R u84 Z1034 84),Z4842,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u103 Z1808 103),(R (R Z5582 u62 62) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z343,Z3884,Z343,Z343⟩,⟨Z1191,(R Z5023 u102 102),Z1191,Z1191⟩,⟨(R u103 Z2025 103),Z5770,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2846,(R (R Z7748 u44 44) u108 108),Z2846,Z2846⟩⟩,⟨⟨Z503,Z4318,Z503,Z503⟩,⟨Z1350,Z5172,Z1350,Z1350⟩,⟨(R Z2214 u44 44),(R (R Z6943 u16 16) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u124 Z3029 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z774 u77 77) u80 80),Z4753,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z5459,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R (R Z7380 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),(R (R Z4887 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1847,(R (R (R Z5623 u62 62) u102 102) u126 126),Z1847,Z1847⟩,⟨(R u124 Z2671 124),(R (R Z7550 u44 44) u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z374 u16 16),Z4023,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1216,Z5069,Z1216,Z1216⟩,⟨(R u103 Z2061 103),(R (R Z5858 u62 62) u126 126),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2870,Z7804,Z2870,Z2870⟩⟩,⟨⟨Z525,Z4406,Z525,Z525⟩,⟨(R u28 Z1370 28),(R (R Z5220 u62 62) u126 126),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u45 Z2303 45),Z7056,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u63 Z3219 63)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z907 u20 20),Z4774,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5504 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z7424 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,Z3797,Z281,Z281⟩,⟨Z1133,Z4953,Z1133,Z1133⟩,⟨(R u45 Z1880 45),(R (R Z5670 u62 62) u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2750,(R (R Z7616 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨Z402,Z4078,Z402,Z402⟩,⟨(R u84 Z1240 84),(R Z5106 u102 102),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2116 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2888⟩,⟨⟨Z551,(R (R Z4506 u62 62) u126 126),Z551,Z551⟩,⟨(R u28 Z1416 28),Z5254,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u45 Z2338 45),Z7110,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z968 84),Z4815,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1754,Z5536,Z1754,Z1754⟩,⟨(R u49 Z2586 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z308,Z3843,Z308,Z308⟩,⟨Z1158,Z4991,Z1158,Z1158⟩,⟨Z1948,(R Z5720 u102 102),Z1948,Z1948⟩,⟨(R u63 Z2805 63),(R (R Z7667 u44 44) u108 108),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z476,(R (R Z4184 u62 62) u126 126),Z476,Z476⟩,⟨(R u93 Z1287 93),(R (R Z5136 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,Z6875,Z2179,Z2179⟩,Z2966⟩,⟨⟨(R u28 Z579 28),(R Z4595 u102 102),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u93 Z1489 93),Z5298,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7189 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R Z4715 u62 62) u126 126),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),Z5443,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2499 49),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3710,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z4850 u102 102),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1819,Z5598,Z1819,Z1819⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7481 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z347,(R (R Z3967 u62 62) u126 126),Z347,Z347⟩,⟨Z1197,(R (R Z5045 u62 62) u126 126),Z1197,Z1197⟩,⟨(R u103 Z2029 103),(R (R Z5784 u62 62) u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2852,(R (R Z7752 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z507,Z4332,Z507,Z507⟩,⟨(R Z1354 u92 92),Z5179,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2231,Z6974,Z2231,Z2231⟩,(R Z3051 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4757,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R (R Z5471 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,⟨Z1107,(R (R Z4899 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1854,(R (R Z5641 u62 62) u126 126),Z1854,Z1854⟩,⟨Z2681,Z7576,Z2681,Z2681⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4042 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u84 Z1228 84),Z5090,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2065 103),(R (R Z6733 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2875,(R (R Z7823 u44 44) u108 108),Z2875,Z2875⟩⟩,⟨⟨Z536,(R (R Z4416 u62 62) u126 126),Z536,Z536⟩,⟨Z1401,Z5230,Z1401,Z1401⟩,⟨(R u109 Z2314 109),(R (R Z7070 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z923 84),(R (R Z4782 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5516,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z290,Z3811,Z290,Z290⟩,⟨Z1139,Z4959,Z1139,Z1139⟩,⟨(R u109 Z1917 109),Z5689,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2773,(R (R Z7645 u44 44) u108 108),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4115 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1244 84),(R (R Z5113 u62 62) u126 126),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2133,Z6819,Z2133,Z2133⟩,Z2892⟩,⟨⟨Z557,Z4538,Z557,Z557⟩,⟨(R (R u28 (R Z1438 u20 20) 28) u60 60),Z5263,(R (R u28 (R Z1438 u20 20) 28) u60 60),(R (R u28 (R Z1438 u20 20) 28) u60 60)⟩,⟨(R (R Z2381 u102 102) u126 126),Z7117,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3321⟩⟩,⟨⟨⟨Z141,Z3647,Z141,Z141⟩,⟨Z979,Z4821,Z979,Z979⟩,⟨(R Z1761 u102 102),Z5544,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2591 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z328,Z3852,Z328,Z328⟩,⟨Z1170,(R (R Z5000 u62 62) u126 126),Z1170,Z1170⟩,⟨(R u103 Z2007 103),Z5733,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2819 103),(R (R Z7671 u44 44) u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z488,Z4206,Z488,Z488⟩,⟨Z1304,Z5143,Z1304,Z1304⟩,⟨(R Z2183 u108 108),Z6920,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4613 u62 62) u102 102) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1500,(R (R Z5305 u62 62) u126 126),Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7196 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4736,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z5448,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),(R (R Z7325 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3719,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 Z1044 29),(R (R Z4857 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z5603,Z1825,Z1825⟩,⟨Z2660,(R (R Z7494 u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨Z357,Z3990,Z357,Z357⟩,⟨Z1201,Z5058,Z1201,Z1201⟩,⟨Z2043,(R (R (R Z5800 u62 62) u102 102) u126 126),Z2043,Z2043⟩,⟨Z2858,(R (R Z7777 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z511,(R (R Z4362 u62 62) u126 126),Z511,Z511⟩,⟨Z1358,Z5208,Z1358,Z1358⟩,⟨(R Z2237 u108 108),Z6996,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3089 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4763,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z5479 u62 62) u102 102) u126 126),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2523 49),(R (R Z7410 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z262,Z3764,Z262,Z262⟩,⟨Z1116,Z4911,Z1116,Z1116⟩,⟨(R Z1865 u108 108),Z5653,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z7590 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,Z4051,Z386,Z386⟩,⟨(R u84 Z1232 84),Z5095,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2075,Z6778,Z2075,Z2075⟩,⟨Z2880,(R (R Z7829 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨Z542,Z4442,Z542,Z542⟩,⟨Z1406,(R Z5238 u102 102),Z1406,Z1406⟩,⟨(R u109 Z2322 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z928,Z4802,Z928,Z928⟩,⟨Z1723,(R Z5523 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R (R Z7432 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3823,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1144,Z4969,Z1144,Z1144⟩,⟨Z1934,(R (R Z5696 u62 62) u126 126),Z1934,Z1934⟩,⟨(R (R Z2784 u102 102) u126 126),Z7651,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4130,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1251,Z5120,Z1251,Z1251⟩,⟨(R Z2158 u44 44),Z6840,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u113 Z2921 113)⟩,⟨⟨Z561,(R (R Z4547 u62 62) u126 126),Z561,Z561⟩,⟨(R u29 Z1470 29),Z5273,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7148,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3328⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3653,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1018 84),Z4827,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1773,(R Z5554 u102 102),Z1773,Z1773⟩,⟨(R u113 Z2605 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z332,Z3861,Z332,Z332⟩,⟨Z1174,Z5007,Z1174,Z1174⟩,⟨(R u103 Z2012 103),(R (R Z5741 u62 62) u126 126),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2832 103),Z7678,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z495,Z4216,Z495,Z495⟩,⟨(R u28 Z1311 28),Z5150,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2187,(R (R Z6934 u16 16) u80 80),Z2187,Z2187⟩,Z2999⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z4666 u62 62) u126 126),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1505 29),(R Z5422 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,(R (R Z7201 u16 16) u80 80),Z2469,Z2469⟩,Z3399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43313 ok43313)
