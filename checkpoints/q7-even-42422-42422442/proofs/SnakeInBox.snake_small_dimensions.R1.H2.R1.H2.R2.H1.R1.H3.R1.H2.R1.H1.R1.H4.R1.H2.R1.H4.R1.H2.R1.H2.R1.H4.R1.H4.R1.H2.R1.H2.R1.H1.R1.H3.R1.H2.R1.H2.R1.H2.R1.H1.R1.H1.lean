import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 8590655515) (lf 57349)) (node (lf 56628540203047) (lf 1144026468625399884) (lf 8707745999584586399782) (lf 56628540203047)) (node (lf 12027736542807803314182) (lf 1144052852273938460) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 7896161332227578953792) (lf 15638241445) (lf 15638241445))) (node (node (lf 1122313) (lf 3211609) (lf 8560172030501967134728) (lf 1122313)) (node (lf 1071961176664260774) (lf 6715326495137909162008) (lf 9002893914660080746552) (lf 1071961176664260774)) (node (lf 100344827939109294114897932) (lf 7895990184446622285868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091565) (lf 139653010145376) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801155093) (lf 810731500307120152) (lf 6789140490831622602772) (lf 46732801155093)) (node (lf 135802102669463) (lf 8855337958876459368472) (lf 1062977063999078504) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 8265006131814288850990) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329300565) (lf 10403086356) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 84122774184073) (lf 918828892922937388) (lf 1044917583902081046) (lf 84122774184073)) (node (lf 12953559221) (lf 1080959575597105180) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 8855401024664405458996) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054572732) (lf 13154607172) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597579) (lf 3506485) (lf 6051198663690790535176) (lf 1597579)) (node (lf 7046897701) (lf 17046683715) (lf 12348751928) (lf 7046897701)) (node (lf 44535120453641) (lf 7822230222052832739358) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 8265060189303468556360) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3178857) (lf 74775381344264) (lf 13624270987)) (node (lf 31339638579221) (lf 7895981166252251250712) (lf 9076870042139403075640) (lf 31339638579221)) (node (lf 62128917192777) (lf 7527136367765052981292) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 9298240000213807661152) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 1008895936929988632) (lf 108861583835156) (lf 1237015)) (node (lf 3825655833) (lf 8265096191712208519192) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603593) (lf 131953073193006) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443416757) (lf 10403102742) (lf 16443416757) (lf 16443416757))) (node (node (lf 85837127663780156267462668) (lf 918833290969448500) (lf 127554355527716) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 12214255644) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 9298023804341949300790) (lf 15101321375) (lf 15101321375)) (node (lf 70927023841377) (lf 16510050422) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 6125057697579801018376) (lf 10000343173)) (node (lf 15771984011) (lf 1135024764781297750) (lf 13288276038) (lf 15771984011)) (node (lf 128106595147973) (lf 9298023791147809767454) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040712) (lf 9298122893429356281928) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1215997190170861574) (lf 3252619) (lf 108861046964236) (lf 1215997190170861574)) (node (lf 134702322573461) (lf 7084360455804573614104) (lf 1044942874280263748) (lf 134702322573461)) (node (lf 14430150867) (lf 8265060173910305767468) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 1130531058946473992) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782161559) (lf 116559171977244) (lf 936830092259754004) (lf 118209782161559)) (node (lf 499755) (lf 810734797835190300) (lf 499755) (lf 499755)) (node (lf 761883) (lf 8264961099116549947444) (lf 761883) (lf 761883)) (node (lf 16577781943) (lf 11006861348) (lf 16577781943) (lf 16577781943))) (node (node (lf 6510092317) (lf 1144014371850010678) (lf 9002893903664964468772) (lf 6510092317)) (node (lf 106115624304824) (lf 13422362652) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101296848) (lf 138550679928886) (lf 15101296848) (lf 15101296848)) (node (lf 3350935) (lf 107762542116932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3375437) (lf 107761266884616) (lf 2617368583)) (node (lf 1062952877763674276) (lf 783709901133414424) (lf 16509747288) (lf 1062952877763674276)) (node (lf 13758980235) (lf 8265096195010743402526) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 9371909871923351961676) (lf 1941613) (lf 1941613))) (node (node (lf 13959807116) (lf 3408255) (lf 107761669537806) (lf 13959807116)) (node (lf 31339772698647) (lf 8855256894083166552088) (lf 1062958372301406278) (lf 31339772698647)) (node (lf 117112149942421) (lf 9371954890327439704108) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124990184) (lf 1130494775464869902) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 48929945346069) (lf 864780749256523806) (lf 101165136543766) (lf 48929945346069)) (node (lf 2056371) (lf 11543085084) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 8855337974269622157364) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 1130511269750145062) (lf 1024123) (lf 1024123))) (node (node (lf 6778363941) (lf 954873083104755784) (lf 107763280150566) (lf 6778363941)) (node (lf 97926090784102505085681668) (lf 16107044892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 7822320312737077985344) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 1107994370387132486) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 1130534363923857512) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 14362632278) (lf 891803994274971686) (lf 819750800901554310)) (node (lf 1035945575462789314) (lf 7895981169550786134046) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 8265105220901695832128) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004103) (lf 3359067) (lf 7674737322161552801800) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 7822131139562495524888) (lf 8707755016679445807160) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 7084360466799689891884) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 8855401042256591503444) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108257235091) (lf 878307490654584856) (lf 8781388850795878055956) (lf 117108257235091)) (node (lf 135801968320663) (lf 7822338305145354944536) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 109962840309806) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101522781667380) (lf 1130511268542185492) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 828746454143238280) (lf 1008900885470511148) (lf 8707908120375079010326) (lf 828746454143238280)) (node (lf 16980091061) (lf 900818886352863260) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 9298167918430513791028) (lf 16980353237) (lf 16980353237)) (node (lf 70927023792239) (lf 13959913552) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1089541) (lf 3424567) (lf 7231790284410349322248) (lf 1089541)) (node (lf 1333122668064718884) (lf 1008922875703066708) (lf 134152767569976) (lf 1333122668064718884)) (node (lf 48933703852101) (lf 7084369466302363254814) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 117661166649416) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797121270128132100) (lf 3178861) (lf 9003074032256896827400) (lf 9887797121270128132100)) (node (lf 64324987412501) (lf 9371720692151699734552) (lf 8560181070686570725444) (lf 64324987412501)) (node (lf 123709085556937) (lf 8265006130714777223212) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 738675560167014408) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 1144003925751349272) (lf 134150351650836) (lf 47832447049751)) (node (lf 4362543129) (lf 8265105198911463276568) (lf 4362543129) (lf 4362543129)) (node (lf 48934106505241) (lf 8265096203806836424750) (lf 48934106505241) (lf 48934106505241)) (node (lf 9298262528114529304756) (lf 1130511268676403222) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 999886538786652302) (lf 1008905283517022260) (lf 135250937036836) (lf 999886538786652302)) (node (lf 17114341567) (lf 1080963973643681820) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 8855337975369133785142) (lf 1843297) (lf 1843297)) (node (lf 70927023611969) (lf 882806692436803640) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 8560027915313891016712) (lf 11074117765)) (node (lf 59926403915789) (lf 1135030262339436640) (lf 134153707094086) (lf 59926403915789)) (node (lf 128106595147913) (lf 112160789856286) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 9298239987019668127816) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745222791) (lf 3449251) (lf 134149814779916) (lf 11745222791)) (node (lf 134702591025317) (lf 7822230218754297856024) (lf 1098986069808808004) (lf 134702591025317)) (node (lf 14430134419) (lf 131952938975276) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186193) (lf 666609718919331852) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 100615985488007) (lf 123156241842204) (lf 1098959681529741332) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 10603446300) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 614427) (lf 7527136372163099492404) (lf 614427) (lf 614427)) (node (lf 140204310192311) (lf 882795697320525860) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1297089473536049176) (lf 12886237248) (lf 891802894763343908) (lf 1297089473536049176)) (node (lf 12953551032) (lf 1135017065582231580) (lf 12953551032) (lf 12953551032)) (node (lf 106994141370981130044981282) (lf 8265105215404137693238) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 1130533261996294212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 129751499767816) (lf 4765048839)) (node (lf 1062952877763625100) (lf 900803493189877784) (lf 135255500439656) (lf 1062952877763625100)) (node (lf 59928820162635) (lf 8855401012569777553438) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792233005) (lf 9372026965513663807564) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 3539327) (lf 127552879132686) (lf 1543675923)) (node (lf 65424633258023) (lf 7527136356769936703512) (lf 1044949471350030416) (lf 65424633258023)) (node (lf 990909030104334484) (lf 8264952088618760306734) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132506990739664) (lf 891797947900542990) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 31337759301641) (lf 10603749406) (lf 129752439291926) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 1080958476085461020) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 7822338320538517733428) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 1130517866820010022) (lf 2089211) (lf 2089211))) (node (node (lf 125905692565637) (lf 1008916278633300040) (lf 127554489745446) (lf 125905692565637)) (node (lf 117111747322053) (lf 1080980466318344220) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 112163071557696) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 138002668650576) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1130537662727225452) (lf 1335429)) (node (lf 8486322024707295297670) (lf 15033172035) (lf 1098969576328855590) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 6715398556030482104350) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 8855446067257749012544) (lf 1892455) (lf 1892455))) (node (node (lf 13490135177) (lf 3375457) (lf 9002902895471056437256) (lf 13490135177)) (node (lf 12148170899) (lf 9297870665461944008728) (lf 9002947957855609290808) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 8264952087519248678956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368015970476) (lf 9298167936022699835476) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117110136316053) (lf 10939990040) (lf 91269397528596) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 9371864807339775852568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 7822338317239982850094) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662549) (lf 1130531059751780372) (lf 16443662549) (lf 16443662549))) (node (node (lf 101165338640520) (lf 11678277678) (lf 747687704002871332) (lf 101165338640520)) (node (lf 4362592311) (lf 963869282075574300) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 9372080995515052818484) (lf 6510338135) (lf 6510338135)) (node (lf 115457138711704186097745982) (lf 15570526312) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 8559955857719852957704) (lf 4630585349)) (node (lf 3020251147) (lf 1135023665269669972) (lf 114362363281476) (lf 3020251147)) (node (lf 48933166948361) (lf 8855256897381701435422) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 139651399532616) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988677) (lf 3408241) (lf 81373255860236) (lf 11610988677)) (node (lf 64324987297813) (lf 7527055291976643887128) (lf 8560226106682844512324) (lf 64324987297813)) (node (lf 15101206733) (lf 109962706092076) (lf 15101206733) (lf 15101206733)) (node (lf 1144046262788374702) (lf 16845438984) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 87421443301523) (lf 95668450738204) (lf 828743701202665492) (lf 87421443301523)) (node (lf 106115288719513) (lf 8855446045267516456984) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287234073) (lf 9371909855430677545006) (lf 53332287234073) (lf 53332287234073)) (node (lf 13798700558169410289718) (lf 137998776336406) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 2080612377) (lf 1144013272338382900) (lf 8560118002699601379364) (lf 2080612377)) (node (lf 12819226783) (lf 918839882200645660) (lf 12819226783) (lf 12819226783)) (node (lf 8657838169) (lf 7896125297933001785398) (lf 8657838169) (lf 8657838169)) (node (lf 70926084087873) (lf 101165472350264) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 91268592222216) (lf 13221798021)) (node (lf 11068532865973856059404) (lf 1144046257687216240) (lf 129756331606096) (lf 11068532865973856059404)) (node (lf 128107132035209) (lf 9298077834343338311710) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110461640) (lf 123158993305676) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206178758790) (lf 3391869) (lf 828739305840508940) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 9297969744653746339864) (lf 1044943972181147718) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 8265096202707324796972) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577380161132323242064) (lf 882790748511567884) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7895918115861830975622) (lf 139648916504604) (lf 738672808166719510) (lf 7895918115861830975622)) (node (lf 1548443) (lf 1080950779503951900) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 8265006135112823734324) (lf 1810635) (lf 1810635)) (node (lf 16577798329) (lf 1130537657895387172) (lf 16577798329) (lf 16577798329))) (node (node (lf 417827) (lf 963875884313002048) (lf 90168544133156) (lf 417827)) (node (lf 680003) (lf 963882476215304220) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 8855446061760190873654) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 936857584546742342) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 7231952413996934955016) (lf 13355786375)) (node (lf 11142112669538808283150) (lf 963853888912588824) (lf 15838740588) (lf 11142112669538808283150)) (node (lf 59928551710733) (lf 9371954882630858309662) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 131955623329876) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013723795) (lf 89620398440472) (lf 9530507278) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 8265006119719660945432) (lf 1062977062656868440) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 7896026214343152943150) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662547) (lf 1130533258372415502) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825410069) (lf 963859941058854942) (lf 10067378198) (lf 3825410069)) (node (lf 4362575901) (lf 819750793317302300) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 117659824472116) (lf 8389402717) (lf 8389402717)) (node (lf 70926889558125) (lf 1044926383417786406) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1026915284114751620) (lf 13691805772) (lf 135251071254566) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 1080981565829988380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 8855355995265201438784) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 114357799878683) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 1130538762775740532) (lf 1335431)) (node (lf 3825524745) (lf 16912769148) (lf 1098969577134391334) (lf 3825524745)) (node (lf 57729259987013) (lf 8264925058224903012382) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 9372026958916594040896) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3539297) (lf 936823497874341896) (lf 9597722763)) (node (lf 16308920467) (lf 7379472332187444281368) (lf 1098979471933505592) (lf 16308920467)) (node (lf 1712209) (lf 7896026213243641315372) (lf 1712209) (lf 1712209)) (node (lf 69826572574827) (lf 8855446079352376918102) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087250813074) (lf 954846689523949592) (lf 9002758786880050085908) (lf 954862087250813074)) (node (lf 35737953558581) (lf 131951596797976) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 9371864819434403758126) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549845) (lf 1130537656821645332) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302683) (lf 1144009973803499566) (lf 107763145932836) (lf 1302683)) (node (lf 4228309039) (lf 1144013269854748700) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 7822284278442500816950) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443547838) (lf 15973179502) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 6789077433839769534472) (lf 2483200005)) (node (lf 11611234443) (lf 1144030862041055299) (lf 130855037943876) (lf 11611234443)) (node (lf 57729796874249) (lf 7822284265248361283614) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 9298113886230101524552) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3277173) (lf 738667313292935180) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 8264925054926368129048) (lf 1098986069003272260) (lf 93091568025198314593222676)) (node (lf 16174948553) (lf 9298059827641410191404) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 1130512367248523272) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985504407) (lf 109962102112284) (lf 7305793440084505690132) (lf 100615985504407)) (node (lf 12953526453) (lf 9372026936926361485336) (lf 12953526453) (lf 12953526453)) (node (lf 12691792317210438467608) (lf 9372026949020989390894) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783975) (lf 747687708499165220) (lf 17114783975) (lf 17114783975))) (node (node (lf 6509813785) (lf 12214362166) (lf 9076626836764408348708) (lf 6509813785)) (node (lf 8657575999) (lf 1008911876090232860) (lf 8657575999) (lf 8657575999)) (node (lf 123709958095056) (lf 9371864823832450269238) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260675) (lf 1130538758749208632) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 8707610875103090622472) (lf 1543577607)) (node (lf 103915460010125) (lf 1144052852273938499) (lf 15570108504) (lf 103915460010125)) (node (lf 1044949476249747592) (lf 123155906297886) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726091) (lf 8265096220299510841420) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026907785) (lf 3506557) (lf 82472901722126) (lf 14026907785)) (node (lf 9002857884217955877012) (lf 7527091320773662916632) (lf 9076843028238220197958) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 9298122878036193493036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 137998105247756) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551422750854) (lf 810737553727979550) (lf 9076536757075279380502) (lf 7896026205551422750854)) (node (lf 1564827) (lf 819749693805658140) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 7527172400960118521908) (lf 1827019) (lf 1827019)) (node (lf 16510779576) (lf 16845684774) (lf 16510779576) (lf 16510779576))) (node (node (lf 1466531) (lf 1135012670153392192) (lf 9076870031144286797860) (lf 1466531)) (node (lf 1728707) (lf 1144026463994478620) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 9372026953419035902006) (lf 1892547) (lf 1892547)) (node (lf 3244303) (lf 1044943975603830854) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 9002839845076273135624) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 1143997876691763224) (lf 7305793459875714990136) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 7084333445201925619756) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 138552827412566) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29138736029715) (lf 878288798956634136) (lf 82473304375316) (lf 29138736029715)) (node (lf 101717107957911) (lf 7527172385566955733016) (lf 129750962896984) (lf 101717107957911)) (node (lf 48934106488855) (lf 9371765740242601426990) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 698140415546802196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410057) (lf 1144003926154002462) (lf 8781478923887937257494) (lf 3825410057)) (node (lf 8389107765) (lf 11677319196) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 139650057355316) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672121417788) (lf 1130537658029604902) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691372583) (lf 1080976071694614604) (lf 8560118003799113007142) (lf 3691372583)) (node (lf 8412670172895966150788) (lf 1135030259721961500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 123158187999296) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 130849266401307) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3457321) (lf 8590942296) (lf 155653)) (node (lf 88859811120685952352403462) (lf 14228414548) (lf 9002893904764476096550) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 7084324430306089467934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 8265096213702441074752) (lf 16443613413) (lf 16443613413))) (node (node (lf 4899151881) (lf 3277145) (lf 8707745983091911983112) (lf 4899151881)) (node (lf 1071952929991475342) (lf 7084261376612771282968) (lf 9076680890955053170744) (lf 1071952929991475342)) (node (lf 114912724082885) (lf 8264925065921484406828) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 138554572243056) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801187861) (lf 819744752580083736) (lf 738671708655091732) (lf 46732801187861)) (node (lf 100617327796375) (lf 9298059816646293913624) (lf 1071984263253835880) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 8855301942174068244526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329300533) (lf 16845537300) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 101715094462613) (lf 918841537910636588) (lf 1062931982679998486) (lf 101715094462613)) (node (lf 12953559213) (lf 1135002771930857500) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 9298122882434240004148) (lf 15101305037) (lf 15101305037)) (node (lf 1139548160517701820) (lf 16845930564) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335443) (lf 3522869) (lf 6124985639985762959368) (lf 1335443)) (node (lf 7046733833) (lf 963886879429279828) (lf 127555697705016) (lf 7046733833)) (node (lf 57730333745223) (lf 8264952079822667284510) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 8855355999663247949896) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 8707908112678497615880) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 8264916047727113371672) (lf 1098979472739041336) (lf 64325255864371)) (node (lf 1513262256791060552) (lf 105564659515436) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507192058031) (lf 9372026976508780085344) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650343447) (lf 1080953530968047640) (lf 9932832788) (lf 30238650343447)) (node (lf 4362543157) (lf 8855392002071987912728) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603545) (lf 138550143057966) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664461525) (lf 16845553686) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302559) (lf 12080930868) (lf 129753378816036) (lf 1302559)) (node (lf 12953575607) (lf 954863182198259740) (lf 12953575607) (lf 12953575607)) (node (lf 17114587351) (lf 9371810780636921724982) (lf 17114587351) (lf 17114587351)) (node (lf 70927023841345) (lf 16846340214) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 90169080578056) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 1144031966183538774) (lf 127556637229126) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 9371810767442782191646) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 8855446071655795523656) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671480971) (lf 3277175) (lf 9395961868) (lf 10671480971)) (node (lf 103916265447589) (lf 7379508360984463310872) (lf 8781713136357328388164) (lf 103916265447589)) (node (lf 16309199059) (lf 8855355984270085161004) (lf 16309199059) (lf 16309199059)) (node (lf 70926084202577) (lf 1130534357481406472) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 100615985488019) (lf 116561319460892) (lf 1071938082557329428) (lf 100615985488019)) (node (lf 516147) (lf 819741997224149020) (lf 516147) (lf 516147)) (node (lf 778267) (lf 8855256909476329340980) (lf 778267) (lf 778267)) (node (lf 16577650871) (lf 16845668388) (lf 16577650871) (lf 16577650871))) (node (node (lf 6510092313) (lf 1144014369366499382) (lf 9076680879959936892964) (lf 6510092313)) (node (lf 106115624304824) (lf 954873077803057180) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 139650191573046) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 138001863344196) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 108860778528776) (lf 4764852231)) (node (lf 1062944631225090188) (lf 810731499300290584) (lf 1048664) (lf 1062944631225090188)) (node (lf 1053954476615417994) (lf 9298113863140357341214) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 8855446073854818779212) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13959807112) (lf 3441023) (lf 108861181181966) (lf 13959807112)) (node (lf 65424767508519) (lf 9297978751853001097240) (lf 1098987169320435782) (lf 65424767508519)) (node (lf 121510330671253) (lf 9372080991117006307372) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 10403037198) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1677910025) (lf 900806791725080606) (lf 114359276273686) (lf 1677910025)) (node (lf 1400987) (lf 954857684640038940) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 9298059832039456702516) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 891803996086911014) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414894044026257412) (lf 954873077803057219) (lf 108862791794726) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 16912449564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 7896107289032050409536) (lf 1990819) (lf 1990819)) (node (lf 3162391) (lf 1130538759688732742) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 1130537662458789992) (lf 1106053)) (node (lf 1035927981531652258) (lf 14362001475) (lf 936839990548758566) (lf 1035927981531652258)) (node (lf 963880284776317062) (lf 8264916051025648255006) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 8855401031261475225664) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268778629) (lf 3391835) (lf 891787498916200456) (lf 10268778629)) (node (lf 1466419) (lf 7895918115857467949080) (lf 9002902921859335503928) (lf 1466419)) (node (lf 130305886822541) (lf 7379508371979579588652) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 9298122900026426048596) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136283283) (lf 900809545872900120) (lf 9002749779680795328532) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 7896125281440327368728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 9298059828740921819182) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724904574675183108148) (lf 891797948303196180) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84122707067016) (lf 1008913530458210348) (lf 9076843001849941131286) (lf 84122707067016)) (node (lf 16980091053) (lf 918833285130780700) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 9371954894725486215220) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634747998) (lf 16846028880) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 872488965) (lf 3473719) (lf 7305577260705321746440) (lf 872488965)) (node (lf 1333122668064718856) (lf 1008922877850550356) (lf 135252279214136) (lf 1333122668064718856)) (node (lf 57729796874309) (lf 7822239229252087496734) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 123158724870216) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121271134789636) (lf 3260781) (lf 1062924287440945160) (lf 9887797121271134789636)) (node (lf 31339638464533) (lf 6641611576436974796824) (lf 8707755023276515573828) (lf 31339638464533)) (node (lf 132505178579145) (lf 8855301941074556616748) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374758) (lf 747682759421771784) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 84022336846697872777953286) (lf 1143997876692082712) (lf 135249863294996) (lf 84022336846697872777953286)) (node (lf 106115288719541) (lf 8855401009271242670104) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332425) (lf 8265105211006091182126) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 891797948437413910) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459926) (lf 1080962877555081268) (lf 11006902308) (lf 999903581552459926)) (node (lf 12819292335) (lf 1135007169977434140) (lf 12819292335) (lf 12819292335)) (node (lf 8657838173) (lf 9298059833138968330294) (lf 8657838173) (lf 8657838173)) (node (lf 70926889525345) (lf 1130511270958104632) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 8707601867903835865096) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 1144037461594194016) (lf 13288603718) (lf 11068316684945203691532)) (node (lf 128107132035269) (lf 7896125284738862252062) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 9372026963314640552008) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745353871) (lf 3187075) (lf 9396289548) (lf 11745353871)) (node (lf 134702591025301) (lf 7896017195049270280216) (lf 936857580050448454) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 138550008840236) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084153425) (lf 10403020812) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 118208171532423) (lf 131952334995484) (lf 90170020102166) (lf 118208171532423)) (node (lf 1564861) (lf 954849988058529820) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 105565196386356) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372058511608756486326) (lf 891802896575283236) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 303139) (lf 12885450816) (lf 1044925280483475492) (lf 303139)) (node (lf 565315) (lf 1144024264971190300) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 8855401025763917086774) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 1130534361507938372) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 130851011411976) (lf 9597689991)) (node (lf 1433647) (lf 918817891967795224) (lf 15570305128) (lf 1433647)) (node (lf 44535388921869) (lf 9298122870339612098590) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016382146554406048989228) (lf 9372081008709192351820) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 3211649) (lf 129751902421006) (lf 10134659219)) (node (lf 65424633159703) (lf 105563317338136) (lf 1062963869859545168) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 9371756733043346669614) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1990771) (lf 1130512367651176462) (lf 1990771) (lf 1990771))) (node (node (lf 48929945346057) (lf 13087522846) (lf 130851950936086) (lf 48929945346057)) (node (lf 1548349) (lf 1135001672419213340) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 8265060178308352278580) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 91265370996763) (lf 2056435) (lf 2056435))) (node (node (lf 125906229436549) (lf 1135017068199903304) (lf 129753513033766) (lf 125906229436549)) (node (lf 112713432342661) (lf 1135023662652096540) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 7822338327135587500096) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 1044949473161969744) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 1130537662861443182) (lf 1597573)) (node (lf 3825524773) (lf 15033983072) (lf 91268055760934) (lf 3825524773)) (node (lf 1646665) (lf 7084333437505344225310) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 9298167925027583557696) (lf 7449944167) (lf 7449944167))) (node (node (lf 900803497552822404) (lf 3408225) (lf 891787501600555016) (lf 900803497552822404)) (node (lf 16308936883) (lf 9371657641756916432920) (lf 936849886153408568) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 9297969755648862617644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 9371954912317672259668) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136283269) (lf 10201096216) (lf 7674593213570546450452) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 116558433779736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 7896125293534955274286) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662517) (lf 1130533258775068692) (lf 16443662517) (lf 16443662517))) (node (node (lf 101165338624136) (lf 11677491246) (lf 8560036937906308562980) (lf 101165338624136)) (node (lf 4362592303) (lf 1008905279020367900) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 7379562420672666271798) (lf 8523620447) (lf 8523620447)) (node (lf 115457101795695841518534718) (lf 16846225512) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 9002677715489687502856) (lf 1409392645)) (node (lf 7181017131) (lf 1135023662652096579) (lf 13154058308) (lf 7181017131)) (node (lf 57729259970569) (lf 9371765731446508404766) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7896161336625625464904) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472325) (lf 3457393) (lf 90169349013516) (lf 13758472325)) (node (lf 93089501971846011145191444) (lf 95667712540696) (lf 936856483223175236) (lf 93089501971846011145191444)) (node (lf 16174948557) (lf 7822320301741961707564) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788341934) (lf 828747552714588168) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 100615582834835) (lf 98966985670684) (lf 8560117993903508357140) (lf 100615582834835)) (node (lf 12953526455) (lf 9298167903037351002136) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210438565960) (lf 8855446057362144362542) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17114783987) (lf 1130531059885998102) (lf 17114783987) (lf 17114783987))) (node (node (lf 4362330141) (lf 1144013269854871604) (lf 8707691955289546227748) (lf 4362330141)) (node (lf 17114325167) (lf 12885426204) (lf 17114325167) (lf 17114325167)) (node (lf 8657838161) (lf 8265060179407863906358) (lf 8657838161) (lf 8657838161)) (node (lf 14167680482238421401696) (lf 138001058037816) (lf 14167680482238421401696) (lf 14167680482238421401696)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 6789149491433807593480) (lf 7231862348606289805445)) (node (lf 90673421238057828838834188) (lf 1144046259834699888) (lf 130855843250256) (lf 90673421238057828838834188)) (node (lf 1044949476249747652) (lf 9371864810638310735902) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925227) (lf 131955086458956) (lf 1925227) (lf 1925227))) (node (node (lf 9597722761) (lf 3416479) (lf 936825696897597452) (lf 9597722761)) (node (lf 9002857885867424759972) (lf 9371756720948718764056) (lf 1062958370959065158) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 8855392013067104190508) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577380161132323209296) (lf 891797947766325260) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7896026205551489900690) (lf 139646432993308) (lf 8560027923010472411158) (lf 7896026205551489900690)) (node (lf 2056381) (lf 1134993975837704220) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 8855301945472603127860) (lf 2056413) (lf 2056413)) (node (lf 16443580601) (lf 11140382747) (lf 16443580601) (lf 16443580601))) (node (node (lf 1351843) (lf 1008911880586788928) (lf 9076843009546522525732) (lf 1351843)) (node (lf 1614019) (lf 1008918473160097820) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 9298167919530025418806) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 1130517868967493702) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3490133) (lf 828737104132898824) (lf 10134610055)) (node (lf 11142328850567594852390) (lf 1008889885857382424) (lf 15972958318) (lf 11142328850567594852390)) (node (lf 59928820162629) (lf 9298239963929923944478) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 139652204838996) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161207443) (lf 83567380234264) (lf 8560117990604973473806) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 8855301930079440338968) (lf 1108013059601662040) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 8264961095818015064110) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 1071941932995690510) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972893717) (lf 1008895937332641822) (lf 7231952421693516349462) (lf 5972893717)) (node (lf 8389140541) (lf 864786790262095900) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 123157382692916) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658419804) (lf 1130531060959739942) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1026919682161262724) (lf 954875284275494988) (lf 11141120038) (lf 1026919682161262724)) (node (lf 7822338331541218279556) (lf 1135024762163740700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 9371864829330008408128) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 127553751547992) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 138005084897396) (lf 1597575)) (node (lf 7046897703) (lf 16912449603) (lf 107764488110136) (lf 7046897703)) (node (lf 40136939708425) (lf 8855220868584682405918) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 9372081002112122585152) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 3162467) (lf 1044909887320686600) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 7527046284777389129752) (lf 101163660410936) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 8264961094718503436332) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574767) (lf 9298239994716249522262) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230218758660702340) (lf 954870333587488792) (lf 747678910594203668) (lf 7822230218758660702340)) (node (lf 3825655861) (lf 138548666662936) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553853078) (lf 116559910174766) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549813) (lf 1130538756333289492) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269907) (lf 819754099167117364) (lf 108862657576996) (lf 1269907)) (node (lf 8523341879) (lf 864791188308672540) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 7896071254737473241142) (lf 8523603999) (lf 8523603999)) (node (lf 1148555359906676926) (lf 16846274670) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 675614716802023432) (lf 4630683653)) (node (lf 15772000427) (lf 1144030866671910996) (lf 134153572876356) (lf 15772000427)) (node (lf 57730333745161) (lf 7896071241543333707806) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 9371900862525073948744) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448981879698046982) (lf 3309941) (lf 91268860657676) (lf 9961448981879698046982)) (node (lf 101716973740197) (lf 8855220865286147522584) (lf 1107993268392230980) (lf 101716973740197)) (node (lf 16175079633) (lf 112161729380396) (lf 16175079633) (lf 16175079633)) (node (lf 70926084202605) (lf 1130517864806744072) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 118208171548823) (lf 1335324) (lf 7674728321559367811092) (lf 118208171548823)) (node (lf 12416622745) (lf 9372080980121890029592) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210304249880) (lf 9372080992216517935150) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17114783959) (lf 747687706351681572) (lf 17114783959) (lf 17114783959))) (node (node (lf 6510092319) (lf 1008906383028650038) (lf 828752499980042276) (lf 6510092319)) (node (lf 8657575993) (lf 1080969471201902620) (lf 8657575993) (lf 8657575993)) (node (lf 15101313244) (lf 117659958689846) (lf 15101313244) (lf 15101313244)) (node (lf 3285391) (lf 891820488761327684) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 9002758780282980319240) (lf 2617319431)) (node (lf 130304812884133) (lf 1144052856904466556) (lf 15838576728) (lf 130304812884133)) (node (lf 1044949476249731208) (lf 131951999451166) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 8855392030659290234956) (lf 16040943819) (lf 16040943819))) (node (node (lf 9530605704) (lf 3539325) (lf 90169483231246) (lf 9530605704)) (node (lf 9002857885867424645268) (lf 100065759117336) (lf 1044943973791891526) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 9371909854331165917228) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 1130531059214909452) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 810734798842003486) (lf 738672810851074070) (lf 1253401)) (node (lf 2056383) (lf 864785690750451740) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 109963242962996) (lf 2056415) (lf 2056415)) (node (lf 135256306679992) (lf 828753601303609382) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1351717) (lf 1144019869408149568) (lf 1071946879858491428) (lf 1351717)) (node (lf 1613893) (lf 14227767324) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 9372080996614564446262) (lf 1892515) (lf 1892515)) (node (lf 3260687) (lf 1130531063107223622) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 828737106817253384) (lf 13355901063)) (node (lf 131403384971407) (lf 6346391613663047041048) (lf 7674728341350577111096) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 7527055302971760164908) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823949) (lf 139652339056726) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 29139004497941) (lf 774708756306296856) (lf 6789077440436839301140) (lf 29139004497941)) (node (lf 105015777091735) (lf 109961363914776) (lf 130850474541144) (lf 105015777091735)) (node (lf 65426915254295) (lf 7527136368864564609070) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 738671711003901972) (lf 2007157) (lf 2007157))) (node (node (lf 5972893705) (lf 1144001175226966046) (lf 9002839852772854530070) (lf 5972893705)) (node (lf 4094009373) (lf 954858784151683100) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 8265096207105371308084) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 1130538757541249062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3154436103) (lf 1135019267223158860) (lf 8781478932684030279718) (lf 3154436103)) (node (lf 1630279) (lf 1144037459110920220) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 131954281152576) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 138004682096728) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155655) (lf 3375405) (lf 16845373528) (lf 155655)) (node (lf 100617059360903) (lf 14227767363) (lf 882796795020214310) (lf 100617059360903)) (node (lf 127008023060679) (lf 7527046288075924013086) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 8855392024062220468288) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205143286557491204) (lf 3293529) (lf 9002893888271801679880) (lf 9740205143286557491204)) (node (lf 1071961176664260750) (lf 7526983234382605828120) (lf 882806690624864312) (lf 1071961176664260750)) (node (lf 114912724082829) (lf 9297942734051098345516) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590605) (lf 139654083887216) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840614172431630340) (lf 819738699561877528) (lf 8560027921910960783380) (lf 83418980840614172431630340)) (node (lf 135801968418967) (lf 9371846792941266337816) (lf 1071986462277091436) (lf 135801968418967)) (node (lf 103367511405016791359471638) (lf 9298023799943902789678) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329169461) (lf 1130504671472320532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094462601) (lf 11544059948) (lf 1071939182068957206) (lf 101715094462601)) (node (lf 16980123837) (lf 1144009971319816220) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 9371909858729212428340) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 13288824902) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3359031) (lf 81372987424776) (lf 1597587)) (node (lf 7046897673) (lf 963886874261880899) (lf 129754720993336) (lf 7046897673)) (node (lf 48933166964745) (lf 8855247890182446678046) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 9298077857433082495048) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3228009) (lf 1044909888931430408) (lf 1155085)) (node (lf 29140480991253) (lf 8855211858086892765208) (lf 1107986671993798712) (lf 29140480991253)) (node (lf 1513271052884082760) (lf 7822284272944942678060) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203907735727) (lf 9372081019704308629600) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47830836387863) (lf 1134996726496591896) (lf 129752305074196) (lf 47830836387863)) (node (lf 35737953542169) (lf 9298113859841822457880) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 139649654702126) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664461493) (lf 828747553654112278) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080563215) (lf 12080144436) (lf 130852890460196) (lf 2080563215)) (node (lf 12953575599) (lf 963870381587218460) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 109963377180726) (lf 14967038111) (lf 14967038111)) (node (lf 70927023743073) (lf 1269888) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 6789140484234552836104) (lf 13221568645)) (node (lf 1417261) (lf 1080987066810892384) (lf 129755660517446) (lf 1417261)) (node (lf 128107132035271) (lf 109961766567966) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 9298167929425630068808) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222795) (lf 3309943) (lf 127552744914956) (lf 11745222795)) (node (lf 103916265447573) (lf 7527082313574408159256) (lf 1062957272789778500) (lf 103916265447573)) (node (lf 14295916691) (lf 117659287601196) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186217) (lf 1130537656016338952) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118208171532435) (lf 117658683621404) (lf 81372451110932) (lf 118208171532435)) (node (lf 516139) (lf 864777994168942620) (lf 516139) (lf 516139)) (node (lf 680011) (lf 9297978767246163886132) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 828752501791981604) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1297071879068287000) (lf 900825489529700416) (lf 882795695508586532) (lf 1297071879068287000)) (node (lf 12953567420) (lf 1008916274136809500) (lf 12953567420) (lf 12953567420)) (node (lf 942181) (lf 8265096208204882935862) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 1044942876092203076) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 9127526408) (lf 2617434119)) (node (lf 1062952877763674252) (lf 819738698689249304) (lf 129757942218856) (lf 1062952877763674252)) (node (lf 1679437) (lf 9371900839435329765406) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 9298167931624653324364) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13959790728) (lf 3473791) (lf 114358739402766) (lf 13959790728)) (node (lf 65424767508503) (lf 9371765728147973521432) (lf 1044949469739286608) (lf 65424767508503)) (node (lf 134704470204565) (lf 98967723868206) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990160) (lf 16845488142) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 3825410071) (lf 918823944785068062) (lf 10067050518) (lf 3825410071)) (node (lf 2056363) (lf 963864884028997660) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 9371846808334429126708) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 1130512369261789222) (lf 1007731) (lf 1007731))) (node (node (lf 99517413499013) (lf 963880282359513160) (lf 114360350015526) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 17046683676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 8855337980866691924032) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277079) (lf 138001997889606) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3506477) (lf 138004279591016) (lf 1138821)) (node (lf 1035923583015338118) (lf 14362894422) (lf 1044926379995103270) (lf 1035923583015338118)) (node (lf 1035937878814244998) (lf 8855211861385427648542) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 9298122889031309770816) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004101) (lf 3490139) (lf 8560181037701221892104) (lf 13490004101)) (node (lf 3691421747) (lf 8264852997332330070040) (lf 891813889879621688) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 7527082324569524437036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 9371909876321398472788) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516071190661) (lf 900803493190197272) (lf 9076536755975767752724) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 8855355973274968883224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 9371846805035894243374) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724936101521842143284) (lf 1130512368053829652) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 101165338640532) (lf 1080958479508570156) (lf 91270471270436) (lf 101165338640532)) (node (lf 1135012671898681516) (lf 12080021532) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1135030266232471756) (lf 9298239976024551850036) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 115457138711704186634747966) (lf 1269848) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 7674512142180183867400) (lf 1409359877)) (node (lf 1400875) (lf 1080980469741125716) (lf 12349079608) (lf 1400875)) (node (lf 44535120437257) (lf 7896026205547059920926) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 131954818023496) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988683) (lf 3285391) (lf 1071931486695702536) (lf 11610988683)) (node (lf 64325255864357) (lf 7084333434206809341976) (lf 891820486949388356) (lf 64325255864357)) (node (lf 14027432137) (lf 9298023798844391161900) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762366017710) (lf 1130494775062216712) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84023517438318590189256710) (lf 89620801110044) (lf 9933160468) (lf 84023517438318590189256710)) (node (lf 101717107974297) (lf 9298122867041077215256) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332377) (lf 8855401021365870575662) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826975031351) (lf 936833944711200790) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 999903581552459918) (lf 1135006073083625524) (lf 7231952429390097743908) (lf 999903581552459918)) (node (lf 12819292319) (lf 1144014369366392860) (lf 12819292319) (lf 12819292319)) (node (lf 70925010280529) (lf 9371846809433940754486) (lf 70925010280529) (lf 70925010280529)) (node (lf 70926889525313) (lf 891813891691561016) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 9002749773083725561864) (lf 11074183301)) (node (lf 11068532865973856059428) (lf 1135039058432458864) (lf 13959364688) (lf 11068532865973856059428)) (node (lf 114912455598217) (lf 8265060166213724373022) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 9372081006510169096264) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911371) (lf 3219847) (lf 8560117989505461846028) (lf 96217938911371)) (node (lf 134702859460757) (lf 8264952076524132401176) (lf 8560226107782356140102) (lf 134702859460757)) (node (lf 1744981) (lf 139649520484396) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991999184976) (lf 16845471756) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 118209782210711) (lf 138549404860444) (lf 6789140491931134230550) (lf 118209782210711)) (node (lf 1548467) (lf 963857187447488540) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 7822284277342989189172) (lf 1827037) (lf 1827037)) (node (lf 16577896681) (lf 90168208588836) (lf 16577896681) (lf 16577896681))) (node (node (lf 319523) (lf 13087801408) (lf 1062939679261392932) (lf 319523)) (node (lf 581699) (lf 13690830876) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 9298122883533751631926) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 1130538759554515012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3375445) (lf 134149546344456) (lf 10134560903)) (node (lf 61026049810471) (lf 10200776728) (lf 130857722298476) (lf 61026049810471)) (node (lf 59928551710789) (lf 8855446048566051340318) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091627) (lf 117661971955796) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013707411) (lf 3342721) (lf 130851414065166) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 7822284261949826400280) (lf 1071971069114302544) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 7084369475098456277038) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986913395) (lf 85221681332238) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846103) (lf 954852741804097566) (lf 134150485868566) (lf 48932092846103)) (node (lf 4362575925) (lf 1144008871808172060) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 8855355988668131672116) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 91269867700262) (lf 2056427) (lf 2056427))) (node (node (lf 810742502000967812) (lf 1144024264971190339) (lf 130853024677926) (lf 810742502000967812)) (node (lf 117111478853765) (lf 1144030862041055260) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 7896125303430559924288) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 1130531063778312272) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 1108016360619688046) (lf 1138823)) (node (lf 2617548809) (lf 16107462768) (lf 9003074048749571244070) (lf 2617548809)) (node (lf 44535120453701) (lf 95668115193886) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 9371954901322555981888) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 3490145) (lf 936823495189987336) (lf 1138699)) (node (lf 12282388627) (lf 6715389545532692463640) (lf 1062950674377670712) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 7084369473998944649260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 9372026969911710318676) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 810731505810817156) (lf 13087473688) (lf 747678907909849108) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 117657945423896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 8265060175009817395246) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664576213) (lf 1071938082556829716) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 237595) (lf 1008901984982138926) (lf 747687706687225892) (lf 237595)) (node (lf 4362592287) (lf 1080962874132037660) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 7527136373262611120182) (lf 6510338079) (lf 6510338079)) (node (lf 1148555360443678942) (lf 15838961772) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 6124994647185017716744) (lf 2483134469)) (node (lf 7181033515) (lf 1135023667417153620) (lf 127556503011396) (lf 7181033515)) (node (lf 57730333810761) (lf 7527136360068471586846) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 8265096218100487585864) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758734477) (lf 3482023) (lf 6789140486433576091660) (lf 13758734477)) (node (lf 93091568025198314593337380) (lf 7822203197156533583896) (lf 1044942872669519940) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 8265042159511796252716) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144045712696983726) (lf 1130504670667014152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118207768879251) (lf 100066497314844) (lf 8707691946493453205524) (lf 118207768879251)) (node (lf 12416639129) (lf 9371954879332323426328) (lf 12416639129) (lf 12416639129)) (node (lf 12691792317210438565912) (lf 9298167915131978907694) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577880279) (lf 1071941933532561430) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509813789) (lf 864791194952532022) (lf 8781478931584518651940) (lf 6509813789)) (node (lf 17114325151) (lf 954868679756480540) (lf 17114325151) (lf 17114325151)) (node (lf 106390194929471084095537232) (lf 8855355989767643299894) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 14167680482238421401664) (lf 1130531062167699512) (lf 14167680482238421401664) (lf 14167680482238421401664)))) (node (node (node (lf 1105927) (lf 3211591) (lf 747672310840082440) (lf 1105927)) (node (lf 11068532865973856010252) (lf 1144052852273938467) (lf 134154378182736) (lf 11068532865973856010252)) (node (lf 936859236700815496) (lf 116558836432926) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 138552156323916) (lf 7449976939) (lf 7449976939))) (node (node (lf 14026924173) (lf 3441021) (lf 8781713105571002810380) (lf 14026924173)) (node (lf 9002857885867424759956) (lf 7084369463003828371480) (lf 108860241805382) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 9298113870836938735660) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577380161132188991568) (lf 1130512367516958732) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 7896026202252887867526) (lf 774708756708950046) (lf 8781388851895389683734) (lf 7896026202252887867526)) (node (lf 1564851) (lf 1144001175226662940) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 9298023803242437673012) (lf 1810587) (lf 1810587)) (node (lf 16510779624) (lf 11141341222) (lf 16510779624) (lf 16510779624))) (node (node (lf 1368227) (lf 1080969474624847936) (lf 9003074047650059616292) (lf 1368227)) (node (lf 1630403) (lf 1080976068271767580) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 9371954895824997842998) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 108862053744710) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 8560117987306438590472) (lf 11208351879)) (node (lf 11142328842320922066958) (lf 1080947480969052184) (lf 16375611508) (lf 11142328842320922066958)) (node (lf 44535388872717) (lf 9372026940224896368670) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 123159664394326) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 107212584484888) (lf 8707908115977032499214) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 9298023787849274884120) (lf 127551939608664) (lf 93696104730989123407757334)) (node (lf 52232775720983) (lf 8855256906177794457646) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577880275) (lf 1130534357884059662) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945329673) (lf 1080953531370700830) (lf 828744800714293270) (lf 48929945329673)) (node (lf 4094074925) (lf 900815587817930780) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 131953475846196) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419772) (lf 1130533259983028262) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8412526040113556504708) (lf 1008918477656555596) (lf 7231952430489609371686) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1144031961552699420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 116561118134336) (lf 7852564549) (lf 7852564549)) (node (lf 3178785) (lf 138004279394392) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 138005219115126) (lf 1204363)) (node (lf 7046750217) (lf 16913031292) (lf 108863999754296) (lf 7046750217)) (node (lf 48933703852103) (lf 9371729702649489375262) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 112163608428616) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 3195235) (lf 1062924286098604040) (lf 13624254603)) (node (lf 1482805) (lf 94568200896536) (lf 9003074058645175894072) (lf 1482805)) (node (lf 62127843418185) (lf 9297978762848117375020) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 9372026971011221946454) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087049461892) (lf 963859940656201752) (lf 101165002326036) (lf 954862087049461892)) (node (lf 31339772813337) (lf 139648178307096) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 117659421818926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 81372451397652) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269899) (lf 864790095440904244) (lf 114360215797796) (lf 1269899)) (node (lf 4228243487) (lf 900819985864507420) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 8265006136212335362102) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 16375832692) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 8707538817509052563464) (lf 4630814725)) (node (lf 11745452171) (lf 1008923977362178134) (lf 13154385988) (lf 11745452171)) (node (lf 99135164195684672269221896) (lf 8265006123018195828766) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 8265105225299742343240) (lf 1908841) (lf 1908841))) (node (node (lf 1215988393071165446) (lf 3342709) (lf 101164465455116) (lf 1215988393071165446)) (node (lf 101716973740181) (lf 9297942723055982067736) (lf 107760730177604) (lf 101716973740181)) (node (lf 1080987069898653896) (lf 7822338316140471222316) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 137997836812296) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615582834823) (lf 548892) (lf 882786896731209748) (lf 100615582834823)) (node (lf 12953526425) (lf 774706000279355420) (lf 12953526425) (lf 12953526425)) (node (lf 761931) (lf 7379517383576880857140) (lf 761931) (lf 761931)) (node (lf 17114783927) (lf 11006148635) (lf 17114783927) (lf 17114783927))) (node (node (lf 4362313753) (lf 1080963977066709046) (lf 882795692824231972) (lf 4362313753)) (node (lf 11806492703664705601592) (lf 1135012667535654940) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709958095056) (lf 123157516910646) (lf 123709958095056) (lf 123709958095056)) (node (lf 3318163) (lf 1130512371275055172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 747672313524437000) (lf 4764803079)) (node (lf 130303739076749) (lf 711652306021744664) (lf 15972810840) (lf 130303739076749)) (node (lf 1663051) (lf 138549069316126) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 8855401037858544992332) (lf 16040943787) (lf 16040943787))) (node (node (lf 114358739894408) (lf 3359103) (lf 738668412804562958) (lf 114358739894408)) (node (lf 1499191) (lf 7896026202248525037592) (lf 8781713137456840015942) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 8855446056262632734764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 76974404886540) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677910037) (lf 819744752982736926) (lf 91269531746326) (lf 1677910037)) (node (lf 1466539) (lf 900814488306286620) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 7822320306140008218676) (lf 1826971) (lf 1826971)) (node (lf 16510681272) (lf 1130504672680280102) (lf 16510681272) (lf 16510681272))) (node (node (lf 3557138469) (lf 13422362691) (lf 1098968477622763556) (lf 3557138469)) (node (lf 46734412161093) (lf 14362001436) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 7527172407557188288576) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 1071965573368102982) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 7674728314962298044424) (lf 13356032135)) (node (lf 131403384938639) (lf 6420178589958019465240) (lf 882806687940509752) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 95669054717996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 131956428636256) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46731190542357) (lf 783715955561054232) (lf 675621313871790100) (lf 46731190542357)) (node (lf 101717107859607) (lf 7822320290746845429784) (lf 134149009473624) (lf 101717107859607)) (node (lf 65426780905495) (lf 105564793733166) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 1130493676355878932) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5973155865) (lf 819749701120606252) (lf 8707745990788493377558) (lf 5973155865)) (node (lf 8389107757) (lf 963865983540641820) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 8855392017465150701620) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054703836) (lf 12349300792) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3691307015) (lf 1144026466477916236) (lf 9002839861568947552294) (lf 3691307015)) (node (lf 12027736550504451858498) (lf 1135039055815114780) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443580645) (lf 138551351017536) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 138005084799064) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155659) (lf 3391789) (lf 1130533264412213352) (lf 155659)) (node (lf 127005875364007) (lf 14228676692) (lf 9002902911963730853926) (lf 127005875364007)) (node (lf 127008023044231) (lf 94568603549726) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 9371900858127027437632) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778631) (lf 3342681) (lf 882780302345797640) (lf 10268778631)) (node (lf 1071961176664227982) (lf 86871619387416) (lf 7674737348549831868472) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 9371729710346070769708) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 139654889193596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516071190675) (lf 864780748853870616) (lf 8707601874500905631764) (lf 99516071190675)) (node (lf 105015642742935) (lf 112160387203096) (lf 1099008060041363564) (lf 105015642742935)) (node (lf 103367511432038389123694614) (lf 9371810776238875213870) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13724936101522781798484) (lf 882790749048438804) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 101715094446217) (lf 963864889196724268) (lf 82471962738710) (lf 101715094446217)) (node (lf 12685058221) (lf 864790088797028380) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 8855446060660679245876) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 16845946950) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 6789068426640514777096) (lf 7158066364012550996100)) (node (lf 1333096278577676296) (lf 963886881576763476) (lf 130854232637496) (lf 1333096278577676296)) (node (lf 57729259986953) (lf 9371756724247253647390) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 116561655005256) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3309929) (lf 8781713103371979554824) (lf 42334217805837)) (node (lf 64324987412517) (lf 9297933715856727310360) (lf 7674737355146901635140) (lf 64324987412517)) (node (lf 1513271053890756680) (lf 7896071249239915102252) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203773485231) (lf 9372081028500401651824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447000599) (lf 1134990677303123992) (lf 130851816718356) (lf 47832447000599)) (node (lf 3825639449) (lf 9371900836136794882072) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 7896161322331974303790) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664330421) (lf 882790749182656534) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 855771350710796430) (lf 954862087988478004) (lf 134151425392676) (lf 855771350710796430)) (node (lf 12953575583) (lf 1008906378532012060) (lf 12953575583) (lf 12953575583)) (node (lf 17114587295) (lf 8265042165009354391606) (lf 17114587295) (lf 17114587295)) (node (lf 70927023743041) (lf 2056320) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 738665111585325064) (lf 10000375941)) (node (lf 24741897609229) (lf 1080987068958376032) (lf 130855172161606) (lf 24741897609229)) (node (lf 114912455614601) (lf 9298059819944828796958) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 9371954905720602493000) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480967) (lf 3342711) (lf 129751768203276) (lf 10671480967)) (node (lf 101716973625493) (lf 98966247473176) (lf 1071964472044535876) (lf 101716973625493)) (node (lf 16309215443) (lf 123156845821996) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 1130538755527983112) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145171) (lf 117660831105052) (lf 1071938083765469204) (lf 118209782145171)) (node (lf 417835) (lf 918821190502694940) (lf 417835) (lf 417835)) (node (lf 1007691) (lf 7379562419573154644020) (lf 1007691) (lf 1007691)) (node (lf 140204310323383) (lf 1130504672546062372) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1297089471254331416) (lf 918839888039215168) (lf 9002902910864219226148) (lf 1297089471254331416)) (node (lf 12953567416) (lf 1080973869248479260) (lf 12953567416) (lf 12953567416)) (node (lf 942183) (lf 8855392018564662329398) (lf 942183) (lf 942183)) (node (lf 3514795) (lf 1130531062973005892) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 3539277) (lf 127552476479496) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 864774695634042904) (lf 130857453863016) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 8265105202209998159902) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722466349) (lf 9371954907919625748556) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1204243) (lf 3506559) (lf 9530179598) (lf 1204243)) (node (lf 30239992635415) (lf 7379562404179991855128) (lf 114357799944272) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 7896017207143898185774) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507124957392) (lf 828747553117241358) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5972893719) (lf 10940039198) (lf 127553416003606) (lf 5972893719)) (node (lf 2056347) (lf 1008900880973791260) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 112162266251316) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 936839992360697894) (lf 2072827) (lf 2072827))) (node (node (lf 125906229502117) (lf 963880284506996808) (lf 11140792358) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 1008922871206674460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 9298059838636526469184) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 114359611883600) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 1130534364192292972) (lf 1204357)) (node (lf 1035927981061849222) (lf 15033720928) (lf 1062940778773020710) (lf 1035927981061849222)) (node (lf 8486466154191170060422) (lf 9297933719155262193694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 9371909865326282195008) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187370117) (lf 3318163) (lf 8707754990291166740488) (lf 110511187370117)) (node (lf 12282405043) (lf 8855148807692109463576) (lf 8707800052675719594040) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 7896017206044386557996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 8855446078252865290324) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108257235077) (lf 918823944382414872) (lf 738671711339446292) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 9298077831044803428376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 112161863598126) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549875) (lf 936830094608564244) (lf 16980549875) (lf 16980549875))) (node (node (lf 828746454143238280) (lf 1144008874291871788) (lf 6789149506826970382372) (lf 828746454143238280)) (node (lf 1564735) (lf 954862082686615580) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 9372026952319524274228) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 2056280) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 666607517547266056) (lf 2483101701)) (node (lf 3154485291) (lf 1080980471888609364) (lf 108864805060676) (lf 3154485291)) (node (lf 57730333745221) (lf 8264961087021922041886) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 138551887888456) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758472331) (lf 3375473) (lf 6051198665889813790732) (lf 13758472331)) (node (lf 64325255864341) (lf 7379481339386699038744) (lf 936856480538820676) (lf 64325255864341)) (node (lf 132506252353741) (lf 9371810775139363586092) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796782) (lf 10402988040) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517546404981246148614) (lf 94568939094044) (lf 7231952420594004721684) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 9371909843336049639448) (lf 12416639157) (lf 12416639157)) (node (lf 48933972287513) (lf 9298122879135705120814) (lf 48933972287513) (lf 48933972287513)) (node (lf 13798732086116386390102) (lf 85222218203158) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 8191210140077751713934) (lf 1135006070465912884) (lf 828752497295687716) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 900825483422728220) (lf 17114325175) (lf 17114325175)) (node (lf 6510288977) (lf 112162400469046) (lf 6510288977) (lf 6510288977)) (node (lf 70926889394241) (lf 1130512370469748792) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 738665114269679624) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 1135039060579942512) (lf 127557308317776) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 8855355976573503766558) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 117661435084876) (lf 16175145161) (lf 16175145161))) (node (node (lf 96217938911367) (lf 3375485) (lf 9002839847275296391180) (lf 96217938911367)) (node (lf 134702322458773) (lf 8855247886883911794712) (lf 936857582734803014) (lf 134702322458773)) (node (lf 48933972369477) (lf 7896161321232462676012) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161132323242088) (lf 828747552983023628) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6715326495144419672198) (lf 138546787147804) (lf 7231862349700968775702) (lf 6715326495144419672198)) (node (lf 1548459) (lf 1008893184392282140) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 7896071253637961613364) (lf 1810643) (lf 1810643)) (node (lf 16577896633) (lf 1044925283906158628) (lf 16577896633) (lf 16577896633))) (node (node (lf 352291) (lf 954868685058244672) (lf 1098968476817227812) (lf 352291)) (node (lf 614467) (lf 954875276826345500) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 9371909859828724056118) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 138001863671876) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 9127854088) (lf 11208302727)) (node (lf 61026049777679) (lf 954846689523630104) (lf 135255768875116) (lf 61026049777679)) (node (lf 42336231399437) (lf 9298167906335885885470) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873101) (lf 123159530176596) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161191059) (lf 1597475) (lf 134149948997646) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 7896071238244798824472) (lf 1098992666878574672) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 100067235512366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 1130531059349127182) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677893641) (lf 954849988058832926) (lf 135249997512726) (lf 1677893641)) (node (lf 4362575917) (lf 810743593928343580) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 9371864822732938641460) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 137999850078246) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682631049378) (lf 13690830915) (lf 134151559610406) (lf 1026919682631049378)) (node (lf 117111747289221) (lf 1008923970718318620) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 8265060184905422045248) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 1130537660848177232) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1130538762373087342) (lf 1204359)) (node (lf 7046750245) (lf 16107044931) (lf 1062940780115361830) (lf 7046750245)) (node (lf 48933166964805) (lf 7895990176750040891422) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 9298239982621621616704) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3514795) (lf 8560226073697495678984) (lf 1006739467)) (node (lf 16308953267) (lf 7084324427007554584600) (lf 1071957873766629432) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 100067101294636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 9372081013107238862932) (lf 1957999) (lf 1957999))) (node (node (lf 954846693886673028) (lf 954852741401444376) (lf 8781397857995132813332) (lf 954846693886673028)) (node (lf 1515577) (lf 123155503644696) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 8855355985369596788782) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 1071938083429924884) (lf 16980549861) (lf 16980549861))) (node (node (lf 253979) (lf 1135002774548742190) (lf 101166076067876) (lf 253979)) (node (lf 8523358271) (lf 1135006070465789980) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 105565330604086) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443678910) (lf 16846258284) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 82472499068936) (lf 4630618117)) (node (lf 11745468587) (lf 1144030864524427348) (lf 129755526299716) (lf 11745468587)) (node (lf 48933703852041) (lf 105563719991326) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 8855392028460266979400) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 3195253) (lf 8707601870102859120652) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 7895990173451506008088) (lf 1062957271447437380) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 8855337969871575646252) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 1130511267736879112) (lf 1974385) (lf 1974385))) (node (node (lf 87421443301511) (lf 105564055535644) (lf 9002839851673342902292) (lf 87421443301511)) (node (lf 106115288703129) (lf 9298239960631389061144) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691760790363645214744) (lf 9371954891426951331886) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577880247) (lf 1107970730551590934) (lf 16577880247) (lf 16577880247))) (node (node (lf 4362330137) (lf 900819985864613942) (lf 9002839860469435924516) (lf 4362330137)) (node (lf 1581121) (lf 963875879145439260) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 9298077847537477845046) (lf 123709958095056) (lf 123709958095056)) (node (lf 3187075) (lf 1130537659237564472) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 8560036922513145774088) (lf 1006706695)) (node (lf 130303739125925) (lf 1144052854756982908) (lf 13959692368) (lf 130303739125925)) (node (lf 1044945627757707400) (lf 117658348077086) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 139651667968076) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026924169) (lf 3473789) (lf 1062926486464200716) (lf 14026924169)) (node (lf 9002839869819446395028) (lf 7379517368183718068248) (lf 8707908146763358076998) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 8265105209906579554348) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 85221547114508) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551489900678) (lf 783715955963707422) (lf 9002749780780306956310) (lf 7896026205551489900678)) (node (lf 1564843) (lf 783720896249823260) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 9371810779537410097204) (lf 1827027) (lf 1827027)) (node (lf 135256306679992) (lf 11141079078) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1400995) (lf 1080969471201927232) (lf 1062939680603734052) (lf 1400995)) (node (lf 1663171) (lf 1135019264605519900) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 9298239977124063477814) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 138001997561926) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 8707691939896383438856) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 1134990677302804504) (lf 16509829238) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 9372080983420424912926) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 131955757547606) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 734173610880778264) (lf 6051207677487115059220) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 9371810764144247308312) (lf 1071986461069115480) (lf 93696104730988573316399126)) (node (lf 65426915254343) (lf 9297978763947629002798) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 1107970730014720014) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846101) (lf 1134996726899245086) (lf 8560117995003019984918) (lf 48932092846101)) (node (lf 4094074909) (lf 918829986595848220) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 138550545711156) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 1130534359494672422) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368103) (lf 1008918479804039244) (lf 828753596807315494) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1080987063388209180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 117660629778496) (lf 7852564517) (lf 7852564517)) (node (lf 3326241) (lf 138004547862616) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 5534689829625983565832) (lf 1335435)) (node (lf 3825508361) (lf 17046986878) (lf 114361557975096) (lf 3825508361)) (node (lf 57729796874311) (lf 98966650126366) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 7822338331533634011208) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3342691) (lf 1098953083654438920) (lf 11476787339)) (node (lf 31339638579237) (lf 7822194189957278826520) (lf 1062950675720011832) (lf 31339638579237)) (node (lf 62128917192781) (lf 7379562415175108132908) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 9372081014206750490710) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087250813060) (lf 963853888912908312) (lf 107762072190996) (lf 954862087250813060)) (node (lf 4362543159) (lf 7896161310237346398232) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 123156980039726) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 747682760361295894) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946329101) (lf 900818892459933748) (lf 11006574628) (lf 1946329101)) (node (lf 8523341871) (lf 918834384642424860) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 8855301946572114755638) (lf 17114603743) (lf 17114603743)) (node (lf 70927023841393) (lf 16846323828) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9076473698983914684424) (lf 9463472261)) (node (lf 15772016811) (lf 1080981569252753494) (lf 114362497499206) (lf 15772016811)) (node (lf 114912455614661) (lf 8855301933377975222302) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584161865) (lf 8855401035659521736776) (lf 7584161865) (lf 7584161865))) (node (node (lf 1215997189164187654) (lf 3211639) (lf 107761535320076) (lf 1215997189164187654)) (node (lf 134702322573477) (lf 9371729699350954491928) (lf 8707908145663846449220) (lf 134702322573477)) (node (lf 5839167571) (lf 7896125292435443646508) (lf 5839167571) (lf 5839167571)) (node (lf 70926084202601) (lf 1044920334828765192) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118207768879239) (lf 1597468) (lf 7674737328758622568468) (lf 118207768879239)) (node (lf 864792845495992472) (lf 783713199668314140) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007709) (lf 100067638165556) (lf 1007709) (lf 1007709)) (node (lf 16577781975) (lf 11007123492) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509797401) (lf 1135007172595253302) (lf 8707745998485074772004) (lf 6509797401)) (node (lf 106115624304824) (lf 1144019866924613660) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101313232) (lf 131953610063926) (lf 15101313232) (lf 15101313232)) (node (lf 3326211) (lf 1130517868833275972) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3375433) (lf 101164197019656) (lf 1543626759)) (node (lf 846771849111306380) (lf 774702701744455704) (lf 16375513176) (lf 846771849111306380)) (node (lf 15772262603) (lf 139648580960286) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 9298122895628379537484) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114358739894408) (lf 3383707) (lf 101164599672846) (lf 114358739894408)) (node (lf 31339772796951) (lf 8264961083723387158552) (lf 9003074066341757288518) (lf 31339772796951)) (node (lf 102762974726246480931749908) (lf 9298167914032467279916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587536) (lf 698140415144149006) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13745439023113) (lf 819741998096760862) (lf 747680010105831446) (lf 13745439023113)) (node (lf 1466523) (lf 918828887084204060) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 8265042163909842763828) (lf 1728715) (lf 1728715)) (node (lf 16376463544) (lf 882796796832153638) (lf 16376463544) (lf 16376463544))) (node (node (lf 3020201989) (lf 13423370312) (lf 101166210285606) (lf 3020201989)) (node (lf 97926681115943860034904130) (lf 15033171996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 109964048269376) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 1130537660177088582) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3178841) (lf 882780299661443080) (lf 7305658333200028598407)) (node (lf 855780147877691534) (lf 6641539518842936737816) (lf 8707746009480191049784) (lf 855780147877691534)) (node (lf 100344827939109294114947084) (lf 7822203208151649861676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091597) (lf 138553498501216) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 29138736029701) (lf 810737553325326360) (lf 90169885884436) (lf 29138736029701)) (node (lf 135802102669479) (lf 7896107267041817853976) (lf 8781713156148537688168) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 7896071250339426730030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415221) (lf 747682760227078164) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 48932092846089) (lf 864785697394393132) (lf 8560181045397803286550) (lf 48932092846089)) (node (lf 8389107741) (lf 1008901980485435420) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 8265105214304626065460) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703804) (lf 16845832248) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6912663591) (lf 1144026463994478659) (lf 828753599491670054) (lf 6912663591)) (node (lf 12027664485213765386246) (lf 1144046255204073500) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241477) (lf 139650862661696) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 138005219033176) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p34213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4c0259440857b0b1415e83689093212426988cd110214eaa24c6550cd5511e074812ea88b17642ed8026a8870be41b4544189160fd2a1fc5090ad150f630e8400a8771aaca1cc7330bc950de02e9424a86b110432848c79076231a44ec8cd113a1722427c03109a24f1c38387bd8f7a213aa19c17b01094f469e88084a863007405b542f8cae1a3a107c2ff041d50b632b86aea70f060c9c353d1a7a22122a15c031278d50a63169392a84f07541075425879a188427b8402a8470ed4a10c5a70355229e9ad885490b7216c4538640a83f1564246541d8bba1ad2453c88f114d4f1e1e585f509a20f9228dc3d508864f1a28cc5190aae146a9b8c07d26e1506e26085168fcb134c1f246b387a61aca096c3cd080604b43f28858a833188427e8402a82f01b404943138c6a01c4207431186220d5418954158f321ad2a09c8c10fb15046007800b029d503e005815088130f5420447e5915a1f92a06c07708190b6e39d873d02a50b5e16d834d05ad502e2c094098b3a16e29acc07d26b122fe09d85a50a2d1cbe2e4872f113a233445f4d55a80e35541be8c88a80f0dcc1b6836f1925055e2a9854d075e1e620a9c157002e054aa02c73d2721500e0e9804903d950060758114a7ff12d42df46958b0216e2348c6950b9a1a429fec8d7101722d4405480f908a203a9fdc22f04ed07d630681f489c313842b453f98d6a1b8a108c3ad076208429fbc3ab06154fd60758150a64309dc3b19320900f4fd44035251a4a2494c35c924ea7870d249e188cea7eb234c470533783324cdc2b445c18c6e08422dfc5c10a9a16fa9f9c8e910730d244228838a7e30bc49f7c8e31053232441453ed86121d6a9f5c5a10b714fa626186f8a7cf215445bc8cd116d4f960eb8239004d4f8e1d283bea7c300642f253df8c4a10061e68400a7bb0f340348402917322b445c53db851e0da29ecc35106c6097a9ebc04f022d4f560ea86330bc94f4e03580e0a7a323343e653cfa77a21a29e6c85311961f2a9e5c23704fd3c667db82ab1e314f2646a8871919221c298cc76126314f1e02283f6a78b17943b586f50ad14f0e46f882ea6ab072c9aa81e2a7830e4c1de53bf86e61dd21f1c3cb07c50ff61e683fca77b232c42953bb8aaa159c24747758ec21dd287dc16f02c605e487d47738ec21dca378c76b0de14ee61e585ed08560f8a9dbc17309a62c82378c6f10ad14ed63938780a76703ac08b53b183560ed41d886b0a75f169c1da879aa6470eb499153ad8b0e0fa424753ab8ed2168c3a487988e470ea43b487330f311c5639187150bc94ea61be86690ef106ae0cc81aa8f071da41d4859f0f3218bc1c285850f06195c08f44818b3e3a9223ec47d0a7a12029d3c56d0a5616d29d2c7670b121c643c253a38af6198c98c4ea58ed20ea43cd4ea39d463854708879f1c253a8e7528ea30f463a82752c7a70f5a3a929d0c58b0f05047e3b387810f061bbc30185e482330464007811e8793074c021860b059207ca1e3c3c906960f1a9cfc04f07e500962648025002e145c28a86350819104603d8410a73b1da439987990aae1be29cdd315112110461ea85110c6a10429ccc5ff07e14e5e3008650841b0754106539383aa4e4a9cac1d50c7208329c9c2fd041d4e461d78796a71f0754316820ca71b0a5c1b4538b8b0e124a9c4c7210eb5220e147830c8f771eec4418536a70f03ac0aa479d8ed21e729c2c1d504113bd61e981d300a2009a3eec4410fc1001611b825e8003001400087dc8f7b1ef445d4ef39dea3bcc2b453838c1a01441fa5381911e213a3eec1050fba14da9bfc4450fc318ac9bd47c18f821f82051c19d01454df6456888288170f54205537b87aa10329bcc6310c720a029b8c3d526e14dde2bf857319bd4dd632b86aaa6e71da410886330c6e1e729b8c63908194dbe31b820ea6db0754108536b81d6053a9b4c4a90b714d9e084810f004d4d9611b8284a6c7161c274536187aa10429afc3d50c7210429a7c1d50c7208423eac8c10fa9208e1c283c48fbf22b43ef47dda69e1f723e4c7c910454d763b38782a6b7233442453598c72083a43bc8df10ed4d5e469880690fb2344449487b912e21f23e1c7c310f520b643e889710594d56427888f0ff54d4e29b935190924d3e46688808f2f1da43cb534d9092233445148b391ba195c34646d191661b429a5c81f119223529a4c23705014d1e2eb85dd0d5523762e585cd0d5522ce46e88df115d1f163e288b2a6670dec9995345a62a233a9a1c383077d4d0619b9310a67f075c0ec8368a67b08dc13247fd8ffa232c423533b8ece0e2c3448784a64f1d84993532987224ca23f5c8d30fd54ce699683bc99730dcc1b78cb8a66f03cc0d5481d91a6207298bc3d707b215a2281c4bf0a051b5698b86d4a66b0f54318807b08194cce2bf86650ef14cc6147932f846e0e1c1b4532d91a220fa995c277068e0bc2994c28d05e14c9e2bf8776a64b04440c95323833204e40d546b38c120fda358c6b10baa1aca44dc8e9077a210e3e488428f6f1edc44d85c8a6431e4498fc8e5102f22d440b481191be204298ec0eb004d06b60cc81aca637130427553198da21de498bc8b111a3234c468531591be2372989c34d06194c461c083bea61f0e1c130530d91ba237c41e47c78f8e1fc2985c45f09194c2632f83630ad1) (ReplayFast.packedGroup 6 0x52228dac6330c6e46d48ec817d0b5e13dc29c405f80be522a9d0c00700de4e829e7d3b908ea12929a6d34d0c814e869af919a9e7b0e9c1e24007800e436a3efc72109cd001e8c6919d000e52a471484131e7a113c3ef44a78b5e129a3ffc1a5229d1f7e9d0885d0ffe215c4359413233e46642d793cf094e11cc35b91a30fbe52b48a547df8c4a018c3ef826b04de4694313942c9e7b3cf48cf47df8fbe030279ed1a11c52104c003919d2742215c43585af094e1b2c8d54007800e4632424c55709d1001e71480070892466a003d19f11be38a4209919b088652bc8ce884901ee038405280611e823cf48a58007233152be8ce8e29082652a40368443011a21249c3832f28011f7e0d187df040521268cc91a1109243faa45c1a501811296a4584a4a95b13e40b38b14a94f134c0b08536a79f4e849e784a28b8700ec269853b110221fc9ad93bd0b860f929d4c5af02ce14e2434d3a3162d1fd69be88588faf5094267c4f727510be69a3874a839316143be41c7899a0fe43028609220e13548ea412b8bd21b1c32040bd85f20552003c167034a071c3eb87e3017a030400381f90255071e2d781670fea21a443f81c9038e128c29d853906e215f40d08467099e13d4a5354ab8596139a424c5af02e62122a54c0911c51529e2a587e8909321243f254a58c624d82a51c3b52943169c0d6549fa93e440c0be9100a93f05c40b991aea77300dc9dc549d8bea0f92a4dd19f09f646a2a4cc34b0629525e02294958bfe0fd2a49c3a7034d4ed68a884f722b14ea642c937d0a7138a6a4293a9276a466c8a58e29233d524668e812919dd4ea68ce94852751237e46f9196a91f13a42af848ea91b15642dc548b90d6212aa44c5af0a71521e2d081a88d671394359548580e2102a461c0711185520e2d381aea9031184051547f834a454a2e1c5c308014c4e98983c0a77311d49dc46ef8ebe1bbc3ae547d8c0a0fd2a0cc3ab06194ed6036919d08164ed42df8e2b0b5e467a984d309233d4ed68ce93a9a33610748cf53a381d64fd40aa83ad26e716840d653338c4e4dd2994c5830b794c2627b91a8951b155c27548dfa342086c8c648d38c6608323efc2dd02a500263ef8008919b2bc454681b314e5232e53a81c115e5232631c840e918718ac20746f1a62e1bc2104c0790411213e218884e91831d849d148b58332232a456c1d526e5227e3b69308912f0f4ca3e4895879a5062447c761275122363b393b48f071e0c240477b8ec21dea0f1c1cb03c506860ca81a087bf0f2c1ef43e187960f821f3c3cb07cd222e18c9328840707341014403879a100a3c6c7630f191e4e3b187928f1f1d8c3c7478b8ec61e2a422c76126651dde3b087768ef31d843bc47918ec61e423f2c42f0fc91fce42287f2906b225c41a4873912e2252432c89710e520ee44b88648f7f20ec3df47f790761fda3e8c83b0fa12216447888490c722d44314803916a200a40fc8c9103d200646488009067234c41947b991a61ee22a5c8df0a95209646f8824911322b4461486b918221aa3e9c8cd0fa5172644f85c88a9722242a54835911a152a419c88b0a950d264198348906320d41a447b990620d22004c7b900111efe3df8008a87b18c4204543780c650f2189c3d5062550362129436a7d30f54a06421183aa08420fac1d303e94f7e3b593e8a74301a49ef539f8ece4e829ccc3d3273d4d0e1d29342a72f0f4c9cc539380f24e4a3cdc62d272d03d60cd80f48df31dac37c424383ae090a3cac7690f291e663b4879888c71da43cd420b83aa082a1ebc3d708c507ce0e981f283df074c0f741f183a607c21f9c3d307e50fe61e983f88cbf1db432f47818ece1e023bfc7670efd1df63b3877c881f0f54207429b83b20a6a265c3d9099507b60e981ec835306640d441af833206ba0d3c199034d1e163b38784a64f0dfc99343f587a60fd21f8c3d307e14dbe03c936ea8cf18d4a33542980f250a29d5c3af27554ebe3b493aea69f01f49a7538387a64e0a99dc58b267551f624483f4841307540a980cb041151ee098802684d3030c013426384c60d3c13454798e861d6aa3bc44326f551d69e393510a751f9601d87e4a8e701c4a38c63126f54cc632b868a858b1814162483787564cc23f8c7f10692225c41b48c780de083a3ffc83b0ffd1f9e175812f0e62231c3f3546f80de024a9b7c1d506124dba465c1d50422069a17fc1d505fe18dc105485390a6232c3e58084841f0754107486f91a621ba3f2c3cb0bda1f92a35c3cd28d51bc6378856901e6132aa36c07d26bd138e077856889c3138c2704e2989f238a21f2c3cb07c9170603c81d506121702a34c1d528d151ae27c8402a6b3075417f9358a8d30bf49ac420f8c6e083a3ecc1870fb150fe286943ea8cf0f5403d8511081d51962c384eaa8c718ac206c3d500e210323ebc8cb0fad51862cf85bc905f237c41783488177059c05d545f87520f12a2ec0e902c2134c01d8104a89b5134a1e545b8cae1b5c34743ff879a0ffaa2cc5dd0d5d515e1ea862b08921032a2ac1d526b1514e3a18310a8a3060404944f18f4214ca276c4ed0a9e13c2a27c38304bd1f660208092825b1d0c28c40bb80c60f3427c81a5080604b442b800711821f6405d43f787a60fdaa26c0bf2826215aa25c5cd0d5d51062af85590a251f8e46587e2858b)) (q (ReplayFast.packedGroup 6 0x44427555518b3e16eaa8bc3792a2e1ddaaa7c5852a555536319820aaa9701d41425549898a03d2aa3c21523d1551625d85beaa4f54bca935543aa7e097a3b9c3a90b3e0f0c3a787988dab1b543b95541867a0f0aa9fc60703e554f61c19500aa77130428a553983f20bbaa9bc5bf0bbf12ec2ef55098afe5422a9ac58529f95236a468492aa67044416a55318d361b42a97c33d078d54b640b882aaa4f549c57d552b8d024d72a94c8d910e616d2a93c1b117815496163804d03e5548e34180b504c91b46368879085f318bc17c55218b424c8aa8fd3fd049920c614681f91062205c13955038ec61cb41469502aa3b0e8c19983c2aa370e14a8054f5876253d2a8cc6350811542614683790e0a040c15b8821103e1f1c46a81a10ef6029433082648bbf177c1c18f3d078e542419e8b18aa2f4d2c15b551586ba0982a89c4c109cd54461ab8260aa1f02940d0550da68a4c9aa85c66917f9177e2ef950786720f1aa6ac669199120d638d87808f0720d447345dfa9b636fc25894d50b0a0e143c0935d0c061a3c2ef85e10f063a14a6a8385096e12c4a6d85850f024d74301868f0bba177c2f087831ca61754a8383f129fa1d2c73b872d1c5a39c495dc3dd0a424aeaa74c0a729d1542662d81b117c1541ea6a83850b0a541638c8780aa074fcc3c95501874a0f12a6ac4b129aa394aa7dc72d0f1d53c6146882ea9ab332425884b7093238b46ba8e8306ea15ec33494f11ce20f74382877b11ae218ca6a847ca9e3536ca7d8cc91d0612c4348849929e153fe4058250a9e335d41ba8be129aa1604a7894fd8b3a16eaa78c5811b7e3a14334857b1cee1cb493794f30aae53c43a783c6a9e3139c27583db01ee53c423e54fb999212c425b84990b3e38b47298be129aa35d4741866929d253cc73854e987ba53e4a74847ca9f30dd42ba80a729ef040c0d054f581964dcaa79c5810b7553c6a7481a0a9df4d143c754ed81960a12a5ac8dd296953ae316820aa9d3218c3f754e790f6239aa72c6350819538e41d88d8a9c313ac27394df809e51f2988c3a306564c42a6ec04d03d9536e19983c6a9b330340538b50a9af18040f754d59992394c0538be0a9a707bc0f685cb00160832a68c07b0815133e1d184cea79b4f3420154cf89a614ec9be803b109a453aa66c18127e9532e30094c9808607c2461c44911854c76039931ca98f03bc013427d80ea09f2a62c5a50355530e13b8817106153062cf8798a97f01dca38549d89ae5272310c0750c4152f6417880504a151662eb9458a9771b6c328402d805a10c48a754b9809207c2a5bc60b03dd52d63138650a86b17fca1a546b8c1a51aaa2bc04d28ad52ce2d281ac8de71bcc14d54b1808e0472167c04d0c160b3c0f954af90f213faa56c04b07e5143e2879360a953183402883f8a93f012406f424384860da2a45c65d0485522607582c7023551fe16481f2a8d701441fb545d8bfe112c44b46b3809e1aca44bc04b112d515e3009437858e07ca3eec07d0fb9504e03d87e0a74318ac9d053b588be197a9d4c28f061d4e8e3a984eca74311149f4530980564c22429c61d00ba00ac4298400a613015c429943684b30b0c12c51d98c1607ca8e9c54d0a2d470e2e5937aa3730e1c99e51b5816a12428acc13501e9455e03681850125455630081f0a2a7155c2dc514f89a60f928a6c72109d9096612c81eca21b13e420e8402a20b18b43009427041a07cc41b81f09c5318340f948d387060efc45ac35704c9228630681f091130584434c61109f21eee3dd885890b7010c0f6485780760f2c074800928b91ffe0389456892f209c17844918922154424b47db8d061b8a13ec27d0c664db2134c0eb04d24fd2310c27d11a51846033946a8b871c3c2f244e58dda4f1c39888891099001e00390da899f0cc41df44a3901620c20e3c6c12349030614b93de8177069427e8c56812b216c2004007800e467a02fc4e507f1001e00393a107f638a404a83db08a602eca1488c700de4674316820d04d6018c20985af00be45649da942510b24df429984d10ea6455a05dc00700de38a49d083fb233a02541ed84530c5a083413584130b5e017c05d936f229a05f404885bf162d02ee06080bb22b1017e27c84a300bd02ee03186210fae02ec0be914c8183018c06091b902fa170c886818110d1030603184f70fae056ca4f93a31ce902568ce8e29012a16bc00393a100c601bc20980c1118e071c316844f285208348e1914f04d6188405d41c7a3a61f5c0b3817322a6441417e9386818338a400393a1233a0254031806f082616bc0e3862d089e08348d6826b02fa1f5c8e1936f0ffe453c06084f909471f6c9be93a8838f46742d78063236205f40e387d723a64dbc8a9947f116a13e462b41c78c2218dc20084cf23a502569d08063233a0fec0038e29082618f430b84530802215c42c93bd10d64df44508095233a38a420986170256129c00388c707f638a431e845300de104c8ce86c1038e18cca13930905fa4ea48a541c7808a001c0378e29082646748ec85af09ee128c9d48e750a6611948aa80912746071a04ac04507a6185c031840110ae21ac04a86c1094d02fe2ea868a812b018c200885926fa215ca09806f03aa46d4106826b018202fc0d18095004e522405d914aa91301bc8da942726de04cc9fa949f2612) (ReplayFast.packedGroup 6 0x15742aa8fa50b6e16b44fb47cb9d9606740cd83eb006a009c36184770bf61b7432883d51f0a1144757805d07a63e047c68417006e1f2c3758f7d02fe0212375cf8d07aa3e141e98f810aba15542b187530ea23e742738fa10a26134427b8a26806b3e341f586c308ee17ec1a8855d06b215540cc86eb1d5e00d47c284490ca21b747d285b71f1216b44a483c512e606cc4e9403587d61b0c23b85fb006a104c20e8c8e806b1bac7578ecb03a63cfc01a81d51eaa0fac23b85fb109e211c1098f7d130a3e049e387531f3926162aa8563089e1d4c1fb87d909d5213e0ea8f5500d218940e98f3f033606649de8611284a100c7908fa109e6056418082131ef91bae0e98f3f03aa08547aa46c383360674a2243eb88ee17ec765836306a200a41f58f81197a3abc7c684310d861b74375884f0baa18b431586290d1e3d547c28fa104be016ca06804d10ba3c043e881750109213e7578f811f1a10c436e85fb0ca211147c2805d28661f2e21887cd0f964d6c9de942b281a3e743a68fa08dd71b742fd86eb095a1942375c36306b2189c316862b1f323d541408f8500b62614771809704de5132361c3eb1f0232f47578f8d0862004400984770bf63b2c7c493bb08ea38cc36186d70cae179434586eb0ede1c3c7ce85f5109d1b0e7108f990c9e3e247c6855d0aaa3e942db85ad0d86398a710cf891f1a15742aa8fa50b6e16b47104e33997a037c1b18359033a0664313862d0502034265ec3eb08ee32f47c64ccf8baa1a4a65ecf8100823c0476585550ac6134c2748cbd1f124eec23a8429011a387a65ec5fb0aba158c36e84510ca218ac3148f851f42144c20b84f71c65323e7c488518dba19421f5c4771d960d8c1a8805104be013c78080451d5e3e340ba8851008a3abc2fd841307d611047c2885328b63e62428c0451d5e013c2aa856310a21b7424393970d221c6427548519f1a3e2421b8fe688ef0d8c1a8826508ee3e5476588511f020114757804f1e023e340ba80511e7e09242ae85630446087c10a8cbd1f223df47aa820f285218b47d085171e42509c27d8b651542333c081832d191d32f60228eaf00a23cfc02785550ac613ac111821f1f221d4c7be48519d963e5423b80290ace15542b183db0be611e424a8cbd04923cfc021804d1d5e3c047c684e9086205d401684d31612214470f87d1010a017402d80591f0a3d54790935f080a0504a134cbd8aaa159c1ed84951d963e5423c847706a20d8c13293d1009a3c041ed85550ac632f47c6559b8c1657b29e8c5550ace0f6c24a8ecb1f2a11e423b802906a20d8c1328f3f2be63abc02993d11d5e3cfc10f8f7ca7a311e42f9959b02b6060c7c68f21086201649e883e2ab3711e40cc8a9b042a3d54acd8f2102d63e32af9cb5f0082067c78055efa6aa0f8a7f3c1992a4d32f627484d319793f467f38fd1086e3f527f3c421084a3f9aa23c05902be511a4c2c19d0332034223bc35106c609942b3819b0aaa06747ca8ecb2be63cfc1248477130a125223bcf3f0492066c0ce95ef08ee11e47c48f8107a6009c0ea85d31eaa0fd422695f5842a3abaaf9c35106c60994af8c19b033a07c40e985d1004d57be0cd819d1302260c013498587a62614013488d8b120e2444647bb89ee1eeca1255ed859207baaf5c6a326f519ee337867b0bc957a61ec83d50a2945363b6865b0ad1044e089914cabcf05140a58026abcb164c3b181950ae620caaf1c6790cda1792af0c3ad0b4a05340d555df8b22164c70755dd88b611543159360abb70eb409c81a6abb3169409d81a8abaf169409d81aaabab0eb40a481a684ab157c2ac8516849f09541a0824ea85f1b64a1755d3a4364884218905eaba3029405c80e0ab9b15dc382877b27925732ae7c65907ad573625f852309b9572e1b7957ca6974d2c15c45458a8a119c26d55c987660a1e39d85a30f310a0e14383570505223e2b79529111d56f635295bcab8f199c2bd95c58ef2236cae1c8432ad5570610c91f2ab7f167cadec3b308c556ee1de930d0f1d56e61d49340ab6f16149ae55b58c6e082aad9c4c901e91dce1c285850ee61e02ad8c385099d56be1c29540ab5b0e149ae55ab80ea4e12ad4c22f0cce029c1285189845e07e413950f5a312069487a5573aae62352ad3c69b0742166c3c855a5903e0ad2ad1c3a907851b4624f86d0ab43181c0f855838afe19943cf95830ef155ee1bd94f90e0a1fcc46d957aab3f15ec3bc559d845e52f2acdc2fd00f24daaaccd3ef0f25565e41788050499565638d82d2ab270ce41e1559180f24e12abbc375051a0c6c0ee82b32aee0952ac7c60703dd44a638281032251563639e8798ab1707e41385589862e0f1aac3c2a5034156162c094fcab0708bc46788d71022202c3e28273049a085c3675581902209daabfc1ef0c16181c3c2557d845e0942abdc6690af61deaabcc57b111d55de40f8808aaeb12f48ce55178e0a545aab9c87109b94fde10293f6aae319f433885e4aadf0e5c3c7556d86f21c143bb5527aa4e3112ab0c69b1181549ea9395611bbd553e1c5954ea65312c499455678162559aab5c323077955a634d8790aacf02b40135565851e0b52ab1c559092555860d98bc0aabf18141fb555d86e64ce43bb555b8b0a2f22aacc3bd265a1de2aabc38b0b0a1e02a71d4e308f555569f7878eaaa7))) (q (q (ReplayFast.packedGroup 6 0x1b0c7b882151e9d1b0e10e82231e71159e75582171d510a262b3808706b20a241a883bf288916f6303825d03e1159e014803f06b20a241a883bf033615742aa819d0332159c01380d90b7a4e522b3c35905120d441df896a851315742b1819910ae0614678828903aa083c4f285170ace02444648ed08acf18b419a94268513215c0c2855d0ac60a242b388f91185159e678828907aa251c4f3428999e20a240698028851333c442b891b012217ec0c2855d0ac614541b1835906be06643a8831501161b0c4c28f810dae09fc14485671ec63db47e28f5e9237215c0488857030a15742b1851519e2066c0ce8199185a549c71083eb1dea001c7a58e33083a246a678c08710ad30b60cc8f711ec63db421195268acf159c7748fe11fba3f5413782eb09f633c22b3c55d0ace15542b181991dbe405477982eb09fa06946164edf8332250c7768ef709f20bac6dd494384de524460a42898aba0d8c1ac82890ac614547978edf1e3e3cac79a8f3709ee09bc68e485790ae250c0368f209287215c0cd8199005200fc04986c301b2250c785844f26be3be40a8814f06023c1a77cc5630aaa13a42ae85b91e5a3c9c7978ef90b5e4eda785c9e727263c824a1c25d12853c1e2ae85630892144a42bc857001600fc0144ee38e360b62719cff3042e3db248dcf67042e3faa42bc8571dc638cc48d8f8c9c67215c771809313ca07547194ee380d601bc03889e71f121d442ae81210ac614741ac836304fe3b8c7c28f551f323e8413784fd1a3938ce22789e793ce3e4242bc8570c0e38cc0f84ed38c5e1aba719c25d27a600a242bc3eb01b200a4044806f00e238cc30381f3058e215a719c3510aaa4f6471985fb0dba19443a985d50f021a32719c1992a4e3e447aa8f4908323d2a42bc0d9005201c4037808901ae0fac18b85550ac6181c1e481f309de00a402a81210aba158c28a8eff039a3e3414e8e331dd23eec7858ed3012e215a719c1991c663c1c7e2c4172a4d38ce27c816128b638cc5384f4b9fb2085c7a54f499e92085c7e24eff8ac61554274855d024214547b68f631ebe3bfca2dc4f909a6058458f544d8c1651fa4a3c19b033a251a4fbd4290c5a15742b1807d13ed51160cc9437a86e2ecc5a481b714d950dea1b8c3703622baaa1bc1bd03662a1aa19c00b01a150360da8c34a7a306cc62453cd8afe0dfc3bc53bb9f22109c7c2539592ce27240dd8a0e9fcf01f49ca4fc19016210265ec07d0c7232f27d4c20f0a2d36b67aa821d1f2134366868f5503f236b27c4c0190036189c47a4009801204127c0c5fb0ca13b46a938e219da2388420c842f1fa93b467dd8fc508463f02710ce211fb10fae3028045089a0faa719ced11f52067c1638f069c43105c7f9496b833224fc4b581b3139932f6a3489f6991f0404ae649e5833606741e98045004d251e0e98043004d250e02195f092131c3c37c48f98ea2145a47ac5fb06be158c32b85e50ea61d4437c45ef995214465ad81b5180511de34785d50ca1023e047842508363f02047cfbb08623f5201ac04f280100b632b93d4805300d47c880291efa00b41128eae805b00d47c880291efa00b40e98510805b00d47c88f8d00523b2c0478f7d06a20d641df802c811f00d47c88f8d08ee3f9c2178cbd1c4100b60be819b033a00b40478027008614461108f3e811f066447a88f903662422016c19b0aaa158c0ce808f004e0f4c2e88f8104423cfc0f9802d1e0213a40cf84d3128500b61ea8f8507a63e042ae8181059e044479095e91f3a13e42688a2680533e3401a8f911d9611dc0cd819d005200b471085ef1f4214447908c8f13ca231c0c38f551e02067c719802707aa251c27c8f8493cb11dc01a8f911f1a00b471081992a4e066c0ce89e507a60f5422b4c8f9d9600d47c8802908ee3e340168e210bde3e84288819b0aba0674af489e5804e00d46478f908a23056c0cd8199030a0c047578159005613cc2888f850c2e01749e680848bdf3e440cd855d0ac606740cc872b0bde0cd40ac851307aa3e222f7c72b1f22066c2ae8563033a3c8428b84fb0bde27947c4c027191f074c0ea89e79e7e085c7aa49e582b60f4c1ea8f811f0a115c03387bb030e134c78045ef833606744f289e7004d00b60148f8d006a3e442ae8563191e3d541078fa11f123c8428b802d0826108c4648f84805b13ec0cc802d1d5e023ca93402d8bde066c0ce82231e7e3bd40268f811e0200b49a894a69f13066c2ae856303320bf40ac94690a2500a601a8f91033606640148151029e0bf41808f55191e158c2ae851307aa066c0ce80271c67074c71940299f1a066c0ce8f210052246c1e98f89004e07547aa491b833615542b1819d1f024d7c78084e909a6058448d8917004d4d7e0cd85550ac6045ca5581149f1300d47c8819b033a3bd4719c2171e7d3886209842f086a3e047c4860507d500a67c680351f2200a46478f54997b01147c04c8f842e087479f80431d5d00a60148f850c7215742b189f7841e145c9b0402980523c847c8861708461844033885510ba4d6c3e889f71d5e05ac04249f7808a01047c087e51e0117be2f685ef1f02014479f484f80ba016c02c8f851eaa51a479047cb844a088c7be94371e7d0fae24383f4806b3b2c2b3819b0aaa06741f58035004e0f4c7c087cb1f12123c23a8f8d1f12) (ReplayFast.packedGroup 6 0xecc7b3559f8e7a36b2ac0c4d1250955b68378f3723e555a62cb8f009e1719f478545038a46140aab1c743029a0c3aaafc00b2709554eada934f270a01e428c549d851e079c41b876b2939552e0a581a8aa8309c41a382ecaa6315743cc551586520c7c56f543ba876374a995c5a7275e36b40d581ad0d2e1cac09080b92655150e2a1878ea9f707dc18854cd871220d2a58c389288952ae1b8836f16cd52863408c2c84db09b43c6549d851e20dc1d5876d040d19be33793b4a92f1c8408882d69ecf1aa43538f66a923189c2f254838d06098a1a1d3af0d3a0d0aa3fd317023d51ee69481f91b893f561da85a71fa9518e8ef94eb2445516e0fb80b904e1511633f939ea87707e469a5439809613a2a1ac54f0abe1252a18c31f137550ae2a69562a7c301d410653d98eda08ec1b441e7870e079c38f82d285d30ba413953d3826e51ea795c22f1e554eee38f82d6a76f04c4aa4426d868e09b417740cf83360a4499740cd819e03329afc1e5021a0b5a984c1f923d9453e86f95ab23bd443640587ee8fb712ac3ed5015a44a48b43b892289fe7169c9914feb8b1a15a27f0c8a109d93f761c9839518313f66af381aa9fab22b403a94a09fa3172ca254fc580f208327ddc31f1b793ec60fc831f23bd3eb61ae834f05a5033606680269f4b174c2e8835d069e08f416a82d3009a3e8608380269f3b06ac99b81549f332b7c6e48125185d3e562bb877a9f130a4c37c4f8585a60b5402681f0931726244c585e4948f291452385e49efb19946604f7185261c4c9ce4f6d8af615fc5e94f67870e4cbc99f82930bc93c7e2c383e91e3e139a795d5810fd11d1e3a38f2a9ebf0a047af82849ec70e541c88c2e9eb70e4c7ad4f5f80ea509a7adc39119e53d56149836884cf099c16c4f4f83ce098a7a5c04b07f13d2600e81549e8b1bd42f24f3983f247ca79bc06f27093cd66d68ed3275d0aee15d83689e5f169c1da879c9e5b1aa42f24f2b8e8a1792793c23b27693c961d683689e43202cae54f1f8abe123244ec6632b3d1d0608884ec840f179439b82070619099e1ae82668dfb1bf444e47378e6e1d042f24f0b870e079c11b82609e0f1a7c35185e49c430e7ca98485d8f4e3882082c0390209151621d885c8a7b14f42a24f01873e55a2719c5911c65323e1bc8c8e90a71084429406780ce443201dc03b229d02f607880bc9d9f0e6c7674c2d871230b277fc5772ad93be61c295a29def18aca1a4ef5886250aa779c03b2939143e318850e9ddb01b4a664ee98b0a554212cc04904b1225603388948de70e9c9b942c185821bca02fc60900bd228602888a09dcf0e14adb4edf889e525a464c07d119107d602881f49db30e9caeb4ed78b4216ea768d383058a097a767c59729f53b2e2cf83af0f313afe2c184af0b6d3ace39084ea9d571a949d74ea99db23b5c2b442e9a62a1e443c6854305d220ba019d527076a279a004c09700660022719c51f0a0538861cb95309b5b169c1da87989a1b1c84aa94cf182720eb41854c2d8e361dfa521c38513ef0e9caa049e7835a549a4f2c3872a2a0b4a344c689273d26161d986a50f2d25ae39c943886870ed42d393af0f321a84a1c42f5876a520a179c2f506860bca108c2110355041626a82b1020923d6023943129611bce07686f290bb17b49a6942a909f181c12d81f080bf013c02f47cb889e518a3cdc4b30ca11bae03680eb03020552329c07301a1158e0d98dee86bf02d434543598bf62142144c01b27c1072e0e081bb14b905a60da8a6681bf10fc047c487270501567ca802980aa037c6d681690b7a00a403e805501be36b40b485bd005201e404741699f22088c79f40df85123aba047c055011e4eec7908f851f22213c11186171e7e100430385bd10ba00a476587d1001600ac04287cb02be3c02047cf91044a3df202ac5fb0396074c2de80290036023c31480550cae1b5ca1d40559f320a240e585bd1d5e0d64014865300fa3e1402a84130f361b747e840558c3a0a240e585bd1d5e3b2c015802900aa100442e87d1010a072c2de802905123abc1ac865300ea01f406f896b02d23c821acc751011f037c0478fa081bf0a240e585bd005201cc06d408f9e42037c1af83590c5a0c542ae86270f3a072c2fd85bd0052002c0f982891d5e18b432982c928ae189c7cc836306b20a0431585550ac6191c275955f1f4a023c3c48d0c81bf072c2de8029001645542fd81f300360a240e9855d06b215541af85630a2e1baca2b8f8905921e6427586f90bca19c433b8f8129520cbc19d88f51f323e943c480df00ee3bfc1758f8509fa373a06fc02900fe111406f48f586c60d6403a828504151bae2fd81cb0b7a00a400581f300360a2475781d306c60d641af8563061e194c03a820b050a195c2f287130df1194e7aa82191ef916f602485bc83970a247578289130a3cfc10f8f7d0dd6072c1b1835905fe552c10741cb86b2157437584631f4a3e64a148f21039618b40ea85fb06be158c7d089f70ea6186c3c48f850a3a3e7437c83cd09fa1bb42fb86528dd718b40ea86eb11e9194e3978a430ca617924c2cf552bea3cfa4b5cf251dce3eb47d88ecf02d64c2242bc8b90e151b0e42b8ea91d56084c75945678d86159c75f4947808e037248dc1b911f306c45ef485790ae087c10c8f3890af3d6c10a8f448d87)) (q (ReplayFast.packedGroup 6 0x5c9c8ef91e9044a4142b93d72720ce086c82f5727843a0864911572580e601d4b03572380e2038ab90c26f24b95c7e0dc8906ae3b496c8618249233d5c6e1c882eeae33479c1709164aa730e64a9c4f49802a3d22b2ac01700160472388c7112ca9201eabe88071e015a0e2c49682ae2f0e4c2cd87a70ec60db41178f0111c223a49ab941d10863cb414f83bcaaef0d2c3cc51338cce55da866d0cd033e44cab8ad35704995b261cd83750ec65b22b89c22f04e55c460ee90feab071a6c1bd9582ae1f2284ac7970da8061242b85d36703255a3e2aa968f00a95c260ee91aaae0f302c0d88aa2ae0b465ca6e911cae07199c053824eae033c049a2889cadff2cd463881b117f55bf6146941cadf707746a856f983ba452a7ccd1692b1e452a091c1231f315bde1fa84ecadeb0b848b856f3860a0da2a61c3b52b3e0a1c0aa4305860a530ab78c705020640ca98bc3a92d313d1698b8f450ad1512e313944aaddf0764011801902a20c52b76c6872dd71c5c3bf56e9819a3b4ab49c6732d25530e07886f6a7df35ec56685231afd1bde37b829a84ef0a341bb8195045e0e6413b94c31026205429f87eb26ae20a40d0824b05560bc23c9c39b0e5a1e4c9f79538a9ef0ddc2bc94f6adcf4e1479b807903115b960ca8197169d5b8e44d8eceadc30dcc18c8eff2dbf4cb49e056dda63e09d2b6dc7212a655b66b008844adaf04a441c5677919e21127ecc5a51fb10a860ca967705420682b6ac21d23e55b4e1cd8792ada30e0ca8e56a581f65a923bac1dd19b9091e1ba8247055a0a7c3ba56cfa96e563c3bf56cd8e860542b65c3852a395b2634d822f10615b1e1c29504ad8b09bc8f956c386da0adab57c04d04bd150eb578d7284db4c543b1854304d95b061b98778ad7f4194833842320c55af626480f506c215a29e2c63527895a862e596a0a83b08bc1ba87b89efb0de43bd4ea18bae5072153d3570f720a9c1264e639cc6399466f86671d41398e73186631ef9398e7318cdc8d130e2c344412382462c5ab5dc38b06d137466e88dd2ad73181c34556b787de014ab5ac73b28355ace18e82f0a9e30e64a7856b18d02594c3bf56af863236f2b56c28d05695aae3d18c6ea7e30e6c3c9872d024e4fc2accc39b2b320bdab54c4e909d61c741fa56a7863a0aca3c9c5970f255a960808be6ad470de444e56a18b9a1ad2b4fc7430eb958f6b1e8a48aa0b1624a82569d9d02347c34d8e7cad37049c41c569987060f12b4bc67f0ef95a561c883971ba95a4eb46896aab4b56941a4568d8b165a32b48c7190eb15a3e33095acad1b1a14b45c7170ef9170e2c5939f0f0219cc34285c2ad1318ac2f25687869a0c3ab42c4bf09b55a0e38c877cad031a5c9d7561d875a5872150c2ab0542128e251824aacef0dd4b3b567f903e0d22b3ec2a504954c4e1d1873d262559ee26284c3053537466ce87ad1ba109ee1b4809f84f6027ab3cc3990d36165ca8156778fd21fbc417880b068e0a7c125483987361cb49f88ece8eeb20e446d8774a0a7576c09c905319e159d612f96738c0e09e2b38c20504fd59be14a8368acdb08dc99e966b84c20124b34c60103e5599e14b96658e224f7a13cc04303e509d613c834504e9598e3a1814128a63f9c28c56618afe040ca8b565f898222fab2ec6290e9538a60288e28acb71fb440f82b2acb3005c08a5657acae35041918d9cacaf0c6c18f8d50acab1c742f2565384ca0984b28c04923b1227e44f828887b30f641e984e68e1b012402382d08e130e24ac945c58e1a17143844f2d86de0932353c6a71e59593e1b78250ac9b002c08b564b85aa01341695649ac4a1dfab23c3890e4e16243c25645808a1242b16d62d00860b42a8ad5151b3a0c845784e638cd2398ab21c7a319c1048e093812318cd59061f493628c07180c346563f8c865852b1ec9d30f46292a9fed3fd0ee958ee9129197049242f2b16c2d12c5a07c2b1cd3fd04a51e4e3968792840f0a3c38f8713040d58de2ea868cac6b05240a18026ac6758c403c827e9eab1dac7aa5631850a09fca45c633284d027e04f948aac5f07e48885563875a558aa5cd62d29720b42ac6c3af2b1958b6168860b05a958ae1d6830cac53165c73a4f25851e3c92b13c57b0cc61deab12c2d30c0e3e12875d0eb0492436a41dc041022d152612894bd101a152423fc83b08fd0ba61cf881105d109b61cc9315104a09b441756238c9e1d7ab10c39f0d3609dab0fc587091958762d2814d035d4f861cc839f1ba9415e11091e8a0a74f841875041a0a641041109056ac3706543f856198d421e5a337c69d0cdd585e2b0855309d1585631b8756ac1f2ee407e8e02aa8f583c8d0954720cd583eb07821d04464632b09c06b00de09fa9fbc13d27ed0afe1ae82bf04c1584683791f3042a46aab07d043042e4142b06c3f92952012c12f4725870e1c94343877eac1700549c256098d021b827c4c4c70e6a1c4c7c4503f8e5a049c81f5607851e0c2a0afd12d02be45c2b02d06d20de1dc48345603835601cc0d65601919e57fe98a8eceabfb3ac47bf82251f2557ee7bf8f5904323ac29f0c63727c157e64708eceabef132c2b454cf8ee241e22fcc5f9299d57d68ff905d043e4652af9c4cb229957c641482f2abdb5534ada8796abd30a1413f86332b9b01bca1355b7a4ba496435c925a9ecf) (q (ReplayFast.packedGroup 6 0x4864314877124fe105c2189289081a41dabcbd285253e5dc620b84312ee15e2e2ff85fb0c0247448e291c923ae10c4461978aaf2717fc3a8874d2f1b4a043a687510bf6193430086490bfe48043ba97912432105c218978ca16b14843d192fc998742d43a687510c9a180432485fb0bfe48043ba97910c52330cbc98e050e0a5e5c18d8d9f0e861cf47058e190a424bf43d093551c215e5e90c841708624a2c2069070af271d343a886490bf617fc900864d0c021dd4bc88cc30c520c8c90c841708625e34bb8929f251241dc3d188c30e7654eabc6c74d0ea21934314928b081a41e2bb8c771253341ec94ac40d2519330e6618e05064643469499280a16b1d343a8864d0c0219242fd85ff24021dd4bc890b51c0a396c19190cf24324344949d2850ee249fa90cd771252943463a687510bf617fc867864d0c02192490087752f2210a420b843121a24a7c94490770f46230c39d9796a1a31dc423c907b2526036486850cfa53a4a649408429086211e4948907901b2433a85ac7052432330c1ee8df106461e8c94c97970a425e32661c7052eca4a0429083230636382c3a18d9e8eeb30b4b4196ed2d1a1df42c287751c2237c46a98cab1bca38141ee81dd0a5646f23bac775178e358471b8cb71c460c8c08181dd014e440447a90b48eeb1dd4191831f1b0e35f46a197990a561cf495e87a91b1d1dd6661979b2f261dd42958d7caf3746dc8dd91ad09a216c47474cc3a4fa46bcbcc81dd19a60f7466157999afa0f746b647758eea361abcbce6907ba3a52bcacdc707ba36d2bc9c1dd0eea14ac66948c986960d34a3388c9061541c683884d120f15e463248e82a41316042735205a412105c90252c9a0c2105c83151cfa39e084c9085219a5fa477495192c90a42084c1ee84171cba4864bba92e2af1f147c3d08e3ea5df4bbc3b890852382087c940578d8e763972977d2ef210d38fe725873b1c7d5e26bc4978b0426533ea67907aaf17413c3b8904caf135e243b895f5210e232420b9092af13421482d841711924242bc3c73d1b515e162af855109cd5e0e66986691cb554ee6c787051d294c1e2ce953aa3ab5dac98350aba1564752bc0c5ad23395dfe8e685b123ad5df65918b310a562c02bbdc21f23451fee01e82132ef648643fd84d127020f9abbdc1e304260ab490c5779a3924824109928caec3161c273535589625d8290bc03d09a20ab490b52efa38a087c9425215a33a4acc9779215007a134490bd35507cd48568ce92ef055a4a4a900c751078d42ae94e82132429416693f82132401412e94f91d70426485a81ed0ab2152420c82590770f5600f4109905926de40f40b69475082e423cbbbc8c92eeb1d0ca2a547589a251d2bb9d771239e087c84f51cfa39e1dc48e85771a5361dc494c5211a4261dc4908576fa39a087c94a564d802e5932bb6c0b504c55dae97c84d125895da63a59767aa42549abb2d2b9257a1dc495b509fa13a42843b8909eaec71604a89575f8b025d7abb0c583283e16dabafc4e70aae16ea8e4d1c9082e47127ecc3a71fb14c6e2c0931aad370a34b4d5533851e0cb4a99575d8e365ccab49d6832d2636b2badc67f2d055d661c29444aeaf0c641de575587661e5aba9c62b08115d4633993b4a7e71d8c11793f31e015d3e77f87052ae54e3e03a938eae7f5cfc2198427245d5c860f681ef0016172ca1356ed87165bb2b14c5932c514ede08493b69edb15c47b655038b023b5a79ec3831e79143e03d850e86c70d8c02a866106a20992418c399106109a61cd950280e701cc13454c7873633b23efcb55037e2a4a1ecc72107b2044c3ef94c709d9042e39083ed021613aa67cc39707260e4467c507fa0fe10ac84d4a81950206fc5a150e7a1ce5c848f3574d86fa1ddaba5c1c311ed5c7e0dd971e825b05040964fe182221c847f09496a0eb55e45ad4b47968e41d2822c1e52089525e19d9496ae93005400580b6944f14942958a268523041c1485747a0c2478410c921aae8b147c6f157438c7217927a5c48b1e955d069b78512ae7f48d420d9242ae7b496483282252441099e13383f2ae771de446883972e7320fc1de5737a0ce418420c9062ae6b157c2a884eaae670e243c2573186aa0d2c169572d83a65cb215dd54705763e4c758972f843a3d62957c433255d3c960cc8f24ae5b075c130572ba8d61242148c4c905215ca69c183f12732182416b55558bfa1804169540d8bfe0fda17bc39b2aaa0bda965d2cb15da149c70052cb8a5a147c5774bcf8ae615bc2b68bce84cf014413342bf870e0afa906d19f23ce085483251f98676064a108c6370b8208428d8c3f5002217928c9c70d016d02ce0598026a2b3174c2f0869285230a448ac4ccf8b96333a085c10b004d463e79783b528ce06aa83ac961036a24da5a3c1bb038224b25a2d2cb25ca109c84a41cb839650345d841cb837607045a34169839605a40e58a83037e2d120e5c1c3039505a60dc8168a09318141f84f4b8c0a3d2a7d0c0411f42024a822c10d00a50b0e1b8836f06e62daa15dc2c3057541068249075208a085c1119040a0eb4124112821b20814116822821d231d412682490750426087c8205075a3f2085483a5049a362464c10c9048a397472c906821704464152906d047043a46428e5d1cb213608549064267870e012c0278266ae4f) (ReplayFast.packedGroup 6 0x1e9c94d8d7d2ec638e2017ce4506461cecaa88e450b02556c71c8103005e44bc89b84d1226100be72285811c722cc4720859f05ba2e7401781210252311c1da81aa87cb17342e985d107ca1e9c3d88b010e7a2bfc4648d630392357a464c31f0e761cf461682d72e623914720859f08c65d7c71c8b9d1606041c0868b31005e04a44648c46966346dc8d684d1235d00be5988ba90dd641c410a802f26de47f4a3a91f4975345cc268917a973b049c29191af166345d49b786eb23ee08548394b019c9a30b46b243e58bce2cc41f2831f16022bfa1f2d29b25464a148dd8d7d007a17143de83e4960330b439587430e7a0a3c7208b011c9a079c2cb8329072e32e4add4b319ac65a0cb76968d1aba322c6ac866723a92c066168b0317920704bb38e4495ff36ac6168d3c8067044c314874d0ea2193430086490bf617fc90080331bbe356c1919014806700cc6ef48c9add2528a15bd4f50d5d00ce14e85e70e561eb401982b7063e0ca456b87430e7a0a3c57f8b0503ce0e5c2cb8a990f1e199453484f591c223449e642b7a1a24a7c8dd86630cca00f4af7403385ae5cc42e685d30ba2173c083810d292e00cc16e95272bae1d2ca5196e9275d00ce3d68033056e13d433281c116ba2e743bac28f03cd13d68ea81c117850ade6d38e35051e47540f38665196900ce01987431b4900ce2e685d30ba20adc2cf84632a4e5ba401942b78b9e5da2089d2010c92193427a81131bca0ca418f8b011b522f1c0e097671c85044e27a82b70e9a1d4432686010c9217ec2ff92010eea5e4446497651752044c194831f1862330c2928d5316465d7c5984d538e9a17ec2ff87510c9a180432492010eea5e444649765056e2ea427a811306520c7c6188cc30a4a525c6e38e8f1aa61cf41478e9503ce1e8cbc192c499873a24a4b8b2a986314ac2908e991656372ca908bf1036631a2089c1130a42382a5d4c74d0ea2180432485ff240219342fd87752f220adc27a88c92eca37447d682d70ba617443a18ba9022614ac2978e1115e616740c085bb0b7e153c2a8851500e24e8406c80a31f412ea6b98831f19862ea4aeb81b31861374697791bf043e420a464c4f50ea218043a6864d0c9217ec2ff92010eea5e444648dd1082e10c42688e4b212242a4826978904261d0ca2a905a9c97392c0378071240e084c8e34e4b8fc2492271fc58329f937463a687510c024804314864d0c9217ec2ff87752f2213d44648dfb1ba21cf493187a31d09374618f84cd2f2a374497e976b23a25dcc10995cd242137463d787a31ba237646c3c5832aa1354e2ff85fb26a923266a984170e9a1d4432686010c9217ec2ff92010eea5e4415b84f502260c7c4648dc7292e330a464c74d0ea2193430086490bf617fc90087752f220adc27a811306521d0c39e828f05a6232492587a31d2a525c59c4d538e9a1d4432686010c9217ec2ff92010eea5e4415b84f502260dcc16b80f70e56354ca4b8be90afe0c7c6e387430e7a0a3c7448e9503ce1e8c2cb8cd32f164be4ab7824911c21fac0d04d538e9a1d4432686010c9217ec2ff92010eea5e4415b84f502260c7c661873d065241dc59c4cc386522b82089d7311c0a525c0898af301060c846cf87431c1614a484f809300da01bcb0344f59aa61d343a885fb0bfe1934300864924021dd4bc890d124320adc3958de5198638dc6be978f0f46390c71f8e4b2f0e48645e383911afa1e8c725859f097e15dc1b982d701ee134494e84f52652388a27ac1950ec219a42368479196e06840f387e9051620942a584f505e135f6ac092a29aa71d343a886010c9a19242ff85fb24021dd4bc892190c52354c93f978c9aa74a1420b84312531330e2ff82b702261d343a88601292e17ec326864924021dd4bc892191aa64a046be841708624a2c66190789aa717fc15b81130e9a1d4430094970bf6193432492010eea5e4490c92931aa649fc6be4d539aa635f658081bd178d354e20b8431251a41ec661c07101250ade3a686490bfe480415b8d5319862e540e0975f1b0d330e32482b72402354c3a687510c9a18042fd85ff0eea5e446be8cc3216a48642689292a16b35f46b0831f1a861d0c39e8d812a76148483bc7a324c5330e324864d056e35849008d530e9a1d4430085fb0bfe1dd4bc88cc3063e350c3a1873d1b0242d46c74cc38c92193415b97931ac10ade3a687510c9a180432485fb0bfe48043ba97910e560de46618de50646486483b8e370e0a4a048db92a309a61e8c7258e3f0e7a1cec6d48391051a0adc40d882511160bbc27c82152516230c8385077a0ee07045e35077aebe390a661c74d0ea2193430086490bf617fc90087752f22330cbcb90cf2f325dc483b831b055a367c8e687432f3941de90c91b3085210c40ee928f20ee32ac06c8262aee31d4430085fb0bfe1d34326864924021dd4bc897990c521dc4bcd977124315e6e3a687510c9a180432485fb0bfe48043ba979106360ab46cf87432f155e6694982ad238a1dc48df50cfa19e0c6c6cf87430e7a382c70c979b25fa1e84bcc579d9c165e6e2929799aebe3842867d7852432433c9408df10862161cb0f907901b21252bcbc74d0ea217fc191978d0e9a1d442fd864d0c0219242ff92010eea5e4419192190c525e5c93fc74d0ea217ec32686010c9217fc90087752f22))))) (q (q (q (ReplayFast.packedGroup 6 0x1db43b581d307a618342f243df8be2134423983de95ff185c30c8f6493cb0e143c049478c124c6a464c7a92add227e19c93e2906b01044a347fd8ed23d9a3fdc3890b0a20d23dec3a90f311e6e2d083a70355171e16496508a6f21a427c85c70a6e1c2c45b88808eeb0e1c99793d90d5d1716036804128a114363ba87fb212514262869518841b104c017874d0c5219442848013001600442e2804f008a1e6cbbb820d284e1ef439b86dd0db608fc9da865f2e6a4e5a3cdcb010a121714022875100a21e6a3dec7bd0ffa4b5421092e68ffb109421b92ce8f7b428484c841d21251e6eafa82190ff900ce01992cf255a10a496a45c588261714bbb87f88b8b14242e284130086002c580889f0f361ef245cc2ab055a45223fcd2630ff2492a44fc62926f5171631484130a12002c3ba906f26f61fea284c5c50a1241bc91e843124c51fee956843125a9142658085c50ff6142485092d50fba08649094509882600bc1fa85c50ff641bc21b8509090e495a284c02f07ee0fd42c386290ca2495c36d8483249600bc31495190fc21cd4284850d113d1ff6109904e8ff7498c212906e8eeb1dd4850841b25791dd620b8425210d17162e2877524c61fe620b923c806700cc95e841525cd00ce1fd841d00651ef68e491d08f37084c90291e68eeb492c314841308191936a1889d28b8b17143e5924a8bcf084c8f945c5a4c6104c20e9257005e0fd4314879a840756d48ff41e3805602120efc62527b9044e943841724f500ce9598417259d00be01785ff0bf618043a8874d03be078c0198dd1022610c4b024113aee65dbc84f403383c6077c08992010bf618043a686290066080c2f395cd0e7a17122f3d1cf239a084c90745c58f5a087e3cf8dfe8407498c019c5ff006648f40ef8113043e1994331803303c600bc2ff86010c9a179c3a8874d0c5210a420b92150b8a1d0cae697790ff64654a33807101b24e84a3888f5217243748ad806523b600dc170826f0c3e0f9c3fe82028b8b105c2f388c32f16485c971421f806600bc2ff85fb0c021d4431492c52096105c037942725c21d0c461403383be044c90085ff0bf618043a8874d0c521e7c3d68033043e46fc82c936f00de509c8be87430e7a383c46184f92555087e3b8923a8067077c017874d082e00cc3b892490c9a18a42064033805e105c2fd86010ea21d3401992df0f7a42aa019c02f082e077c08987ad0f3e1eac01985fb09a2491490085ff0c921d34461873b0a123a8c9048e0683c7077c01781130bfe17ec300864d0ea21d3490c90d10862078c10f802f0e9a1d442fd92190bfe434420b864d0c524a5210fc74d0ea2193430085fb0bfe044c0ef9219005e434421881e3082e10a4314821f081a4a2210fc77125222cc494541e3a99e40f20efc03303be48046fe41df806600bc08985ff0bf618043a881df03c6087c191831f0652324c64e8aa7292e1d0c39e8cd519b2338c29087a724c5087eae9921b244222e420b8b312439078e0898033005e17fc2fd86010ea21d344f282631192078c06c95d283c717ec3a686010ea227940ef8113006600bc2ff85e706460c7c1948d450e861cf46c187750f4e46ac93a923d24c6087c268841703c6149483785c50ff1232645c8323063e351439e87750f4e48f4931842924ad22e691692250d92487a3bac323063e36443ba8dda83c700f40f145c5a6fa22e429a85c509e6230c97141df822600bc2ff85fb0c021d444648aff005e044c2ff85fb0c02179c3a8874d03be496c91b92252ef6105c1099069248a47ac3ded7751185077e0ef81dd0cce09245d48b9d0f7a1b2491e842924c51ef692a87bd24612ea6ae9821f20c241b43dec3e70f7a17125cecb9d01b242fa5cec3e7109a22e42e280d921912bfe57f91ab234646643648417086246748cd9043166301c49bf4affa3a20eec8d748f5a38a477426891d0919317fc3a688c924c649d4268923c91931d343a885ff077648841f2d22909a2486a019c02f022648042ff85fb0c92180432687510e9a30b4b4196ed2d1a1df42c2803307ca23d457f8b3106462322598cd6b07ba199c91b4aff8f6214ac93148f591ea35a46bd86670f6249c247ac32303ba46cc8dd86670f6239621f2c3e516c6070466843e587ca330464687b10a560c8c94d43e587ba0f941918c910f6214ac95e43e587ba127425e927a806700cc6448ca51952328429583dd257249f415691bc806700cc6a68e031bd60774333977e806700cc3338d491bde07742509574806700cc1ee8d491bde077429591cc80674adc8df852b2df500be08992010bf618043268033005e379c61696832dda5a345d78d471bc2327c6ee810303ba029c333910711ea42da017c74d0ea2193430086490bf617fc089803307ca0c8c0178aff17522cc40ee8bc7173a1e9c5e4cd7d25352f1eb76877d0b0a32d25d4c74d0ea2193430086490bf617fc089803307ca2bfc0178323175246ec3d38b9d2d061df42c28e3497531d343a8864d0c0219242fd85ff022600cc1f2802f064607745d48b9d0f4e2c025d4d6832dda32ca5cecdab0e7a3932580c75124592bfe1918afe805f18a43a687510c9a180432485fb0bfe044c01983e5064600bc57fc7b1245900be19185cf005e5a0cb76877d0b0a38d465a88c983ba2cc2017c2dd06463914017874b1c9a) (ReplayFast.packedGroup 6 0x241678f831e0600241e48f7f00c200847c7804300120b3c1e491d9053a00ec30b87e5108e4ef430884d300023e8c10d84011eb100eeb0b8fc71e22134c01d400182ee13dc00087ba80773ed41a9855b06b6154c80683c30b7616c41dd8e028013010c7c7802100c20d4c2a983610ac2139c0048fc7201600ec0b68f33039a0b540f981ed0c0e02ea0e6c04303024eca0b6cfb509a217d41fd83530ab60d6c2b0812109f205b428a853706460efc700403b8bea018404a8f110076211c42693bd26fa073479984f9294d0736021806106ca156c1ad806d0d3206147b9809301ae03640ef84b7035a322c279815306562332004c0091f3d0256a9282c70c0e02eca6e40098c2e3e3c2b0855309ce0fec030855b0012048427c86110a2a21649be87670ed23e0c7d384d11d1a13c474540098dfa0f647c785610aa6139c04a800901cf3d6410d8f7e80133e3c79180430ab60d6c0368301030a324c06b80d9035a322c0a7829d01ce3d641e681cd00d23b947818ecd02e6002204ac4d109aa3ca47848095030a324a1ecc3d90dfb00843aa469980de0bf406b96311e6d0f667c7861700c210047c184d107b110069b78f2287b3059c434428984323dca04acf6104363eaa031cef11f92018c2f6809480431db43b5876903a6180456e89e7097212b425b88570c8e179435580211fee3fec1448fff200a1e2435d8a5285131d9c3a690051ffa1aec3b88a4e8043074c3b5876d0c02179401082890aa6004cb3483d90ed21aac02e8767141a28ec4f98401149e294c5178a4709a21e847e744018c3a0f34030876714021a642008a1d140e23bc42a87010df927ce3b38fcb201e13444f98a2f0cc628d251dca3b202e1d348094a3b83a61dac3b686010bca1d9c3b48a3b0e9a406c80886bb149e294c3d08a46947749bc80c8fcd059e3c6c80e84d30d7628ba506c3fb0ab6158439584f70a262832500c7670ed2280452d8a3b0cc63f247fb84d309a23c4c1679010978f1e7c7d349e78c0230447cd80610ed2279c36e8bc7186338c434d8e2c93cf279c03080d506ca15941a985530ece12541328e2f1c3a32c43348f96978f279c0309527019634224f3c0610ab60d6c4f34add80c2156c1ad8eb108a2250e06b89e681770d941a980ba90af1db43b380df8dba1a2a030c857178e2cc4314862d1c52104ca35806101be156c1ad83610ac2250ca2b8111061a144c6188add1d8e10947ff4add988e3af475a8ead09ee05f41718adc988f10947d982191edd30c675c8f6504323eba5e3c06101be2f1a608c62729752e762b28553091e16f424649438aa61584759485790ae018406f8ec11fb61094618485781be018442b8eb908463af242bc42708763f5a05dc0d904c9018606f80bb10ae104c06f806101762284598938306ca01ac037806d06a6548c7c38b9d0a3b3c8c2ad835b06ca09fc3b486b1035e0d842b08f931dca3d647cd8629062a14744a14b9d883e3e2a05dc0df06ca0d4c06c8f87017610647c188a107d6099205dc0df00c201ac037806d173a03647c3836500360d4c05d8f33299609941f58f29082e3cc205dcf8706b6156c0d7876d0ed615840e98c111ee63b8430085e50c52147405d8f7a98233b943b6876b03a60694608826f1f263e6c300949098230d6c1b2827f0ab606bc53e8f9302ca1da41ad855b035e30743b6876b06c215840e986010bca18a418a851d1822305c4a182e727e12e7604380618086037c209836506a601841e985d10bb207c442b80d904ca2e744288ff51fb6105c7e3406186ca15940308c4701b2035c05140618086104c049815b01be0d941a9835b06c215840e9802701ce311c06c80d719160a747d080f5030a04ccb16963104ca5b9c1f58f8f191a3d9476a8eeb1f7a3c340e680610796134c0044c8d882e3e0a623c4130086024c06f85530ac2215c7148d0d28d5215e42b8c471fae10547f44c478852105c7e948579f7a3efc20e8fc281bf104c42b80df008601c404983d506ca15940e98c4701b2035c051802719160a44a424c8b86ca0d4c0f681f30c0e0992623c8ab1f1610d47c748ab99123e4a42bc8571912330c7e381d30c1a32e47b9841328d64e0c71488ab188e402a455c2c91155311e2b086fb28ca0b1c455c2191f69215e6618413087210ec645863f044a087442b93711ec1215e1ea83fb0eda15941b3855b0aa6074c02888a10c1a38a4598938328d6091465c93c5053a18c423284cd188e3d747bd8f77289a51247bc88ab0dda215a645ccc307f6104c7e18e2928d61c8464540df99863adc2098c891d82323475d88a10c1a0d941a980df19ab225c1324cc3998610bc7c74cc39912104c6618ec100e2470c6448cc31d82104c038804307aa074c65c81f31ee633547f684291fe933560e6829d0126056c1e583650aca035c06c8eef1db6028c03080271f42039c788800909a63fd2644c1d30c023222661c4311fe933065818af90cd22a6265cc76d0ed60f54ba14cb38d823e6a649c04d2911323621a8ebc991717a42f590111fde037c7ef4c898eda1dac1ea9688988f3da47b08f6501be3dd2618cff5084e3af25e3cbc71d7a3f5c20d8fc2978f2f1c75b84251f792f1e20b84311d7123360b488cd178e06dc0d88bb8978f30f40de8b4e97531cfc2894b9d973a10642118fc2973b3f5c2178fbc9663)) (q (ReplayFast.packedGroup 6 0xf5491742bba0ca0f541e992c885130e04ad1421b944e28f42908a2a83bf0ec40d641d18036004c04941cf839e07443dc41cd8702227a0bbc57f29c64f320b6c7ed10e2136a095c3b502170e041e240e7837206d453a40bba77210ac9a640958b961754347408fae7e5cda037c7272a65018e1be86650ae21de2030c49f1c39008624d84a11ca500262c289e4800300247c58061000238a401084870e4252a2030c0011c520084450836506a61c84a54848904c900ee714872128d5008600080210c1a54942a9856109d651ac25694a880430004598803b28d6113422580211f6a3b04b0a82888043000401d946b0896113459880211d6a086cb0a8eac8043000401d946b08962cc411280210eb500ee0008b311c520a7403084cd00de1134225843f00763ad47da8fb31f6e3ebc2f5805d00c600847dc403b800201bc225844d1662023c31b8095044a00ea04ac001166218dc1448ec0811f0004037844b012901be00083530c1a22841b2808f19a900ee10d8eac804318dc10e8f5c801300840008b31001200ec31b80e68077002403780210c7a0254000400980de0024000860d0aa615841e4803a80df0084000860d0012146ca548b3100de18dc3b683d30ed64f542ad85610a2632cc450946b0c7a1f6c095406f800252a4306800928d6008431e88a100de32cc3ed8f591f1e086c7bf8e71079254947cf84d51e0501be7c780010c1a2cc431780210c7a01bc0858f03059e54943ad406f80021834004851b166218bc0108e29053a018405d806e8217002401084d51f3e02ee1e480e680df3e7c2f58f871eb23e8c035c06900c71bb4a1293e70e15008600480010042113c7c94021801222ac0008b311c522284028938328d600841b2835300c604442e2809300d601bca91851c80c70d4c1b0872105a90086000946b2706002430685610792018a004c021001222ac7c3400980423e1c0e980010c1a32e431e800880430fec24c8001166238a430685530ac20084316845928d657f4164803a804300840008b3101763ac47cb8f930b7a189c7668f9b10a657eca2b8f0302ea3e3a05dc63d000200260048e28804300847588001114219841b2835304ca38a41e985530ac2074c05a80ad2706022408594a8812b4e2471440218cc2008424c80011662025464486310dc502560008b310c860004450836506a60994040849908b202d49c140218102198424c80011662008445580bb02da116404a416d8ab61584314851302573e3c7c38fa309ee39da05dc6bd1f26189c7cd40218102198424c863d00420256000860d0aca154c2b0938328d6124cafe85c700c75494a3240218c7a020424c80011c5218340e984591972008201dd52509d50086040800986ca0d9c1ad82bb2bf9000601084990002020401d8c890012116c9b84009800200ec644972f1f250006000800919123e1a004c03b00c63e4c0048f9707aa1db43b581d30c0e17943188f9a80133e0c30980210d8201842f6864111464d6c9dc80950aca156c2a9856100110256030861300421b042f68641114a21ac253406387aa008424c8b9d0eda1dac2a9856103a602ec09580951f8e402423986310bca182c8058ff509ce13447fa84990ab6154c2dc8062812b3e0c04a807103a632e430594550c724d84a3c855b0ac251a47d44095804211cc363866107aa12645ce80610eda1dac2a9856103a63e6c31885e50c1602547bc8f6f09ce13443748e5a812b18647cf8f8f012a0f7a095c0bb07aa0084030876d0ed6074c7608ec31d6e18c42f2860b1d8a05b409588a326b60f7c75e416d9d82186430a8ead1d8e01f410795fc812b4d6c04a40bb80421af434b866109322e747c186e308e6394a04ac8a30255018e2d78e588043008401dc0011f0d00864558f831f1600ec05d806300421b140008fe4804318f400080951f0e0084afe4095812a02ee0108eb0812b018c2f4800100c23ae404a935b1146190430a8aff118e3f8a01dc63d1f16018c0008061010202ec0b6803b1fbe154c3b385611fae115c27384d102ee38e20b6c001039902ee05d816d2e5d02ee04080ba80771dac3b3803a839b08947d741778ee23f92010c0610ab60d6c010416d8ab6158465e40bb8c7a57f204ac0011f7a01841e48fdf1de60254786406380023e1c6448f9303a6018c65c86071f2d018e030855b06b63d6410e8eb10043111c4a14001804200047c5402180c21db43b5876903a602ec03186010c4e00842f240639f0605dc239847500c6401c2de8eda80c73e0c0bb847500c616f4766406381763e0c0bb847502da185c23981cd0d6e018403141cd80022e740ef900702da1db41b2835b0ed21aac358863304fd05b63108ecd1eb208740698eb081773e6c0008b9d1f060fec0b681cd00c202ec0ef90070d82114c71641df8eda1d9cb5c41cd80022e747c1816d039a3e0c2de817708ea3b320bbc001173a0fec0308176839b00045ce8f8302da1b8a0bbc4531c3905b6030876d0ed6074c300816d0bca277c4f884730c9e1db43b3868b1f2d05b6300876d0ece190c3458f97017711cc35e8e5280431aac32789de80133fdc2de8ea8800300847c98f83004200043b587672bfa002401dc60b059e0b24b0b8728801300847c7800107f6115c30b80610aa615842738eb10ece1da47cf84d10a8a38e45e38e3a8003) (q (ReplayFast.packedGroup 6 0x388e07e8101126537ae6f58e23227e10b489c4e238836108489d4deba05640a420a902c8d1f37ac711868f03622442347c023002237ac08a868f1c46068c4d18585003223c44a081011c6a53f44a28151024a43f2347c5850e3213ac34791529c6b14bc2918939128a12dca04468f9c6a16142e980110e3213ac34784ed0aae0fd425a85b69c6b5a0c38c848709d91a3e2f085d32a0a5a0c1c5868e9bd7388c6f595b11c6937ae2c294fd1dae55446f5833d1c4638d64e48e31836624ea711c5851dae259a700c31b064626d26f5c5db0022006401185e302b21d2c0c696910239379e0a094529ba3168cb5a4dc7838224826d4c1b5124135f6008802303b2074c16982d10e42045a254c4a90b7d35a6b66830c9acb248c33289249abf0a34b594d5b8e721ccc50996828cbf19b46ad84630a9a15649ae834f0cbd356e1a5835726ba154432f4d538e8e4e42142cb19093e2c1a016c285005a09fa6a3c5452706525a686c015001634326a2c5a1265108fe11f97509a7b0ec406581a69a1b168451d80c70351004e061801299ab13240a28516915708dc4554cc3846e4d94455c27f267a22ac12f4cbd8b3e1ef201ac4eb006a139a65cc5a30f2931362cf85850f3231342314cb3896e16fa649c2fd1e6d096e12b825b06d10b962cf86b085c30b9417091f0991b45bc171915c99171e042a685550f324cfc4b540998132011c0094c8987121c6cb244c4d8c5e4d7432b811e988f1cf47654c3180ee102a5e3d5052d060d341a5939d0f2e1a845094b9d8ed20ed499b4a8d951a53ca598c133027a02ca57fc6090f09004e009931c95bb004cb494a5b80263f62529c0132361293e009970a8e23004c3884a3d802658d251dc01327a5170e00985c2840f004c10346a780261a9a066c01301991ff600987fc8687004c1a14a35802652723a3c0130e8d25ae009896a805b004c0164a2f802655c2515c0131e0d1cde0098736944f004caf34a1d80264d9a509c0132bc519ee009867a941b004cab34073802601ca503c01327c91c560098714823f004c08f45e580261792013c013004d28062d1873b0f2927ce038947693e312fc2bb974e93cf01141f949e5890e537a4efd4e50a290ab600082ad1e8e3d441578efc855b3c6415682b11e09273631695cc8faf017421287d693071a64b838b669287507441f44e59e86085c7ac403d807a139249fc0011eb23d0c10a8eb0922b39ec68e869b1ced20de6188d088e1b004c1d58237051e20dc067819d06c61c3401397252ce123be1ae834f05a118a6314802f0ca117be44f85ef16ce06cc60548df83ba093a059c013015e02ca464d0fb204e057481c4835906a04522b1d2cb0ac522ae009860700590186007940e804300840308e22914b119424d80611c59158e7018e090a462bc20e5c1cb189a158c5e948a396ce199c5fb489f913e06d40dd8b5a913f2cf40e08c028d331a6459e81bf14f51a660da81b914bd17a61b6956a80271a6400985e91425220e06595da90d7032c1d8936490d30ec4a76485789420b1c78048538b4a077a2f6c59f0f2902ee2f680ba8d331a644e6485186fe0682423c5a71d491db61d1876c86570cac44147f98b263c023edd0f12d8a49ca3ddc3a526911a66a9780130d32284a3b6c32b27511dae912977b20d11d0605e83688c73237c31c821320ad1c9e1cf93f28e030ea43cb46fd830a146234cc915037e24fa320c577097e0404ba74639a3be085c911461581a2038a309c3a71045184684386112125077e06581de8c231064852460b8196528a2fac6af275d17a60e0893e8bb30ed414345d1875e0ccc39e96872a39171e1d785a7035636b418083c68acb1d44374456187020ea4ac9455d8e56154e1d681392751151639087408a6f0e2c340877e8a3b0e2ca95429b83ba465a13dc29b04f513c634095ac894f193c0494489acfe0aca1efc38107bd11ce1da95d688971c6c16ac38905a90cde19b83c6887f0de499c8efe880302440c943df851e0cac16a430b87460c2a1ecc3a72b250f5632786e887a7164c46442c7a73616d2009c0130b7d0aee2ae85ba802712dc00941d18e521d7a009c9df00260aec209952f03a100ce1d394b28027004c4e6401b874a4f2a009c2c707aa0f4c019801b00260f6410d84170776487210dc3bb2435006e20083de8027104c15d801b0fb2004c8ab82c70bb217441ea83d30ca21d4c3a884bb09da146410d4401885e105c1ea924287bf0f541e99235084648ba1ecc3d507a61fe2089d243085e48ba019c2c7022610bc1ea841708524b341e9803307be0eec943411387aa0f4c01982c707b20f7c1dd811287bf004c00d82bb08260b1c1ea83d322ae1f643a987510a3213b42df821a87b30f541e983d9255210d495343d988461074958411387aa0f4c089841d24f10d961d895d6858f0f541e982c706c30d9492042c78026174416381f300360aec20980930bb20f541e98651067648cc920922106c2036442884b321861fe41e3925b077611e46f442c787aa49041e982c706cb496420c9232858f0f4c1b28361082617442ec865105760f4c06c88510966098c8619233058e496a1b2c4130ba2176415d836501b22144b8e436587a60d86926841524650b1e23c898285770b1c15d83d507a60d6e919841b24810b3e3a88dac858f0aec218842507a6) (ReplayFast.packedGroup 6 0x6fc49a496591c2065c185838f051a5074a978949837223ea4a2c30b074e259a496c22f27851fc608d830b074e25cc3f88948921f07e417647f1836254bc490435382361bec18583a507460ea41d3838f06965b1c3c0858b06a6262452589bb132a26a44a496e5145227d43b1828d045e0dd4346c7f129f10d4e37d8011003e0c2c1a587810b1602dc01196c7023a0e941d183a9074e0e3c1a9868d136227044bc899913fa254451b8375051a065c11794f9014e040c3f48ec9105d1a363468959036a24ca346c76306ea1a344b2896d12ba255c49694f9051a08bcb0d468d836a54bc0dc88f086a70c2c1d38955036a24ba185c30b06a60f12272c1d503a613947c9430b83ae076418583852d1e0da2185c30b128a0f141c0952f0cc2046c487868d0dd2004400c89a78972024a4d1c9a3149a199c4fd49a38cd219944fc494d937e19944de494586160f141e38381128a07540e989390ea6551a4a2c9452a5e268c3b889ad129a03ec49249a383aa074cb0849458022008ca97811b022a268c0e9912d0ee25c444d6430b80aa4cfc4a2952f061524e68d391ef042a41b2185c38102360c2c0ea81d32a8d248e065827e86170e044d18023002204540e9868d0c9e0c2c4d48921129227a40ee80fb01064082185c1d306160774491893911e2020c2989046924706fc488430b861624ca487c0110032046ca9780930c9e1a36346890f12651a364d18023002204540e989a7124606fc4a6894b0f561a32491c1d3124a248c3d59708934727ac497494580aa4cfc1c08945134624bc08d952f13d726240df88fa93c3074c87f49a38022006401181d3023654bc08a80931346269e490894903ba03ec87f49a383a6268c0df894d03ba267c2d987ab233a12e44a549a383a624940ee899f0b661eac8ce84b91245267e0e991aa928b0e0448bc933023654bc487c30b135122e610c918c8d87417c10a91de855b479410b924e8053075c0ec83832e5a00a41b441638ba6178c156872902c6064c08d86c302e223c2361c76703aa074c3618171124206d40e088f7120e159e1d389a682c70ab445c85d30bc61ca43b3811b03aa075c0ec81d30ea6243c48b8567128a0b7419f838506d20e9c0b18da911ed25164a281bf095e0ccc4dd49459242240c0e08333120d245e08d82ad11721d4c48788f11292388c2968944921f07540e9833d122e472c4a4890f168d245e08189169173046c49989a9117206fc47f833d133d22e608d89a903260c2e0df88fe855b046c18588b913460ab418b8917124223c40da81c111ee241c0cc83a70666240c4a2828d0b6259844928767134f0e1499f4917867a4e5419e8a0f128a147c0c5813b122d251681781d503a6440c10a9114922f27440e08944855b0ab40c98920855b0ab40e98917036a07040c988f7120e06641d3933f070a0e0c49288fb0e0a07748854917832623c245cc30b1172064c18588b902360cf448b89331352267e0e0899c922f040c49d490f8a3e062c09d894491733a6447f44af895e070c0df8936895f25240de89d28617388c08d85d30022074c257830b20664084817852d09a226a481481dd0e0a0fe44c48689149112be0ea902302f64452185c17b042a440a08dc5d30022008c2f1868f117239c4394811b1d120c2c9ff84af122e243c711899f0106409248bc011004622e4738811b0d1e3a2418593ff095e269c4f08941010603ec812490f8202243c2978083205d243e0ea81d313d61c1474a9032895f174c00883f70046046c2f1872903aa074c47f8925122e242c38284af121e0f748429203042a4702257c90b0bb60064257937b1bd63a6608188f0861722e42e985e30d1e39c43948e890022008c08d830b11fe245c492870503aa074c47896f102063a56885821522313a260088019119332cc049430b917239c40088023023632cc2ed85d303aa004400c81d30ca2024c8e581d503a605e60b9817b204240c410b902282e305c40b9817b02fa409a0b8c17920e605c4817417982f205bc898416382ba0064011830b0666053a0aece8902ba058c0b790fc82bb3a24817815d20750c2e00c80230616053c74490fb1192059481d4e8982e605ec0b3901e9ce30064ac285db29e64d842d085bf1172174c0088cb32a8a12c4a9380930ca20fd40474e5b87ea13a2725c1d50032008c0ec81512c5605521a2c8d711b6202c421964f068a0ef2718d30d278128b67188a2c9c7327640de894c9c6324ec0de89c8945b22e448847998bc2176c3cc8e390f2926864d08e35143126864ec89d50f3e276a346c5e10ba61a340e989331296268449781dd23ad280e2c1948c935707540ec941893432534332892e93371e7c98248b99172266c19e89c8933755142ed85d303aa074c4cd80910ca218e24cdd5450bb6174c0ea81d3208232cc32848b991721a3c50c48b99c62551472189670d1e551445c48f5863e266a45cd4f52a4217842ed85d30022008c2f181d30b7e3514a8184b70d5e1a2c1fa8729023a4ebc67c89ab1406475447a8663134222e421f49ab9356252c4de8a2d051a0c64b304e438bc2176c3d68e3512ea17d630585f49ad31604aa8498d931a55e44fc430b83aa006401181d9074635a41854e419c8216da185c1d503b20c2a720c5db003212d49bd4d5f8e5a357a71cc3b30d5d38d63d187ad14a1)))) (q (q (ReplayFast.packedGroup 6 0x1e8457a49fb9c5212421b1c0f7034108161d5823704fe08143b3838b06c628340cd966e86c70e2c3b383ab046e0d8c9c68cc293f302440c849f58e42588c6a349eb9ab61c645e349e987560d7414b802c938b0e7cac14207865e081a12dc00104b522962d38b9c8043229401043d987020f624e0c31d2d3526f6000910492a30e244a847f98f4a1fe24d1c3351bcd18062d28cd486570e8c195406f871201ba13cc60104f119de33b8f26933f111ca39499980023d0a031c7ab00c5265e1cc932a854f0dd415342478492091a150c37b05412656b018f9c93231d9ca3f426d873209b2174c76305d1263e0cb9716840f0eac10342698b2e09a2133d04904cd26361978a34930f169c8c7498186765b6a4bec3352d3d255e199931292630ea41434013a842004ca5144c5898a13a21a9c1d903aa0d4a47ed501126254bc47e81b11e7a255a4acc38b12b125e605a948292eb075c0ec876907520da24b6c7672d750d7e2f085d303ae074c12f835f2e59259e4de89b50f5a26fa4a8c1d903a656524a5c28d2dad058e008802302c523c60ea899f23e6085c93546ad8b0a4fac06b9486895f23c42578906805300a418545f58d3649ca2b3c9670d5a17d44ea856712ea06d44a545f592a21ab42d485f5272a1d9c2f085d303ae07641c28ef90752322c1b4874f2a61254635687a511fe159c4bc81b512a11ab64b387670bc2176c0ea896d1222274c1c2951b2a3a26544dd968f03f24cfc1d48a4b0d5a1a6c8f6496d8bc2176c2e985e31222291a4b3c967142917d62f085db0be9259e2f085db0f621e9c4888a4b0bea0edc9ca4163823a058a4aec319051a5b0a4acc6812e59255638d933a91f707540eb88fa929b0e94014493b939e14ac4e248ff927623fc4ea493b8f621e944ed48f59c0223d44ce492983aa074c85990bb042642f248ec6d9050524463fd811a8acf06643b3856692170cd4b3148fb8766256247bc7a11d9d172638186ff0b9112d60ec81d3070e0b421a9d6ef066a0c32106c93b037a083448842cd8b3a006401185d9029e145c28c854f1c821e6215dc5e10bb6174c2f185812a26502425a8a52841b24ec0d98967076e28b419d820d027657640c880d70b7d0ade33191d4841b2864106859f12760064011958d056e0564aa2835313d208342cf893b14320adcaa28353076e28b4ac6876903a60ceca4b82bb004600640ac85d3002206cc994818d12da261c72183f9059a2f2215dd33f0aaa0aea1a9c3b7145a008c00c859f2b1a05640ea8353067606cc4ae8e4313810d4e1a583b7145a167c008802303b2074c6be83530e9e0b64a79811686a7167c3cc42b7aa8a08342ed93af0bc20ada106c94d06a608341948924841b23ec49487a3076e28b44a6831706a635f41c3834b127617842ed81bd036627a49ff88f71c96242c6a294f5097608348ac93f891f724a43d18397076e28b44a6831706a635f41c3834b127606f44f488fb12fa247472593cd0b2e1caca774929929a0d4c194892886a7287c49d894d14320c5c1db8a2d06e20e5c3d181b306a62554470954513010d4e49d894d062e28640d983530f460edc51683712a8a53d44c088e114122644ab48a14930315fc0ec81d30fd623443bb93cd0df6198416b82d301ee0e1c0d080a512e226344d1889d130125c62588a0286a71e8c18b83b7145a07540ec81d312e2165caa28975130e0c344d5973112ae1beca868352930f0c7c4ae49558bb6178c395874b0f1e54842cb8970929b0edc516893b0bc2176c2f189eb067606cc4a68a4114ae25dca9094f52a8a1d2c4df89970d5a2934396869b2541253649d89eb03660edc516833b06e2263c1cb87a3130e2534a9089552a8a25d499c8844929b24ec1db8a2d13d60cec0d9898f0f4625344c3c57f06e2075c0ec81d3070e0b4c16886fb01ee1ddc46c87c72a1e097a4a6d5450f460e5c1b883bd107a20fc98a88d1279a25347678987108a28fa4c7c57f076e28b419d837103b2074c4bc952129ea551467c899914a238d49e0955d107e1bec46882d3108a0e1c4c749eb927606f448849e9837a06cc47b85a1035523ee47d81bd125d25f66b28e39037a19944a5494d929a25f24e0d1f32dea48b24d8c933038226a2478c4af1b8e23c22f3c1990bcd25962c5969692b31a94140494984de47924a2c1d503ae0ec449149358b261e4248bc763045e1a6c17448ff8f522942347c7af0f52295a2f3c769076a4cfa152c2a528390b862f382e1191a4582170c2eb05c2477a2f3d22b05c245ba185d507061516560ea81d32356179c916430b8b2a0c2a1a9c79f1e010c2e18583a507460e9c1a9895512b22574347895686a70c2c1d283a307520d4c4d8898f13822664347c1d503a607e40ee918c86a70c2c1d28353132e54bc1d288fd03721a3c4ca4353922e1d8c1a9830b07460e3c08d952f126a251447f8921036a23c247fc28d063a23fa4a2c949131123fe11788fe926b25944dd48ff86ea065c3f8c82f1036077415a435386160e9c1a987f10b2a25dc0dc952f124916563f8830b075225142ca952f037224a22cac9450fe20c2c2ca952f074a06e447e45958fe21e844a2859506160e8c1d3838f0032008c47f878f2a5e053c49a89658372240a49ac1d523e60bac8b848ff928a1fc449a952f037223fa49ac76106160e8c4b2952f1206) (ReplayFast.packedGroup 6 0x7c30a40df802200642534065807a0c2c1c1972d138e07540e988f12c220d7c06988fd0dae1f6a01ec0df007a01940ea81d302ea0d4c39d82bb0236323410a9547030e0cfc165875482371cec1a9811b06760b320bac0df00ca004401181d702ea2684035c06b0229075e06f8065066a0cec15d811b0d1d05d606f806503aa00640e981752a8e23c43ec93ff0d1d05d606f803d00ca075400880190046074c3a9864f0fb25844347859d02e9037e0ea81d30b2a18e406f868f055e23fa06fc03d01be01942d1873b0f320d4c0ea81d30c72004400c864f041a075c04986c2841b006400f8287076603442ed81d503a618e4327937b14021b6c39d85190302038a0ebc90303ae26d201ec03d1912272201ec20d0bb600649b080df00ca07540e9803d2a8e061c4b0403d80ca176c2e981d503a61d4c3a88215191a19448d591f32c220aec925927524ee498c2098625089e0b7427b803d2479085603281d50032074c32787d92c22283c50c87af139108362ed801926c2037c0ea81d30b2a18e4106821505c21a3c1a9864d13910b860ea80190046074c15789a1188e05644b39719063e274427c914b04264572157c64f055d085606f80650d863bb48b085db00324d8410681d503a618e42ca8215055e193c91084f9134207540e986390d860abc910844f08a2193c2cf87990b6e1d342c083e514450abe2ed85d32a8a194210ac019003e1a3c646893311f603440d290de81bf01940ea81d3042a165431c80df0d1e32341a9864f1392193436185c5284508360ea81d32336478c109921c83af0c8448340df8b42085408d81d503a618e42f085d303ae32242dd85bf0b06083406f930e842b019410a82af0576508c4d095450d1d0aee0ea81d32c2201ac0c3833e855f07540ec832f2b3e0eb408d83150d1e1d44478421580ca00440118183042a0cbc08a4215804600640328183298600449c3833f0b4a0b2c03588ff0d1e05d675f82bb022d01ae165829d062e075400c81d3235647cc4789611160249d42fb87d9089e112493b9263082648f492584d100d501960ea80190046074c01c806502ea32343478353042a0d2c143815902aa36b415781850ea2551a157c1d503a618e43a682d711ea465c188911c842b0d4c47d81d50032008c0e985e7029e0564500821511ea0abc31c92210db6283c2d7921e855f006400f80d103aa074c0c295470db6038a10ac1d903a60cec168417580ca00e400c8023023605d419d832f029e530caa288fe841b17842e98011003e1a4c05b8a5712fe25dc86341758236019401c81d50032008c0ec81d30c720b4416b84b506961d34186820d298223fc0ba8ebf0b4216740ac41758022007c05b8a571251019603281d303aa551c31c8011003205d408d833b119105d601c868f020b508c9ca4065807207540e980652246467c8f39165042a084c83292210e161d4c209844f0892497c9199241112a1d44930406580720754008801903a6019487f9111042a084c812911d0ea61d442fc8bc90c9e024c19a95450b6226ea032c03903a605d48a5810500ca05863a991a680cb0584074875103a607548c68065293646a431186ed0fcd04160e9919705c20b5c8d382af020905d601c817505c20c460e982d709aa0ac4082c11b02090b860ea874d06220b844da89bf19121ebc4dd44d583aa47bc109922882eb00e40ea81d309aa05d43e0875312711f0615887c1117624943d7820d124122ee19d8c8902091f064b9890682eb05840ba90368bf307640e98c8d1342046c2cf957705b1135601c870b089e17e437d84d509da28c44e787af19121eb43278a448bf31c2c22784130ea6193c8b6923b13aa05842fc470b8bb6174c0088019003e194404987530ea2551419d868f11f636b449980d1020a0ac487781a522d904164ce89ad0f5e26a201cc1d5002200640e9912d235623c42ca961100721d4c3a8927524ee498c15884d50bee1bb438588bd11761f049c08cc30126455c0ad917101d20412661c413089e4f1c91e4bc983aa444489582eb21f12f1e1cf932092c325845e34a49895a0392514c389111a045c77149d98d6a1b9a1a9c3af06a5271e0eb81d3289e0c2a4a0c7530ef9058e0b189cf128207045144973867626724b0cbc912c225ca326c31f0c9a1ebc4df497793b219a44e34961978e5c7c0db8920926725844bb87af12e524be49981dd125d2546524895113513226488820c949708bcb1048ff91fe24444d04a47867632221a9d3ab0e7a567c1a948ff8bc2176c2e985e311fe274c52587a7148d294652885e10bb6174c2f18a4b14921e7c5234c8d8bc2176c2e985e313aa274c52487ad148d2f26b8f974a978f2584b8f89d294af25fc49b80a7138d2936332931893ab29344ea87ab13b129363d787b11499240e18f832912051a3e347963c94a3294452b87a5149929463d587a114a12e761ba8830968f15c4a948efe94a70ce408d49db876225b2347c68f13b61e844ec46c383aa074c36191969483228402684ec947f5154ba04a37aa9a56d43ca43078dce195c3744303860e0c0c1b44a3588821aca516c60d2a4913762bc810309b9287e2c487192d0619e433687810eaa0d3432193df0bc92856005840a8bfb17f42fd877c914f003c0058154912b22544538ef29413010ca374a0396a63bfc5a549fd8f52)) (q (ReplayFast.packedGroup 6 0x14a42bc81950662133cad8834d14b21b0c18743cb8a5215e40ca802507960f441e685010e6e21e43b0886f14b219ec26c447b8b3214a42bc8195004a0f2c1e883cd0ee632f439584ff0d5a21e43b0886f0d1e249c26d95b9020626ba21ec1a30a5232cc3a443df804a14a4659843d12c60f7c291952f121910f6294852112d20f7e1e78a21004a14a41e6879b024215e41e583d1197a1cac282887910de136c07e8103122656e44d243cf804a14a41e583d10ec605dc2cb893d032a15e41e7886d087a141c290847b0d5a136c26c81210e5a03dc08186fb0f36257c1ef895a8a0f165c3b185f710f200942948cb312c61e6c090847b0a0e148c4db9521121910f665981a32a4e24f40bb85970ec614a42bc819503620f3c436885f0c9a00941e583d1079a148421e847b0d5a136c040812102521cac07b8747067a06223a3c0250a5223cc48281030eda2402361c7610e561ab21e7c3d1079e1d8c2cb854a8a5314a45028d6914411ab61e883cd0d5914a6294893c82ef05dc5054529804a54bc01281950ec605dc65986c3144a278c48c85290b2e06c44b7879b0c2604843a387368d8753cc2d089690362244a23dc7630b2e1cda012c025139505de01289cb0b3a38fc0bb874d110a24c44ff895308f61e1452c447b832a32cc4f6849d07960f441e787610cc60dfc23d886110c656142a588d714721b0cb13897b0e0a0f644d94177804a05dc444954513ad2226a9b81778d6e1e1c71f859d196627bc4ee849d0f0a05da442c56b0b751cde1e883cd0e6d1f9ea5194bf130d1f6e2ce941a8f7701ac00c83ef09d1009601287bb0b0627ba3ddc7bb27d624f40d989688f831b9438781048f77009425889ee8f33102420585cb00160fd2294c7990a5e14a451247999232148448f4783917e145439f93e8804b00943a6d545142d1d2629095268d5b17dca5740258e92009449e469385d22012012c9690f3206f42be81950d263ba4a7a899329ea1adc35885a119660f2c51089130d364c8c1af89b90e9a282caec813b01861ab4012818b0032013c91c474d8ec60f441e787828d271e643a6869314351e663d687991dd2286a3c1c5970f063b3a3ccc7a70f5a25ec3888a588f0b16142dd474d996612744ee469387960f3c3494749836624f23a3c57f0af228ca39bc5f710f2140238ac6fb0ef2198478f47118b0a3b5a0bbc3cb079e286c51089ef142e1e7c33181771279141e1e883cd0e5a141a386c58326d11c2e048818a8daf1d2428c46c38b362882353c66327991a4e33181768d1f16640cb85f70ec206c44a7467b8df60022326c4990b7d033606681ae8c3f187c960841b25b5187e2198427255918565018b4085ab0a3c16a45f9846e594a2fbc3cf07a220ca2f3c5870e325e14273961f098619cc00f45e58b0a1e12243c4872091178e1b783bc8bc31a0437245dbab8241ba2e9c3392d8e04622e1c8a722ad16de90982eb230d135626a8e470f5639322cac23d0145159e797952689cb0a34a8b44d58f4a1e7c72244b587664d22257c0cb0505129e44288c4891b12342538a6902062bf2253c0fb02022f0a246cb89158603f46ae40118022287a1f2c01113d508160088204802700440094099802202621afc0111a190d4e0088d5286870044598431580223132188c0110e1902ce00880b28617004456e42e18022296a166c0111e890aee0088a4e855f00443884215802228f2106c0111475081e00885c283b3004410341d780221a9a066c01101990756008834283a700444c6417580221d1a0b1c0111321047e008896a823700445174105802228aa06fc0110e6d01ce0088a2680d7004450e40658022284a01ec0110cf500e60088a0c80530044039402780221c52011c011023d007e00885e48033009c008c1d503a6004400c801f2c2100460088023003216540358038803300a400c8566803f16540c38038803301940148959061600f448889d301be006400f80110126041449d897f03b2291c4ce81dd03a6467a082c5d300221c64bad96f680cb037c0148959061600f44bf801f01220194483899d03ba278407d893681bf007c008802301be0244032811481bf00a44888959061600f44e9897f003e004400c81d901261f64523899d03ba074c2ca85b1233d00f6014891112b21dbc2f085db0ba6178c0e9803d0b2a0eec8cb92210b6225440ee898a807b00a44ac8911003e0c2c0ec803d030e061452380910236041406f411b8b1619fc25989410dd1037e18585e10bb6174c008801907ea26c49ca89450d6a4dec06f892f03ba07044c440df83aa074c8c6919f234a43fc8a591992336187c2698417111100f6014891112b200f2032c0290022008c0ec81d31451007e0148959003e244401ec30b095d007e014891103a60754aa3802912b20c2c0ec8a47003e1b74b418162803f039400881d303aa551c32785d3005200f41fb81d912b2291c3b385e10bb60064011801f016e04742c5867f288a12cc246877d0dca0d2c2af85590e9a1d4c9bd94150a2626ac0c7894502b100f64ac8011003e5d6c05b4029807a0f1c01e833d007a0c2c1c1972d0cc201544ba89c70bc2176c0ea81d30052551c27280d9129a27641af402980ca00f418583832e5a198402a89750052294c5284029807a075406f893f00520e9c18583832e5a1b5c3dd86dd0032) (q (ReplayFast.packedGroup 6 0x6d4549478b836a29b2163c593058e1e2a511c6672a15267624f8be0924307e488a44f189362f021e0c3850a6e1a04a5083d5124214dc38784f10a9a153cb7694a1070a0f04b5889a50476144c4ce8631003d1bbe25c86ee94430e7c3b196fc8ddf193c1ea8ccf0ddd287e63995791819287633e8f4e94374e0c3084949a4a625248724a19ae92036a50bc6630cce2a9a509c6630cce303a508c3850e3630b4a50810b067226861aa9624933b13c4b04854f0a9a268416c461f8c3e2c142958b268a6316a4bbe8531133907a601c868704ca098c11d8a0703d2007a322c6450dcd283e1cf8a7c941b1e7cb8049a5871626924f5c19b2d791b0e18f86c28ffb1eb43fe448f8b0e123a2e1c1850b85247e3d689ea8c8f191caa946418baa247a2e9c33d0ba5148e291864094170e6c505497792ee3a8a4bec36d12f917e6a5085f8932f0ed44cb42478ec2091a1a2c36f0689282e0938d5e940b16045464311870e0c42501c393072e0e5460e49ff9bd2126c6ef42af855e2802273ce2909cd27be57381bf175d27b66fd849f1bd10abe1e8869d055d27ae33196c08adb15bc2b68b0893c708bc34645f78bee5a0a1eac4b907a927864e889dd8386276e0e08a6c93b30dbc9e043df86e60f7a4ebc37d1181275601c80e093a714c444749d195d6273e0df8bb28d1b0dec0ca828d0d19272e1638790939306e461a49c78d3637ea38fcf890e3e007a4e1c2c312fa35520d7d5ab035d176e2ed922c8c8f3f9c17f82fd0a31088e11191aa8c770ab48ce41afac3a582c0d74405880a191c31d49bf8d364bea31dc73f0c7526ee9c18ed104c11b5e105954d0c5a1b820a0cfe72aa6050436b49b98a9a507a4dbd6a103e526d61ae80f5140d2536a16894c835f5874aaf81ae936708e405149b1808a0104274494d929a1aba4d7cbcb0a562fb210bd19f23ce085c92c49a58e6a26924d6d66b04c926ae8f9926b042e46aa4d4c54f0a9a2ea24d2c73f0e9e1a1c3bf49a1a826144a05fc5cb017d26762968e368e3b1c7472d46ef8dce0c1c35a41d18dde07424c9c2650c0e097a4bec37906ee2ef2096c97d0c9e04b24c8c041280124a64948dfe931b10ec217907c93170f4427f801e93131ebc3d48e86855f0abc280497792ee1ec43d487af1d4d261e3d78e8292ff37ec4bdc7a51bfd25de4bb87a10f4a385a4bbce190f56386a4bacd991b2a0f746c949738476007a133c3f10c12099a4b7c4c10a2601eca0d45018e761d54327896e82c714040b1496f8982168c39d8dd112d732e499a851292d315cc2b68bb492cf15cc2b68bda92c7145c289813f28e1258632186db1ebd257ea3582628f0704ec2d2878292b708dc4ed49598e521d524a9c3ed08ad254697486b925d5253e022804f0315253611d8264928b4e0c2ff904085330a64ad940a18cb602841eb412d825a4dc44d142d98a9e474a168c2d90e9e0b424a0c397073e531a49fc14b00e624f650380a2927707a4131461f8a6214b471d40cd87620332308c61f0c2124e69b894bf269124de54987a1152124ce4998c750f5631da499c7a10f4a31ca497c931163924ae3fc8b1892531e846fe49278ff20db418c8e30924b07e434d96dd0ff124861ab9652923f047c350870084872cbc2968e8c81db00740768242923304143724913871654120aac15504fd17e61c586810bf214da32fc6a50cbe56f42a689850e721ccc48680652d152446b76811e921b047cbaa4907a6ae0db41c9822f2cfa5072482d6ed275e36b4481c73303ad1bd637a80f3099524063d88e768d0f1a1c33a801e91ff18dc3a548fdabe2238a47dd6e11b7523d634d8bc691e7202c478c1dd049523263318665197d172632d8994804b00942e447bf804a1efa3dbc0250f6d1cbe012872e918b0e941c1823728864d0a45ec5770e0a3df2153c8d10ec25b049df8541054d22ee1469538912b1e843d58e9c8e2b1c543bb48898f4a1e8474d4271a9f609c2442c28f20a5217ead5938500f2524a3fec845265a178a3cec0a72b951db61d48822862b0e2c18a474d807a1ba2129c66105a6076c129415581e201e40aa47498e4a1ff43a3c62f285a30b23a2c1ed296e290239bc3730f5a2302361c82510220e440fc95408d5b161c05983ef291d0bd631a82f48d1f131c00f41eb83d64eea33dc38b0d120fc482486090efd19de1c593a4804b24f401281c1139624f401281bf2a5e244a325c64b0dd119662c480270ef90bd69b0841100ee0bd214bc2af0eae1924b33801e82af1cf4ac68557052e055ca0286a10d3a0194b45801e852f0a5c484464d9f1230b438d833b00ca1cfc3ac460d8ece533461683890e36153c2a686790cda322c08f83550df21e5435080648a8b0cec2a294970e4218343ac9623023e351c34e8677114117de00886790cda15e639f8735003d14a611e82148a0f1984b414505875e1d143ce45018cb24d7227fc69d0cbd06be2d28073035d123e1f484ad2f0a123a26fc319087d004e1da801289b70cec16b44cfa792137a23dc20d035510f61178bc687bf5b7cabc43d18d4228021e7c20d034d0f2e06383ca879b576c16a83cb81860062198c20d28450b5606395d482ef0cbc16a4025804a2842092c1f905e5009649e8177079e0f7c2cc843d08f60f2c01281251255009601283cf07be10f423d8599079604a44e183a30242) (ReplayFast.packedGroup 6 0x1152711c69b1639380634d8ab29b8f17ec34585d51f0132fe39d85ec96872d0c57b8b390f5a2cea5a1cb430f3e1e9c57a4b4395e61e8c59b4a41a68a1a9a4e4c57b123d2416324801e912b54b44c84877838627221a9c5cb06a50cae32e832a86a71a841a944a5825606fc5e643e3894a0f8a3a3c23d003104ae0e1812b139d0c1648283b5275e36b4a1187471da60c149ec479597761eac5de46af8fd221dc719412b8a5a2254095879504233cf43a0412b912a0e143ca83a70256084429681bf0786290419c83331e7a54045f087a516da2e645d68b850cce1aba44ac795025608440df8895148b1eac5f14895875e2ff4a11860b1e7a0f64acf812117022da45ca8dbf0cd228ba3cac8950f2a1db40b44795825608440df81b90f2a1eac5a84a4197ea1e945f84895842204ac0dc8a410f4a22260df8b50875f2ffc3d08bfc84fb09f43d287ab1d0d09f674187a11d09089e44488951d3d04ae11383af139e14b41088dad275e3cf409594a32846171c1e3827d114e1d440f6873d8b62085a357c127145d1746146890e875f089c1d7856102d10ebe1d7822702d21db42968153197e149c0df81b90f2a4c5c5a18b41167a049c33481dd0d5d0ebe2e88226861b0a3c1d7873d065e261418645d18ba22ecc0d88c368a07049c3968502945f08bc146837503ba243cb8a8826905b20b428146afa306563c8a84227948a1abc4e78613044d200e0ee86ef864e4402113c3a7042214b40df83d929b60f1c1e28317069e34343778a2f17ea2db45cc8bad170a2f2c146812703f20774041890f044e200c41546af948a1abc0b44d5f87121c6c616832f051e5892357c2110b521abc1c281bf037216c44c18a112d9e28ec5a049a1934230b2522c211148a06fc2d88f3d1abe1a0448994a1170e04645da83d5020227bc33d83dd2279357e1088a451e7a24a26aac7e90fda357c2a54a458d5e0e2ca50816912235a641ab96b08d5f1abc3cac1bf03722d4a357ca450423070c10844f189fe147429b854d2dda244438787950d42007a195ced30d5e18cc19542119472371c4e78d5509e2158427885270a5a182c2d383b52c06508c6d685c7078e0844453875103da085a423c49f2a511d062d383b52c06508ca5181990ed20e144238ef9013e1d026f3d075177917464ab873d280a174431989851f89371e4e7931709e1243e1cc890e89e3070c2784da987623432462c28f075a06644b68239070e4f6446245298a523c926bec0f702ed35961b681dd1e5a0d1c1594c8b91a2322a6afc8710a7905de38d8176921f0c844874d279a4e34ba462c32f0e36079cb2580df042a4ea2278c4f1037e2f92278cd55147213c44e785270b2215bc0df88c517c2127c2da88911ab74c5466148c58b2206642b78be1093e16d44488893262a23443fc8b7903be34f42ad88c516c255e46ad4d5d9d9e33ba6add6cb17c5355629681bf17b9354e1d382371a19349eb638d26997f06fc0dc8b4c89e3273c0dc81bf0a5a541c1e3833309e20e94a80834f1a1a32fc5a64d0d81963356b198d3c89e315bc5ee85910a4e32fc3098f3d0dde2f9466188e710e613c42da4cc39d9e2e8265fcb55168232364e08b42991737f4abc8ca29913032ca6d8d3d2a020d3cb1943679eaa041200dcd3d03be156c06583b10332006c9b288c500f21a8ca13430f8cf219b406f430d8eba0c3c18686431f890c462c88e7a860f0f5432283070cf201942bc870f0ea9074e0e98367062121f643e806298e71ea47424c4d989a1ec43d28af6989b2ce43d48af2981f17644bb4bc9a6ca00e41c5934711552ea63338e169663164c6ff452d966216940ef852c96632cc45c4ca39150d2d2e50b81dd23452cc60da8b01947229b2251c22d09452426263890895cf29643d78c0095bb30343348c729587332c3318cc895770eac9ed46458d461912546c0c50192006252dc7a90f623a1252ccbbd0f422efa52bcb592af22eaa188c32f0621294e6fd86a71bf9294660087a517f9293e08081dd221d29163d08a41837e06e45aa4a39837e06e45a44a2b81c2038c01f80b68a5b2784498852c93230e648c4452d8a5a2c1c0df8bcd0a5b14b4515478b957606fc5c0452d93c226442968a390c262782296c52d14821e2c52e4a41836a14b45434a398a5a2c742c989d796322c6c536837f141914b64eb81bf0372184c2b78b5116aa127c3fc87a50b26239c43985b50a5a5b1c5a549d7947206fc5208be5145e2f845f18b61093e1a6c4eb4a41874e0e0c1df833917ca164c5f08be3171a0de45064a39837206fc5a88b5516a6127c33187a50b2638824c8c99114572acc0df8b78932327844c89507078228e41c296cf0c2616a44c18a2b0b6228ec51eca63036a29fa51dc1dd233d28e64f083c7070a541c1e096cf0c265b1c0df81b90ba62cf45a08b4b03ba040487f49d38a562d1a4c8c9e1078e541c1998991074e3cf40d783c50dde0dac4e98b1d14da2c6c5638adb153a1d8c1cf81951467029c334828d2b39274e0df89d3145e2db46008bad173228c611787610cd20e640fc828d03ba3d4cacb4a2f8f422f8a4e9cbe50b262f8c5e08b610936274a515d1ab03ba2b1a514c1b514ed26464c88a278f162a1a4c8c9e1078e0ccca8381b9037e2d4c5aa8b430f4207e4323921302f605cc0b3905d223626448af4a2594f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x306117836f17be029c0d983e504ee0304630846ba9f223cc3f74277985e3714a5193af29f202e434b8f2a8183169ca519423076a36b405c81210e5609da013c4ff0cb2009c33c80c100c90d069ab88f0843b0c644cb41a986e60c64153973880ab39446fc87730f0e01544bb80f10eea06a410e8c5904eb08dc50b421d8d22398c93841a99cfa1dd43b983970f0e01544bb80f11cfe0dcc2bd8663123e5564467931503520d047dd41a998322aacab4890b18cd05de98685e880df0dcc50640559bf21dcc0788e7d00aa01bc3c3893f0de101be02a81a90eea2f7c191806f1f7623146b9406f86e215f40ca87a70ec630645558c23121605dc0378c6701ee3184ab48597097e23843f58833034211ac238885c83531e9c1cb821d17be0dc41de883d262a31641a08dbd1a3e209440893150d363c040fc82e90b1e09d41a380b905da04840d44341a646163c7808d1e843b1e9c1cb87630346065c2cd81b316fe1a6cad388e111ca23a443788170f8a210c4eb83bd0e360cec1a0935f04e607e45d3890b02ee01bc1478bef01ee2f9c0f38575097e0fe4419821d08da486a10ec69b1c421b3c24e853d043a549c0489070849f0e5cb7140559cfa0e5c3d385ef0eea52ac12783bd062e3eec3b388831816199c2f480550d26308a127d4ab0f4e20f441f9315100e093c1b2962909b739d46de872d2add093e9ab87eb18162d3c33380a70afa237c12781a11846076c07b871b09b5201e9ab87eb1106302c5a78667014e15f446f81a11afa308a349c3890e360a3c55d8f8527ee3e922f7c6930f4e068c2cd81b329562dfc2f788a30d3621741178807093257445e3479d851a0c64b6b46938f3a347ca558bdf1b7a331c34d87a70d251e763ce93232bb6163c05c8ab11a3d1e763d394ab072e30646058b4f0d36199c11780a70f3a201c40285971022319c13981f713451a4e11786930f3b199c3ce4ab18f4e1a6c5e3822f198d26b609d81908ee737e40788773135a2ac473e4b0d864610fa558c6631cfd26b64d68e80942f220c6d449ad9cfa26b430586f093af0e540d985e9172526b63ba89d7135a0dcc2bd8a171eb63eecaac4aab863e30ba4d6cd3518de528ca118ff3017204844d68dd30d8620f49e0837117f1285e7f98c58941f0c7caac49d78f5a39fa4d6c31f1ba5227604380188ee71dcc44e8e80927f34f41d880cb026204dc5e4492f9a8e0cec0489324913b1bc4182c38b03320c123bac1b317bd1dce3b98e7c84ef09dc34b84628ee71dcc378860b1d011dce07886f117be3a042d394a32646331c68f80b91eb6029c33395cb100a2044b4093fa8de32f7c200c1b318b10e8619d8400820f041c086801882eb32a40538bb8818305d406043158742283a078c0f1062a2c5c35b9536862b03c458b95370eea1dcc0788b17062a2c1c79e861329ea1a44ac283d90de10c5658387750f0e2c5c3b9859d01e20c541c19535196653cca9e83c52a4e275c70086b106ae2c944dd886387ba48e218ac59d2a6a285c49783a5196653cc2df810b2a4e126458d878d0f3e227458988d707ba218c18a847c925f54d4348893e8eeb1dcc49780f08ee703c458b87730eea3cf41c1878719665b44a9e83c52a4e1ac41ab89bb135a2c6c58c89d78f0e1ac4700879f24e526b61e3950700125b1c2e9874f2a6e38044eb89ad160d275e5388acb1d2a2c7a4d6ce7125762c4a3c6c37906fe298a3bac77301e22c5c3c685a129ea1c441ec94f30d221dd4378c7870d622c6c3788a171c02266a3c6ccb32a4e2c1c3c686911632285c58d879f24e124fe50b87870d623804982879f16351e361c2951b1dce5b1ca8e87fb0cc22c6454e849d1c0224fc54387630f1924fe5308aab29d22ad23c6c197045e2b1c5ce8ada8eeb2c3454d8a6b15622714587477381e22c5c3b98383262e2c4459c8b2f19665b44a838f3d2a7a0f14a93815315ca2a4c55f8357093a04a431f81f922ce458c8ae89ad0c5a0d623b9c0f1162e2c1c58e87730b3e1584a798b1b14da2c4c54e957b158d1bc65528a75164655ec567431594da029c54e40f1962e5514078414b8cd2052cabc42e3ac0255e20a5cf2111ad03c65838aeb16323a8c58b8e9f29ea03c45598e9f0b420c540a587851685052e71183930b421e1456d8b1d0de2052c05c8a6d06e22c6c35388cf11b64c5440888430f1a09d417193c08297521c0a58145007229b458d83712ac2126424e940901ba2bec2a8808d127d1bc62d087850de10c562d081992bc20eb49b981ab01860c54378cb1d162a165c4eb43158ece16141c5955712261bc4ae7935c81e32c5ca7a81990ed2528ca1183b5188e031c18a93af1b5a530c39c8ed301e21dd411d836906d62acc56d8ac70632265c3d68b1a932f4f0441e8811104a265a751cb1915d62c1c58b8e9f1d522a74a7a8ab306e61eb444e88d71016198c75195ca9d531c4458d4ea3814e29b274ece9d2af93a7e5758a87036629b274ecfc113b13a6635289850e723d7a74ac103224d3a2614687929ce32b6c3968b149cb729943968a709c9b16042754c318c9219f4374487b9862102240cc87b103125b60aa896c8e934ebc6d681990e910afe15f96529c974ac49728431212d390e9bd93e92e4530c66188e389c83419c91a843124b138ee5338aed02062b0271cc63126e20a0a71ac45b0c56) (ReplayFast.packedGroup 6 0xa34117819502060774ad28efb04523cea354c33520a51a4e1a9952f0de237e2346c58b0cfe1df4387944506965a3427f811f2c32007a339c3532a5e37e41a9952f02b60304728465983ea5c322bad7490ae917ae71c937a8aeb02dc035943889b30a54084954886a7331c1a986130aea0c3c1a996c702325d6407883852d9e13621a9c35319522a8c2f1c1bd16cd0d4e1a98d51159a06f45c943539bf223341a9830f0bc60aa42f545ef8b2e282c3968127105917ae146839106ea03c4539858b0cfe5a34bad853d032a1df40ea8b2115721bec59a8103045e25743b1967e8bc72b7c2e9c1bd174d15f6116827e80cb19b433c80650af224221a9d6cb06a514f62c5867f09665a343e0877c89b35a94b8843ab8966128a016c3ab2d065414336867913d20d3c06f966500590d4e26c8df8804f13fc1a9802689b30aa458b44a3875a0b540d384a301c10c3e1878e7c868f500c42d80da861f0d1ca97830e868f0d1c1878339070a1c2438d89a0868f0c3ca8d830f068e2a8c648898316ce136407d86b106c63384b658c9b051a0c749f88cd719360e9c64181af03f247ec2e99116868f0c3c2f184d906c61ac41d383470a7a162c1c2957f2d8e04642be8b93159a33a46a08d7b03f203f488b9143035e4fba2bec11906c615f45398b35032a17aa2f1c30f0a7a15d4b7283470b160e14abf96c70232178c49896ff0d620d8c2be85eb95725b2456f45e382a6048c58b96a503ba43da2bac5751599166e5bf81b1183114f6187951b0a7915d661181b1172514f6663853d061e1ac458b96cb0aea33a45bf8cf31a2a03ec05391328aeb5b2c74085751ad62f4c6d981952d9115d674087632d960d8c1c296c702325b3c2cd8d730cce4f841ba828d2d4a3c542ba80a72b39166e6a0857dad4a0774884457596fe2e4c5fd96c9174d150e51088e08a7b2c5c18784d911f23162283c37b2b510d8e1b18e808a0b07e468f44db9a6e07e46ea44d992621d0226bc4c10069128e0a180b288db12b478f444ba446535c8cb43638d36347a1a3d6cb061f0c3c6fc42079b5a4ebc3998ed3040e57ca187ce7d061e331a1a0c1bd17a50c3e15483b700aa162c1a3830f0de2214c0ef858f06825334b4a83b72cae3a043d385e3107a4c5426d434983ea563c24a40dd812212b406e434181960d02187c347061e0d1c1b194ab0692150c68f83b700aa162c1a4822f1d021a6c2258805115e5d743308f2d04421b3a1a4c349107a347c740844b922e36f21b1c347162e1bc41878d1f2646163caed80b9045e23d47404349877a4f041cb8d36868f1bc4acf85d92846169c0cc83b700aa162c1a38131040e5a346d693af0e6657cc08f4347876a169c2c58767132a117cb46811f1b590d06aed8b16847f51642824207ad1a541438c9683069a0d2c9ce8673023e007c3cb86270ea90216209808483af0eccb468341040e0d341a381d7047e007a1a3c70f27390d062ea86a912190c3e3d38e80855306f45ef428b86de3a72128c32d075a2212125c0c100aa1a04078891307aa147429b854f0a9a15ac37d8bdf0366094473781031b7a31644ae882110ca092c13bc7832bb109469918c58849738ac73a83dd097e148426c4229acaa4e12082c9b70dc5030602a80f1018208a46b9833b0e3630b4523867906aa0d741498065020a58fc140422984a2030402a865f2d2a03c41b68229032a092c64d8ce1051a1d8c0d98c0b1a7a0d940908cd70e5a222c41388290f72238c11682772da5092e11480c100aa09443ba865f2d2a0a2c1468195014e092c3b1836d03ba31641d884a31a190a86a7c81032cb50a2e32f8195014e092c3b1836d2d2a30bc1d88d0d045a0aa2125c36d053a5a541458c71051a0ec468681dd045a0d3c12596cf100a3d044174229853a03c402a80c10cbe09445b38bfb174e07743ba8b4f06ca34f41d88d0d17de04dc1a7872d2a0a5b3c11482a123521d44107954685432f9c045809110b60fcc5e283dd23310a2e6ea8eab185d094e14583470712094c3bf42778d2e21a2128c055018203c46af8d73198e0c8c19a81571abe08a444181b318c20774081970484532d9c5f38b9303ba0c8c8cb94dd114252dc88e921b09ae48a2060cd1f01e20154060830f04523a041288c9b19220e2419d871b0c9a5414b118cd719a232d4b94872d07ba0c7c64d81f904ed09460788055061e08a415083710afa06540608e810ec60e4c11780a71ae60cec616866104a252f4406828b0f8e0d8c22542a1974e03047408b9307120cec38d864d03f25414b118bef17ce2f14b94872d07ba0c7c13bd2832b6a47d2114c229198d09ce146876310620d243c488292a7108a61b6830f07260154060822f17be15f405382290ec609dc150883f13b20aa414681f904e50aa6053857d032a0a740ee824b100a203441787c729f206846e282a92d061c64ac791a68453029c0ca822f06da0e4c3b780550d6e3754146831906821ecc47588b704521a34a5e85071d2508a6053822f0eca07e40ee824b10122034400881f0f8e08a4b5694f90bd61c1a1a0c22f06da27641a0883e88d701ac0c54273845e0e4c409882704e61e24b8d430f81e201545ef830f1abe35ca187ccc706e208bc053815708d639ba13bc371032a1fac48381a082af0cd4b41830f2d21030668f8cc702ae3d6c060860d1ae5)) (q (ReplayFast.packedGroup 6 0x11640c884110eb907965d9875903ca1c84488839f0ec6065419d89291bea328c38d94b1185a0dec11796231bd219846ef89ff014e094a0f2c47d17661d64aef82510e42080c0f294a10ae6365c6fa8de91bfa3b3c25f851f11c2239caf288d110e64f3423485b484070cec128839f0ec606546cb8df519461cb4767837b045e238447187b90f8638cc17382df04064a9223ec7591bed094e1ee847d10c2219c417880f04a52446a508928921f14942da490d874e4d02483c51f0a4a3782475c0df11d60f645d948f9960e55e454e48f58b2222dc2da48f38ff22f82478c06315c123ae06f81bf07b22baa46fc8d10e292316af08df6916f149c28f8b26840f162c10348a3871a027a06fc0df03822e32356c0c701864edc03586ad07951b462c9869b0cce1b42446c0b50d065cac4bc45e386760ed42d394a32846580c0618131020e178c00c488b894a2aca390cfe1070e1c8206fc0df03822de2442c99d179920ce2c98be481bf037c2d383b513ba528ca1196030186041c106808b23f11966090890e871312944ed41eb83aa0cec0f542c78b222c5206fc0df1066296c2ae883307120b1c12881c10b2625543ac892f0cb22f3c5f088e710e62f3424f85b510cb2f7428f8bda858f07042c98955118a12942968a6b1cb629d4538856f093e1a6c42e82c70cc2147cb238a6e906752841c4c9dd10ca296c1c4855c8cb31fe46df8ecf17e10e261c4865903822d843ac883290cb21943d4855c90cb277443294b103822f6438d833b1fc2588c5f6972910df2f2c1ee923c90cb07041c486590c9a2d84419c36f1065037e1db80df0aa71ea40e08ae681bf154c0e089dd17ca2f8c06f875906e620ce5ee81e7174120b66618bdc83cb02d41c3868303c9202626483ca8aa70edc0e085530f522b9a2a9c1c10aa62f922aec1c117c9154e0e08b6113ba0b0c3ac833b045e07041c98bdd0aba239440b81e717420a3c2a995da8abb0f4c2ae8cc28eb308a408682290276022c0c54553a8b633c20f3c31f049d037e1c3833b03320eb4147855303ce4f6406f472186761c844c095330ebe1d64149965c900f12cc05a868313f625e23f8d401008f011c02080da8fdf1a448d147c1848a49c4ac79708813f06643b483b5275e36b4a51809f28451eee07180db096602da3b2c57f0ec20dd405387652af2233c46c882f0f8e561a24bc28d0732507424b47b38972116a3cbc4b908b11dce1d388830ee627da244c28d073212223c1c5870f751dd61d38c888ee70d3c68643438686136405947658cd2029cb1c95788e9312ccb87474183de5a84394d58f29ae1b82225c44b232e18f442d94d32e4d1c968d594d710b6534c384d26b2daa41ba343d403069119d677f870502064d2a301c377045e21140ee86652a3d123ea258c1085470de43828577054612fc2909572853f0fa49d6845f0922180c247424d9a521b0c6e24247845e19943b0824d053e091cace42a38e0a3e52126c7612b2e0a8c9fe824c854f0a9c41f45d380aa39fa154c3370551166e1a694988a07003c00581588783590c66f409f813e5bca19bc337131a392a19bc429086a10dc84042bfa12e2d142119088855341fc84a424b809e0fd20afc1dd181503f6a2c8fd10e51033e39d875c819b0034a1940c1811a022400c405581820e2c3b382a90782066402a823710d2032c1d8895b1eaa22ac13f80cf016200e431980790d0e033415f854d2e6501561e0861301820f0415480552942231444687410ba6140c0af8765049603f488887732a9a38543848e1081fb583c2cd80fd1d261e9c747424b866e34020afc50300aa03041e082a9118a174c12581f92ada47ccac8815e8a07030415494a1078223143a080550ba61d243b98e151c22140c34d8d008a0722347018e15185a19d4a6687250e36140c7048f890af21a1c3aa862b1351140e28194e72da51dce0de859a8ecb136c0fc8d010f4e34ca3a4c0c105520f04462805502b62234b2693850ba63ce41254741a9421d22125c24b1a01174e2e98d9c87830f04a8382a88b372fdc3d38bfa87831a4c02a42a98552546c06082a900aa056cb6396cb02323cf42cd83c102a6048c87c96a51ae5166e0ad96c7023235ccb6396a50eda1ac4740859b17be06c463687098d36449a383c8a728011b3e0058114866f34cc3d38d36855337e41548054849706f45bf405581821a240608055071603c412583371221092e06080552942092a0f2c26304ca07941ab8239041a06ac0d38557018e041c4da424b9bf235cc1258e5080ab030434480548bc7022c0c9405581e254bc02a43418b9623747af430f80f20642114d5d905220f2a060c30f045252c4114830f142203041a085e319510d06114830f1422030436783411bdd1b3e36780c104520e24a828bdf0e0e06f47014707814e0dec11494cd0ad61534616866101fa06843f7880b037a077cabe8d008a07165c28146cf81821a4e0ad88cc818308a407883371ca203046fc4659851e576c09c82d5065a030c08386588ce712e40714659ac5a0622114ccc7045235ca1a9d31f132108a618783532a5e056c114975b1ca2092c6fc4229861e0d4ca9786930ce6162c33f84b30a7a5114346877d069a0d2c37d86590d52595c6fc8f5b0452347c3b18375045e2f7c0ca8dbd051a1fc2114c3751baa34dc7498bfb09b6) (ReplayFast.packedGroup 6 0x259c5b08ba1051a25043b18375045e30b441e882f17822fde25c8ff092cf2df45ba813b012212e45fb818b29ba46722dbcba116c225044b38833107a4c543c7872b0b6e20b2616ca49176516de09d8519269e16da59ec9e1171a2f9466188e910862d844b3c37517662de45d0831927810f4e15a83651506032c4418bdd10662f3c28f80e3093216d4448931519862f9215ac96705690f361e98bb2852b04e40c8905301160a541e649f19e023a0a15ad52f05690e3e1cc899c856b2cf406f82b5185a07041c7847313e237d21c7cb3d056a037c61681c119fa0e3c6fa95e113e307040818dfd1bee24b628f89f0871f07046fa80df12fa070463395d7071e576405c8195125a328c0ca80df1886204c4ce8d9698cf37d40ca892d1882328a621c8d114423bfc6d0492d9c36368c65787611dfe0e64146892c985b2ecc15a8b3d01be2de45ed8393161a2f8a524c31913b109eea2c827a8913147c5a342b5967a0ad40e08c2d09111aa62c88df689132924259867f09124c8c16a86a89497381cb428e0e8913292406f8cfd0912292c65181951883365c6fb8a212bf112267038da30912292c707448993c2147c657822f02060ddc0ca8749063607747a684889497575c1a5944494932cc452495db017233f46ff839f138e1e4447288171946292c6fd4a499662037c0ca8cfd14925764aeb80b9071e37fc4e3879111c2239440b8c42949337fc67e8b31032a0b7c47088e511ce1fac40b8873188253dc0528a490172310e6518a211496367a524c0dd01c212645244c41994a28846cc42df96620b7c7808e76856b2cf415a8c2d8d1a508c2398131040d0ad659e82b52646576c16a80b9107e12cc33f86a9a85602cc14a83ad0d5120fe5f28bc511ca205c5bc8be114962d8215acbb3167a2f2467c8ba101be0db433f858b051a0c641de883f103a30b415a86fb0ef930b60ee8b6097ef07745ab4bc99766037c5e3c36d19f22f945e295c311d12f164798b78967b2a0c69e80cb026e04c405980da949316d49d3974491f30a7447c49dd894a29b24d3c8a71e921eec515806d134d23c625288b793ba2baa43ec52d094a224c46888b711e221f24f0ca49164a2782524cb3d053a037c1d88d3d019604c409b8883149204343a34a49876234f454180cb0676220c5244b9d83be1534a664b4d969a310a59ecb3d164a26025a6c1c116a92d0e5a881c1187d2cfe62081c116a523f61eb8fea91f3073452348f591fa3b3a478c89111264c5446888f91d9e23c4571487d96722cec554887d11e9032605780c8943f0df43b78a1f189e235c33494d929fd29361be8a4c967b06ec0da8bb3164b0e0414e83392a5e4f8c5234b1f837624fa585c4a11781287e50f8c4e831f12e40c74b07a68a5d32573d455284e18b422c4637a8aa18dca134ad3999e1b82524d633069e2922541cd3d026e04c444180cb0762022c3a34a49ac66292406d4a5794ae2e7a4c6ca910f5e2a0a45bcb0b165a55e45504243916e090a4c3c98d130d02be11e80c508c202bc05140c9895a030407180e5019202ca55dd613012518de31b85188d574c2c3554a59805e1ba24c4cae70f522962494c989125127f64fe8b1c956315cc2b78a6a8623164c18844ab91a212aa245c48b01c1108621092d09143116422d94551142483254ac0d32c8929be1d88cd4844749ac111906e923355547c248f9952a3b3c55443678762066411b8f0b070e0d9c43544ab91f22c6a234c4ab0c8a00f4234891894a3010ca4f47478e8e58c2524c35d297105561ae81549157032c1d88199046e0e1c43580b51eaa22aa17ac07b05e9291e06f950702d1285e57187a115c9284657087a515c91d2e2e785cb0e9527ee28f8b1293ef27dc0dc81b514e127de54581bf169927a659687a1165d275e5f987a117e90ebe52887ab075d273e4958b1c86a70e7c1a98934913b022c44e49a99352317a4aec95d16a1256ea83895a938b1b943738643007926de54881bf16a522264448a8e93531a6c62d49a1894a2c2a0c7c64f012211643ae8411031d2676117958a9303260461b488d896602d448b888c8e3f3e2439d83d114021a7438f801f0c921d524c3c9871bf5265e0da8bbe931b1eac3d88dfc9307315c0dd8df692b7037c4ad81bb130307045a4495d967a018c5a9495b81be255661b893f836a2eca48fc4a515dd244667280df1221245e0488a489223541c60a81bb19f9243664296c718fd23ae5c196c716f51e5e327879690cf15c403184a12a51211e0dc81bf167d079642386a681bf037c1ec81e519c9037e0f280df19f91c8ea358fac8143508c09885a7076a580ca51876903321c8c19e8a431d4a0aec050858d2bed081e2d38199040d218625980b301c91d362d38dad078e12cc75286a10e461d443a6480f895a1c523e1c1bf171907960f2952f0f85005600a800b010e031c3dd41e583ca2e340df8ac68f87079406f8d4a8e43363c3d08d8c8e3718e442d97268c971e945cc45e395a61e8456841e583ca178c32542f585ea5294797464b83ca037c2b08aeb0ac2273a23ec63f0da511a6255864a83cb037c475890d03c90dee64b8dbf138a37020f2c1e51bfd0b9e28f8df485bf1fe47678d9e84a70e7c5dd8b5b17621e9436841e58eb21c840f286b11bee37ec6fa87a50d36147c97d41e583ca37fa101c0910c9e))) (q (q (ReplayFast.packedGroup 6 0x325c0b18201046a0654279820304e2070415a80df0a7e54bc62045439bae5b1c6cf453f99ee5b1c676449f9b2a290c6db42b584e21dcc6cb4235840609c45ac8235056909c64418270856b2eacb638b9a846b0edc12980df04e208d45b8425391062e82100c1630406080413582711bb62eb4b63853e82c7080c1298163056a21e4b63847f194d0ad60e08b6082c7094c15a859306f60a341cd820306ea058c0ca81c1093e09b43938a2111c21e3c395965f0fda5b1c0088e0a84db13342a18ed92bae09b468245439a4e33fa24fc8530ee637da0b1c2530406058c3f496c7176e11feaeb826d869654120b1c253056a0dec1ba828d04060c641e9816313b220f498a826d0e562f140088be282c706645be816317050f4e4298bdc86f7037c42983d2856b094c1018199056a336c0b18ce2856b080c12982b506f6080423f952f1c1e17dc70d437b8406094c0e082b583322fd460081638b4a575c09d84c10a2a22fc3b385890696058c2b4425384060dec13580df0a86094c15a81c119460e9cad78cca856b2dacb63868516b5094e2a18ecf11c21d8c1bd826b01be0a341cc8375283a093c0ca82532a5e400429285af17ee2eba129c37b073209ac06f828d0a863b3c4708763283a06541ba824f02720ad4129447f84d6037c1ba828d073204e40e0847f074e56bc743447f8ae606546f98e19014e199c24f85072b3a20342a3847e86f708041f48203099a0dec5ab890d038231e21bdc20107d20dec1018575040207041f48cfd074e56bc691457586ea1334475824f16e50fa61bd828d1d9e238c414872d073634f4090831b05e10dee4f080df0ee62e340e08d4a84e30cd413842018406080469d96c71a0e0bbe0e08b84801b036c2ba800d0e8d08065f28773068504e64f08203027208041778dbb06f62784101887101be04e410082ef1cf654bc66283e908db07046fb43e9905a2edc41788e886f7080c177820110e23472177c541095a16da100c9e1040604e41f4887101be150c2f3837b2a5e080464b82359742065427981c118810806a9786b7073e0de42b8876108ca0a343968ecf11c2238c46888290ef21ddc38186ff08da2d840ca81cf0f7208d433588a90f6e080418d82ee88db3b3c4708a21032a093c5d9437b8bce150c4f0820310e2037c09c83e906f218d423682030ede278409c837a88db080c4f0887102720fa406f83790a86179c31a81950b2215c41468ecf11c2234451093270ef21bec330846d0d0e149441b831b0f251a1e6588857199118d62c884f30ae220b447088e711a221cc3bc87770cc21bec2368be11616018c4878b5c8bcf080c4388b792a5e070467e454397ca54bc1a1453f8382368a1a1c1c11bfd04e62c393232bb60b5409c855901860d0c26c8687003201ac04596b682c718d40b143498692014a1f4c20313c221c406f83e90a7e54bc25989c30b6e37f42a181c117e516deaeb95d906aa1ab22a1c5430382093c5d545438382300229fc20307d214fc43880df0a86179c2db859313e223843f4819510f228846e68ed91b4121e666c8ed919591fa65de8ed917e516de2db8e7a8bcf2784a038e870b2627c4474884327820c640e08baa8a87080c43883e90a7e037c2a18dc11d9e23845f181951442332a2a1c3e91d0d14fe4388d2287d3080c43880df2d8e5d6c1f4853f0a82245468e8543174a07046cd454386220a342a18e0f194e2edc7058375032a1c9a2a1c39906da0c6473d8e311269150626082768a7f080c43886b101be179c29f85410ae62e822a0c5911b86369429288571b7d14fe3f4853f0a8215cc43c8bbf052a150c5ad487987320a341b68319049e4f044a18b6c8fd316443f48879195e32ac64f88c58a4a215a43cc8790a4a377a43cc22f06ea37fc4e38ff904d11fa61b6824f0ab91a161b6824e8bcf080c43880df0fd233f21f4c719012211b41f484ad1c6a1a142f3487183be34f40578557026e04c43c1483f86320f7a417c84314911fb6a978e0c8fd30db4692824f19dd16de76c8dfe875b0e4c1cb8b84856b290c5f14295977e3b3c5cd4271875a0a5210ec08b0795080e15a82032946508c23980c3041a022c138821d038216a40508df488cf08bc1cc876484e3080ca1194a3018608340458473056a16a410e81c104e202846fb42718c16037ca1194a30186083404580b91fe611cc2d482710142328c67e8d9729f20e643f48811133909c67f994230b52028406f851f032a04846ca8ca119f60a341cc8dad0e5638cc43c90032839087610194232946030c106808b0c1611cc15a8ff30b5208740508bb2843b037c1b68ba1043a2de2101c2710382080ca978df484e3080c5ed424f8632093a101c2b5179e080c0e0952f04e10f4e4f08d7084e309c46ff83d3118a27841e68de9194625043b18d9713c633f21e9c3651bed0f3606f83651a9d09c613889e11a96040c3b184bf0a3e16440ca83cd1bd2328c6aa94f8879b16d44498de919461faca7c4271897e147c2c884f3032a27846f98caf1aae53e408187e90fda1fac4388893149616d423390030a95080ea9782b5179e0f4c2db95db2bc202e441f8bdd2bb602e4991858f02722f945b0827109322f3424d8bc1066a080a138c51f0b6a224498a8811079a1cac5bc839f045e0cd413845b787a62cf44f08b8d17922f942db85af0a56) (ReplayFast.packedGroup 6 0x271c67e43ad8276062a1bdc20d0ca50146a5194230fce031c0618131041a061401c808f00a2098a13dc1b51685099e06d8263011607ca01dc73b12c62802015d52f17660034015803b033a54bc1bd419d83aa528ca1180c7018619f4098820d007224ea084cd4704cd00ee006802b033a00ec048866b093e12e4327879701ca01dc05a80b1015a00e4068813103160424088c3f91e96172c2e693f8807754bc2b7952f176600aca97819d001a00ec385827b12fa2f344198be317ca2f0424d89d304e200343858323075a2f6c2a0889b105900ee34189790e92223405a84b3236a4e2c01d81112e6915be3d98b48833b54bc5d981bb03391286af480da86931a0c4bc8749016a46e213dc02b2a5e003434083d510660034340838b0efe1c3c9ae854d0a9e4e9433d96ed0d122f3ca5085f9015608ec00f86430dd21b8424c86970c5e2f3413d8349073e1e4447388730b6a258c432434990de2fb213dcb73170a1dcc1d689ca805754bc015419d801a09d45a4402b97660dec5d98be1001a06747f9870b00560c145f1825b9392236c4218569174100aea519423024202e47f9800d04ea1c2c0158b77173e15a4361883c833b2f840068275075a1c2c015819d179a08d64e4820391b6210c2f4419d801a1edc419802b110a09d4385819d040209c411a8b7917ca217434286610cee2eaa0cec56f001a09d4385836d0056067410182710f1e08d409d89f9062e2de413d93c0846b34745d2892717e9080e3a395e117b906762b7800d1066221413a870b04e21d1c2da851f17da1a145d1413f8942274a09ac7690b4613046e88135027e06743c1402b97660dec232800d0f6e02d40cc870b00560a74a519423076a3fcc061820d0116043c5d9800d0e1609d4406410f821e0fbc1018053069208d412d480d96f22f6cb708ba08c6b164431a47ed8e5a23d2073c0e7111107ae08681ea8fd314b448f467586ee19d2182c4f1060913962bb84e48fa714b44d04749900e1d22142c28501e115b62b680f08f9b0374558464191060942252c7351211093e2e5864083c72444674419b853a291a095c29d12b503b6232812a81bb056c25240ab87165ac203ac19b01d900ae5d98be1001a09d43db870b06f201d4015820104e22f945ee824f174100ae006870b04ea1edc3f4802a80eb1ac42d78b79137e2f92015c7b7001a1c2c13a80b50ae209140ad82710f1e104c256809101ba434c84c80750056482c055805b0fa61f340f147e99122224c98a88d1178a3bfc5f647b78f6e07046f4879383821e4c6fe47b7979a1e4c5f147b383762eca3c9c68900191e3e5f08833161616d44d7877311e623a4421878f0a562ebc2b48da48f1f2ed42b48ba28ee72dec2958b748e8f22644218891262a2f143a38bbe8ad30db42b4474786da15a45d647278e161182392c1bb167d1c2e13a80de8e07077439246ff8d2e5c4a368c0d72bd11ab6b848b4082c716440b14687811e549a03ac07515cd19ce081892c801b54bc0064635893618d2335c64f0f65136604884b909b118d6292888e8bcf024425c8d4f0a3e13622dbc6691751151e1ba81dd0a8d15d6a2a954687230e44aac456987225d5a2a3c31b2d59150e4d48c148a7f0644075811c89b3193cb9e8335114104ce09984d889db12cc35289850e662712160c1dd173106760ce82c089c753e4886850685370c8c14d449f812219ca23fc1b5186d119e08e819b09c511864aa81bb03822d02006c00d07d325541bdc1bb1301094e1f28252869350d49b142c18b0e15a42308782856b0a3418c883884f720f498a8bc517c908d6b3d82c126c5080e08783ef09d904e678e819f1db90286a1194a30186083404583b50b4e580c03581310c16080405087830b0e02cc1f7855f0691003600694232946030c106808b0c16080c10089e10b5204e4050d42302620ed47f994a30ed20664050823504a609b61c6827b275d094e9d78f350cae5a0a11ac3e5114504e600694232946030c106808b076a169cb01820300d604c405983ef0272014a0b1c52510cd04e603582bb2b3613b2006c26d046a00340b18139040608041388db11b9e32645d28253056909b611a8203040207045ee423584da058c11a800d027209c41bd83e91b5e0ad4a978c94856b037ca97819512820ad467643e9838209b21bdc1c12a5e368a136c163001a04e43b78271175a295c6ad88ce846b08d4129c883001a1dcc0e08d96846b094c006c203040204e40b18235001a037c5ee826d06f654bc0e08ca686f70e6c0ca80df03820dec3b2822f2a5e33fa1bdd52f1bd909b60ca8cdb1cc2119c6984235aa5e09b406f816306f63b3c4708235051a0e6c1f4876f19150fa60b1876101be04e446883e9032a54bc650941d19f50fa63b783e92a5e379a1f4d52f17610f4e11781950ec90dee13680df046a058c09c8be52a5e06546578df308ce341a15ac22f0ec909b61f482350ee637fa11ac16302720dcc00680df049e0c640e08b6d17b20f7c5c2400d84060b7409c83b103be34f40658a830aae153409b813100190806aec80c7018601ac09d870b0a81058e09c820302c609c4100823507a60dec24f82b504da0e7c36885432a5e36842fb8d9a86f707041bd43d384e2327423f8c9886f70804101816306f609c45d28bab07a617dc5e3423584e2370a100c27102c6)) (q (ReplayFast.packedGroup 6 0xb7e01585a9119a009c259802b01be032c07082df016a2782163d7090d310a1614e80270e92201c0159709153908fe451816883d300ac45b40278056009c0da89dc839b009c0d1802b0a5a27dc01381b503d2037401583c72a0e0c5c1998a7914c6252c5324111ae122aa205ec0dd15d502de61881d4804f00ac06e8a8703d2009c015852d01ba0e9c1638311016e037c41181cd14c62b245678ac515962b4428f8110816f00ac06e82850a5a0b1c2b6829d016e182c0658613093e126c43e82e70d222c642da844d0a3e2a7c1a38b4a816f00ac29680dd074e16a41f6876d2946508c06180c7047e02dc1d3819907064f6405e83be847f16342d3876903320f5c47e8995114a08fc26543ed8056037429682c7074e184c202846b08ce29c45968b2b0fa60ddc506431183d20fb418840b7962a0374142852d058e113458d89fb016d113606e8b0909122c3a05bcb47111e2a7a013c02b01ba009c23d81e9150e00ac06e80b7039a2b1a05bc1df0a9a155c69e80cb005614b42d4829d0fe25b1c24d849f114e3d2405b8a2b01b612f422684e8893f00ac06e829d09362c643488285019654741a7834710d21a5c3e680dd093e2d2c5268b0e893f037454e449bada2354a23dc027005614b406e821d08f62a145458a8f14fa164424d96c715225a8c46b880b14ba0ddc5068a93262e141c53d449b805605a423dc02b01ba087401381e908f6508c2d3802b033614b4acf87bd1faa229c79e83c70ea207b44d5447b805603741d3852d2d8e1014235892b08ce23845968b2b0fa62344b51446b81ba0a145888b3914f22cec711837f1181119e01580dd12562384468846707065b441df831708d6388c23d8e8915b111eeb518b1a88d7037458c446781ba24ac25588e0880b00ac445402d95de07045384027804e00b401580dd150e0fb6015801b0a5a34f406594db134d00b6013802b0b5200b430588cc805b00ac2d488cd005a009a181cad71d9e2c12016c1df0ab634f406583b1033200ac296802d07da27841c6840509720384515809b1e920c0c13f440581ba10140e08ae90fd22bd454b863513dd101629680dd14d629c452f8a770c6a29a21f6cd3d0242077c2c780cb07620374015823706ce21ac13f869703ee01e41f6814305be14b406e846703822bdc3f48ad50e5a1012233ca7914ca396c202c28d2b310fb601c89d501b612e436c81399412098a016cd3d01960ec40cc802b0a5a037409c802d13c20b7e53181c1158100b6015852d03320ec40658d3d0272077c2a68557053a1fc401688a71e9228ac3dd87192d060fac277402d819600b209cc237040a25b2013c0dd0056087416f8027150e0f1c18b93170eda00ac0cd852d01ba171ca5194231b5a1c1c45380c302421cac05b888b02721d841f68a9b14d62b640ca849687db29b454e80a7219504e65538ae314ee065409c8496804f0b7c015819b0a5a05a4a5180c3004e27740e088a3005605a4296942305ea528c0ea867d0c9230c41ea80d701aa27bc50d8262804f0ed42d387690b12009c27f83d713290c56063949300da038a16fc1e905be00ac06e821d062229745428a7b14fa2a4c18a8195045e1d94b638a90862300ac06e8ab329b6217c79c8ada85cf14b406e8b1485bf07a401580dd1e7a2a1a10ec19b01be29fa0f4c02b11e107960c68191010e01aa015d52f004300840da802a831f0e2ca5086810bc214dcb7686e91d42594c3218972827f157c2a8871d2e6904462b981e481ef271c6ff4021801a008413a846a80430444010846b001a066438594a3284611cc1da8ff3053a0c1406180c70262083401c808b01ca126424f86a901ee043c48b818f1bea1aa401581030f2604fc4968de2831f379470b89d31c0903de35484992846083417a85a9097a03dc6fe82e7168e37d207bc06b05760fb49d18952804311ac0068021016a0444385829d122e3e9c0c78311093e33f46ff800d00561c2c14e8fa7031e15cc6ef8dfb0a4a215a010c02b001a008414e870b09350086088802b09361ac4006870b00420244138849f043a575caec8201075a26b41aa834b018e03dc18b86471bea10140f48dfd09ca365a0f4c9a5094a18040f4421d893e09c401586b1043a0b7c2338df10bea37ca233cdff005617a447088d114a50b7e6838d0519f6340c52085e8843b127c59889ed04e200ac2b982df043a16d4173c2e71bed087610e889085bf00341c5849f274a198467e8dff166227b47108dfa804300347d3818f00420c4424f8271005615cc10e88910ced087698a8cfd05be37fa0c7c2772bb2119c264821c80bf017cb114111822200340ce846a80bf0244335805f031d0446088800d053a1c2c235c49b0055044600688070a8211ec24f8c37001a15bc048866b0c9e12e4072846b016204422b7c02b0dae022c2b786528daf3e9c006802b08ce194a361c9411a0e0e646d1465393fe2cc42b986530cef16d4292cddf0a4a37da329c891262a194a233c2772bae57642d28201075a153c2af84c906960d5c063846700725aba329cdff0bd337f46fb88f71b2d15be13b88092bb111ae07180e50186031c058820d08d511ee2a0849f186e003428e854d08f6003429b870f0d025bb405586d70476007c321870888f7022c0558357047211ea2a0c49f04e230da24fc1c10055126e0e08c3687f3) (q (ReplayFast.packedGroup 6 0x2f82134cb73036a304a103c9971699028649f8c3704d21e9412c80a1060a37fa050c01104d21e9412c8dff01be0a7427985a928460284098820701be0a7416f8bb284d300446fd42598022261a0b6c7950f621ebc5fe4011802254bc47c80112a5e05b4bac861301ba289a127c1b517110876146831b0541071655487a1154d00f601e81c482db0044a9785b10b5616cc1e3833301da06d40df816d126e285c79e8775043a217c54e874103ba2acc116c1f9231905b60df81b5078e0ccca9783a928be4c5c1a78e992bda087411684b3078e54bca2f824f262e0ccc1d4834f1d3257b40df81b5043a08b412c84f3097210241b5816d04d21d141e3825906660ea4a2f834f1d3257b410b4269842e099ea54885b011d096636d87510e0105b60b68af8845b08b48ce825910b60392116c1dd055a0b3c34c41c58dca1ba40c7c69d120905b65818a9919822b5c5578761014e0a341cc822f0a9103b62d9952f01da05b406e84b30e92467440381e90f420a920b6ca770f4229e2076c3c7066654bc1d4945f049e4c5c1a6836b069e3a64af680ed09661d24337863b0c921d4c9ce801e81db03745358a7714c6299452f8a3114c1004600881c501da05b41a187a9036a30dc05ec29d017905b60b687a9176505b60e2801101da2efc14e81bb169a02f65ce80de802300443d480ed0ab9004600881c502da5d6c05e416d89e616a40088563023216cc0ab9141096602f20abce3b02d206fc5c34011838a05b42c4851d02ae004425c864f012211643a294550b62472a008c16d038a162428e84f301da055c008975b2d061c64a7084c311fe1d1433685570cf21d9ca8283510abe0b34321873c82db07140b6858b0cfe1df434484b309e614f4b4681ef176608b43278091031e116436f851f0bce529408196550b664502116c9690b22241c6fa84bf032a1bec2d9830b0206137443688750fe653dc052849109261acc22e8f0f0a95063e25c8d4d194a0774bc084d882db05b425c80ed038a063c2d884d882db0c0c5d981b5032a241c0e280ed02da5bb429b86810a3a1c9c05586fb0e1e15341bb822d0476007c32186e10d2e18cc13484bf0206137443a87f30f9253dc052826704c6035c0ed82b9062e5c9a134ce07187209a49918d9882db328c5d989071bea377c4b4816d1bd10c0e5d981c501da063c181430b81be1182181c5b3120e25a46fa8ddf194613cc0b68d49020607748ce81f510b653740f68a151bd505b625f83dd1a96040c0b694f8831f17e40c74285867627d20e2c0ed125105a607d8101176903b60e280ed034605a2076c1c5060603b4346838881db0c0c3d781c501da066c1428349100e0e3418581bd13190d2618181c50f5e0d22142ca7716a60a1406e434981ba2c6a181c1c506061a3405e4303838a03b40cd8303100e0e3461b830b900e027a181c1c5017903b675584ed01da2632142c8071145071658f81c5050a0f94278865f03820ee44c08dad275e528ca11872b0d2e02e40908bdb16c22de417bce3310324fea0e2c7870d6e0a143b787b511da1fdc1f2868d09e218340ad81c505bf37a461b8ca31bea352c6d6942329f21cac09086ae854b2dac0ee8b96850b0a140dd893f050b0a1475582a485ab521420582c180ee036a142c285054b30dc3d78c5c850b037c0ce829d114508fe39c961881db03b443b41e985822db20efc01b006a06fc5f04035805600d406f8ac702c7009c45589e0806b00d430581e90486058c339802b1625058e0138587006a0ed42d38769003613cc01581632b3e00d20b1c99508be3cd201ac23f03d20de43b78761053a006c2c880270056090c0ca8673054a032c0ef8d3d0aae153416f828509361fc416a8035153a0bdc56d40358ae2009c0158b271552058c01a42f7ac02018a01ac0352c821bec54c8b0706050b5600d849b0ede009c015834905aa12b454f816315f90b7e69e812101960ec45798b3916460b54570828d07363b3c39682f711c207dc2be87b885ab126c0ef85590a9a34f405782d52a3a050c10a834f01660fbc43488b309290a960f4823f048606541bc85710036009c01582a515d62c7455989cf11c223440318779153a19841c196d1016a099456d822d2cf10a9600d802b1631090e0158a6c83d307a416f85a70332006c27980270b16075c1858f35275e177422f914d114a132a0f4c29d09e600ac0f482a5167629e4b638119164e090c0819144854b07a400d8591004e00ac15285af0a3e0b7c2c596c72b5a546c55a8b230cc23882152c1e900562c6c3b1829d0036009c01596c70d120e14a8d96cf02322acc8a2839f12562a7480091d1054a23821a4c0cb094508fe01589da8037006c11f8349037206fc1f6c02b0b5223345928b408693009c11f80df0692278400d81c3037e1dd45c3423f88ce006c1f6829d004e00ac2d481b9037e08fc466931708f71a643a486ac847f1d343b7829d100e08fa233c01b037e0a740138467100e536c3a4846b13825c245b6446bae122d62233c01b089b06fc0e18bb2880b06e44db43ed803606fc0e181b9053a009c01583bf2eb2201c4db8b6b0eea1c0a1dfc29d177a1a24bad8b5b02322ed43a48a4e86235d6458d42df80562c6a142c02b15d5006e015828505be006c5928a3c85cf066c10e81b514c5006e015828505be037c00d89e1158d) (ReplayFast.packedGroup 6 0x17640164021801a004401040ed801a0fa2055c4ad053d0036006953d0eda00444f0800d0c1600ac055801113c20034305802b01da075c34c82b90cca1f02055c2df147900363b6800d02b6066c3e180ab025624c45ee412b837e0032055c011001a03740ad80ed07521da427981bf0256148c0ab85a72b3e1ef49d78f3d1e6a1cac34b865b132a161c5bc8ba301562d8a0abca39001904ae00681bf17c5003698b812b002200340ab803512622ada0abc011001a2784095814d0f1a037c0b68011001a03b40ab416d806a29b40ca816912622a820b4c011006a1d84031822f119e53c458a95e115b5055e01a893116550536008800d163504ae008800d144d03b600880ed0e9a009a076c0ed1262004400d89f681db004498b800c817b01b40a840ab912a02aa01dca010d3a0f442d1864f0c921a3c01d40ab863622ea032c3a72989004603283c700ca004405e852d025603b4055833906060e14b6386890b165b3c3c08753029a546c323414d802214b407680ab042e16b431d84ad0a621e9430f412b80ca04aca8d8385002202f4296858b0f020a74344968d03de5b1c07680ab0b6205343a98647042d053614e83c3074e039c3d28207144904ae07680ab04f903b603280112a5e14b4bac84b3015616cca83880701da1d240df919d0bc607740e2401180ca0044055812b044e184ca9789f682570194008812b2eb20374a978b148257004405580652a5e27a40df89d6815701940088931017a02ac10889f6815704ac05e80651262004405581bf029904ae05e8065025624c4008874d13ed053659587ab165904ae05e80dd00ca24c40088b14817b54bc03240ab97e61eac5f84065817a019452d80ab017a1ec403285d9054206d462d40bd80ca094c4bf40ab80220194480816c80cb019405580bd0f520a9429e812b04f614b43268d78825702ac15285f90a7a02f43d4806504f617dc0ab829d03822fb45ec81e9179626bc1ee812a817b02ac008814d054a14f43f480bd0c9a0f3423040bd9a9e02f44c1414d81560044152853d0fd202ac15285f90a7a05b42fb8157029a214c44f414d825a0a741ba8bb3029a535c0f68729001657ac1338ddd1b2608746f041578972193c183414d9bea055c6c9897503ba14ac0a6415786ea06d4429821d186905368de9049295a5c72095d19f03ea48ca055c0650256055c3d48d7902ae1ea4095827b015614b440380650b5205a42fb944512ca52dc0a6833f03820c2a0b4c9fd037a26220abc0ab04f614b40b481570b5251140a6c8cd069a1d0c0a695630c8e166a0b4c065131202ac03281bf13f9055e0558157155a06fc5b94157815616a44668065025609ec055852d100e037c0dd85f7288a259408c834b296e06bc19f815715aa32540b4880282af046425985b302ae07e48894207837e0c2a0ddc9fd037e2622055c12b04f606ec03280ab125106ee03282070f5209ec485823b03762d3211dd5530f5204ac06f95d706960bbc3d4823b03822db211dc5532d9e07743d485b1038246440fc8bac840f09ec09582a5040e02ae29b86810a3a5bb41ea870f0a9e1534055823b003e15e432189630dc1081e0958d4b055a09a4156851100ca09ec48586c32aa6081c61481b51735081e1ba822f0b62081c0fc831b1ed609ca156c27b054a04ac06f95d706965b3c156421d83ba0872156cca30b6228ea152c065125109ee008806502da1ea40e08bf4813f176446640658022027c13d898307a20a1c1aa834b094a0194b75898a84f7027c12987af0e49094e04f895482db00446fb40a186f2096204fc0110bb211b45ee4011813e05b43ba80a10022546c15641d7aa5e0e9464480e682db02840b687b112f505b600880a118e637ea050c09f0142546c008809f02da075c3d5860b0571075e30580e682db54bc050c09f0c1602840b687b108fd05b604f860b0142004413d40a1813e004412987b10f5602840b6951b17c505b6533816d03ae0372050d52f04a61ec45d9409f813e0a940cd801101420b3c3258b948143028417b83852a3a0c12185c11914f22fb40f481010ddd0c1615280a105ee027c18287a5061606fc05082a5013e0bdc18287a50616066cb6381190022284451296c7164e040c55f8377032a3cf43588e2315523c5c117883086170e1453c8b85175a03740938689273e2db43308a2e860b028417b83852a3a028417b96c7013e0a940088305037e00441528b18860b2ffc6df8a750bde2fa2181c7210f561e946c842f7802209f404fc09f01425b2c04f82a52b3e004417b83030f562c6c0d88c5c8607004415282f7037e2c6217bca4517c1027e04f80df054a066c17382df8372307a167c1bf05cd027e050876d013d0b360da8a80813f027c152801101ce1eac15cc405145226da04fc0a1054a066c00884f31e7a084404f836b05720b343d5878a859b2e0c0df8abc85730ae43d58be3037e2c6a15ccdbf17c206540df8aa504b22cda156c3af036a24ca152d52f014109660ee822f0ec20e64146831b2b2e1dc4ad2425380222f82050c0a104b2004427985a9119a0a943d887a5055a06fc6268aad060a567c6d693af2946508c1298a9715aa1cac34b80b902422bb41cc82f6855b1d9c5338bbf01ba567c2d393af076a3cd42c585c8854b232c0df81c317750a863d88be08143004405087b10382))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc5f18ba1066a04cc5868bda83732f8c5bc8665131d04f60da87a7072e0dbc5c68be32b8e2f32099c4b102661a540f28557027a1e0a0bbc1b902ee070c38881b318ad070e73d81c3038a06cc10187a71ae239e462b8d1d1cda09c447d41c586e216040d981e9038a080ea7a8c56838b551448a81c483d3351462b41c5838a126473c87371c9d07169f585b918d6312c60b858f1419070eaa28e7682ef06e40e181770e2207142c285bf096216ec2ab84b7039a163c388820303d10846a68840b290a59540c542038f4e12641c5867b26ba198442e8203046e21ec0d982070a1a3112103c0d92ce9080e0d98c1482ef06e40e181771af2071474383710afe53d41388cf91a8a395c0efc7ad0cc657120e2c1b318bd05de0e181b9038a077c1cb87a704e253d40bb81f5aad235720efc1c506e235dc6a294f50b2e33945068d66838b07140d98c070f4e02d44b88661183e31740ef93cc83d306cc60341c58366307c0e281df8f4e0e5c10141c59892272462e41c3837207140e141cd8e325384b4141c58e2207020e1c1b92a8a07147429545038607320ebc2712a8a079c6da41cd86e209c4aa281e71b7d07160e081b883871e8c74141c1aa8a06cc62d41b9aa8a06e438882711a8a07045fa8bf117222fcc5e887a704b507066a282710e2206fca7a806f173230045ec87ad04b501be2cb87a700de0db40e081c31392283446795ff16e1070e3d38685175507063d38685173d01be5cb8b8b00de2dba0dfd54517fe2e545fe8dbf0f461a120dccbdd169255140dc8b8d17c22f942df84990b0a1e9c3ce81bf16c21e9c2df84b7122619ec43d8ba11782081406b850c837f16645b0838b26ba198442e8b78837306e40ddc4b10b7d06e65c68be3179a55140dc87ad0f462ffa0dcc395046a06d6aa28be0835f23643e388d710160dbc053970303420aac1a2419b848e1ff203bc077294900d608184bf1dfe233c46c854b0f8e00d4a7b416d8c7e1b52080c00d020105a60068c9119be3bfc6684163801a0f020abc667186905361548337029a392c21692b4829b10e4957412b801a5bec6544111801a38aa080d6ab18e103b60068d7281cf003473740df801a331a06ec00d1b7901ce333828a80c7003462c4021801a008201ac5770e0a11bc23884cf117900b63328663194100ae0068e7e804f003468f402183ba326a00dc00d1d0100466fc800d801a07040e180ec801b00340158011004206fc016802b049e0082006c02b004206fc5598011004e00ac0cd81bb001a201c259970f00360c54a6d8021037e00d4173806306fe15cc06e803300ca02e4061814500e602cc0728a950cc21de4467881115b60e3c54e40ddae122a82006c021037e00ac559801b005600840df8011006a037458a95e1001a0b9c0ca892b11c2037c5708a211549037e00d802b004206fc03180dd05ce0dfc0ca8169153903760dd8f3d003700ac01081bf05ce066c00880270036039c4038749058d006e0158021003627dc0da81bf14fa0034173819b0022009c03187f911c223449e693271dfe211433086fb15121a64bb684c10b0e139a00dc021036a06fc0158a7d001a0b9c008802700c60dfc2b9801b0ce6039c54487f901ba2384a9388d1101d00360158021037e0b9c0cd8011004e003406f84b3100e5c3c08840df801a00ac01081bf144a004401a8b2f2bc22b9457b83a7157e2ce43588e23035e4c2206ec59100222312031c021005600440138063037e0c440dd4063804200ac0df801100c60374016c853006a1dd401640dd8b522334a8d82b880c7008401581bf00c606ec06e8613029903760088035004e0034b68868915c62cec55e8b37165a00cc05c892480c7004401381b5037e00342d488cd057229f454980e72d961a2434d81d705990086080802b176600843ba8b008043004453681b90042037c1f6402194da03740cd8011038a008403184b3100e536cb87846b16f20044146812b06f215c40ab86610ef2233c4128bdd0cb201920abc39b01ba12cc00886e50d2e24d447188e51052205c0ab8065024217420abc99116c9018e5bc8a6d038a0084095837901ba066c2b8801111e623844688eff0eee1de437d866102ae2f74032816317d2018c5b14157802223cc47287c5016a5db47149435236a5d8424c84ad17d22f0c34d847c8257004400d816d03be148c5bc800d10660de406e85710022055c47988570b6a23845e0812b17b507161bc8a6d037203740cd876f0022211c0e289f7039a201c23d41cd801a2d542c985710ede00445a88f0111c2234430a87770ef225742c384c10df6198405a84eb2ec25db451688d2838b06e40068b550b26004400d81c516a25b44780934512b9058e2c384d680570044015410197c60404006801102c65d640e64163820200442d4802b004e299c4668163077e2e1a080cbe30376546c5f08101001a1ac4008802b033603b45bc801100561a6cb638119228e05cc97d41d786a61a620e2c011037232320ddc01100562742080c00d18020044015800d177e29e40dc87df0202058e008802b02c6066a080c00d002200ac53c8385004e162c5cc86892d8e0464080957f03d2443a0b6c0110a4e00d20abc891262a06fc4794101820203ec5f6412b8932237a076c011048500865f2800d804200342264021801a00440768021006a) (ReplayFast.packedGroup 6 0x2c48224491849a07e41b74261899256cc4da834d04c10d0e06c84c90116021cad989b5069a081c132424f92924944127423b84760f741a1448984f61e8c13942938e661c4c7b882930eae0d2c48c447f816a1a0c259849088fb32e4204447b885e4d4c3f2400d801a3f72238c00d2d4911be006969c86c700341b1446d801a1412235c00d09b5057e006815e80ab003402a4467801a2aaa078c00d01e105d6006817488c300343eb4123801a048a22fc00d2cad11760068e62889b0034b4a4405801a5452200c00d27c10fbe0068f6287db0034a1d43e9801a3d6a1f2c00d1b910f3e0068aa2879b003464143c3801a30621e0c00d15710efe0068d348773003473243b3801a2fe21d7c00d1ca10e5600685348723003429c438d801a14ca1c4c00d0a750e160068cf286f300345d34375801a35021b8c00d1b4d0dbe0068d9c86db00346e9436b801a37521b4c00d1cb10d4e0068c6086a300345904349801a380a1a2c00d1a510d0e0068e90866f00347494323801a335a18dc00d1ce90c560068e3c862300345f7430b801a3822183c00d169d0c160068c2e8607003461142f7801a30f2177c00d15e10b9e0068e1285c700346f742df801a3242167c00d15990b360068d7e858f00346a842bb801a362215cc00d1b150ade0068b28855b003456f42ab801a2cd2154c00d14e50a960068b328547003464d42a1801a337a14fc00d18150a6e0068ca88517003466e427d801a334213dc00d177109ce0068bfa84e300345e9426d801a2e4a134c00d17cd099e0068d1484b700345bf4253801a34aa127c00d1a6509360068d00848f003458b4243801a31ba11dc00d1c8908e60068e14846b00347334227801a34da10ec00d19c1080e0068e4683d32eec0db8b5083cf109484141e58b3a1c32094c1f9025245720ebc1d703bf0ecca6041d7920656fa0e8c34b116907361ab8239079d00d62bf8761032a00d20e2c13d0021070e85d819f222104f6006810f00a21bc2087c00d00a2015473f800d00de508c17a8051027a35cc00687ad06e6508c30594a301860dec04580b9026204842d383b52c063fcc7ad81990d6e070c01c80e50932071418b93af0d2e0ef421f883d10821f14369863d039a254c08784bc839b003412641c5801a1eb47ad82bb2cae10fca3d914e83870034a11860b294604c47f983b503321da402a826c8383003466b8c832ad233820dfc00d0d6e0d8c0cec6b124e504f6006805117be04f4006806f00a201540ce81b5801a39f20cec19d114501ce0398132835f003414d8b6682db1d448d4413d801a01442004133801a2f7a037c051015e0034028806f00e60dc4740800d1cea09c43d1800d03ce36f2057c00d0ba501ce0d9806280df00345ef8051aa8a01bc3b49551188e3ba42aa85830b0216fc25b8073015e04cc9e894f5076a508ca518dad275e3cd409880d50e721bdca1685cd0cba0da41c682630c52076c0e88051062e356470f8e250f5a19d2099c0af00e601bc2df84b72aa216042c1856b0aaa3ba42cf8c470ed25514099835f29ea0ed4a1194a31b5a4ebc4568f3502620f2c06a87390dee03f4a1685cd0cba0fc41b4838d04c618a402681d100a2389c09e8d0b1ac636ac0fc8103222104f63d682b682670dc42df84b7036604cc62e8c57183e31143318103054504ce6108c6318560c8c3d68663072102be0378073026655140578c5a826716fc25b95510b0215547748c470ed25514a7a83b52846528c6d693af1e6a04c41e580d50e721bdc07e942d0b9a19741b4838d04c618a402681d100a2358472491291c6d02be0d9807380de55442c18bcd2a8a01bc77495510b0216fc25b84990ad61554623876900e62d24a7a83b5284636b49d78f3502621ce437b942d0b9a19741b4838d0c5207440288bc080e755145f0839500e62e345f18bc10f5a198c382816c80e72e3c5f5836d03bd01beaa2817700de161438885bf0b7612c425b8557039a01cc2df84b7096212640e081b31892199c60f8c4529d23152039cbe517c22f745e687a70cce2f045ed83dd0a424af482492f880df05dc0378073027a06d40578d9118ee53d46a28d3b1cd6138ca818e96815f1eb4332884511aa235c46d881f1016210c0d78d45184e15a461981bf015e04cc6328323020635920dfc7ad032a0dbc501819b183906be3d6884511b6210c46b880b0cca15fc0df81af0ad2314c1388db8837f309c6b794f50a0e33aa0dac177036601ba09ec19506de55147538d8f0ec206cc63a827129ea351467c8dd91a7228cc734407382ee01bc09e87a7036a06cc0df8d8318d609c4a7a8d451b9a34bc72f8319014e01ca0dfc7a7072e15fc33287fd108a315c6b882711a8a0c640d78db0836b06cc0da87a71aee1a1462e82711b8106d63d383970ffa211446793151d9e0c8c0da41b99a1e53d462441b5983e09c469f413daa8a04f474d8d810f4606cc634827129ea35146e58d2d107e397209ec1b32a8a04f4a7a8c5a827b06ccaa28e832a8a1e8c09e81b51a8a316a0dac7a32a8a06d460d8d1704e20b8c67a41b58f460e5c0ca836f048a55141178a1f0eca075a09ed545184a09c46a28d4305c635b2037cbe500de2f72099c335026501be09e81b500de35145a4406f969209c4a7a806e836b55145a88271037d04f61cb81b50f4e04f45c686850372)) (q (ReplayFast.packedGroup 6 0x91c07d80c90342029c1d744ddabc20c6c42288cf262a55a426cd59f0035107e21c841f213510e615f8421086a10748464421887210dc21042bf857e2d1421d84252599133e34980f0897b043400841b7979a06c40de8c3482cb05942a181b701ed059625e817d02ca461225ed29702ce45e224ec54f22a505e60bc91ca891b13dc27c918a83d307a40de81b1187d12062ce8513087b153ca7e411d8fc2504c00b800b0322062c19d811c882b18242f2439d87de09341ce82f688234c1498186c725d90fe6039801086cb06cc09940f787f203dc683436383662e021afc2d928110c66043808b01b2035c49e889c854b035ca514295837e567c0df85a7076a118c6d6862f0bb2102400c81b90d6e508cb0188a7012618a417041bf80aa06fc00d879f0055087e152879f055506fe0df8775003204ea106c1bd079d07d60de8246833b0b9c1d981bd054904ee0088137848e04360de8132806b25dc9394019806a06e400c87e72a5e508c09894a30186227405981931b5a1d4417040b3a946030c1988473021a071200cc6b7037200d402a80b31db20d9409d95d904ee303c1b186b1018e030c26492fb113a0064856894f08624b1a059d52f006a071401a86b700aa25dc0dc833b03ea06740c99325032203ac086813729a208341e580b30a1a52043598722833b1adc02a897715060d8c0ce41f58d6e00d402a8977067606e425e805325ce06e401a86b700a612f402a897703ea4ba42178d472e524aca0fac1b9006a1adc02984bd00aa25dca5a8dc725da4bac1b1827508b9014e24e83ae806b014c10f8d45063207d404583f329ea548479b86b7037200d414a86b108220d7ca4294e52bb218041e5435f86be4904873841501ae4932208d23923c21a6c0fc8dc286bf10a420b923f23c6491c06b826f21c507d6029821f1a8a0c641af81b903ea1f849cb835b86b64b24832435b86b610c4212922e863308046a3805083eb06e40fa8d4506be5484a7a8e41270a4e0caa342959b0e0a52170d6bf05c2490421d924285c310942139258843f087c6c386b7043e06e414ad4a30186508c098889d29ea1f9c1da85a129e6118c79a85bf0b9a0fc4608808e843f087c02980350b421adc6a2829502764ec407b87111bfa1a44016926c852b351410f835f00a600d4a7a81b90d6e03dc35881f508161c446fe8691005a4bfc96e92f7084a105c8538edf2585087e6a2835f29ea16840dc86b72a06087c1da94a328461f9c0618131113a00e42318dad1e6a18bc2e681e70ca2023a10fc29500a61c4410f8dfc852b06e40fa8053006a1adc07b952105c222bc458931511a237a43888dfd052a5a8c3538759170d0b860dc81f50d6e014c01a80f705c21b3418c86630e2237f218cc0531bd10b8624e8de8852b37a424e86630d9a22c446886a7052a2eda0dcc2e103722f040de8afa85c304440298dde837306e408841f58c7e06e60298ddf006a35141c995210e2238bc6d28e1d0f5a0dcc331857b141d014e65981b91c7e3cf402941e7a092257a029d5070372540c76c86f301860b8408c81e7272e16fc06a80d729ae014a0f3c1b92a0653d437980c305c2578406381e707e251ac02285cb26da551a0f3c1b91db21bcc06182e10232079c2df875d01aa035c3aa959b00a5079e0dc8ed9023253d435b85d90d621bcc3cd84110b7e035c0478837091a449a0dcc6f3018e184c3cd94f50b421adc0dc8481197a4c5c79a862f0b82173465983d929e603f40f7865109b2567c45380932a8d06e6a7a86b70d621bcc05c8613006a0f64a818d451e7a06e40f381f519761a6c2cb843d0f3e39520fac69b0d6e1a440fa8ac3260a1e7c66541f58cce49b20f3ce7317ca395c66684e31af106e635b86910d6224540f381b917ea39846c28e8d2af6336a0f3ce8b17e6397c66c84e31b0506e6464899a806b540ca7a8d1b03ce184c6a286b71e7a1a44a7a81f5099e1bcc0d180350f3e2de40dc8c7d0b7e029c17ac0d521ad00d60f38f3d1a8a07d4a7a803507b20bd418c85d916fa3204abd8ce686332e14643957b19d50bd668c85d91a2500d6a7a81f51a8a079c79e84cf006a03c46478d250ac233920fad4f503ce184c69141e783ce00d4a7a8ab3037a2de20f3d4f519f900d60f394f51a4a351426e952129ea33bca7a82f5006a33f43d381f51a3a1d645bc8ce506320a34b3084e483eb53d417a803519fa1e9ca9081f511c223444e484e58e22348a01aced90e2234746918b790b2e1e7c01a83d919c9079e0f394f51966342226ec1a30371079e0f381a31a8a06e20f3c1e705eb53d42d094f31a35079e23284130d6e1c44a1181312946030c44e847305ea53d426683dd1a46198c9d78f350b9a195c1f892ab03ce4ada150c05505410a2e5b0828b01be55140d88c0c8517037c14595452a06334c2978cb3196d0a2e5b080fb053a056c26e81192a062d8407d84dd05162d8427281bd0535139614e815b02321d143ba94db078e217c10b920d0c9e0104b2c87d889bb06f426e829b0eea536c1e6885f12420a8a26ed5452a6e32aa187d5cd061e509a26dc1dd01d9136619e875e89af172cb1b44cf8cca198c63d44cba6ea1aaa261cb5f0cca2f5a25fca13180a199462844ab95ba313a252cb6914462f52251d0ed034a45aa24fd54500a912661ec80ec892b0a3407d96a68927) (q (ReplayFast.packedGroup 6 0xaac15682b5056d07660de82c706160a0411c417584da09ec1398379056a0c420aac3b1019606b4a518d3d29ea00040da805506c2055419783ab05fa1fc407884af1246143c11b823d068e28ac10a84b90db6076406c89ab00ea06f4163812b02ea03ec85741d98222036c025808e82ab53d41b088531a7a0b4419f403f9a7a01b4541885329ea00040da809309720ec40658001036a0d840aa8199007e0d3c434963304fe1a7c197814903b20c2416b8a51137a1d6a138cf6d037a2d8413882730cd25cea0aac28f02a900fe00081b506ce032c1d881ad01c603842ad803f2c5a14a4168c001036a032c1d89633069e0d8445381551e920d9c0d687bb0aae1bac8ab84b901c228ac1ea84690b7a1c4c16886f886c300040da80cb0762576caeb81c5067609d21a8c08f02210c561ee8110854f19940df42798d0607420dcc73b12d6145a088c1112a4e06e47164111aa8a0442064c3f12092032212ec15d01e1096e2ac85ba84130ca419382c682070a9c15482cf02060d42030c061282d044e12d811306c1080e38c9683140a5d7c4f285be81931c5c0e4407984060324a1482fd00f251a4573820d0222167424e8a3e829f0fd44a383f28193080ca1482fd00f206144638c9329164e4c0a78a3f0b3a1694a08936b22ae032419c88cc819301542ea85cb041219140da868b0192494436586c924c9082602a85cb0bae59044ac414f85fa01e41018c93030a03cc429814e840751b4a1482fd03ee048418b825d0412116413c83810b7e0c541b882030fda015426a4381a852082422c825d05fa01e4a45936f0acd09e6a1482fd00f216fca4586e703690826a1482fd00f20614ae68c9302a6522c2e1820910d653d4229800100aa06d4371848b199d0976a1482fd0826170c106425b87f60d8420b84232469093e2bf825a820b07e406e405384f259cc0f981051fa206d412780532a4d041612e966902090df6aa181d086e703b40ee80de82eb05d4171433386f207e412d433186e60df414d432580221e8c00d402180420dd213ac2751506032c53780e301b60d741a7823d0966464a0f5d4a3018607ac198431b83a209fa174cf7100790b4e13593851f610afe2d280c72a950a2e14582de854f11c407642a388ba1fba14ac091081a1bf2140c9c106dd094671c840c83830704078420d857e10e4210841f2115042ea97810a83af4de49bd410b841a0e941e2834f29ea536c659810b03ae16fc25880f103da50440ae41ed87ea0fcc3048a0483af011455d410baa8a0e941e2834f2a7a208ca6d810b0b0612c499489b928c2135c2658f5e821708341d283c5069e53d4a6d80f102160d04498815302ba07b4af4410b83ae54f41d2810b03de03c4659820d078a0d3ca7a94db0b7e1b440ae81530b3a53f42a78a3f050252d40bc420d874a0f141a7810b078e53d4a6d81190b025614659887b2a8a55442df84b10682092cbaf87530da21a1a0f6c5bf01ae05720e3c1c72341070608c8170835334f49b789228337161402a416983da500c02180e4826f0c0c0d8826c822f00dc23a842d07c5043e1f8904915fd032620889510d7a1b0498040b3816609341cf823881670e5c1c982268157431485890c3217e134c23d407589120eca000c0ab026606f41238001019200640598075026d02ce05983a0819300040648117021e0f3c14d81bd16c1043e000801102d202bc00086b700aa043c6078075038105a60578665022e000435b8055021e303c03a82ef07820b3caf08393045e06a41564117821e01d4000805508e6045a087c075015e00040b4810f03361eb4acf8dad049a0b1c185836f0e5608340e282ee841b1d84093831d092e065413d419b815e043c0008075038a066c0e0824d058e180c13d41c18cca06f412d826d064a06fe1c9822f054e27620cdc37d07820aa416782ef072606540cd410f8002032414d810f041a2d8201ac46f00690326064816980ea000409bc055022f1adc237811681930324000813701e2006423980b30742071209bc0af00ea0324055815b2b3e0fa400084051eda1eb41b995590cc606f413840c98002004405a80c9026d045e35880348193245c00c407580ea037c0558275026d02ae000801080eb0004008813310a6000402a86b70c1625dc06580af037a2114467931500ea091c18d95db1d9e037203ac60b0035000602a802b01560a8c0008075052a126c06f40758d6e01541d382a3021606fcb6883cd16c20b7c0658d3d11061fc40a183cf0666032407d845d0d220c9c89a400185d20a8c0df83a700aa1adc13582952bc25b440e08b6126ee1364470837f08ba234425687770df60ccc38a816907020a3cab282512c960b4c7c281170002173403a44d9838213d45b042e985461e7c79e821c8547158426c83a70b4e580ca11860b1e7a171ca978dad078e28dc17483cf0e760b7c1518b6101f64e1cb1744d98c160ba479e83cc85d302bc055c0ab02650a5635b86b108de037442f846d23d902ae05580dd09ba1e7c26c40ab8cca09142bf837f00aa1adc271802705d2528c05c84e5100a233cabe85070ef602941d7829501561584273c0e70e0a03b2272c811071d0ba6013822f06fe1adc237801b0f3e0ba4b3b44e390a6182c18d801b0f3e5b6226ec84511b21f1c2bf837f09ba009c988860b1a7a220c07681bf0286) (ReplayFast.packedGroup 6 0x7ec10684f3001a04bc1b587e30f4621fc21f8394841b467c1f284f929360c4c8cd412982520b7c1e681f922ba479c888918d056247bc3a791f323e2058c27d800d064504a610681dd0576078c0fc812905721e8cab64129a8460034181812905990836116919f229646341df82eb23521d448d591a10f4605d4235919b001a1ce4207420b86de0934095822c84130fbca11844c840f104c1c8420588260f820f3c4130719076e209838883b3104c20141c188260ff20dfc41307fd04462188110837318fc08841af886604420d4c42f0221067621b81108327109c0884177884a04420bac423022105c620e811082cb106c088415f883204420a4c4170221050e21d811081e710d4088406181e60182028c3b700a1050621593ce827b52b40f3413986ee125209ac3b70279033e28586f4813f17fc1254017802e1b3a01dc11106b64e5c170400d8286003200fc42902210036ae480550056052400f809f026a00ec087815f0282176409c800d036609b426f82688077052439d83d1100e00ec5008287019e1d541a58357052a594c33e86d92c1a05320afc09f1216037209ac149013e242c09c82af026a057c06e4135813e04d42ec89310395057e0da89c911b6210c087856901d905062ec8062813f24c404f401f8bb201540a48931003e242c0a0845f073a057ca038165077e093c1e681e303ba112c0b8955d2ab210fc37d8665068a14040da41718e76043c1e8803b02e1059600f81410e76059408783d100761d740b8c755052a566caa34165829201540af9407003e242c0a080df02ca3ce41ba4165845e24c42ec890b073a052422f83bd107a050402a816504860fb41b681971eae53c20b2c43f054e0f7c0df81b50cc20abc01d86e909660da20afc9310bb2007c485814100aa0524173836f05ee093414d82c709220cc40cb825923e5007e9d5814912620cfc22f8055003e06d422581db004204ac0138fb103f255341058f3728c6489c26b86b90ed5007e0a485a307a2082c500869d0e36193c324801f098e06e20a4c14312621c7c0da800107f1050e65f873b29fa1204659933505b104e64988010822b14bc088410f827206d2079c48d230213f49794061a2fe4b4427d92d8801312fc255400580aa052425b8005001254d4a424047877649aa004c38b2a0a011c002806100aa0524774838b096212dc07980d701b20024088954f0336091408a855913664d740878087020e081c0bb823701ee0b940af410f80aa011c3fd811880c354d402a404780aa54d4023805502920014774838b096212dc07980090222553c0cd824526ba1e042dd855700c2043c0c28143046e095c47782e502ee03dc0afcde910c637d20a1c005029201540cd838b26ba1fec103410f810e022c0c689b502bd018602a8149000a066c2dd85a107161e049ae8ee901ae0024258954f01e201840a18165139a1d4c08793330505059602a8149096200141c584b701e6044e08981108287018402a8149096203c4002819b0b7616841c587811dd212dc07980d700120444aa78205021e1d4c089406180aa0524002819b0b76168425b8060821f1ac40b2404780aa0524002838b0336011a079c0450285011e9ae85bb07d62122002c38b2a0a011c02a814909620e2c08a85a101de00143fd853f038103be0c9817101e1011e02a80472aad023e07780f30161011e1c59505011d00160268005008d023e0cd8055029212dc1c584b1021e04542ce81110ff61d4c047840b29a208440aed64d04b904563c280548163062c12e400980aa052425b84b103360e2c00483c710460d5c4dd815f02ea02c4a97882307460024388811101e216ec2ce815302ba0b2c08a801708160d6a0bac38b0292015400483c710460d5c0af810b0e22097c06d82c9019a47620afc0d90792097a0aac039151a0382068c01d002e0342002c0b1000a03320a6c14d08b604420a4c5bf00a9050ea3e841507e904e605787ad002202bc09c83a900021584498952f02860b3c0a494db0246054caf6953d079e5c84b7c4149aa5e00040a182cf1262255c0918153262e0f3c33281dd1f31050e076952f12620004a6d815302464c5c48d815f060e03ec8a594dd21f104e602a952f043e006c00080550f3e090c0d883b28197044430893830445020e041811080eb11641068110807f1dd4a7a8001036a032c01f95db0272055413a403fa9ea00040da813906ce214c0658d3d00ea3d2445387bb0dd600fa03ad4f5000206d406583ab01e204e41b394a300aa050c161819d037a01d41948270828753d4008413982aa34f4a7a8001036a032c1d881d902ea05240a183ab0fe203c410481a9058e09ec07d8139068e04ac8804139a6ca08dc01c89d50db209fc06d84b9027106a6a7a8001036a05d40ec80cb075603c4a518055035e06a43d1819c835f06f413941a9a9ea00040da817503b2032c1d580f1035206f413641a983b253d400081b5019605d41d580f100aa06a40de83b283530764a7a8001036a032c0ba83ab01e2055442983b1037a0c442918269035e4d9411b869f0d4606a414b41af868e06ba0bac1d91a7a048442980cb294653d40578175059e0bbc15582ad056e1e8c15a41d990a653d40e24175a9ea0044a7a80cb294601540ba81bd00e905d6a7a815b019634f40908853294605d40ec82cf05de)))) (q (q (ReplayFast.packedGroup 6 0x7d4020801302b6007c00384432336113c8d08617005202f48cf807901d6463403481d910b24df40f384cd27ad0106009919f02fa465a009c01f000e110c8cd844f2342185c014919f040e21fc9de81c0800f02f400f919f13323cfc00990b3011202440698007008205f40b38173232e452c87f807901d646340608835013620ec0aa940b26d629bc0198491037a0cca020c0f103ca091a009d19f003e466401b80bd233a11d40f690ff014a00a407080132336114c0c280412296019c0b381be80ef4df41034041803e06140488041017a467423a8037005203ac546938f231a01a40ec885526b60814266883a8027029405e80e1003e0244044919f233200dc8ce847503da43fc0208029089246849dc8141109a1adc0e386c726fa01dc31891a3040e4dd4a16816700262a348a5814726d500a605e919d003e467c2798007011a024406990b3033e466401b847503da43fc014914b09f2466c224946d00ee46848c681c70c3202ea0f6c4d302e6076c9a88204833f02f4279800701a642cc00f8091011a467c22784432342466c27b84f92352452c014936f21fe46340b9819f03da0aa205ec0bd232e007c8cf8091095a05f407840bd803e12dc00f80d1088e467c0448055095a12e406b80d901e206d4000816702e6452c87f80eb017a4dac0608301288226cc15141f582ce452a079c17321fd007e8cf801f233605d40b88149234246748cc8edf096603cc08791aa81e7467c00f919b02ea46840a491991dbe05c4258919c81570114079401f803e01c48cf94850fc2539420691a10b9606a405591990fb6146a00fc40d003e46744cf91a5233e172c31591a10352466402283eb07ea468c35c84b3036902ae00f919d133e46948cf81a923320fac8d186b9008a02ac0da89f30b9612cc1fa40f387ea172c20640ab803e467425885c5233e03cc8d081a9233202aca6840f3803e4674036937e803f467c00f80f323321f2c8d041ed8c7a07dc31c80d1095203c20ddd3592a8d06e60bd919e8103467c0bb8081233e06e40dd84f922964dbc8c6954704321d448cb41c98ea246820dfc7f5040d06ee02e815b233e081c43f93bd037d06e60ad8187233d06ae2688ef526a2076a0c3c4612351061630e8625234a18848c6409f828604448d0809f2331055617d82bc829f45748b5826f21b104fe4b7937a823f19040fa411b86a606cc13440fd80220c7c06e40f7866e1e8c1a440f586ae59d40e840d1867a0142055c045029d01862c096a880a300e404881552a8a01840cd800500a21d4c2fe84770391014601c815501565514048808b030e07b419d805101a206e46fd40d1a90a046a030c0390b7e00e4aa2833501ea0cec0558051011602440aa80d1030a061c06c80d700c204fc07e889d063216546f48dfb01ee1ac408f8bb281fb16040f684c480c3035c06c8dfd13ce03f40d581bb005a06e403041ab80a608dc2504061a90a07ec14182f9296a23740309331035507ee46389cd2b9a018405f81aba1ea30ea07ed4851bfa3cdc3588dfb01ee37a433180fd035654fc0dc9243042e052491a41abab6e4bfc0d492c2823f37f433186911946029c86a40fd9b8e49b207ac33b012200e47749545035635a407e80f50ea217b40ef848e81fb1d3c2f681df01f903d604581870122055401c81ed2aa215442a78d69015606aca4280d701b20cec0288ee91bfa55142cf81850eaa231c39c811f01ea0d341aa835d08c609fc4a6811b037206ee7298be11aea32acabd8e04823f035c06c889d0632028c42d86910482183c08f41ab8b7e00e2055c00d012200e40c2820b035605540488039030e022c0a7859d010e03440c284bb01ae4dfca3894e50bd6095416c89eb0156150c0dd92390352499a0d5c0390b3a061421e85148157061401c80910416035c06c84bb113a05540c3808b029e13cc043815b04aa146414a8319035651c42e5809503e207ec05584a301ee06cc5b090eb049206948b4420b8b3a12744ef835e83af154412d41bb8a861ac492e41ab951a16520aac1bb0071046e91a924302924962074d23302ea48ba068c187030a00e42d081ab06aa521c04580d70796127407a405386ae0d2c1be4039866a00d619e809100220cec09a8035099209dc0294035810e06140748011067604d431b800d00aa022c503803901a214643a8873f0e6a05542e689930696046c42780350dc230c436886b4806b23741a080348237046c131415583e615e413189ab0ce2043a068c0e9010e00e40c28011067604d431b800d00aa022c04887ff28e2539420682550b960c640f98155042e18ec13180f3003e48d4a3e88070069014e043818501d2004419d813500aa022c04881872b660a641a1835506ba014c3ff8e4329ca075c2e582d901a207cc070826112b20b142624053830e03a4008833b026a0614ad9835d06aa0d341a184c9010e18dc006808b0122146428a87510e7e082c714967303e626e42b282650682034c029420b8532098408dc9ab0236043a104d1e723c605248f040e980220cec0748129041206cc1364209830a0244074833b0252216c06f81dd03f7467c8a581a521b6035c8ce80f302e2007c8d0919b0f964662094c03f00c503a60438091030a061c0ad833b1e6e015418b808110b6082c104812906da00841c28375233e43fc8a5918d01d2) (ReplayFast.packedGroup 6 0x1de25d805709660462033c01f0976009a02bc4bb2a5e015c008403d807a1514033405780ae12ec08d806280af12eca97801f096612e402c813301ba0ebc008846d00ae035406380c3038601ac09e80e7062a478202bc4bb2a5e015425984b92946576407e81c4803f015c06b80d9003d015ea9e8077007e12cc25d8057099d01de35284b480af12eca978057002101be11b893904fd015e25d84b3007e54bc02a84b900de046c233810100ee015c06593710e1101de19d810901fa4dc403b411b89760d9202bc2370dba015c4b0406f83a604b403740fd86760a1408485db01fa5d1a08cc4bd01e1040e25980f1097612f207ec0fd0f46040a03bd28d00ee4a12081c23b077103f619b8315046901a68908149223d0166a6d80690021015e1a5966c807b02bc3b7800d00b2040c01e84b309720464144972900ae004402fc0b5077603a202bc409287a5d4c569403d8206016401e811905261b9437486a1031d00f601e830d020500f608c810300b2047cadc829300ae00f435089c480af017c82480570022072c08d831501fa486a08fc1030ac2047a08cc10306760ce408f410380ae04bc46694db025e003408c810300ae048c0a990f8825f0034a9781c4823f015c466405980ae016498b88cc80b354bc006805700b2071419d81cb00be04f4087c01102360c5410d923c81ff48cc3cc9240819f06cc1824057a946030c6d69423019e4ebc34e80550b4e06643b4805711f903e616781dd079d03ce90e905f0326488a075c03f0166015426d82df04fa0a840b18b0c818308740ee82b8817b1e8c169822681470dbc3d1836a80db267c03684510191024e3138651296a00bc052406d812603cc04884ad01e212dc25c81b5000201b44cf80d901ae496c05e8173244a4494075936b27ea030418094410b2a028c466832b0fe103ce4cf805c8127267c02e8091095a03c48b4816724b5021620685cb290a01c402194c903e6024c14881d706310176079805d010a05d495540f3a56e4bc40af92d281d348f4925814924c503861a59510819348dc922814924b502f60be925a8177491c91c814924b902d690d921d02924882027c04f248102962f681df1fa102260db866716c206f40d88088813f0d44a3e809b8136027c0ba81932139027e847814325a5027610180c88137428c978817725ad026604c909d210606a4851409981324adc0a192be813306bc08892f0811b394ca6a8e828113300c0ab8c3e810b017495f4081801206cc03ec4a516c2199c261402d9bfa00b465586650b6e394a03cd4ad13ce039203bc16520f501a60998069023e01ca034c133037a091c09a95e100e5019e00681c480b3016405a8278804b0c7414681dd0a8e07f4159802501fe03e43df405d8352052496b405b8362018a02cc47f12f208fc25982e91c51015e1da8001036a075411f84b30b9e00f2027d06502ca48ca020c1770292418201ac0e902be06a49204031848e16fc25880f080530774001401f923a08dc18d4007813a001a009c107031a062c1968034800f12141eb4003800e410c0019197002608948d04013800e410c009914b00b2467c0b5801f2352526c230919b0052081c220888723321f4401880848053467c00390430026452c0b5801f235211848cd8003232e4dc445c401f8006465c0039043233e08648c6801f02ee5ddc8cd401f8c9e46ac659810e8007001c821919f0006050c8d087510026452ca4d91a9000e410c8cf80030286468408891990bfe007c8cd862b033a467460883590ea63bdc8d291a3234e46ac23e849f0c3619542f887710dda1e2452a872e8007004c8a580072086007c8cd919f02d600a4003801f2336004c8a580030376526a001c0072086000c87f801f2336004c8a5919f02d6081c43f87e3009e511a001c0070082007c8cd81bb000e410c8cf80412342050c00f919b0026452c0b5949b040e21fc44387e30fa2000a027c2dd0ae9000e0039043233e46840a1805902d60214aa3800300fa515410782dd293604ba020c01f2336467c00390430026452c0b589991e7e01040ce8111013e46748cc85ff146a013c24191a70fba0fdc8c684cd09c214248d4949b0dda188c1758395094e1cc2020c01f2336001c82180132296467c0b58029888246640d58160803f001c8218013229601648cf816b02ee13e42308207235221fc9de81d90c2e0722009c0072086467c00f817f0026465a00fc007208601048cd8081233e00a48cc811108aa12b40784013800e410c020919b00ba467c01491990222007c8d09429231a189402b81d910b2004c03b40578082466c00f91a1233e13dc0b64041a33e001c821817b233e001c82180292332044400f91a1088a03948cf8007208600a48cc8111003e4684018804100ce076c440935b040a119400390430062467c088808500ae016c86d918d013250a40774067800e410c018919f0222134c87f809921b6015c0424041a33e001c82180292332044400f91a1088a01ec3e7937d040e13ccaee4029803e46840039043233e00a40bb9413233500a600f91a1000e410c220919b0052463410c919702da001c821919f02f61182014c01f234211048cd80072086467c009936f030d007e0039043233e18f4aa3822526de004c8cb91a928d211848cd4013800e06e482140078026467c0798013233e)) (q (ReplayFast.packedGroup 6 0xae04a84c103020182013c027005200ac03380910226490c001d3830442000a000c09300010216042800081430294000409d813a000204ad3070001018603080008107077c00040799c9a0002039c10b000101c66b4800080cf4ca400040659dae0002031d5030001016e773800080b356140004055a9e60002029c5df000101462ce8000809f160400040478b3e0002021c5a10001010625b8000807312c400040338b760002015c00101b2022c04884bb2652525404980250192491c860922f08f2394c35d924a805316fc000402781a24874000932901a202440b88149004e035c06c80b5000205d44f383eb1dbe4e0cb1d90f304c62d848668181290e4c1c8bb81a509f23022013c00101a2024434a807924f5009600f8f808043008491981af20c900860a181a920c1007e04a8005017d007600084b1133e02ac91b86b92471006eaa88000802b115c1a840138c6200369bd807105810006006800100710036123952f001900460278011008248ba008c04f00820444831400d802201cc000c01b001a00040da8017002a011c0b4803f0026078c01483cc8027004c1d3801b2bae00040da8017002a011c0b48059003e100400e802101f208b2010c01d03f2004c00d8033017200040da8017002a011c0b48059003e0c84010828d05be08b40f0838f000206d400b8013003600cc03281450796009c02c801f23c2479400e8321015e04cc2bf837f102620543f58801004a050408b822a804b068485d816f01a64142010c013003601940908047034602bc099837f032a1d8400081b505da209c3dc822f00a5006e0008047002606d4010801b00b21cac6d6952f002a010c00b8169003e007411680c103ba1cb41664021808e00540098059015e04cc2bf8001036a00fc1c281e304a600941e6952f1036208412388250f8e03ec5058851044e029c3a682668037006c3308021008e00540098133032a000402c80af00a20074092882711a24f34a97802b0085006e00995890042007400d8001036a005c01f83990736089c0ea8a591b590146ac480128043004c00081b5002e0054023816900b2007c00e8021002600fc129952f024e00c2010c3730459007600081b5002e0054023816900b2007200dc001036a005c00a804702d2016400d801d8042000a00dc01b0039011e79e80128037209c40e801300360094023952f048d011e415881700263cf400081b5002e068c02986ff0dc9009600a8013026600fc0f18f3d2a5e0f3412381dd0271006e02c80af02660dfc3b08195039e207400a8013007e07fc0fc801b03c63cf4a9787b9079a091c11982310049007600a8059007e0bcc17881f9003500561ec80138276015409d8001036a005c009801502d20714001820101d604aa00ac059000206d409d8013002a0074028808b045200fc00a9385002e3f8402395a103e2172c2e686b522aa1b8a023c091000618e402388c3016a084c104401d800206d400b80e30186041c00e886100af0cec077401d82620072009c13b000206d400b803f00ae016c00980e501c602b4063837b020e007619d8188802700040da80170276015c02d808700c60074098801280c7005c1e589d480b7022c013849280af04ec01f80b300b202bc099857f08be071410095d706960d5c02b805b00b202bc1b582b92a120cda02dc7a309ce557202bc059015e0dbc6fa9509058d015600081b5002e015405b81eb1145011ea068027808a009a021c28b079d00f60a19242804f012c072401b870a0a340f140178976009c00d8017064a12ec0138011096600f407884bb021900f601384bb0079009e02b80270086006c00b84bb008e065c16e95070055011e09982dd032a018c1ec802a804f12cc02384bb123604a401340538d6e0a7c1ec828a8057037405080ec803712ec05740178976015401580430976005c008801b097612cc01383af0296029c099401b8976005c01f83f8802f12ec02d81290976005c06f805b0976015c05780530cd2006c1d4813300c6029c2d393af035a1b6417a401b815e018c099801b0736009c1e9849880b712ec25981330362011a02bc4bb29b60372029c4bb09660eba023d52f01e1010e25d80df002f010c25d83f9008612e400b9371097612cc02c803f1faa53acada9591270a3cdc15f804700a603c419d80dd00220c7c0794053826606f4041836f047240fc1854047838a0462021c0170976010c02c801e808712ec259952f01e200e602d8132803f00fc42f4017803e541c00f8383002e036407a83c4803f12ec099801701ae007c023804300720714aec89a308be014c1e181b30499014e09991df092207e406740438976016425d88cd008e0cfc00b80d901ae12e402b8043282e014c0d3405784c61b7431c4047820612ec02b8059015e005c15280d9143a0e1c06b801f096612e401c8087011657640e683f5290a099436e892f00ce00441dd804700ef492c0af923c80cf48b40518067017a0b8a02bc4bb0966072c00b80d900ae00e450e84b901160fd4497810e80cf03dc0518315017a12448fa40578976233200bc4b90966015c07880830976016403b829d064e005c19f905e802f12ec0338059020a12cc02b80f1097604cc03b80fb053a12e402c80832046005c79e936b206a059c82a407780ee541c03b84bb0966015c0788f3d026d) (q (ReplayFast.packedGroup 6 0xe400b86610016015c0068055003a00c491a90c521d217cc04b8479006e0f9c42587d501520914044805b00110036029800b8cc201240208084800301040008011000a001c020805905a9000600080490082002c2e585ff0c0a00340074013804200bc015400f807a56da005c04100720fd4005824b000a012402c80ef0162003c00c83350095003e01c8041049600141fa800b001e0164058804f00ca0542000c00701b600e400b8041002600043108055006200540318005009e005c00d88dc802b005c009804100020052002c017008200140008023002e00e402080250009008e020803900460fc40248085000a001c3ff93a101b500860179264800b01040199371005a001401c802307e2001c93290c5246a003401091e924b211e431880d7290a000c013926704a200c413781151a2100ce020803900460fc4089402d808200e401183f1002e007c0068112800b010401c802307e2012400b801d0cc2007c00280430065001601c801726620014a17401d803a01040098034803b0124020801d0d7248e40d495b6803b0124020805d01320074adb402ba4e21afc93640238092005c01f88dd005a00bc01185cb0072010401580430076499a021c6bf24da121c91c81af02be41ac2069246807749a49328789090e48d472b83151ce500ae0248017007e2374016802f0b96010401d9301090e0034015403b8092005c01f88dd005a00bc2e5804124e2121c019c00d00ed00be01780330d7249ca019d26b005f1aec3629266805b172c00b80410bf617fc01f88dd009200340424023808e0104017803f007200ec011804300a2017a011c023005e00cc1a58017007e237402480390082066c0268015005a1a4406b8383035a50da011c041002e00bc01f88dd0092001c01c802300c2011c016804d090e181c348801504be035c1ab81ad078a50da030c041005e00fc01c804300a2142402fc74b005a536ca1b40478b960032011c5cd0b96008a01fc5cd0b96005c023803f0142118c1a5805f0047066c011405f802e00fc003804708c60d5c1a5899300be010402480390d22013202fc5cb007201049f4840d14324dea026c03b010900fe009804d002e3f4401f808300e600bc00a805f286d013600b8fd1007e00e4020939713ce4e641f9800b28e2028402a82db0161012602680490072005c0208061008a279c1fa806780e22372030c0610092010401c800701b601349c186212a8d014e00b805280af005c01f82a50d610136020801700920134033803f0002015a033c04d0092005c02086b100ce0a940084067809a015c030c0170092014e0208000809b0124009c0070082004a01dc9e7007500f6026817700790136831817520cd0126024800d009a014c01c8017008200b4030400d800e01040064057802e010401c802d00cd012600b804d00a6015c135804900c300c40308dfa80cf00c402981e8809300e42e58007008200b402f82d5080e036c0248759019a0fd40104057802e00e40268053000e0104033802d05aa101c024875900ae340c1b18c1a80af00e4003805f01b6010401682d5080e0124062810700ad019e0188067007e014c00b81e880cf005c0298d03037a2e02031c24b270605e2026c0170072018c316862b0082013406b8edf0506017c0188d2121ce05cc0b3814f0b8a01a2026c063007218ac2e5804100220fc4125804f01de00cc2ab804c80c7001c02080170ca217fc03180db27420042031c01700a637ec00b805f17c206f4018400780820364003806700a2018cba9801080cf00cc031804f01b200e402080670fc2504c08e815c80cf001c06c80410021018e020800701b20082030c1bd17c1001ea2e8041007252b444b85cd000e172c06c804f00c23e4c7c8906724b205dc031924280c3013c1ed80611d624194757817520c6018e9bd879900f60144a1f941a80c3013c0a181931f1a3e3c07f924100a250fc09f4055807201040164009801206c403e4021804248d492c811120cd01363a98078800701440014049805a014400193712a8e00b402880032706053400b937126f6172c00f81f303de012402680db03a20eb403780cc8097140c0ac83f3011e0182016c02d00be027400a402d80be005401680ef0322092c35985cb128a4fb4187402d805a012c02f8015027a018c02c809f001e002c4a7833502b1012e02f8015005a04f402a80470aae4e0c03a80170cc2098c07080d5112e012c056860911ba01840339365030601fc17f8754805b54bc02f8075002e1a4404d802d011a0064040405f80be00a2033c06b00c1017e0338039002e024c0688003078e022c048808700a2102ca4a805f1bf5024e04880870006014420580390116019ca4a801700020094042c0bb01921aec074406781a2000c04580910072021c028840b02260fd4304875e80574b6c97a81492581000e0688091010e000c014937f26e2021431c401d83520072013d0e903524382001c0d1078e022c0488067012a00ac01480d9002e009c0688093244204d400180252cd2028a001c11300064962051c2632e3a328a04ac09100ce279c089809100ce279c01480d9002e009c0009233004a498c92e925b21861aec23c8e52804f00a4013806701a2024400b805513ce0f1c02f809113ce05240898001004a03a405d92370d7637ea049c0911a8d) (ReplayFast.packedGroup 2 0x52001402780070082000400482d529ca000c02884c1283626c4a0b4009800200140248039002e01040048edf008a0fac1fa80670025002602480410012021401c80170082009402081128013002400280010072005c036801f00e24dd2004c00101ae00142668049000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34213 : (runProg 6 (evenMask 217) (s34213,get4 s34213 0) p34213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h39 h72 h78 h80 h84 h88 h103 h108 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,(R (R Z6649 u108 108) u128 128),(R u1 Z3 1)⟩,⟨Z954,Z4620,Z7592,Z954⟩,⟨(R Z1788 u39 39),(R Z5192 u78 78),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),Z5732,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z141,Z3726,Z6842,Z141⟩,⟨(R Z1196 u88 88),Z4925,Z7694,(R Z1196 u88 88)⟩,⟨Z1950,Z5425,Z1950,Z1950⟩,⟨Z2775,(R (R Z5831 u39 39) u103 103),Z2775,Z2775⟩⟩,⟨⟨Z475,Z4071,Z7204,Z475⟩,⟨Z1396,Z5017,(R Z7836 u128 128),Z1396⟩,⟨Z2211,Z5537,Z2211,Z2211⟩,⟨Z2963,(R (R Z6186 u24 24) u88 88),Z2963,Z2963⟩⟩,⟨⟨Z593,Z4334,(R Z7377 u108 108),Z593⟩,⟨(R u93 Z1527 93),(R Z5111 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z5639,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3207 u128 128),(R (R Z6454 u24 24) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3569,Z6750,(R u65 Z30 65)⟩,⟨(R u20 Z1004 20),(R (R Z4647 u39 39) u103 103),(R (R (R Z7636 u24 24) u88 88) u108 108),(R u20 Z1004 20)⟩,⟨Z1825,Z5240,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z5756,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R (R Z6868 u108 108) u128 128),(R u65 Z233 65)⟩,⟨Z1310,Z4960,Z7728,Z1310⟩,⟨Z2047,Z5455,Z2047,Z2047⟩,⟨Z2818,Z5864,Z2818,Z2818⟩⟩,⟨⟨Z512,Z4102,(R (R Z7229 u24 24) u88 88),Z512⟩,⟨(R u20 Z1421 20),Z5037,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2244,(R (R Z5562 u39 39) u103 103),Z2244,Z2244⟩,⟨(R u124 Z2988 124),(R (R Z6246 u24 24) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z696,Z4434,(R (R Z7506 u24 24) u88 88),Z696⟩,⟨(R u29 Z1569 29),(R (R (R Z5130 u39 39) u78 78) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z5661,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3267,(R (R Z6486 u24 24) u88 88),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,Z6793,(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),Z4686,(R (R (R Z7653 u24 24) u88 88) u108 108),(R u93 Z1088 93)⟩,⟨Z1847,Z5266,Z1847,Z1847⟩,⟨(R Z2649 u60 60),Z5777,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3854,(R (R Z6973 u24 24) u88 88),(R (R Z325 u8 8) u39 39)⟩,⟨Z1343,Z4980,(R Z7758 u128 128),Z1343⟩,⟨(R u109 Z2110 109),Z5476,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2846,Z6008,Z2846,Z2846⟩⟩,⟨⟨Z548,(R Z4162 u78 78),(R Z7265 u108 108),Z548⟩,⟨(R u29 Z1470 29),(R Z5060 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),Z5593,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3034 124),(R (R Z6355 u24 24) u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4510,Z7528,(R u16 Z793 16)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R (R Z5149 u39 39) u78 78) u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z5685 u39 39) u103 103),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3328,(R Z6542 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3671,(R (R Z6819 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),(R Z4907 u78 78),(R (R (R Z7671 u24 24) u88 88) u108 108),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),Z5293,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z5806,Z2734,Z2734⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3882,(R (R Z7108 u24 24) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1368,Z4998,(R Z7790 u128 128),Z1368⟩,⟨Z2171,Z5502,Z2171,Z2171⟩,⟨(R (R Z2888 u88 88) u128 128),Z6120,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z569,Z4210,(R (R Z7332 u24 24) u88 88),Z569⟩,⟨(R u93 Z1495 93),(R (R (R Z5094 u39 39) u78 78) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z5613,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6412,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u20 Z896 20),Z4562,(R (R Z7568 u24 24) u88 88),(R u20 Z896 20)⟩,⟨Z1734,(R (R (R Z5168 u39 39) u78 78) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2517 113),Z5710,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3420,Z6594,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z6660,(R u1 Z18 1)⟩,⟨(R Z983 u84 84),(R (R Z4626 u39 39) u103 103),(R Z7604 u128 128),(R Z983 u84 84)⟩,⟨(R Z1812 u103 103),Z5216,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),Z5738,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3733,Z6848,(R u72 Z174 72)⟩,⟨Z1200,Z4930,Z7700,Z1200⟩,⟨Z1963,Z5432,Z1963,Z1963⟩,⟨Z2780,Z5839,Z2780,Z2780⟩⟩,⟨⟨Z489,Z4080,Z7211,Z489⟩,⟨Z1406,Z5022,Z1406,Z1406⟩,⟨Z2229,(R (R Z5543 u39 39) u103 103),Z2229,Z2229⟩,⟨(R Z2969 u60 60),Z6196,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4350,Z7383,(R Z612 u80 80)⟩,⟨(R u93 Z1533 93),(R Z5117 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z5645,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3216,(R (R Z6462 u24 24) u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z6754,Z35⟩,⟨(R (R u20 Z1011 20) u24 24),Z4654,(R (R Z7640 u24 24) u88 88),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1829,Z5247,Z1829,Z1829⟩,⟨(R u113 Z2603 113),(R (R Z5762 u39 39) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3810,Z6875,(R Z270 u8 8)⟩,⟨Z1317,Z4965,Z7735,Z1317⟩,⟨Z2067,Z5459,Z2067,Z2067⟩,⟨Z2831,Z5974,Z2831,Z2831⟩⟩,⟨⟨Z531,Z4118,(R (R Z7235 u24 24) u88 88),Z531⟩,⟨(R u20 Z1430 20),Z5042,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2251,Z5567,Z2251,Z2251⟩,⟨Z2997,Z6256,Z2997,Z2997⟩⟩,⟨⟨(R Z772 u80 80),Z4450,(R (R Z7510 u24 24) u88 88),(R Z772 u80 80)⟩,⟨(R u93 Z1583 93),(R Z5134 u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z5668,Z2435,Z2435⟩,⟨Z3274,Z6494,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,Z6800,(R u65 Z67 65)⟩,⟨Z1114,Z4702,(R (R Z7657 u24 24) u88 88),Z1114⟩,⟨Z1854,(R (R Z5277 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u124 Z2665 124),Z5784,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u72 Z332 72),Z3861,(R (R Z6979 u24 24) u88 88),(R u72 Z332 72)⟩,⟨Z1348,Z4984,(R Z7767 u128 128),Z1348⟩,⟨(R u109 Z2122 109),(R (R Z5484 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2854,Z6035,Z2854,Z2854⟩⟩,⟨⟨Z555,(R Z4170 u78 78),(R Z7291 u128 128),Z555⟩,⟨(R u29 Z1483 29),(R (R (R Z5065 u39 39) u78 78) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2310 45),Z5599,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3044,Z6362,Z3044,Z3044⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z4522 u39 39) u103 103),(R Z7538 u128 128),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5155 u78 78),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2505 49),Z5693,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3339,Z6552,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R (R Z6824 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z1147 u88 88),(R Z4911 u78 78),(R (R Z7676 u24 24) u88 88),(R Z1147 u88 88)⟩,⟨Z1927,Z5299,Z1927,Z1927⟩,⟨Z2754,Z5813,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),Z3886,(R (R Z7112 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1375,Z5003,(R Z7807 u128 128),Z1375⟩,⟨(R Z2184 u108 108),Z5516,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6134,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z573,(R (R Z4223 u39 39) u103 103),(R (R Z7338 u24 24) u88 88),Z573⟩,⟨(R u93 Z1499 93),(R Z5098 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),Z5618,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6420,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z928,Z4570,(R (R Z7572 u24 24) u88 88),Z928⟩,⟨Z1749,(R Z5174 u78 78),Z1749,Z1749⟩,⟨(R u49 Z2523 49),(R (R Z5717 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3451,(R Z6604 u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z6680,(R u65 Z22 65)⟩,⟨Z988,(R (R Z4631 u39 39) u103 103),(R Z7615 u108 108),Z988⟩,⟨(R Z1817 u103 103),Z5223,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z5743,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z185 72),Z3758,Z6853,(R u72 Z185 72)⟩,⟨(R u93 Z1286 93),Z4935,Z7709,(R u93 Z1286 93)⟩,⟨Z1973,Z5438,Z1973,Z1973⟩,⟨Z2784,Z5845,Z2784,Z2784⟩⟩,⟨⟨Z501,(R (R Z4090 u39 39) u103 103),(R (R Z7215 u24 24) u88 88),Z501⟩,⟨Z1410,Z5028,Z1410,Z1410⟩,⟨Z2235,Z5552,Z2235,Z2235⟩,⟨(R u124 Z2975 124),Z6212,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4390 u39 39) u103 103),(R Z7494 u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1554 29),(R Z5121 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z5652,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3235,(R (R Z6470 u24 24) u88 88),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,Z6758,(R u1 Z39 1)⟩,⟨(R u29 Z1050 29),Z4666,(R (R Z7644 u24 24) u88 88),(R u29 Z1050 29)⟩,⟨Z1833,Z5254,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3827,(R (R Z6905 u24 24) u88 88),(R u72 Z285 72)⟩,⟨Z1327,Z4970,Z7742,Z1327⟩,⟨(R u72 Z2071 72),(R (R Z5465 u39 39) u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2837 u103 103),(R (R Z5984 u24 24) u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z539,(R Z4134 u78 78),(R Z7241 u108 108),Z539⟩,⟨Z1445,Z5047,Z1445,Z1445⟩,⟨Z2260,Z5576,Z2260,Z2260⟩,⟨(R Z3023 u60 60),(R Z6268 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z778 16),Z4466,Z7516,(R u16 Z778 16)⟩,⟨(R u93 Z1593 93),(R Z5139 u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u16 Z2454 16),Z5674,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3284,(R Z6506 u108 108),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R (R Z6806 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R Z1119 u24 24),Z4718,(R (R Z7662 u24 24) u88 88),(R Z1119 u24 24)⟩,⟨Z1863,Z5283,Z1863,Z1863⟩,⟨(R Z2677 u84 84),(R (R Z5791 u39 39) u103 103),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z352 u103 103),Z3874,(R Z6991 u128 128),(R Z352 u103 103)⟩,⟨Z1354,Z4989,(R Z7776 u108 108),Z1354⟩,⟨Z2150,Z5489,Z2150,Z2150⟩,⟨(R Z2864 u24 24),Z6062,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z560,(R Z4186 u78 78),(R Z7313 u108 108),Z560⟩,⟨(R u93 Z1487 93),(R Z5069 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z5603,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3087 124),Z6392,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4530,(R (R Z7551 u108 108) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z5698,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,Z6570,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,Z6829,(R u65 Z118 65)⟩,⟨(R Z1169 u24 24),(R Z4915 u78 78),(R (R (R Z7681 u24 24) u88 88) u128 128),(R Z1169 u24 24)⟩,⟨Z1934,Z5306,Z1934,Z1934⟩,⟨Z2764,(R (R Z5819 u39 39) u103 103),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z446 65),(R Z4050 u78 78),(R (R (R Z7117 u24 24) u88 88) u128 128),(R u65 Z446 65)⟩,⟨Z1383,Z5007,(R Z7818 u108 108),Z1383⟩,⟨(R Z2188 u108 108),Z5526,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2927 113),Z6152,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4230,(R (R (R Z7342 u24 24) u88 88) u128 128),(R u16 Z577 16)⟩,⟨(R u29 Z1503 29),(R Z5103 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),(R (R Z5626 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3169,Z6426,Z3169,Z3169⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4592 u39 39) u103 103),(R (R Z7576 u24 24) u88 88),(R Z932 u84 84)⟩,⟨Z1759,(R Z5179 u78 78),Z1759,Z1759⟩,⟨(R u49 Z2527 49),Z5721,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3456,(R Z6625 u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,Z6704,(R u65 Z26 65)⟩,⟨(R u20 Z997 20),(R (R Z4642 u39 39) u103 103),(R Z7631 u128 128),(R u20 Z997 20)⟩,⟨Z1821,Z5230,Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z5749,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R Z6862 u128 128),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),Z4956,(R Z7715 u108 108),(R u93 Z1299 93)⟩,⟨Z2030,Z5448,Z2030,Z2030⟩,⟨Z2789,Z5853,Z2789,Z2789⟩⟩,⟨⟨(R Z508 u78 78),Z4095,Z7224,(R Z508 u78 78)⟩,⟨Z1414,(R (R Z5032 u39 39) u103 103),Z1414,Z1414⟩,⟨(R Z2239 u108 108),Z5558,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z2984 124),Z6224,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4418,(R (R Z7502 u24 24) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5126 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z5656,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3260 u128 128),(R (R Z6478 u24 24) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,Z6768,(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z4671,(R (R Z7648 u24 24) u88 88),(R u93 Z1076 93)⟩,⟨Z1837,Z5261,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z5772,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z3847,(R Z6958 u128 128),Z300⟩,⟨Z1333,Z4974,(R Z7751 u108 108),Z1333⟩,⟨(R u72 Z2075 72),Z5471,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2841,Z5996,Z2841,Z2841⟩⟩,⟨⟨Z544,(R Z4150 u78 78),Z7248,Z544⟩,⟨(R u124 Z1452 124),Z5053,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2267 u60 60),Z5583,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3030 124),Z6350,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4483 u39 39) u103 103),Z7520,(R u16 Z784 16)⟩,⟨(R u16 Z1616 16),(R Z5143 u78 78),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5679,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3323,Z6528,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,Z6813,(R u1 Z90 1)⟩,⟨Z1138,Z4731,(R (R (R Z7667 u24 24) u88 88) u108 108),Z1138⟩,⟨(R Z1869 u108 108),(R (R Z5287 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2713 113),Z5797,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3878,(R (R Z7056 u24 24) u88 88),(R u72 Z392 72)⟩,⟨Z1358,Z4993,Z7785,Z1358⟩,⟨Z2157,Z5497,Z2157,Z2157⟩,⟨Z2869,(R Z6076 u108 108),Z2869,Z2869⟩⟩,⟨⟨Z564,Z4202,Z7318,Z564⟩,⟨(R u93 Z1491 93),(R Z5090 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z5608,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R Z6404 u24 24) u88 88),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4546,Z7562,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5164 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z5704,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3385,Z6578,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,Z6836,(R u65 Z128 65)⟩,⟨(R Z1173 u24 24),(R Z4920 u78 78),Z7688,(R Z1173 u24 24)⟩,⟨Z1943,Z5420,Z1943,Z1943⟩,⟨Z2771,(R (R Z5826 u39 39) u103 103),Z2771,Z2771⟩⟩,⟨⟨Z462,Z4056,(R (R Z7176 u24 24) u88 88),Z462⟩,⟨Z1389,Z5012,(R (R Z7826 u108 108) u128 128),Z1389⟩,⟨Z2198,Z5531,Z2198,Z2198⟩,⟨Z2942,Z6170,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z582 16),Z4250,Z7349,(R u16 Z582 16)⟩,⟨(R u29 Z1507 29),(R (R (R Z5107 u39 39) u78 78) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),(R (R Z5631 u39 39) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3182,Z6440,Z3182,Z3182⟩⟩,⟨⟨(R u20 Z941 20),Z4606,Z7582,(R u20 Z941 20)⟩,⟨Z1763,(R Z5185 u78 78),Z1763,Z1763⟩,⟨(R u49 Z2532 49),(R (R Z5727 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3493,(R Z6637 u108 108),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3512,(R (R Z6651 u108 108) u128 128),(R u1 Z5 1)⟩,⟨Z962,(R (R Z4622 u39 39) u103 103),Z7594,Z962⟩,⟨Z1789,Z5211,Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z5733,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3729,Z6843,(R u20 Z161 20)⟩,⟨(R Z1197 u88 88),Z4926,Z7695,(R Z1197 u88 88)⟩,⟨Z1951,Z5426,Z1951,Z1951⟩,⟨Z2776,(R (R Z5833 u39 39) u103 103),Z2776,Z2776⟩⟩,⟨⟨Z478,Z4074,(R Z7208 u108 108),Z478⟩,⟨Z1400,Z5019,(R Z7839 u128 128),Z1400⟩,⟨Z2212,Z5538,Z2212,Z2212⟩,⟨Z2964,(R (R Z6188 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨Z594,Z4336,(R Z7378 u108 108),Z594⟩,⟨(R u93 Z1528 93),(R Z5113 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z5641,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3208 u128 128),(R (R Z6456 u24 24) u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,Z6751,(R u65 Z31 65)⟩,⟨(R u20 Z1005 20),Z4650,(R (R Z7637 u24 24) u88 88),(R u20 Z1005 20)⟩,⟨Z1826,Z5242,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z5757,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,Z3794,Z6869,Z244⟩,⟨Z1311,Z4961,(R Z7731 u128 128),Z1311⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5456 u39 39) u103 103),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2820,Z5865,Z2820,Z2820⟩⟩,⟨⟨Z518,Z4106,(R (R (R Z7231 u24 24) u88 88) u108 108),Z518⟩,⟨(R u20 Z1424 20),Z5038,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2246,(R (R Z5564 u39 39) u103 103),Z2246,Z2246⟩,⟨Z2989,(R (R Z6248 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z724,(R (R Z4438 u39 39) u103 103),(R (R Z7507 u24 24) u88 88),Z724⟩,⟨(R u93 Z1580 93),(R Z5131 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2420 109),Z5662,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3268,(R (R Z6488 u24 24) u88 88),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R (R Z6794 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1091,Z4692,(R (R Z7654 u24 24) u88 88),Z1091⟩,⟨Z1848,Z5267,Z1848,Z1848⟩,⟨(R u124 Z2659 124),Z5779,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u72 Z328 72),Z3855,(R (R (R Z6975 u24 24) u88 88) u108 108),(R u72 Z328 72)⟩,⟨Z1344,Z4981,Z7759,Z1344⟩,⟨(R u109 Z2115 109),Z5477,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2848,Z6016,Z2848,Z2848⟩⟩,⟨⟨Z550,(R Z4164 u78 78),(R Z7274 u108 108),Z550⟩,⟨(R u29 Z1473 29),(R Z5061 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2305 45),Z5594,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3035 124),(R (R Z6356 u24 24) u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4511,Z7529,(R u16 Z796 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5150 u78 78),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2490 49),(R (R Z5686 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,(R Z6544 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R (R Z6820 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R Z1144 u88 88),(R Z4908 u78 78),(R (R (R (R Z7672 u24 24) u88 88) u108 108) u128 128),(R Z1144 u88 88)⟩,⟨(R Z1920 u103 103),Z5296,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,Z5807,Z2748,Z2748⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3883,(R (R Z7109 u24 24) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1369,Z5000,(R Z7795 u128 128),Z1369⟩,⟨Z2180,Z5508,Z2180,Z2180⟩,⟨(R Z2889 u88 88),(R (R Z6122 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z570 16),Z4215,(R (R Z7335 u24 24) u88 88),(R u16 Z570 16)⟩,⟨(R u93 Z1496 93),(R Z5095 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z5615,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6414,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z908,Z4563,(R (R Z7569 u24 24) u88 88),Z908⟩,⟨Z1735,(R (R (R Z5170 u39 39) u78 78) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2519 113),Z5711,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3422,Z6596,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z6664,(R u65 Z19 65)⟩,⟨(R Z984 u84 84),(R (R Z4627 u39 39) u103 103),(R Z7611 u128 128),(R Z984 u84 84)⟩,⟨(R Z1813 u103 103),Z5217,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z5739,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3735,(R Z6849 u108 108),(R u72 Z178 72)⟩,⟨Z1254,Z4931,Z7702,Z1254⟩,⟨Z1969,Z5433,Z1969,Z1969⟩,⟨Z2781,Z5841,Z2781,Z2781⟩⟩,⟨⟨Z495,Z4082,Z7212,Z495⟩,⟨Z1407,Z5023,Z1407,Z1407⟩,⟨Z2231,Z5549,Z2231,Z2231⟩,⟨(R Z2970 u60 60),Z6198,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4352,Z7386,(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1535 93),(R Z5118 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z5646,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3232,(R (R Z6464 u24 24) u88 88),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3577,Z6755,(R u1 Z36 1)⟩,⟨(R (R u20 Z1014 20) u24 24),Z4656,(R (R Z7641 u24 24) u88 88),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1830,Z5251,Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R (R Z5763 u39 39) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3814,(R Z6877 u128 128),(R Z273 u8 8)⟩,⟨Z1321,Z4966,Z7736,Z1321⟩,⟨Z2068,Z5460,Z2068,Z2068⟩,⟨(R Z2834 u103 103),Z5978,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z533,Z4119,(R (R Z7236 u24 24) u88 88),Z533⟩,⟨Z1440,Z5043,Z1440,Z1440⟩,⟨Z2253,Z5572,Z2253,Z2253⟩,⟨Z2999,Z6258,Z2999,Z2999⟩⟩,⟨⟨(R Z773 u80 80),Z4454,(R (R (R Z7511 u24 24) u88 88) u128 128),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5136 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2451 16),Z5670,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3278,Z6496,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,Z6801,(R u65 Z68 65)⟩,⟨(R Z1116 u24 24),Z4706,(R (R (R Z7659 u24 24) u88 88) u128 128),(R Z1116 u24 24)⟩,⟨Z1856,Z5279,Z1856,Z1856⟩,⟨Z2666,Z5785,Z2666,Z2666⟩⟩,⟨⟨(R u72 Z334 72),Z3866,(R (R (R Z6981 u24 24) u88 88) u128 128),(R u72 Z334 72)⟩,⟨Z1349,Z4985,(R Z7769 u108 108),Z1349⟩,⟨Z2133,(R (R Z5486 u39 39) u103 103),Z2133,Z2133⟩,⟨Z2857,(R (R Z6054 u24 24) u88 88),Z2857,Z2857⟩⟩,⟨⟨Z556,(R Z4174 u78 78),(R (R Z7308 u24 24) u88 88),Z556⟩,⟨(R u93 Z1484 93),(R Z5066 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),(R (R Z5600 u39 39) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3051,Z6366,Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4523 u39 39) u103 103),(R Z7546 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5156 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z5694,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,Z6556,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R (R Z6825 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1148,(R Z4912 u78 78),(R (R (R Z7677 u24 24) u88 88) u128 128),Z1148⟩,⟨Z1928,Z5301,Z1928,Z1928⟩,⟨Z2757,Z5816,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),Z3888,(R (R Z7113 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1380,(R (R Z5004 u39 39) u103 103),(R Z7811 u128 128),Z1380⟩,⟨(R Z2185 u108 108),Z5520,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2893,Z6136,Z2893,Z2893⟩⟩,⟨⟨Z574,(R (R Z4224 u39 39) u103 103),(R (R Z7339 u24 24) u88 88),Z574⟩,⟨Z1500,(R Z5100 u78 78),Z1500,Z1500⟩,⟨Z2329,Z5620,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6421 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z929,Z4582,(R (R Z7573 u24 24) u88 88),Z929⟩,⟨Z1751,(R Z5176 u78 78),Z1751,Z1751⟩,⟨(R u49 Z2524 49),Z5718,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z6606,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,Z6692,(R u65 Z23 65)⟩,⟨(R u20 Z991 20),(R (R Z4632 u39 39) u103 103),(R (R Z7617 u108 108) u128 128),(R u20 Z991 20)⟩,⟨Z1818,Z5224,Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z5745,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3759,(R Z6855 u128 128),(R Z191 u84 84)⟩,⟨(R u93 Z1287 93),Z4936,(R Z7711 u128 128),(R u93 Z1287 93)⟩,⟨Z1974,Z5441,Z1974,Z1974⟩,⟨Z2785,Z5846,Z2785,Z2785⟩⟩,⟨⟨Z505,(R (R Z4091 u39 39) u103 103),Z7219,Z505⟩,⟨Z1411,(R (R Z5029 u39 39) u103 103),Z1411,Z1411⟩,⟨(R Z2236 u108 108),Z5553,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z2976 124),Z6216,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4391 u39 39) u103 103),Z7495,(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1555 29),(R Z5122 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),Z5653,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3237,(R (R Z6472 u24 24) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,Z6761,(R u1 Z40 1)⟩,⟨(R u29 Z1051 29),Z4667,(R (R (R Z7645 u24 24) u88 88) u108 108),(R u29 Z1051 29)⟩,⟨Z1834,Z5257,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z5768,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3829,(R (R Z6947 u24 24) u88 88),(R u72 Z286 72)⟩,⟨Z1328,(R (R Z4971 u39 39) u103 103),(R Z7747 u128 128),Z1328⟩,⟨(R u72 Z2072 72),Z5466,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2838 u103 103),Z5986,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z541,(R Z4138 u78 78),Z7242,Z541⟩,⟨(R u124 Z1446 124),Z5049,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2263 u60 60),Z5577,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3026 124),Z6272,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4467,Z7517,(R u16 Z780 16)⟩,⟨(R u93 Z1594 93),(R (R (R Z5140 u39 39) u78 78) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2455 16),Z5675,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R Z3285 u60 60),(R Z6508 u108 108),(R Z3285 u60 60),(R Z3285 u60 60)⟩⟩⟩,⟨⟨⟨Z87,Z3642,Z6807,Z87⟩,⟨Z1120,Z4720,(R (R Z7663 u24 24) u88 88),Z1120⟩,⟨(R Z1865 u108 108),Z5284,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2681,(R (R Z5792 u39 39) u103 103),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z380 72),Z3875,(R Z7015 u128 128),(R u72 Z380 72)⟩,⟨Z1355,Z4990,(R Z7777 u108 108),Z1355⟩,⟨Z2151,Z5490,Z2151,Z2151⟩,⟨(R Z2865 u24 24),Z6066,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z561,(R Z4187 u78 78),Z7314,Z561⟩,⟨(R u93 Z1488 93),(R Z5071 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z5604,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3093 124),(R (R Z6401 u24 24) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4534,Z7555,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5160 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z5700,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3373,Z6572,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,(R Z6832 u108 108),(R u65 Z125 65)⟩,⟨(R Z1170 u24 24),(R Z4916 u78 78),(R (R (R Z7684 u24 24) u88 88) u128 128),(R Z1170 u24 24)⟩,⟨Z1936,Z5308,Z1936,Z1936⟩,⟨Z2768,(R (R Z5822 u39 39) u103 103),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z447 65),(R Z4051 u78 78),Z7122,(R u65 Z447 65)⟩,⟨Z1384,Z5008,(R Z7821 u108 108),Z1384⟩,⟨Z2189,Z5527,Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z6154,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z578 16),Z4234,Z7343,(R u16 Z578 16)⟩,⟨(R u29 Z1504 29),(R Z5104 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),(R (R Z5627 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3179,Z6428,Z3179,Z3179⟩⟩,⟨⟨(R Z933 u84 84),Z4596,(R (R (R Z7577 u24 24) u88 88) u128 128),(R Z933 u84 84)⟩,⟨Z1760,(R Z5181 u78 78),Z1760,Z1760⟩,⟨(R u49 Z2528 49),Z5724,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3458,(R Z6630 u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R Z6708 u128 128),(R u65 Z27 65)⟩,⟨(R u20 Z998 20),(R (R Z4643 u39 39) u103 103),(R (R Z7633 u24 24) u88 88),(R u20 Z998 20)⟩,⟨Z1822,Z5231,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z5752,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R Z6863 u108 108),(R u65 Z226 65)⟩,⟨Z1304,Z4957,(R (R Z7717 u108 108) u128 128),Z1304⟩,⟨Z2041,Z5449,Z2041,Z2041⟩,⟨Z2796,Z5858,Z2796,Z2796⟩⟩,⟨⟨Z509,Z4096,(R Z7226 u128 128),Z509⟩,⟨(R u20 Z1415 20),(R (R Z5034 u39 39) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2240 u108 108),(R (R Z5559 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z2985 124),Z6228,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4422,(R (R Z7503 u24 24) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),(R Z5127 u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z5657,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3261 u128 128),(R (R Z6480 u24 24) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R Z6772 u108 108),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z4672,(R (R Z7649 u24 24) u88 88),(R u93 Z1077 93)⟩,⟨Z1838,Z5262,Z1838,Z1838⟩,⟨Z2626,Z5773,Z2626,Z2626⟩⟩,⟨⟨(R Z321 u8 8),Z3848,(R (R Z6959 u24 24) u88 88),(R Z321 u8 8)⟩,⟨Z1335,Z4975,(R Z7752 u108 108),Z1335⟩,⟨(R u72 Z2076 72),(R (R Z5473 u39 39) u103 103),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2842,Z6000,Z2842,Z2842⟩⟩,⟨⟨Z545,(R (R (R Z4158 u39 39) u78 78) u103 103),Z7249,Z545⟩,⟨(R u124 Z1455 124),Z5056,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2268 u60 60),Z5586,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3031 124),Z6351,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4494,(R Z7521 u128 128),(R u16 Z787 16)⟩,⟨(R u16 Z1625 16),(R Z5144 u78 78),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z5681 u39 39) u103 103),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3324,Z6534,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,Z6815,(R u1 Z91 1)⟩,⟨Z1139,Z4732,(R (R (R Z7668 u24 24) u88 88) u108 108),Z1139⟩,⟨(R Z1870 u108 108),(R (R Z5288 u39 39) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2719 113),Z5798,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3879,(R (R Z7083 u24 24) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1359,(R (R Z4994 u39 39) u103 103),(R Z7786 u128 128),Z1359⟩,⟨Z2158,Z5498,Z2158,Z2158⟩,⟨Z2872,Z6080,Z2872,Z2872⟩⟩,⟨⟨Z565,Z4203,(R Z7319 u128 128),Z565⟩,⟨(R u93 Z1492 93),(R Z5091 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),(R (R Z5609 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6406,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z883,Z4550,(R Z7563 u128 128),Z883⟩,⟨Z1712,(R (R (R Z5165 u39 39) u78 78) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2514 113),Z5707,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3386,Z6580,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R Z6838 u128 128),(R u65 Z129 65)⟩,⟨Z1190,Z4922,Z7689,Z1190⟩,⟨Z1945,Z5422,Z1945,Z1945⟩,⟨Z2772,(R (R Z5827 u39 39) u103 103),Z2772,Z2772⟩⟩,⟨⟨Z471,Z4062,Z7177,Z471⟩,⟨Z1392,(R (R Z5013 u39 39) u103 103),(R (R Z7829 u108 108) u128 128),Z1392⟩,⟨Z2199,Z5533,Z2199,Z2199⟩,⟨Z2946,Z6179,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z583 16),Z4251,Z7350,(R u16 Z583 16)⟩,⟨(R u29 Z1508 29),(R Z5108 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z5633,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,Z6444,Z3183,Z3183⟩⟩,⟨⟨(R u20 Z942 20),Z4614,Z7584,(R u20 Z942 20)⟩,⟨Z1765,(R Z5186 u78 78),Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R (R Z5728 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3495,(R Z6640 u108 108),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3527,(R (R Z6652 u108 108) u128 128),(R u1 Z9 1)⟩,⟨Z979,(R (R Z4623 u39 39) u103 103),(R Z7596 u128 128),Z979⟩,⟨Z1799,Z5213,Z1799,Z1799⟩,⟨(R u113 Z2554 113),Z5734,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3730,Z6845,(R Z163 u8 8)⟩,⟨(R Z1198 u88 88),Z4928,(R Z7696 u128 128),(R Z1198 u88 88)⟩,⟨Z1954,Z5429,Z1954,Z1954⟩,⟨Z2777,(R (R Z5834 u39 39) u103 103),Z2777,Z2777⟩⟩,⟨⟨Z483,Z4075,Z7209,Z483⟩,⟨Z1402,Z5020,(R Z7845 u128 128),Z1402⟩,⟨Z2213,Z5540,Z2213,Z2213⟩,⟨Z2965,Z6192,Z2965,Z2965⟩⟩,⟨⟨Z599,(R (R Z4338 u39 39) u103 103),(R Z7379 u108 108),Z599⟩,⟨(R u93 Z1530 93),(R Z5114 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z5642,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,(R (R Z6458 u24 24) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R (R Z6752 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u20 Z1009 20),Z4651,(R (R Z7638 u24 24) u88 88),(R u20 Z1009 20)⟩,⟨Z1827,Z5243,Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z5759,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z3795,(R Z6873 u128 128),Z247⟩,⟨Z1315,Z4962,(R Z7732 u128 128),Z1315⟩,⟨(R (R Z2053 u8 8) u39 39),Z5457,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2822,Z5868,Z2822,Z2822⟩⟩,⟨⟨Z519,Z4114,(R (R Z7233 u24 24) u88 88),Z519⟩,⟨Z1425,Z5040,Z1425,Z1425⟩,⟨Z2247,(R (R Z5565 u39 39) u103 103),Z2247,Z2247⟩,⟨Z2990,Z6250,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4439 u39 39) u103 103),(R (R Z7508 u24 24) u88 88),(R u16 Z729 16)⟩,⟨(R u93 Z1581 93),(R Z5132 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3272,(R (R (R Z6490 u24 24) u88 88) u128 128),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,Z6795,(R u65 Z65 65)⟩,⟨Z1095,Z4694,(R (R Z7655 u24 24) u88 88),Z1095⟩,⟨Z1850,(R (R Z5269 u39 39) u103 103),Z1850,Z1850⟩,⟨Z2660,Z5781,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z329 72),Z3856,(R (R Z6976 u24 24) u88 88),(R u72 Z329 72)⟩,⟨Z1345,Z4982,(R Z7762 u128 128),Z1345⟩,⟨(R u109 Z2116 109),(R (R Z5482 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2851,Z6020,Z2851,Z2851⟩⟩,⟨⟨Z551,(R Z4166 u78 78),(R (R Z7277 u108 108) u128 128),Z551⟩,⟨(R u29 Z1474 29),(R Z5062 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z5596,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,Z6358,Z3038,Z3038⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4514,(R Z7530 u128 128),(R u16 (R Z798 u8 8) 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5152 u78 78),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2492 49),Z5688,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3335,Z6546,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R (R (R Z6822 u24 24) u88 88) u108 108),(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),(R Z4909 u78 78),(R (R Z7673 u24 24) u88 88),(R Z1145 u88 88)⟩,⟨Z1924,Z5297,Z1924,Z1924⟩,⟨Z2749,Z5809,Z2749,Z2749⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3884,(R (R Z7110 u24 24) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1370,Z5001,(R Z7797 u108 108),Z1370⟩,⟨Z2182,(R (R Z5513 u39 39) u103 103),Z2182,Z2182⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z6124 u24 24) u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u16 Z571 16),Z4218,(R (R (R Z7336 u24 24) u88 88) u108 108),(R u16 Z571 16)⟩,⟨(R u93 Z1497 93),(R Z5096 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z5616,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6416,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z926,Z4566,(R (R Z7570 u24 24) u88 88),Z926⟩,⟨Z1736,(R (R (R Z5171 u39 39) u78 78) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2521 113),Z5713,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3427,(R Z6600 u128 128),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3533,(R Z6672 u128 128),(R u65 Z20 65)⟩,⟨(R Z985 u84 84),(R (R Z4628 u39 39) u103 103),(R Z7612 u108 108),(R Z985 u84 84)⟩,⟨(R Z1814 u103 103),Z5218,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z5741,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3739,Z6850,(R u72 Z180 72)⟩,⟨(R u29 Z1255 29),Z4932,(R Z7704 u128 128),(R u29 Z1255 29)⟩,⟨Z1971,Z5434,Z1971,Z1971⟩,⟨Z2782,Z5842,Z2782,Z2782⟩⟩,⟨⟨Z499,Z4083,Z7213,Z499⟩,⟨Z1408,Z5025,Z1408,Z1408⟩,⟨Z2232,Z5550,Z2232,Z2232⟩,⟨(R Z2972 u60 60),Z6200,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4354,(R (R Z7489 u24 24) u88 88),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1552 u78 78),(R (R (R Z5119 u39 39) u78 78) u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2381 u78 78),Z5648,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3233,(R (R (R Z6466 u24 24) u88 88) u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,Z6756,(R u1 Z37 1)⟩,⟨Z1042,Z4658,(R (R (R Z7642 u24 24) u88 88) u128 128),Z1042⟩,⟨Z1831,Z5252,Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R (R Z5764 u39 39) u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3823,(R Z6880 u128 128),(R u72 Z276 72)⟩,⟨Z1322,Z4968,(R Z7740 u128 128),Z1322⟩,⟨(R u72 Z2069 72),Z5462,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2835,Z5980,Z2835,Z2835⟩⟩,⟨⟨Z534,(R Z4122 u78 78),(R (R (R Z7237 u24 24) u88 88) u128 128),Z534⟩,⟨Z1442,Z5045,Z1442,Z1442⟩,⟨Z2255,Z5573,Z2255,Z2255⟩,⟨Z3018,Z6262,Z3018,Z3018⟩⟩,⟨⟨(R Z774 u80 80),Z4462,Z7512,(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R Z5137 u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2452,Z5671,Z2452,Z2452⟩,⟨Z3279,Z6498,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,Z6803,(R u65 Z69 65)⟩,⟨(R Z1117 u24 24),Z4714,(R (R (R Z7660 u24 24) u88 88) u108 108),(R Z1117 u24 24)⟩,⟨Z1857,Z5280,Z1857,Z1857⟩,⟨(R u124 Z2668 124),Z5788,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z340,Z3868,Z6986,Z340⟩,⟨Z1352,Z4986,Z7770,Z1352⟩,⟨Z2136,(R (R Z5487 u39 39) u103 103),Z2136,Z2136⟩,⟨Z2861,(R (R Z6056 u24 24) u88 88),Z2861,Z2861⟩⟩,⟨⟨Z557,(R Z4182 u78 78),Z7309,Z557⟩,⟨(R u93 Z1485 93),(R Z5067 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z5601,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3080 124),(R Z6375 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4524 u39 39) u103 103),(R Z7547 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5157 u39 39) u78 78) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z5696,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,Z6564,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,(R (R Z6826 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1161,(R (R (R Z4913 u39 39) u78 78) u103 103),(R (R Z7678 u24 24) u88 88),Z1161⟩,⟨Z1930,Z5303,Z1930,Z1930⟩,⟨Z2762,(R (R Z5817 u39 39) u103 103),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z440 65),Z3892,(R (R Z7114 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1381,Z5005,(R Z7814 u128 128),Z1381⟩,⟨(R Z2186 u108 108),Z5521,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u49 Z2895 49),(R Z6142 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z575,Z4226,(R (R Z7340 u24 24) u88 88),Z575⟩,⟨(R u29 Z1501 29),(R Z5101 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z5621,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6422 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z930 u84 84),Z4587,(R (R Z7574 u24 24) u88 88),(R Z930 u84 84)⟩,⟨Z1753,(R Z5177 u78 78),Z1753,Z1753⟩,⟨(R u49 Z2525 49),Z5719,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3454,Z6608,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,Z6694,(R u65 Z24 65)⟩,⟨(R u20 Z992 20),(R (R Z4634 u39 39) u103 103),Z7624,(R u20 Z992 20)⟩,⟨Z1819,(R (R Z5227 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u49 Z2577 49),Z5746,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z194,Z3762,(R Z6856 u108 108),Z194⟩,⟨(R u93 Z1292 93),Z4954,(R Z7713 u108 108),(R u93 Z1292 93)⟩,⟨Z1975,Z5443,Z1975,Z1975⟩,⟨Z2786,Z5849,Z2786,Z2786⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4092 u39 39) u103 103),(R Z7220 u108 108),(R Z506 u78 78)⟩,⟨Z1412,(R (R Z5030 u39 39) u103 103),Z1412,Z1412⟩,⟨(R Z2237 u108 108),Z5554,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2978,Z6217,Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4402,(R Z7500 u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),(R Z5123 u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z5654,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3258 u128 128),(R (R Z6474 u24 24) u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,Z6766,(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),Z4668,(R (R Z7646 u24 24) u88 88),(R u29 Z1057 29)⟩,⟨Z1835,Z5259,Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z5769,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3830,Z6948,(R u72 Z289 72)⟩,⟨Z1329,Z4972,(R Z7748 u108 108),Z1329⟩,⟨Z2073,Z5468,Z2073,Z2073⟩,⟨(R Z2839 u103 103),Z5988,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z542,(R Z4142 u78 78),Z7243,Z542⟩,⟨(R u124 Z1449 124),Z5050,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2265 u60 60),Z5579,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3028 124),Z6278,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4470,Z7518,(R u16 Z781 16)⟩,⟨(R u93 Z1595 93),(R Z5141 u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2456,Z5676,Z2456,Z2456⟩,⟨(R Z3286 u60 60),Z6512,(R Z3286 u60 60),(R Z3286 u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R Z6811 u108 108),Z88⟩,⟨(R Z1121 u24 24),Z4729,(R (R Z7664 u24 24) u88 88),(R Z1121 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z5285 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z5794 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3876,Z7027,(R u72 Z383 72)⟩,⟨Z1356,Z4991,(R (R Z7781 u108 108) u128 128),Z1356⟩,⟨Z2152,Z5492,Z2152,Z2152⟩,⟨(R Z2866 u24 24),Z6068,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z562,Z4194,Z7316,Z562⟩,⟨(R u93 Z1489 93),(R Z5072 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z5606,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R Z6402 u24 24) u88 88),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4538,Z7558,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5161 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z5701,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3375,(R Z6574 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,Z6833,(R u65 Z126 65)⟩,⟨(R Z1171 u24 24),(R Z4917 u78 78),(R (R (R Z7686 u24 24) u88 88) u128 128),(R Z1171 u24 24)⟩,⟨Z1937,Z5309,Z1937,Z1937⟩,⟨Z2769,(R (R Z5823 u39 39) u103 103),Z2769,Z2769⟩⟩,⟨⟨Z455,(R Z4052 u78 78),Z7158,Z455⟩,⟨Z1385,Z5010,(R (R Z7822 u108 108) u128 128),Z1385⟩,⟨Z2196,Z5528,Z2196,Z2196⟩,⟨(R u113 Z2933 113),Z6156,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z580,Z4238,(R Z7346 u108 108),Z580⟩,⟨(R u29 Z1505 29),(R Z5105 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R (R Z5628 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3180,Z6432,Z3180,Z3180⟩⟩,⟨⟨Z934,Z4602,Z7578,Z934⟩,⟨Z1761,(R Z5182 u78 78),Z1761,Z1761⟩,⟨(R u49 Z2530 49),(R (R Z5725 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3469,(R Z6632 u108 108),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R Z6712 u128 128),(R u65 Z28 65)⟩,⟨(R u20 Z999 20),(R (R Z4644 u39 39) u103 103),(R (R Z7634 u24 24) u88 88),(R u20 Z999 20)⟩,⟨Z1823,Z5234,Z1823,Z1823⟩,⟨(R u49 Z2587 49),(R (R Z5753 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R Z6864 u108 108),(R u65 Z227 65)⟩,⟨Z1307,(R (R Z4958 u39 39) u103 103),Z7724,Z1307⟩,⟨Z2042,Z5452,Z2042,Z2042⟩,⟨Z2815,Z5859,Z2815,Z2815⟩⟩,⟨⟨(R Z510 u78 78),Z4098,(R (R Z7227 u24 24) u88 88),(R Z510 u78 78)⟩,⟨Z1416,(R (R Z5035 u39 39) u103 103),Z1416,Z1416⟩,⟨Z2241,(R (R Z5560 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u124 Z2986 124),(R Z6231 u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4426,(R (R Z7504 u24 24) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5128 u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z5658,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,(R (R Z6482 u24 24) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,Z6774,(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),Z4676,(R (R (R Z7651 u24 24) u88 88) u128 128),(R u93 Z1082 93)⟩,⟨Z1840,Z5263,Z1840,Z1840⟩,⟨Z2628,Z5774,Z2628,Z2628⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3849,(R (R Z6971 u24 24) u88 88),(R (R Z322 u8 8) u39 39)⟩,⟨Z1336,Z4977,(R (R Z7753 u108 108) u128 128),Z1336⟩,⟨(R Z2077 u103 103),Z5474,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2843,(R Z6004 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z546,(R (R (R Z4159 u39 39) u78 78) u103 103),(R Z7250 u108 108),Z546⟩,⟨(R u124 Z1458 124),(R Z5058 u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2299 45),Z5588,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3032 124),(R (R Z6353 u24 24) u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4498,(R Z7524 u108 108),(R u16 Z789 16)⟩,⟨(R Z1628 u24 24),(R Z5146 u78 78),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z5682 u39 39) u103 103),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3326,Z6536,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R Z6817 u128 128),(R u1 Z92 1)⟩,⟨Z1140,(R Z4904 u78 78),(R (R (R Z7669 u24 24) u88 88) u108 108),Z1140⟩,⟨Z1871,(R (R Z5290 u39 39) u103 103),Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z5803,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3880,(R Z7094 u128 128),(R (R u72 Z401 72) u80 80)⟩,⟨Z1360,Z4996,Z7787,Z1360⟩,⟨Z2159,Z5499,Z2159,Z2159⟩,⟨Z2878,(R Z6099 u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u16 Z566 16),Z4206,(R (R Z7320 u24 24) u88 88),(R u16 Z566 16)⟩,⟨(R u93 Z1493 93),(R Z5092 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z5610,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6408,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4559 u39 39) u103 103),(R Z7565 u128 128),(R u20 Z894 20)⟩,⟨Z1723,(R (R (R Z5166 u39 39) u78 78) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z5708,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3413,Z6586,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,Z6840,(R u65 Z130 65)⟩,⟨Z1193,Z4923,(R Z7690 u108 108),Z1193⟩,⟨Z1947,(R (R Z5423 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2773,(R (R Z5828 u39 39) u103 103),Z2773,Z2773⟩⟩,⟨⟨Z472,Z4066,(R Z7181 u108 108),Z472⟩,⟨Z1394,Z5014,(R (R Z7831 u108 108) u128 128),Z1394⟩,⟨Z2209,(R (R Z5534 u39 39) u103 103),Z2209,Z2209⟩,⟨Z2952,Z6180,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z584 16),Z4322,Z7357,(R u16 Z584 16)⟩,⟨(R u29 Z1509 29),(R Z5109 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z5634,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3205 u128 128),(R (R Z6450 u24 24) u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u20 Z944 20),Z4618,Z7585,(R u20 Z944 20)⟩,⟨(R Z1786 u39 39),(R Z5188 u78 78),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2550 113),(R (R Z5730 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3498,(R Z6644 u108 108),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3528,Z6656,(R u1 Z12 1)⟩,⟨Z980,(R (R Z4624 u39 39) u103 103),Z7602,Z980⟩,⟨Z1811,(R (R Z5214 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2555 113),Z5737,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3732,(R Z6847 u128 128),(R u72 Z172 72)⟩,⟨(R Z1199 u88 88),(R (R Z4929 u39 39) u103 103),Z7697,(R Z1199 u88 88)⟩,⟨Z1962,Z5430,Z1962,Z1962⟩,⟨Z2778,(R (R Z5837 u39 39) u103 103),Z2778,Z2778⟩⟩,⟨⟨Z488,Z4078,Z7210,Z488⟩,⟨Z1403,(R (R Z5021 u39 39) u103 103),(R Z7847 u128 128),Z1403⟩,⟨Z2215,Z5541,Z2215,Z2215⟩,⟨(R Z2967 u60 60),Z6194,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z605,Z4346,(R (R Z7382 u108 108) u128 128),Z605⟩,⟨(R u93 Z1531 93),(R Z5116 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z5643,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,(R (R Z6460 u24 24) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,Z6753,(R u65 Z34 65)⟩,⟨(R (R u20 Z1010 20) u24 24),Z4652,(R (R Z7639 u24 24) u88 88),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1828,Z5246,Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R (R Z5761 u39 39) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z3799,Z6874,Z267⟩,⟨Z1316,Z4964,Z7733,Z1316⟩,⟨(R (R Z2055 u8 8) u39 39),Z5458,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2828,Z5871,Z2828,Z2828⟩⟩,⟨⟨Z522,Z4115,(R (R Z7234 u24 24) u88 88),Z522⟩,⟨(R u20 Z1427 20),Z5041,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2249,Z5566,Z2249,Z2249⟩,⟨Z2991,Z6254,Z2991,Z2991⟩⟩,⟨⟨(R Z771 u80 80),Z4442,(R (R Z7509 u24 24) u88 88),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5133 u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2424 109),Z5667,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3273,(R (R (R Z6492 u24 24) u88 88) u128 128),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R Z6799 u108 108),(R u65 Z66 65)⟩,⟨Z1101,Z4696,(R (R Z7656 u24 24) u88 88),Z1101⟩,⟨Z1851,Z5275,Z1851,Z1851⟩,⟨(R u124 Z2662 124),Z5782,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z331 72),Z3857,(R (R Z6977 u24 24) u88 88),(R u72 Z331 72)⟩,⟨Z1347,(R (R Z4983 u39 39) u103 103),(R Z7765 u128 128),Z1347⟩,⟨(R u109 Z2121 109),(R (R Z5483 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,Z6024,Z2852,Z2852⟩⟩,⟨⟨Z554,(R Z4168 u78 78),(R Z7289 u128 128),Z554⟩,⟨(R u29 Z1477 29),(R Z5064 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2309 45),Z5598,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3043,Z6360,Z3043,Z3043⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4518,Z7536,(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5153 u78 78),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2496 49),Z5689,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3337,Z6548,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3679,(R (R Z6823 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z1146,(R Z4910 u78 78),(R (R Z7674 u24 24) u88 88),Z1146⟩,⟨Z1925,Z5298,Z1925,Z1925⟩,⟨Z2750,Z5810,Z2750,Z2750⟩⟩,⟨⟨Z406,Z3885,(R (R (R Z7111 u24 24) u88 88) u108 108),Z406⟩,⟨Z1374,Z5002,(R (R Z7802 u108 108) u128 128),Z1374⟩,⟨(R Z2183 u108 108),Z5515,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6126,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4222 u39 39) u103 103),(R (R Z7337 u24 24) u88 88),(R u16 Z572 16)⟩,⟨(R u93 Z1498 93),(R Z5097 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),(R (R Z5617 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6418,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z927,Z4568,(R (R (R Z7571 u24 24) u88 88) u108 108),Z927⟩,⟨Z1737,(R Z5173 u78 78),Z1737,Z1737⟩,⟨Z2522,Z5715,Z2522,Z2522⟩,⟨Z3430,(R Z6602 u108 108),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,Z6676,(R u65 Z21 65)⟩,⟨(R Z986 u84 84),(R (R Z4630 u39 39) u103 103),(R Z7613 u108 108),(R Z986 u84 84)⟩,⟨Z1815,Z5220,Z1815,Z1815⟩,⟨Z2574,Z5742,Z2574,Z2574⟩⟩,⟨⟨Z182,Z3756,Z6851,Z182⟩,⟨(R u93 Z1281 93),Z4933,Z7707,(R u93 Z1281 93)⟩,⟨Z1972,Z5437,Z1972,Z1972⟩,⟨Z2783,Z5843,Z2783,Z2783⟩⟩,⟨⟨Z500,Z4086,(R Z7214 u128 128),Z500⟩,⟨Z1409,Z5027,Z1409,Z1409⟩,⟨Z2233,(R (R Z5551 u39 39) u103 103),Z2233,Z2233⟩,⟨(R u124 Z2973 124),Z6203,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4366,Z7490,(R Z615 u108 108)⟩,⟨Z1553,(R Z5120 u78 78),Z1553,Z1553⟩,⟨Z2382,Z5649,Z2382,Z2382⟩,⟨Z3234,(R (R (R Z6468 u24 24) u88 88) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R Z6757 u108 108),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),Z4660,(R (R Z7643 u24 24) u88 88),(R u29 Z1044 29)⟩,⟨Z1832,Z5253,Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R (R Z5766 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3826,Z6903,(R u72 Z277 72)⟩,⟨Z1323,Z4969,(R Z7741 u108 108),Z1323⟩,⟨Z2070,Z5463,Z2070,Z2070⟩,⟨(R Z2836 u103 103),(R (R Z5982 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z536,(R Z4130 u78 78),Z7238,Z536⟩,⟨(R u124 Z1443 124),Z5046,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2257,Z5575,Z2257,Z2257⟩,⟨(R Z3020 u60 60),(R Z6266 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z776,Z4463,(R Z7515 u108 108),Z776⟩,⟨(R u93 Z1592 93),(R Z5138 u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2453 16),(R (R Z5672 u39 39) u103 103),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3280,Z6500,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R Z6805 u128 128),(R u65 Z70 65)⟩,⟨(R Z1118 u24 24),Z4716,(R (R Z7661 u24 24) u88 88),(R Z1118 u24 24)⟩,⟨Z1860,Z5281,Z1860,Z1860⟩,⟨(R u124 Z2671 124),(R (R Z5790 u39 39) u103 103),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z343,Z3873,Z6989,Z343⟩,⟨Z1353,Z4987,(R Z7775 u128 128),Z1353⟩,⟨Z2138,Z5488,Z2138,Z2138⟩,⟨(R Z2862 u24 24),Z6058,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z559,(R Z4183 u78 78),Z7310,Z559⟩,⟨(R u93 Z1486 93),(R Z5068 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z5602,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3082 124),Z6378,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4526,(R Z7549 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5158 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z5697,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3355,(R Z6568 u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R (R (R Z6828 u24 24) u88 88) u128 128),(R u65 Z117 65)⟩,⟨Z1167,(R Z4914 u78 78),(R (R Z7680 u24 24) u88 88),Z1167⟩,⟨Z1931,Z5305,Z1931,Z1931⟩,⟨Z2763,(R (R Z5818 u39 39) u103 103),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3942 u39 39) u103 103),(R (R Z7115 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1382,Z5006,(R Z7816 u128 128),Z1382⟩,⟨Z2187,(R (R Z5524 u39 39) u103 103),Z2187,Z2187⟩,⟨(R u113 Z2921 113),Z6148,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4227,(R (R Z7341 u24 24) u88 88),(R u16 Z576 16)⟩,⟨(R u29 Z1502 29),(R Z5102 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z5624,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,(R Z6424 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4591 u39 39) u103 103),(R (R Z7575 u24 24) u88 88),(R Z931 u84 84)⟩,⟨Z1756,(R Z5178 u78 78),Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z5720,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3455,Z6620,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,Z6696,(R u65 Z25 65)⟩,⟨(R u20 Z993 20),(R (R Z4635 u39 39) u103 103),(R Z7626 u128 128),(R u20 Z993 20)⟩,⟨Z1820,Z5229,Z1820,Z1820⟩,⟨(R u49 Z2578 49),Z5748,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,Z6857,(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),Z4955,(R Z7714 u108 108),(R u93 Z1293 93)⟩,⟨Z1976,(R (R Z5446 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2787,Z5852,Z2787,Z2787⟩⟩,⟨⟨(R Z507 u78 78),Z4094,Z7223,(R Z507 u78 78)⟩,⟨Z1413,(R (R Z5031 u39 39) u103 103),Z1413,Z1413⟩,⟨(R Z2238 u108 108),Z5555,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2983 124),Z6219,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4414,(R (R Z7501 u24 24) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1557 29),(R Z5125 u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),(R (R Z5655 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3259 u128 128),(R (R Z6476 u24 24) u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R (R Z6767 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z4670,(R (R Z7647 u24 24) u88 88),(R u93 Z1070 93)⟩,⟨Z1836,(R (R Z5260 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u113 Z2616 113),Z5770,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3843,Z6954,(R Z298 u78 78)⟩,⟨Z1330,Z4973,(R Z7749 u108 108),Z1330⟩,⟨(R u72 Z2074 72),Z5469,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2840,Z5992,Z2840,Z2840⟩⟩,⟨⟨Z543,(R Z4146 u78 78),Z7245,Z543⟩,⟨Z1451,Z5052,Z1451,Z1451⟩,⟨(R Z2266 u60 60),Z5580,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3029 124),Z6286,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4475,Z7519,(R u16 Z783 16)⟩,⟨Z1606,(R Z5142 u78 78),Z1606,Z1606⟩,⟨(R (R Z2482 u108 108) u128 128),Z5678,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3318,Z6524,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,Z6812,(R u1 Z89 1)⟩,⟨Z1128,Z4730,(R (R (R Z7666 u24 24) u88 88) u128 128),Z1128⟩,⟨(R Z1868 u108 108),(R (R Z5286 u39 39) u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3877,(R Z7030 u128 128),(R u72 Z386 72)⟩,⟨Z1357,Z4992,Z7782,Z1357⟩,⟨Z2156,Z5494,Z2156,Z2156⟩,⟨Z2867,(R Z6074 u108 108),Z2867,Z2867⟩⟩,⟨⟨Z563,Z4198,Z7317,Z563⟩,⟨(R u93 Z1490 93),(R Z5088 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z5607,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z6403 u24 24) u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4539,(R Z7560 u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5163 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z5703,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,(R Z6576 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z6834,(R u65 Z127 65)⟩,⟨(R Z1172 u24 24),(R Z4919 u78 78),(R (R (R Z7687 u24 24) u88 88) u128 128),(R Z1172 u24 24)⟩,⟨Z1940,Z5312,Z1940,Z1940⟩,⟨Z2770,(R (R Z5824 u39 39) u103 103),Z2770,Z2770⟩⟩,⟨⟨Z459,Z4054,Z7174,Z459⟩,⟨Z1386,Z5011,(R Z7823 u108 108),Z1386⟩,⟨Z2197,Z5530,Z2197,Z2197⟩,⟨(R u113 Z2934 113),Z6162,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z581,Z4246,Z7347,Z581⟩,⟨(R u29 Z1506 29),(R Z5106 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),(R (R Z5630 u39 39) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3181,Z6436,Z3181,Z3181⟩⟩,⟨⟨Z936,Z4604,(R Z7581 u108 108),Z936⟩,⟨Z1762,(R Z5183 u78 78),Z1762,Z1762⟩,⟨(R u49 Z2531 49),(R (R Z5726 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3475,(R Z6636 u108 108),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,Z6748,(R u65 Z29 65)⟩,⟨(R u20 Z1003 20),(R (R Z4646 u39 39) u103 103),(R (R Z7635 u24 24) u88 88),(R u20 Z1003 20)⟩,⟨Z1824,(R (R Z5239 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z5754,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R Z6866 u108 108),(R u65 Z232 65)⟩,⟨Z1309,Z4959,(R Z7726 u128 128),Z1309⟩,⟨Z2044,Z5454,Z2044,Z2044⟩,⟨Z2817,Z5862,Z2817,Z2817⟩⟩,⟨⟨(R Z511 u78 78),Z4099,(R (R Z7228 u24 24) u88 88),(R Z511 u78 78)⟩,⟨(R u20 Z1418 20),Z5036,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2243,(R (R Z5561 u39 39) u103 103),Z2243,Z2243⟩,⟨(R u124 Z2987 124),Z6242,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4430,(R (R (R Z7505 u24 24) u88 88) u108 108),(R u16 Z682 16)⟩,⟨(R u29 Z1568 29),(R Z5129 u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z5659,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3266,(R (R Z6484 u24 24) u88 88),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,Z6777,(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),Z4678,(R (R Z7652 u24 24) u88 88),(R u93 Z1083 93)⟩,⟨Z1845,Z5264,Z1845,Z1845⟩,⟨(R u20 Z2647 20),Z5775,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3852,(R (R Z6972 u24 24) u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨Z1342,Z4978,Z7754,Z1342⟩,⟨(R u45 Z2084 45),Z5475,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2845,Z6006,Z2845,Z2845⟩⟩,⟨⟨Z547,(R (R (R Z4160 u39 39) u78 78) u103 103),Z7257,Z547⟩,⟨(R Z1460 u84 84),(R Z5059 u78 78),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2300 45),(R (R Z5590 u39 39) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3033 124),(R (R Z6354 u24 24) u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4506,Z7526,(R u16 Z790 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5147 u78 78),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z5683 u39 39) u103 103),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3327,Z6540,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3652,(R (R Z6818 u24 24) u88 88),(R u1 Z99 1)⟩,⟨(R Z1142 u88 88),(R Z4906 u78 78),(R (R (R Z7670 u24 24) u88 88) u108 108),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5291 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z5805,Z2731,Z2731⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3881,(R (R Z7107 u24 24) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1363,Z4997,Z7788,Z1363⟩,⟨Z2161,Z5501,Z2161,Z2161⟩,⟨(R Z2887 u128 128),Z6106,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z567,Z4207,(R Z7331 u128 128),Z567⟩,⟨(R u93 Z1494 93),(R Z5093 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z5612,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6410,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u20 Z895 20),(R (R Z4560 u39 39) u103 103),(R (R Z7567 u24 24) u88 88),(R u20 Z895 20)⟩,⟨Z1733,(R (R (R Z5167 u39 39) u78 78) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2516 113),(R (R Z5709 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,Z6592,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3725,(R Z6841 u108 108),Z139⟩,⟨(R Z1195 u88 88),Z4924,Z7692,(R Z1195 u88 88)⟩,⟨Z1948,Z5424,Z1948,Z1948⟩,⟨Z2774,(R (R Z5830 u39 39) u103 103),Z2774,Z2774⟩⟩,⟨⟨Z473,Z4070,(R (R Z7203 u24 24) u88 88),Z473⟩,⟨Z1395,Z5015,Z7833,Z1395⟩,⟨Z2210,Z5536,Z2210,Z2210⟩,⟨Z2953,Z6182,Z2953,Z2953⟩⟩,⟨⟨Z585,Z4326,Z7364,Z585⟩,⟨(R u29 Z1510 29),(R Z5110 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),Z5638,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3206 u128 128),(R (R Z6452 u24 24) u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u20 Z945 20),Z4619,(R Z7587 u128 128),(R u20 Z945 20)⟩,⟨(R Z1787 u39 39),(R Z5189 u78 78),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2551 113),(R (R Z5731 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,(R Z6648 u108 108),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34213 ok34213)
