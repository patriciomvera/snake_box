import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s34275 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3449251) (lf 140751985016844) (lf 548871)) (node (lf 10478164998020038606860) (lf 963877534318641198) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007679) (lf 918820091528314908) (lf 1007679) (lf 1007679)) (node (lf 16980353229) (lf 138550679928886) (lf 16980353229) (lf 16980353229))) (node (node (lf 22541129293831) (lf 3522869) (lf 101166210285606) (lf 22541129293831)) (node (lf 31338833174565) (lf 16912769148) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 918821191039942686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1130534357481406472) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204103) (lf 3342703) (lf 1153030367398641702) (lf 17043571204103)) (node (lf 11142328850567594852390) (lf 7527172381168909221904) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12249124504285601153092) (lf 963862685006069800) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127639757) (lf 2097275) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832447000599) (lf 774708756574732316) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 1008889885857841176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 100067235512366) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980596) (lf 101164197019656) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1597587) (lf 3522833) (lf 135249460641806) (lf 1597587)) (node (lf 999886538786652302) (lf 1080963977066709046) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056363) (lf 123155772080156) (lf 2056363) (lf 2056363)) (node (lf 193520556818524) (lf 1135019264605585484) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 110512261111941) (lf 3260741) (lf 108864805060676) (lf 110512261111941)) (node (lf 92919941079177) (lf 6641530507245635469328) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430052551) (lf 123155906297886) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 1130512367651176462) (lf 16577847527) (lf 16577847527))) (node (node (lf 149534722342924) (lf 3539321) (lf 9003056044246666379320) (lf 149534722342924)) (node (lf 16174669993) (lf 138548129792016) (lf 16174669993) (lf 16174669993)) (node (lf 1827015) (lf 7895990184446622285868) (lf 1827015) (lf 1827015)) (node (lf 62129856897071) (lf 1130531060959739942) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 100615985488019) (lf 1135014318951071772) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957927) (lf 7379409283991684235292) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509721) (lf 8855446057362144362542) (lf 123709622509721) (lf 123709622509721)) (node (lf 1112522164304265398) (lf 8707610875103090622472) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221568645) (lf 3473693) (lf 134150351650836) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 13422362691) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12684992669) (lf 6641602572536254922782) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 1135039055815114836) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3375445) (lf 2097368) (lf 1155085)) (node (lf 3020251147) (lf 6715371526736136437776) (lf 3020251147) (lf 3020251147)) (node (lf 119310502125765) (lf 7379481348182792060968) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789388457) (lf 11007123492) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161191059) (lf 878301992559493136) (lf 1153055658179723332) (lf 14161191059)) (node (lf 16308936883) (lf 7527028270378879615000) (lf 16308936883) (lf 16308936883)) (node (lf 1974497) (lf 9297978762848117375020) (lf 1974497) (lf 1974497)) (node (lf 1974511) (lf 1130537660042870852) (lf 1974511) (lf 1974511))) (node (node (lf 31337759301641) (lf 783718705078321192) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 6420241642551826022428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 8855355988668131672116) (lf 778267) (lf 778267)) (node (lf 2056435) (lf 8707908112678497615880) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617434119) (lf 3260711) (lf 129752439291926) (lf 2617434119)) (node (lf 56628540203047) (lf 138546787287107) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548473) (lf 6715425577628246376478) (lf 1548473) (lf 1548473)) (node (lf 7315726437) (lf 1130485978969063432) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835723) (lf 3473761) (lf 972878685588095012) (lf 112711552835723)) (node (lf 11068532865973856010252) (lf 94567664025616) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14564270217) (lf 98967321215016) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930667) (lf 2056408) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516339626131) (lf 774708756306296856) (lf 140753998905462) (lf 99516339626131)) (node (lf 101716973740197) (lf 9297942723055982067736) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 117659287601196) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 140754334613612) (lf 16577880243) (lf 16577880243))) (node (node (lf 972861642219094152) (lf 783720904101576748) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107974297) (lf 9297942725255005323292) (lf 101717107974297) (lf 101717107974297)) (node (lf 1663131) (lf 131953475846196) (lf 1663131) (lf 1663131)) (node (lf 9445872513899808129212) (lf 108861046964236) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1138821) (lf 3522823) (lf 6789077437138304417806) (lf 1138821)) (node (lf 990878240020267148) (lf 11678277678) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 9298077833243826683932) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 112163608428616) (lf 1826911) (lf 1826911))) (node (node (lf 40134926016521) (lf 3506487) (lf 129753513033766) (lf 40134926016521)) (node (lf 57728185999399) (lf 6198790635077291409424) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026932878649893058) (lf 112160789856286) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449944167) (lf 140754333794312) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750407) (lf 3506545) (lf 1153055656166457382) (lf 25840603750407)) (node (lf 16040452267) (lf 8855355968876922372112) (lf 16040452267) (lf 16040452267)) (node (lf 12249124504285601103884) (lf 11274977320) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104396091565) (lf 1130504672546062372) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 900809546141335580) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 8855401009271242670104) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 918829987132964910) (lf 135804116164807) (lf 135804116164807)) (node (lf 138554908639412) (lf 127552476479496) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 1409359877) (lf 3211543) (lf 1153012773601722382) (lf 1409359877)) (node (lf 303139) (lf 12214362166) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 6346436652957855711262) (lf 4094074909) (lf 4094074909)) (node (lf 23623114844) (lf 9298122895628379537484) (lf 23623114844) (lf 23623114844))) (node (node (lf 6198790635083801870468) (lf 3211591) (lf 17181474884) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 8264843985735028801552) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430036103) (lf 6641602578033813061672) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 1130494775867523092) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956877) (lf 3391869) (lf 1153052358839484472) (lf 9731956877)) (node (lf 1417361) (lf 7379400274593406222360) (lf 1417361) (lf 1417361)) (node (lf 1826959) (lf 95669054717996) (lf 1826959) (lf 1826959)) (node (lf 16040943791) (lf 1130511270958104632) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532423) (lf 13087506460) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 8264852999531353325596) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905540248) (lf 131953073193006) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986913337) (lf 8707691939896383438856) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 972885281584218132) (lf 11074183301)) (node (lf 99517413531813) (lf 112163272949836) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 7895981169550786134046) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 9298167937122211463254) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559941) (lf 3490133) (lf 17181769832) (lf 15944059559941)) (node (lf 15772000427) (lf 8855193839290336739344) (lf 15772000427) (lf 15772000427)) (node (lf 15638012103) (lf 8264925063722461151272) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 16845684774) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1220629) (lf 1080943082922860560) (lf 1098997069622706246) (lf 1220629)) (node (lf 1482805) (lf 92369177608216) (lf 1482805) (lf 1482805)) (node (lf 13758963857) (lf 9298059827641410191404) (lf 13758963857) (lf 13758963857)) (node (lf 1974509) (lf 1130531063107223622) (lf 1974509) (lf 1974509))) (node (node (lf 1261038683667218440) (lf 900827139132686376) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 31339772813337) (lf 774704903452196892) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 1008905279020630068) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347516) (lf 1153055654153191432) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 9597689991) (lf 3457321) (lf 9076626829067826954262) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 14362001475) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 7896017198347805163550) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 738675560167014408) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 3162467) (lf 1153022670682914852) (lf 95118293049477)) (node (lf 130303739125901) (lf 95667175669776) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 9297978760649094119464) (lf 1663051) (lf 1663051)) (node (lf 62129722662989) (lf 15838961772) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 99516339626117) (lf 918817891968114712) (lf 1153055660864077932) (lf 99516339626117)) (node (lf 134702322573461) (lf 8264952076524132401176) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308434414017740820) (lf 9298239971626505338924) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852679253) (lf 140754334695542) (lf 7852679253) (lf 7852679253))) (node (node (lf 972878684850651272) (lf 918828892922937388) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416622761) (lf 8264952078723155656732) (lf 12416622761) (lf 12416622761)) (node (lf 6510321741) (lf 9298077847537477845046) (lf 6510321741) (lf 6510321741)) (node (lf 17248952545) (lf 130851279847436) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 90169483231246) (lf 1138823)) (node (lf 1302559) (lf 107214463991860) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 1134992876326518812) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 8855446071655795523656) (lf 15101321431) (lf 15101321431))) (node (node (lf 79791760605864921497911300) (lf 3391803) (lf 108863999754296) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 7526956208386795044880) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026932878448541828) (lf 1134993975838146590) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 118757658820620) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222795) (lf 3252619) (lf 972886383511781432) (lf 11745222795)) (node (lf 96218744414351) (lf 1134986279256752144) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738501) (lf 8855446054063609479208) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368016167116) (lf 140748495216676) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615582834835) (lf 918820090991370268) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508503) (lf 9298167903037351002136) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 963865983540953134) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 6125057697579801018376) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483134469) (lf 3375385) (lf 1062968268845580302) (lf 2483134469)) (node (lf 1368227) (lf 109956800512067) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 7527028273677414498334) (lf 8389107741) (lf 8389107741)) (node (lf 17248821469) (lf 123158993305676) (lf 17248821469) (lf 17248821469))) (node (node (lf 7379454317793767399558) (lf 3408201) (lf 134153707094086) (lf 7379454317793767399558)) (node (lf 15637749925) (lf 6346391609265000529936) (lf 15637749925) (lf 15637749925)) (node (lf 40136939708425) (lf 774711500521963560) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274537) (lf 1130531059751780372) (lf 7047274537) (lf 7047274537))) (node (node (lf 9731940489) (lf 3506557) (lf 1153030369411907652) (lf 9731940489)) (node (lf 1974417) (lf 85772107743256) (lf 1974417) (lf 1974417)) (node (lf 1071978770662473870) (lf 8264952087519248678956) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946281) (lf 1044936279022436408) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7895918115861830975622) (lf 1080971123556745246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 6346436651858344083484) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866572952) (lf 100067638165556) (lf 123159866572952) (lf 123159866572952)) (node (lf 1693418338862825528) (lf 1153029265873731592) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1105927) (lf 3178789) (lf 1098997066267262996) (lf 1105927)) (node (lf 6641602578041397330052) (lf 1135019269370642508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564847) (lf 94568603549726) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 138552827412566) (lf 1892515) (lf 1892515))) (node (node (lf 42334217707533) (lf 3424599) (lf 135255903092846) (lf 42334217707533)) (node (lf 1417261) (lf 6641602564839673528336) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 6715425583125804515368) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 13154607172) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 10939924496) (lf 1062977069904658536) (lf 29139004497941)) (node (lf 31339638464533) (lf 7895981166252251250712) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069563076752) (lf 112161729380396) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2105585) (lf 138004682965102) (lf 2105585) (lf 2105585))) (node (node (lf 101715094462601) (lf 1080956280485314600) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655833) (lf 9297933718055750565916) (lf 3825655833) (lf 3825655833)) (node (lf 1810587) (lf 8265105214304626065460) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 6789068428839538032652) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 101166076067876) (lf 10134610055)) (node (lf 100617059360903) (lf 15033172035) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 98966650126366) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1130504670667014152) (lf 6778560549) (lf 6778560549))) (node (node (lf 6346382602072256233604) (lf 3178857) (lf 1153049058962374692) (lf 6346382602072256233604)) (node (lf 12684992653) (lf 8264952072126085890064) (lf 12684992653) (lf 12684992653)) (node (lf 1679563) (lf 8855337967672552390696) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 16375832692) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 810731505810817156) (lf 1134996726496591896) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 900803493995544600) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672326) (lf 8264952088618760306734) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389566517) (lf 78074452492296) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286299) (lf 1135014320024813612) (lf 1286299) (lf 1286299)) (node (lf 833265998702641304) (lf 7527091322972686172188) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369941) (lf 12214501430) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 6789140486433576091660) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204363) (lf 3375377) (lf 14496677902) (lf 1204363)) (node (lf 10551960982613777399830) (lf 12080930868) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 9298122869240100470812) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 138551887888456) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187370119) (lf 3547567) (lf 130854232637496) (lf 110511187370119)) (node (lf 10920940896786378440712) (lf 5829873768000938803216) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12027664485213765386246) (lf 9298122870339612098590) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 10403037198) (lf 16040927463) (lf 16040927463))) (node (node (lf 6420178585566483398790) (lf 3408249) (lf 1098997068683182136) (lf 6420178585566483398790)) (node (lf 1433773) (lf 9298167898639304491024) (lf 1433773) (lf 1433773)) (node (lf 130305886822541) (lf 131952670539816) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 1130511269750145062) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171548823) (lf 1080949679992627228) (lf 118208171548823) (lf 118208171548823)) (node (lf 93694038668630720082395158) (lf 6198817663272125448220) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076770979996205891734) (lf 11677630510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805189939383) (lf 8707601867903835865096) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630814725) (lf 3522841) (lf 101165002326036) (lf 4630814725)) (node (lf 29140078370853) (lf 1080973874818842696) (lf 29140078370853) (lf 29140078370853)) (node (lf 2072765) (lf 8855193846986918133790) (lf 2072765) (lf 2072765)) (node (lf 876645) (lf 14362001492) (lf 876645) (lf 876645))) (node (node (lf 11476770955) (lf 3391821) (lf 15839461484) (lf 11476770955)) (node (lf 128105521160329) (lf 8264852992934283558928) (lf 128105521160329) (lf 128105521160329)) (node (lf 1477220814650114056) (lf 9297933724652820332584) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 62129453998121) (lf 1130511268676403222) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1543675923) (lf 878287698908119056) (lf 8707908145663846449220) (lf 1543675923)) (node (lf 3691405331) (lf 86871619387416) (lf 3691405331) (lf 3691405331)) (node (lf 1679505) (lf 7527091331768779194412) (lf 1679505) (lf 1679505)) (node (lf 202317723697256) (lf 118760410406980) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 7896026205551422750854) (lf 10603749406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 756690504942682140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 109963242962996) (lf 1007709) (lf 1007709)) (node (lf 1024123) (lf 1062968268442927112) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 101165136543766) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 13691805772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 8264925058224903012382) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 138554572243056) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 17181884534) (lf 81000834017446539126980612)) (node (lf 11068532865973856059428) (lf 774698306382430224) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906181) (lf 7896017203845363302440) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 13288562758) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 702645109250031640) (lf 1099008065946943596) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 783709903683698712) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5704933395) (lf 1135001672419541036) (lf 5704933395) (lf 5704933395)) (node (lf 16577896691) (lf 17181925592) (lf 16577896691) (lf 16577896691))) (node (node (lf 119307280490633) (lf 1135014319756378152) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825541145) (lf 783712102706954268) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 8855446060660679245876) (lf 1728715) (lf 1728715)) (node (lf 141304224653501) (lf 90169349013516) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 129753378816036) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 16107462768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 900806792530427934) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 138003205914632) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980976582788) (lf 3244397) (lf 8707691956389057855526) (lf 7527046286980976582788)) (node (lf 1433647) (lf 819734302656217104) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 7896125290236420390952) (lf 1663115) (lf 1663115)) (node (lf 110016382146554406048989228) (lf 16509788278) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17044108140563) (lf 13087473688) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702859460757) (lf 7896125281440327368728) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 7896026214343152943150) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 972859992011096072) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286173) (lf 810743601377476654) (lf 1286173) (lf 1286173)) (node (lf 499739) (lf 100066027552796) (lf 499739) (lf 499739)) (node (lf 8389369885) (lf 9298167919530025418806) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 1153029266142167052) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 1153049057351761932) (lf 548883)) (node (lf 85837127663780156267462668) (lf 1008901984982138926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417835) (lf 7896125283639350624284) (lf 417835) (lf 417835)) (node (lf 14832738461) (lf 918844280784126024) (lf 14832738461) (lf 14832738461))) (node (node (lf 13745036271621) (lf 3359031) (lf 108862791794726) (lf 13745036271621)) (node (lf 22542605918217) (lf 16912449603) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 7896125284738862252062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1130537656016338952) (lf 16443547813) (lf 16443547813))) (node (node (lf 25839664226311) (lf 3408241) (lf 8707908129171172032550) (lf 25839664226311)) (node (lf 11142328850567594852366) (lf 109960827043856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249052438445024641036) (lf 1008898681950863400) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127639725) (lf 2097403) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 30238650327059) (lf 878296495806578716) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002839869819446395028) (lf 1134990677303263256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 7527172397661583638574) (lf 135804250415303) (lf 135804250415303)) (node (lf 138554908754100) (lf 107761266884616) (lf 138554908754100) (lf 138554908754100)))) (node (node (node (lf 7158066364012550996100) (lf 3391763) (lf 17181032462) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 1080971125167358006) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056347) (lf 9298239962830412316700) (lf 2056347) (lf 2056347)) (node (lf 193520556818524) (lf 13690896460) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 92919001391241) (lf 3293509) (lf 14497120324) (lf 92919001391241)) (node (lf 12416524455) (lf 7379400270195359711248) (lf 12416524455) (lf 12416524455)) (node (lf 13490512007) (lf 9298239963929923944478) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 118757658837006) (lf 16040911047) (lf 16040911047))) (node (node (lf 149534722342920) (lf 3187075) (lf 1153049060304551992) (lf 149534722342920)) (node (lf 1433745) (lf 5829873772398985314328) (lf 1433745) (lf 1433745)) (node (lf 1958087) (lf 8264925065921484406828) (lf 1958087) (lf 1958087)) (node (lf 13503521126143666995246) (lf 1130537658029604902) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171532435) (lf 10469269532) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957911) (lf 7526983236581629083676) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441666201) (lf 9298167915131978907694) (lf 119311441666201) (lf 119311441666201)) (node (lf 135805122822326) (lf 1153012773199069192) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 135249863294996) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 13423370312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091053) (lf 6715389548831227346974) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 16107044948) (lf 1925349) (lf 1925349))) (node (node (lf 15944059559947) (lf 3391829) (lf 129757942218856) (lf 15944059559947)) (node (lf 7181033515) (lf 7527028265980833103888) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 7527055300772736909352) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 16845668388) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013723795) (lf 918841536031588368) (lf 1153056757691367492) (lf 12013723795)) (node (lf 12282388627) (lf 7895963151853741735960) (lf 12282388627) (lf 12282388627)) (node (lf 1843345) (lf 100067101294636) (lf 1843345) (lf 1843345)) (node (lf 16175177961) (lf 1130538759554515012) (lf 16175177961) (lf 16175177961))) (node (node (lf 31337759285257) (lf 878297596123529256) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 6641602571436743295004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 9298077846437966217268) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 1153049057083326472) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 135249997512726) (lf 4764917767)) (node (lf 88858040197222780681601030) (lf 138551552344148) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 2105533) (lf 7379508364282998194206) (lf 2105533) (lf 2105533)) (node (lf 7852597349) (lf 10402988040) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720901) (lf 3490145) (lf 8560118002699601379364) (lf 86321394720901)) (node (lf 11611234469) (lf 783705505637187600) (lf 11611234469) (lf 11611234469)) (node (lf 15638012041) (lf 7896026211044618059816) (lf 15638012041) (lf 15638012041)) (node (lf 62129722712141) (lf 15570526312) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 86321931657349) (lf 878296495538143256) (lf 1153051262549065832) (lf 86321931657349)) (node (lf 101716973740181) (lf 95667712540696) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879364) (lf 8855446056262632734764) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16309182643) (lf 1130537662861443182) (lf 16309182643) (lf 16309182643))) (node (node (lf 972878684850667668) (lf 810742501865848876) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416639145) (lf 95667980976156) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956932425629850) (lf 138550545711156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 14496661516) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 8559964868217642598414) (lf 1204357)) (node (lf 990895282651873428) (lf 13087653934) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 112160655638556) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 1135017065582329928) (lf 6510338135) (lf 6510338135))) (node (node (lf 40134926082057) (lf 3522871) (lf 135251071254566) (lf 40134926082057)) (node (lf 57727112241161) (lf 6346364587667236257808) (lf 57727112241161) (lf 57727112241161)) (node (lf 918844288368394372) (lf 963857187447930910) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274567) (lf 10403020812) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448974183116652550) (lf 3539313) (lf 972885284000137272) (lf 9961448974183116652550)) (node (lf 12819226791) (lf 9298077826646756917264) (lf 12819226791) (lf 12819226791)) (node (lf 13758980293) (lf 8265105207707556298792) (lf 13758980293) (lf 13758980293)) (node (lf 139104127590605) (lf 1044925283906158628) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832446984199) (lf 900805692213452828) (lf 47832446984199) (lf 47832446984199)) (node (lf 31339772796967) (lf 9298122867041077215256) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 7896125293534955274286) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 129751499767816) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 3277079) (lf 972878684111699982) (lf 2483101701)) (node (lf 319523) (lf 13087719478) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 6641584558137745408030) (lf 8389107765) (lf 8389107765)) (node (lf 15101321433) (lf 117661435084876) (lf 15101321433) (lf 15101321433))) (node (node (lf 7379382255801213173892) (lf 3227975) (lf 14497136710) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 8855139796094808195088) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 6715389554328785485864) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 1130504671472320532) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956877) (lf 3416479) (lf 1153055657374416952) (lf 9731956877)) (node (lf 1974445) (lf 7526974227183351070744) (lf 1974445) (lf 1974445)) (node (lf 1958031) (lf 7527082324569524437036) (lf 1958031) (lf 1958031)) (node (lf 16040911023) (lf 1130512370469748792) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782210711) (lf 756694358199435294) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 8855148809891132719132) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687640) (lf 138550143057966) (lf 123159866687640) (lf 123159866687640)) (node (lf 7986815033) (lf 1153022668803866632) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 972886381095862292) (lf 13221666949)) (node (lf 99517145063557) (lf 1080976068271767619) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309023) (lf 8264916051025648255006) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 123159664394326) (lf 1925351) (lf 1925351))) (node (node (lf 24740152582149) (lf 3539285) (lf 134156257230956) (lf 24740152582149)) (node (lf 11745452171) (lf 9297915697060171284496) (lf 11745452171) (lf 11745452171)) (node (lf 13490512009) (lf 8855220874082240544808) (lf 13490512009) (lf 13490512009)) (node (lf 1049465172316979368) (lf 12349300792) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29138736029715) (lf 1080971122617221136) (lf 140751985492038) (lf 29138736029715)) (node (lf 31339638579237) (lf 6420241640352802766872) (lf 31339638579237) (lf 31339638579237)) (node (lf 16175079629) (lf 109962706092076) (lf 16175079629) (lf 16175079629)) (node (lf 17248952553) (lf 140754334302278) (lf 17248952553) (lf 17248952553))) (node (node (lf 1261038683667202056) (lf 918826693899681832) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 3825655861) (lf 7895981168451274506268) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 1080962874132299828) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 1153056753664835592) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10134560903) (lf 3375405) (lf 8560172038198548529174) (lf 10134560903)) (node (lf 100617059377319) (lf 14362894422) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 8264952079822667284510) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 747682759421771784) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093893) (lf 3195235) (lf 1153029267752779812) (lf 112710479093893)) (node (lf 12684992677) (lf 7379508356586416799760) (lf 12684992677) (lf 12684992677)) (node (lf 7181279307) (lf 100066832859176) (lf 7181279307) (lf 7181279307)) (node (lf 62129722662957) (lf 16846258284) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 6641530511650192507012) (lf 83568521404440) (lf 1153056760912593012) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 98966247473176) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 131952938975276) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679221) (lf 5460866824533992112136) (lf 7852679221) (lf 7852679221))) (node (node (lf 237595) (lf 918841537910636588) (lf 237595) (lf 237595)) (node (lf 12416622745) (lf 8855247889082935050268) (lf 12416622745) (lf 12416622745)) (node (lf 8389402717) (lf 112162400469046) (lf 8389402717) (lf 8389402717)) (node (lf 141304157569248) (lf 134149814779916) (lf 141304157569248) (lf 141304157569248))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 91268994875406) (lf 1204359)) (node (lf 34636696838159) (lf 1008913530995081268) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564843) (lf 10469670940) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 123158724870216) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605869319544422404) (lf 3506491) (lf 14497022008) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 684626313834856464) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 10603888670) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 138003205947404) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480967) (lf 3277175) (lf 1153030368606601272) (lf 10671480967)) (node (lf 131403384938639) (lf 9664364560) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480325) (lf 9298167911833444024360) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368016167084) (lf 140754334023716) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118207768879251) (lf 918841536836894748) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 123155503644696) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 1008901980485746734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 6789140484234552836104) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630618117) (lf 3408153) (lf 1108004265119367182) (lf 4630618117)) (node (lf 1400995) (lf 109964249694280) (lf 1400995) (lf 1400995)) (node (lf 1548469) (lf 756691604454309918) (lf 1548469) (lf 1548469)) (node (lf 17248821465) (lf 131955086458956) (lf 17248821465) (lf 17248821465))) (node (node (lf 7379454317793767399556) (lf 3457353) (lf 135253218738246) (lf 7379454317793767399556)) (node (lf 12416524425) (lf 6641539514444890226704) (lf 12416524425) (lf 12416524425)) (node (lf 57729259986953) (lf 7895981175048344272936) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161893) (lf 1130537656821645332) (lf 7584161893) (lf 7584161893))) (node (node (lf 9731940489) (lf 3539325) (lf 1044953873959944260) (lf 9731940489)) (node (lf 1080959579624636560) (lf 6420178589958019465240) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1679561) (lf 8855247897879028072492) (lf 1679561) (lf 1679561)) (node (lf 1657386792662171752) (lf 1130537659237564472) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7896026205551489900690) (lf 1135014319085289502) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 6420223628153316507676) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 900818887158333492) (lf 778333) (lf 778333)) (node (lf 206716105818168) (lf 972886380290555912) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 140751985082388) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 13690830883) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564831) (lf 7527055295275178770462) (lf 1564831) (lf 1564831)) (node (lf 1990891) (lf 9298240000213807661152) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888517) (lf 3490135) (lf 17181818990) (lf 24740957888517)) (node (lf 59926403964965) (lf 6715389541134645952528) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564270277) (lf 7379508369780556333096) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133265261412394) (lf 13154345028) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 46731190542357) (lf 9664225296) (lf 1099005866923688040) (lf 46731190542357)) (node (lf 64325255864357) (lf 8264916047727113371672) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 963864884029325356) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 134154915373172) (lf 1990771) (lf 1990771))) (node (node (lf 119307280507017) (lf 1080971124227833896) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638497305) (lf 94568469331996) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827027) (lf 8855401024664405458996) (lf 1827027) (lf 1827027)) (node (lf 141304224719069) (lf 972858892767887372) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 108862657576996) (lf 11208351879)) (node (lf 127005875364007) (lf 15033983072) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 8264961087021922041886) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1130511267736879112) (lf 15906709733) (lf 15906709733))) (node (node (lf 7526974222789667537028) (lf 3211625) (lf 1153051257985663012) (lf 7526974222789667537028)) (node (lf 15906218125) (lf 9297969740255699828752) (lf 15906218125) (lf 15906218125)) (node (lf 15772262603) (lf 9298059825442386935848) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429613) (lf 16846323828) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 810733704834072708) (lf 1134990677303123992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702591025301) (lf 8265042148516679974936) (lf 134702591025301) (lf 134702591025301)) (node (lf 12617996332616565440534) (lf 98967723868206) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852564533) (lf 1152999579059339272) (lf 7852564533) (lf 7852564533))) (node (node (lf 1302683) (lf 11543085091) (lf 1302683) (lf 1302683)) (node (lf 516157) (lf 819740899725983772) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 8265105215404137693238) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 8560117989505461846028) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335435) (lf 3408145) (lf 127552879132686) (lf 1335435)) (node (lf 10551960982613777399822) (lf 12080144436) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 117658213859356) (lf 1466523) (lf 1466523)) (node (lf 1826975) (lf 963882476215369804) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432581) (lf 3178821) (lf 134152767569976) (lf 84122371432581)) (node (lf 10920940896786378424328) (lf 6198808649475800924176) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12027736542807803314182) (lf 117658348077086) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 16845488142) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 3424633) (lf 1108004267937939512) (lf 1187857)) (node (lf 11745468561) (lf 123154966773776) (lf 11745468561) (lf 11745468561)) (node (lf 8707854107422429315212) (lf 138549740404776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 1130512369261789222) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615582834823) (lf 1080971123422527516) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 6346391615862070296604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 8265105211006091182126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259798) (lf 1153011673687425032) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 14496727060) (lf 9463472261)) (node (lf 55528357437477) (lf 1135017068199903304) (lf 55528357437477) (lf 55528357437477)) (node (lf 12685058221) (lf 9297915704756752678942) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 1080987063388209236) (lf 843843) (lf 843843))) (node (node (lf 13624254603) (lf 3440973) (lf 15973679214) (lf 13624254603)) (node (lf 8560118005452542083208) (lf 8855148803294062952464) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1477237857281687560) (lf 94569274638376) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7047028777) (lf 1130512368188047382) (lf 7047028777) (lf 7047028777))) (node (node (lf 82814444134824463330082835) (lf 878294295977984016) (lf 1153049061109858372) (lf 82814444134824463330082835)) (node (lf 7717969971) (lf 6641584554839210524696) (lf 7717969971) (lf 7717969971)) (node (lf 1843401) (lf 7896026213243641315372) (lf 1843401) (lf 1843401)) (node (lf 16175194349) (lf 138003206406212) (lf 16175194349) (lf 16175194349))) (node (node (lf 1253401) (lf 13087522846) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 8264898035527627112476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 918833285667848244) (lf 778323) (lf 778323)) (node (lf 1007731) (lf 1098997065461956616) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1543626759) (lf 3162407) (lf 108861718052886) (lf 1543626759)) (node (lf 1368103) (lf 123158389325908) (lf 1368103) (lf 1368103)) (node (lf 1564857) (lf 8855220868584682405918) (lf 1564857) (lf 1564857)) (node (lf 1990819) (lf 1130480481410842632) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720907) (lf 3375457) (lf 6789149506826970382372) (lf 86321394720907)) (node (lf 11068532857727317475340) (lf 8264916043329066860560) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502109321) (lf 8264952085320225423400) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 16845946950) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840614172431630340) (lf 878287699444989976) (lf 140753327816812) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 7895990173451506008088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 11543412780) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 1130533264412213352) (lf 16443662547) (lf 16443662547))) (node (node (lf 119309428007061) (lf 11274616867) (lf 119309428007061) (lf 119309428007061)) (node (lf 11511025036863824265240) (lf 7895990175650529263644) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056403) (lf 9298167918430513791028) (lf 2056403) (lf 2056403)) (node (lf 139104664527037) (lf 91268860657676) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7305658333200028598407) (lf 3375413) (lf 134151425392676) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 16107044931) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412161093) (lf 8855337962174994251806) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1044920334828765192) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3162479) (lf 9076626837863919976486) (lf 1171471)) (node (lf 34637770711055) (lf 8264961079325340647440) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 8265060171711282511912) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630434348) (lf 16846340214) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 47830433718291) (lf 878288799225069596) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702322458773) (lf 8265060162915189489688) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 8264961095818015064110) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 1153003977105915912) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478020865789331144716) (lf 918829992434565166) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1007677) (lf 7527172387765978988572) (lf 1007677) (lf 1007677)) (node (lf 15101305037) (lf 123157516910646) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 972886380558991372) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 1153055654421626892) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 1080971124630487086) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558540946620442) (lf 8265060165114212745244) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353181) (lf 8855355999663247949896) (lf 16980353181) (lf 16980353181))) (node (node (lf 22541666230281) (lf 3408183) (lf 14496874534) (lf 22541666230281)) (node (lf 57727112241189) (lf 16913031292) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 8265060166213724373022) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1130538755527983112) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 3457393) (lf 1153049059096592422) (lf 25840603766799)) (node (lf 11745452199) (lf 918813494458548240) (lf 11745452199) (lf 11745452199)) (node (lf 12249124496039062568972) (lf 1080956277062533160) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104396091621) (lf 747687708499165220) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 47830836371475) (lf 783715955829489692) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857884217955877012) (lf 10201235480) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 9298059828740921819182) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706416615604) (lf 108860778528776) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1089541) (lf 3277077) (lf 1153011674090078222) (lf 1089541)) (node (lf 999903581552459918) (lf 1135007172595253302) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9224227824150015983770) (lf 131951865233436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818524) (lf 8265105227498765598796) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 110511187435657) (lf 3342661) (lf 127556503011396) (lf 110511187435657)) (node (lf 11342766217) (lf 7526974222785304559632) (lf 11342766217) (lf 11342766217)) (node (lf 118210990497927) (lf 131951999451166) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1130537656418992142) (lf 16040911015) (lf 16040911015))) (node (node (lf 149534722326536) (lf 3219847) (lf 9003074058645175894072) (lf 149534722326536)) (node (lf 1974447) (lf 6346382606463792283672) (lf 1974447) (lf 1974447)) (node (lf 1630351) (lf 8855220876281263800364) (lf 1630351) (lf 1630351)) (node (lf 1648378493627318318) (lf 140748629696550) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 118209782145171) (lf 10940022812) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 711654508668895260) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622395033) (lf 123156980039726) (lf 123709622395033) (lf 123709622395033)) (node (lf 1112522164304265398) (lf 972878683709046792) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074117765) (lf 3522845) (lf 17181081620) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 112161125466188) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091037) (lf 7527046288075924013086) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 16912449620) (lf 1990885) (lf 1990885))) (node (node (lf 24740152582155) (lf 3424597) (lf 134155988795496) (lf 24740152582155)) (node (lf 11745468587) (lf 756683907872915472) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 783718699776720936) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 11141341222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161207443) (lf 107212048072720) (lf 1044953874094161990) (lf 14161207443)) (node (lf 16308953267) (lf 8264898033328603856920) (lf 16308953267) (lf 16308953267)) (node (lf 1974417) (lf 7527172396562072010796) (lf 1974417) (lf 1974417)) (node (lf 17248952557) (lf 140754334285892) (lf 17248952557) (lf 17248952557))) (node (node (lf 1261021641035644936) (lf 810740302842593320) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1515577) (lf 6715389547731715719196) (lf 1515577) (lf 1515577)) (node (lf 1007699) (lf 112162266251316) (lf 1007699) (lf 1007699)) (node (lf 2072701) (lf 1153051256106614792) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 17181098006) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 688195) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 2105529) (lf 7527082316872943042590) (lf 2105529) (lf 2105529)) (node (lf 7047258181) (lf 9127813128) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293082253) (lf 3514795) (lf 8707691955289546227748) (lf 95118293082253)) (node (lf 11611234445) (lf 8264925050528321617936) (lf 11611234445) (lf 11611234445)) (node (lf 128107668906121) (lf 8264961092519480180776) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722712109) (lf 15570264168) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 99516339658901) (lf 900803493190197272) (lf 1153055660595642472) (lf 99516339658901)) (node (lf 99517816152213) (lf 7379508360984463310872) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544200348022960848916) (lf 9298167914032467279916) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007157) (lf 1130538762775740532) (lf 2007157) (lf 2007157))) (node (node (lf 7969822186296669536392) (lf 819749701120606252) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416639129) (lf 7379508363183486566428) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 109963377180726) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 127552744914956) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 9076473702282449567758) (lf 1335429)) (node (lf 990895282651873420) (lf 918833290969448500) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 1008892084881096732) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 13422461000) (lf 6510338079) (lf 6510338079))) (node (node (lf 79790579942186610048679940) (lf 3178809) (lf 17181229094) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 6641512492847125954576) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 1008893184392724510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 16845471756) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671497359) (lf 3506547) (lf 9002893914660080746552) (lf 10671497359)) (node (lf 11745419407) (lf 112159850332176) (lf 11745419407) (lf 11745419407)) (node (lf 13758980237) (lf 8855401018067335692328) (lf 13758980237) (lf 13758980237)) (node (lf 139104127590573) (lf 1130537657895387172) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517546404981246148614) (lf 900827138327379996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 117657945423896) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 9298077843139431333934) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896983) (lf 135249057988616) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4630585349) (lf 3293463) (lf 1153022669206519822) (lf 4630585349)) (node (lf 352291) (lf 918844280247222339) (lf 352291) (lf 352291)) (node (lf 4094009373) (lf 6715371534432717832222) (lf 4094009373) (lf 4094009373)) (node (lf 17248821471) (lf 8855446073854818779212) (lf 17248821471) (lf 17248821471))) (node (node (lf 7379454313395251101828) (lf 3293511) (lf 127556637229126) (lf 7379454313395251101828)) (node (lf 12416524453) (lf 9297861653864642740240) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 7379472340983537303592) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 118757658886164) (lf 1908841) (lf 1908841))) (node (node (lf 9731956873) (lf 3441021) (lf 1153056756886061112) (lf 9731956873)) (node (lf 1384593) (lf 702645110390882328) (lf 1384593) (lf 1384593)) (node (lf 13624729743) (lf 810742496564248620) (lf 13624729743) (lf 13624729743)) (node (lf 1080995317913796782) (lf 118759605100600) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782145159) (lf 89620801552414) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617327796375) (lf 9297870667660967264284) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374549144) (lf 8264961099116549947444) (lf 119311374549144) (lf 119311374549144)) (node (lf 7852597305) (lf 972885280778911752) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 1044953870738718740) (lf 13221798021)) (node (lf 99517413499013) (lf 1080976073842098252) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 8855211861385427648542) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 9298239994716249522262) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 3359063) (lf 135255768875116) (lf 24740957921293)) (node (lf 15772016811) (lf 92368640737296) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 9297942731852075089960) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110232232) (lf 12349038648) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 46731190509587) (lf 1135014318145765392) (lf 1153051260267364422) (lf 46731190509587)) (node (lf 29140480991253) (lf 7379472332187444281368) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174915729) (lf 7896125292435443646508) (lf 16174915729) (lf 16174915729)) (node (lf 17248952553) (lf 127557845606504) (lf 17248952553) (lf 17248952553))) (node (node (lf 84122774184073) (lf 1008898686447255592) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772715033) (lf 8264916049926136627228) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 1135006070466052148) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 78074720927756) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 140751985098774) (lf 11208302727)) (node (lf 100616656707719) (lf 15033172003) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 8855247890182446678046) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1130494775062216712) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3309923) (lf 1062968270321975332) (lf 112711552835717)) (node (lf 11611185293) (lf 7527082309176361648144) (lf 11611185293) (lf 11611185293)) (node (lf 5167996939) (lf 900812290088566824) (lf 5167996939) (lf 5167996939)) (node (lf 68727060930637) (lf 15973179502) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 702645114753925252) (lf 1008913529116033048) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103916265447573) (lf 8264961083723387158552) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509764628) (lf 138550008840236) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329415253) (lf 76974940848136) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 253979) (lf 963864884028997667) (lf 253979) (lf 253979)) (node (lf 101716973658265) (lf 9297969746852769595420) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321693) (lf 1008906378532257846) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 135249326424076) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 101164599672846) (lf 1335431)) (node (lf 10551816850382935736334) (lf 1135006073083625524) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564827) (lf 8265105201110486532124) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 9298239987019668127816) (lf 15101321375) (lf 15101321375))) (node (node (lf 84122371432583) (lf 3522875) (lf 127555697705016) (lf 84122371432583)) (node (lf 10920724715757726105608) (lf 8264825971336519286800) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 56630687883271) (lf 8265105202209998159902) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986798631) (lf 1130531059214909452) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 3309943) (lf 1044953873154637880) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 117657408552976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758931085) (lf 123156577386536) (lf 13758931085) (lf 13758931085)) (node (lf 8855504637150434525356) (lf 828753601303609382) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87421443301511) (lf 85767544659996) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424633258023) (lf 131951596797976) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191327264458147414166) (lf 1080959575597416494) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798700558169410289718) (lf 972867688592605192) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 140751985033230) (lf 2483200005)) (node (lf 1466531) (lf 1080973869248479267) (lf 1466531) (lf 1466531)) (node (lf 1548461) (lf 7895963155152276619294) (lf 1548461) (lf 1548461)) (node (lf 1153045214564942040) (lf 138552156323916) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1006739467) (lf 3293515) (lf 17181491270) (lf 1006739467)) (node (lf 15637881001) (lf 7526983229984559317008) (lf 15637881001) (lf 15637881001)) (node (lf 57729259970569) (lf 8264916056523206393896) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 140754333892628) (lf 7584161865) (lf 7584161865))) (node (node (lf 1187981) (lf 3383707) (lf 1062968272469459012) (lf 1187981)) (node (lf 1466419) (lf 7895918115857467949080) (lf 1466419) (lf 1466419)) (node (lf 1843405) (lf 9297969755648862617644) (lf 1843405) (lf 1843405)) (node (lf 202317723713644) (lf 140754334187576) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 7896026202252887867526) (lf 10603487262) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 6641584557038233780252) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 8855337974269622157364) (lf 761939) (lf 761939)) (node (lf 206716105719864) (lf 1153030365385375752) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 9003056024455457079316) (lf 1543577607)) (node (lf 8412490009117514285188) (lf 13691543628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 783713202218582046) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 131956428636256) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932933) (lf 3359067) (lf 135256305746036) (lf 42333143932933)) (node (lf 59926403915789) (lf 7379472327789397770256) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 7527082322370501181480) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 16845930564) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 13087408144) (lf 1108013066178445416) (lf 46732801155093)) (node (lf 64325255864341) (lf 94568200896536) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 1008900880974118956) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 138005085618292) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428007063) (lf 1134999473395925027) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825639465) (lf 6715398554930970476572) (lf 3825639465) (lf 3825639465)) (node (lf 2056415) (lf 9298122882434240004148) (lf 2056415) (lf 2056415)) (node (lf 141304224719037) (lf 8559955859918876213260) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 14496858148) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 1135039055815114819) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663171) (lf 8855256897381701435422) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1130512367248523272) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046280383705464964) (lf 3309929) (lf 1153055656032239652) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 98965710602256) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 109962437656616) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 16509747227) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 810733705035423876) (lf 10200834072) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 103915996881045) (lf 9298059816646293913624) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248672278) (lf 7527091332868290822190) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852433461) (lf 9002677715489687502856) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269907) (lf 11544059948) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 8264961085922410414108) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 117659958689846) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 9002839847275296391180) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597579) (lf 3440913) (lf 129751902421006) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 13087703092) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 8855446047466539712540) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1008918473160163404) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325701) (lf 3195205) (lf 135252279214136) (lf 92919001325701)) (node (lf 11342766245) (lf 6346382602065745772560) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 8855446048566051340318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1130494775464869902) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 3449251) (lf 140751985377336) (lf 9346855575561)) (node (lf 16174669997) (lf 9298239956233342550032) (lf 16174669997) (lf 16174669997)) (node (lf 1663175) (lf 6715398563727063498796) (lf 1663175) (lf 1663175)) (node (lf 1957999) (lf 138003206160422) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879239) (lf 1134996726765027356) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104703966975552176150) (lf 6641539521041959993372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 8855401021365870575662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259766) (lf 6789149491433807593480) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 127553281785876) (lf 10000343173)) (node (lf 29140078338053) (lf 1135017065582231619) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685058205) (lf 92369580261406) (lf 12685058205) (lf 12685058205)) (node (lf 942147) (lf 1135030259721961556) (lf 942147) (lf 942147))) (node (node (lf 11476787339) (lf 3457357) (lf 16376332404) (lf 11476787339)) (node (lf 1400875) (lf 9297870661063897497616) (lf 1400875) (lf 1400875)) (node (lf 1477237857281671176) (lf 6641611585233067819048) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 108807456308923179341512744) (lf 118757658902550) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10134659219) (lf 878296495001272336) (lf 1153051260133146692) (lf 10134659219)) (node (lf 12282405043) (lf 6715371531134182948888) (lf 12282405043) (lf 12282405043)) (node (lf 1974473) (lf 8264961094718503436332) (lf 1974473) (lf 1974473)) (node (lf 16175194345) (lf 1130531062973005892) (lf 16175194345) (lf 16175194345))) (node (node (lf 13745439023113) (lf 774711505823563816) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 8855193845887406506012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 7896125296833490157620) (lf 778315) (lf 778315)) (node (lf 1007723) (lf 1108004264716713992) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 14496743446) (lf 2617368583)) (node (lf 30239724216359) (lf 131954482479188) (lf 30239724216359) (lf 30239724216359)) (node (lf 17248542905) (lf 9297942726354516951070) (lf 17248542905) (lf 17248542905)) (node (lf 8929278100447367282850) (lf 1130481580922486792) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 3408225) (lf 8560036937906308562980) (lf 95118293049483)) (node (lf 11068532865973856059404) (lf 8855211853688846254096) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 8855247895680004816936) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 1769627) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321931657363) (lf 756694357796782104) (lf 1108019663248212084) (lf 86321931657363)) (node (lf 93091568025198314593337364) (lf 8264925054926368129048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 8265105209906579554348) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 1130537662458789992) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007049) (lf 11275624488) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416639157) (lf 8264925057125391384604) (lf 12416639157) (lf 12416639157)) (node (lf 1728667) (lf 123157382692916) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131196) (lf 101164465455116) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1122313) (lf 3391797) (lf 135250937036836) (lf 1122313)) (node (lf 8486322024707295297670) (lf 16107724912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042086981) (lf 9298059819944828796958) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 1130531058946473992) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204107) (lf 3211631) (lf 1153022670817132582) (lf 17043571204107)) (node (lf 61026049777679) (lf 9297978747454954586128) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 9298077839840896450600) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824868412175078228012) (lf 2097179) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 30238650343447) (lf 756694358065217564) (lf 30238650343447) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 112160387203096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 8855256906177794457646) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461493) (lf 90169080578056) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164980977407000588) (lf 95668451049518) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 900805693018800156) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 9298239977124063477814) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 1044953870201847820) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 82472901722126) (lf 1106053)) (node (lf 846763051944411276) (lf 11677319203) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 8855355975473992138780) (lf 1564861) (lf 1564861)) (node (lf 1135030266232406172) (lf 9298077857433082495048) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 40133852274697) (lf 3424567) (lf 127554489745446) (lf 40133852274697)) (node (lf 31338833174537) (lf 5756068777307456864272) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840311429) (lf 9298077834343338311710) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 140747891343368) (lf 1892455) (lf 1892455))) (node (node (lf 25840603750411) (lf 3482023) (lf 1153051258119880742) (lf 25840603750411)) (node (lf 11745452175) (lf 8265060158517142978576) (lf 11745452175) (lf 11745452175)) (node (lf 12249124504285601153036) (lf 1134999473396285480) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091597) (lf 828752501791981604) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 30238650327047) (lf 819744752848519196) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857885867424645268) (lf 8265105198911463276568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 109962840309806) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 14496628744) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 872488965) (lf 3162391) (lf 9002758783581515202574) (lf 872488965)) (node (lf 8191210140077751713934) (lf 12215148598) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 138548935098396) (lf 4094074925) (lf 4094074925)) (node (lf 23623114846) (lf 8855401037858544992332) (lf 23623114846) (lf 23623114846))) (node (node (lf 110512261243017) (lf 3162439) (lf 135253084520516) (lf 110512261243017)) (node (lf 15637749927) (lf 702640712344371216) (lf 15637749927) (lf 15637749927)) (node (lf 15503909063) (lf 138549069316126) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 1130493676355878932) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724190736521) (lf 3375485) (lf 1153051259327840312) (lf 79724190736521)) (node (lf 1417385) (lf 6420169582758764707864) (lf 1417385) (lf 1417385)) (node (lf 1958111) (lf 9297942734051098345516) (lf 1958111) (lf 1958111)) (node (lf 16175194287) (lf 140754334040102) (lf 16175194287) (lf 16175194287))) (node (node (lf 100615985488007) (lf 10469531676) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 7895918118056491204636) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687688) (lf 9298239972726016966702) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986913385) (lf 8560117987306438590472) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13221601413) (lf 3359007) (lf 9002839851673342902292) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 112155823800387) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 774706002963824670) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 8855446079352376918102) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888523) (lf 3473749) (lf 135255500439656) (lf 24740957888523)) (node (lf 11611234443) (lf 8264898028930557345808) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 7895990182247599030312) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461608) (lf 11141079078) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7748434236364146507923) (lf 1008913528579162128) (lf 1062968272603676742) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 8855193843688383250456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174915785) (lf 900814489111822380) (lf 16174915785) (lf 16174915785)) (node (lf 17248952557) (lf 138003206422598) (lf 17248952557) (lf 17248952557))) (node (node (lf 1261038683667218452) (lf 900812295390167080) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 31339772813353) (lf 7527046286976412385308) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608356753915930) (lf 963869282075836468) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347548) (lf 1153052355618258952) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 79187223900077411688054791) (lf 3375401) (lf 7231952421693516349462) (lf 79187223900077411688054791)) (node (lf 88859811120682653817520134) (lf 1597524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750240579768) (lf 810734799982854174) (lf 140750240579768) (lf 140750240579768)) (node (lf 7047258149) (lf 16845438984) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479126669) (lf 3539297) (lf 9002839860469435924516) (lf 112710479126669)) (node (lf 15906218155) (lf 9297942718657935556624) (lf 15906218155) (lf 15906218155)) (node (lf 8560262138234951729288) (lf 8855256902879259574312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 59930564993069) (lf 16846225512) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 99516071190661) (lf 918823944382414872) (lf 1153056760107286632) (lf 99516071190661)) (node (lf 134702322573477) (lf 7896017195049270280216) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879316) (lf 123156845821996) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566579) (lf 140754334679156) (lf 8389566579) (lf 8389566579))) (node (node (lf 972878684850667656) (lf 900827139401121836) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107875993) (lf 7527082315773431414812) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321749) (lf 8265060179407863906358) (lf 6510321749) (lf 6510321749)) (node (lf 17249050849) (lf 129751768203276) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 1153003977508569102) (lf 1597573)) (node (lf 8117414155484147122316) (lf 98966985932852) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056381) (lf 1080949679992766492) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 117661166649416) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760533807327459983364) (lf 3359035) (lf 107764488110136) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 7379382255796850196496) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026930679425286276) (lf 1080950779504394270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 1130494775330652172) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671480971) (lf 3539315) (lf 1153029269094957112) (lf 10671480971)) (node (lf 16040452263) (lf 1008885487811330064) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 117659019165736) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 140748495478820) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87421443301523) (lf 918823944650850332) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508519) (lf 8855446045267516456984) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 112161863598126) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986896951) (lf 17180983304) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1409392645) (lf 3326231) (lf 1044953870336065550) (lf 1409392645)) (node (lf 1351843) (lf 918844288233209928) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 7379454321087469649950) (lf 8389107757) (lf 8389107757)) (node (lf 15101305049) (lf 9298167931624653324364) (lf 15101305049) (lf 15101305049))) (node (node (lf 7379454317793297612932) (lf 3342663) (lf 129755660517446) (lf 7379454317793297612932)) (node (lf 11342749833) (lf 85771570872336) (lf 11342749833) (lf 11342749833)) (node (lf 57729259987013) (lf 7527046293573482151976) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161895) (lf 138003206012948) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187983) (lf 3473789) (lf 972886384317087812) (lf 1187983)) (node (lf 1974441) (lf 8264843990133075312664) (lf 1974441) (lf 1974441)) (node (lf 14966907023) (lf 7896017206044386557996) (lf 14966907023) (lf 14966907023)) (node (lf 1974385) (lf 138003206307896) (lf 1974385) (lf 1974385))) (node (node (lf 6715326495144419672198) (lf 963877533244899358) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418983) (lf 86871887822876) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008925627905540248) (lf 9297978767246163886132) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 206716105818216) (lf 8707745983091911983112) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 1062968269248233492) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 1135019264605519939) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564855) (lf 9297933719155262193694) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 131955757547606) (lf 1892547) (lf 1892547))) (node (node (lf 42333143965709) (lf 3408215) (lf 17181802604) (lf 42333143965709)) (node (lf 8633859947400709554314) (lf 6420241635954756255760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 95668786282536) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992018976014504) (lf 16845832248) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 46732801122323) (lf 9663963152) (lf 1153055658313941062) (lf 46732801122323)) (node (lf 33538930286629) (lf 7527046284777389129752) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174882961) (lf 8265060173910305767468) (lf 16174882961) (lf 16174882961)) (node (lf 1974505) (lf 138004548747372) (lf 1974505) (lf 1974505))) (node (node (lf 101715094462613) (lf 1008913530189774888) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655849) (lf 8855211860285916020764) (lf 3825655849) (lf 3825655849)) (node (lf 2056413) (lf 12080283700) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 81373255860236) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355786375) (lf 3440941) (lf 91270471270436) (lf 13355786375)) (node (lf 127005875314855) (lf 15033720928) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 9297969747952281223198) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 828747552714588168) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552966797) (lf 3342691) (lf 8707908128071660404772) (lf 112711552966797)) (node (lf 15906218149) (lf 810727103401459728) (lf 15906218149) (lf 15906218149)) (node (lf 12175328511995280900106) (lf 8265042157312772997160) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930605) (lf 16846274670) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 810733705035423890) (lf 1080953530968047640) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973625493) (lf 100065759117336) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 7896017207143898185774) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 5534662808028219293704) (lf 8389566549) (lf 8389566549))) (node (node (lf 221203) (lf 1080971124496269356) (lf 221203) (lf 221203)) (node (lf 12416524441) (lf 98966515908636) (lf 12416524441) (lf 12416524441)) (node (lf 6241820749) (lf 1135007169977679926) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 17181016076) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 108861181181966) (lf 1597575)) (node (lf 10551960965571011592206) (lf 1135014320561684532) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056383) (lf 8855401011470265925660) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 131954818023496) (lf 1827031) (lf 1827031))) (node (node (lf 92919001325703) (lf 3350935) (lf 129754720993336) (lf 92919001325703)) (node (lf 10920940896786378440740) (lf 83572547584016) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12027736550504451858498) (lf 8855401012569777553438) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 140754333827084) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745353871) (lf 3342711) (lf 1062968271664152632) (lf 11745353871)) (node (lf 11745468585) (lf 8855446040869469945872) (lf 11745468585) (lf 11745468585)) (node (lf 15906480269) (lf 9298239969427482083368) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368015970476) (lf 1130504672680280102) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615985504407) (lf 107212853379100) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633159703) (lf 138548666662936) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 1135002771931168814) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805995245751) (lf 8560027915313891016712) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630683653) (lf 3473689) (lf 1153051256509267982) (lf 4630683653)) (node (lf 1351717) (lf 1080973872671359048) (lf 1351717) (lf 1351717)) (node (lf 1548445) (lf 8264898036627138740254) (lf 1548445) (lf 1548445)) (node (lf 843877) (lf 1135024762163740756) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3342667) (lf 15571026024) (lf 9597722763)) (node (lf 15637749897) (lf 711647911599128592) (lf 15637749897) (lf 15637749897)) (node (lf 1477237857281687620) (lf 8855211866882985787432) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584161833) (lf 1130494776001740822) (lf 7584161833) (lf 7584161833))) (node (node (lf 1187977) (lf 878285499884830736) (lf 140751985475652) (lf 1187977)) (node (lf 3691421747) (lf 8264852997332330070040) (lf 3691421747) (lf 3691421747)) (node (lf 1974477) (lf 98967589650476) (lf 1974477) (lf 1974477)) (node (lf 202317723713640) (lf 1130512371275055172) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 7896026205551489900678) (lf 10940039198) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 6715371533333206204444) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 9298059832039456702516) (lf 761931) (lf 761931)) (node (lf 206715971502136) (lf 1044953869933412360) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 1153051256911921172) (lf 2617319431)) (node (lf 8412526037914533249156) (lf 13690830915) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 7895990176750040891422) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 138553498501216) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3391835) (lf 17181868148) (lf 42334217805837)) (node (lf 11068316684945203691532) (lf 7527046280379342618640) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13490495625) (lf 810740297540993064) (lf 13490495625) (lf 13490495625)) (node (lf 15906726091) (lf 13288824902) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190509573) (lf 734172511369134104) (lf 140753059381352) (lf 46731190509573)) (node (lf 64324987297813) (lf 6715398552731947221016) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718215763) (lf 1080958476085788716) (lf 7718215763) (lf 7718215763)) (node (lf 111830139851395719213236274) (lf 138005219836022) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 101715094446217) (lf 1134999476013858856) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639449) (lf 7527055294175667142684) (lf 3825639449) (lf 3825639449)) (node (lf 1826971) (lf 117659824472116) (lf 1826971) (lf 1826971)) (node (lf 141304224653533) (lf 8707529812508821061644) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355901063) (lf 3408175) (lf 127554355527716) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 1135039060579942512) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728707) (lf 100066161770526) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 118757658787848) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980976582794) (lf 3359083) (lf 8560118003799113007142) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 7527091316375616405520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 918826688598081576) (lf 1925323) (lf 1925323)) (node (lf 110016824881924623630630988) (lf 16510050422) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1237015) (lf 10201096216) (lf 1237015) (lf 1237015)) (node (lf 134702859460773) (lf 109961363914776) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248573974) (lf 819750795330633774) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329300565) (lf 82472499068936) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1269899) (lf 13087637548) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 9297978754052024352796) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 8855446061760190873654) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 972885281047347212) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335443) (lf 3457297) (lf 134149948997646) (lf 1335443)) (node (lf 855771350710796430) (lf 918834390481076278) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1400987) (lf 9298167905236374257692) (lf 1400987) (lf 1400987)) (node (lf 193520556818524) (lf 1080976068271833164) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 110511187370117) (lf 3227973) (lf 17181376568) (lf 110511187370117)) (node (lf 101716168335525) (lf 6420169578360718196752) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736550504384708614) (lf 9298167906335885885470) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 1130511268139532302) (lf 15638257831) (lf 15638257831))) (node (node (lf 1224988445433233416) (lf 3506553) (lf 8707908139066776682552) (lf 1224988445433233416)) (node (lf 1433769) (lf 131951059927056) (lf 1433769) (lf 1433769)) (node (lf 1663119) (lf 783720898799976492) (lf 1663119) (lf 1663119)) (node (lf 62129856929839) (lf 1044926383417786406) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118209782161559) (lf 1134992876326379548) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 6715326497336932417564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509769) (lf 117659421818926) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805928128694) (lf 8560036922513145774088) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 11074084997) (lf 3440925) (lf 129752305074196) (lf 11074084997)) (node (lf 55528894341157) (lf 1135017070347386952) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091061) (lf 6420241643651337650206) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 15033172052) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 16510550134) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 86871082516496) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 6715398561528040243240) (lf 13490512069) (lf 13490512069)) (node (lf 128108608430249) (lf 138003206029334) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013707411) (lf 878297594512916496) (lf 1153052359644790852) (lf 12013707411)) (node (lf 12148170899) (lf 7379454317788934766616) (lf 12148170899) (lf 12148170899)) (node (lf 1646737) (lf 8855256905078282829868) (lf 1646737) (lf 1646737)) (node (lf 17248952559) (lf 1130533261996294212) (lf 17248952559) (lf 17248952559))) (node (node (lf 31337759301653) (lf 878296496611885096) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 92369446043676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007711) (lf 8265060178308352278580) (lf 1007711) (lf 1007711)) (node (lf 2072827) (lf 140751984984072) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764852231) (lf 3227943) (lf 127553416003606) (lf 4764852231)) (node (lf 30239724199943) (lf 138549404860500) (lf 30239724199943) (lf 30239724199943)) (node (lf 2105535) (lf 95668115193886) (lf 2105535) (lf 2105535)) (node (lf 1876069) (lf 1130484879457419272) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093899) (lf 3440993) (lf 1153012775078117412) (lf 112710479093899)) (node (lf 90673421238057828838834188) (lf 9297933711458680799248) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143177) (lf 9297969753449839362088) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 1769595) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190675) (lf 878294296514854936) (lf 140753864687732) (lf 99516071190675)) (node (lf 93091568025198314593222676) (lf 8855220865286147522584) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089988771729391762) (lf 8855401020266358947884) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 140754334580840) (lf 16577880275) (lf 16577880275))) (node (node (lf 828746454143238280) (lf 13087604776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974313) (lf 8855220867485170778140) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 9298239976024551850036) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345000124) (lf 107761535320076) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13745036271623) (lf 3424565) (lf 17181212708) (lf 13745036271623)) (node (lf 1384489) (lf 16912449571) (lf 1384489) (lf 1384489)) (node (lf 46734412128261) (lf 109961766567966) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 1130533257969762312) (lf 15906676901) (lf 15906676901))) (node (node (lf 25839664226315) (lf 3285391) (lf 1153029267886997542) (lf 25839664226315)) (node (lf 11142112669538808283150) (lf 100065222246416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551661581) (lf 112161460944936) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623227781164) (lf 2097307) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 47830836387863) (lf 878294296783290396) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 963853888913047576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 9297978763947629002798) (lf 122610110881991) (lf 122610110881991)) (node (lf 138554908754148) (lf 91268592222216) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10478164998020038606868) (lf 963865983540641827) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 109961632350236) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 131953610063926) (lf 15101304989) (lf 15101304989)) (node (lf 3416479) (lf 1062968268711362572) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p34275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x229e11580570d2b1a5445352918daa1c52947c4c30d894a36234802d090540be0e7902ea50311c4940528ba43a1c42944c83d10914a1e1668424a44b489444e528180964a02942c69f054e1d34363528384561a5c133528189b2123a93fc3890ade1e8293ec897115e457293dc1dd056602c2178c2f105ca109293cd1d5115149de46c8862a4eb1a8448292738ca61cb2938c5810afa178a937c713243b194c3bf459b88e6131490e45998b32174c2cd521f8d02487a8c5c471231548f60218019017248f4212526d8126204646c881087831a9c03784aa877f0efc20883c0922300ec09387a2911b08a4446485f90be205e4888816a4d7196432692698b0a12aa933c00b000e06ba932c007036121861158139037e0e34133818d10c220ae47f882a89cb0ae41c3c4e501610e0e1c384090705498e30b84a10b25474e03c91d2a4c300ec054801101e906de84981c3207506ce0db80130365497e92f926120ee0a3484a526185220a4c838525f9f123e041478f7c8f1308bc02282508f071e2432287828e37006406f91948e2f1c6c3218716a4bb1ee42fa80d10b6e1bd416e925b925e21c64838870a4b31a1412c5257816e03c292ac7590f01494e0878022a4a311541dc524f827a06c2926c6412497190c396524981a23012121c22900620b541215247827a05c2922c0b70231490e30b85e28f4702dc07a479f8f3e19343d151a783e6469c2f1427d8d5209f2111c61b0445225620288991129221e48e888688b31e4c5b7422588b20892920c79d0f360edc2ca523f87561652106c1f1041948f61b1816aa47708cc1638022a447016491148a7871e099a3f7c80b0fde229c24d5239802a19728aec697093711ac24d448988e2122288dd15d0f5a446a91bc46b00ca127291ac33d084948ce3d49114a463012c0b6522f84621a9432e522da30e202a915c1450afa157a914c0692411489e9138af30ede2bba913c7710eea2c42429c853244b2494406522388d6126c0489221914e248c4054f338f4e3bca759cf3306a23aca462c91d118945fe3dc917ea43f11c426d921d8082123a90dc65d0f821d7c2f152198096123a90bc6990d8d246e46e86229003200448d52158bd61f1a240c4690901125e2358496a427248c45352118452090a3e4c7b90f91483e03580aa8f8f1ee43e3520b8f82482a906c2e70849482e3ad85e2911b0d4433380350489216e42d89231119482616280bd023103e609e816c81ef03dc00480f8a31b115c8c6520783da112c0be82188b6f10bc37a87cc8a1307cc11145058a0a16dc28452058bce187a901c5f50dda45fa900c5750fc3234442541758c021f820b7c7bf0fbe1f843ac867b0cb902ce0b7800b02e902c60598007016147fe03580b0a3fb012c24547f3901a1fc600287f30fe1143605d850d01e9420e46f8835923a20d282dc6770911401e02a805700b2014c0289007202e416c841830d046247e485691fd0d5242cc3d5909105460e9c13a51fda3f242b411891fd04fa42441db87ab216547ce3338242a00f015402991f30a4a401a8f9c05700a601448f986ab23c2149480c51fd846247f28f0c47323c147f615183a704f547ee2c184aaa3f308c434f82a704f10c4605e8311023147de1a28424a3eb0cf41dd5033809605c2817c13d036940ae819902f0f5640aa8f9c525202547c628885e2a3df11c42488533091d23ee49188fa8a431474290858b0bc547b6342804d0919228e46c88a2a3d724944294321864215428f0c585098e12aa42cc13f08491ff63fe8858817f07dc05f484f86160c142124807909e189440388e6908f478442351e98d5209ea8f3c23104f947960a181aea3c704f40d751738bfe45ca8f0c93511b5477e4698624844b186c0f981170449473e0f891cea3bb08c4355827ca39b07c48e651db82b62284412c8ff104923e648888f8a3b317f42ff8c089103201c44051d78f7e1f828eac9251139474e355827a919b24d446651d1907a2372436c92b10d9234e8bd88dc91a32004468488991a6239444451c583e247128e7c603239b10dc10651cb8c02146a8bac60322e9472643f891d107d471630291c4a38f227449288f2a38b111410651c38ee210ac3e551c190fe247449651bf8d361b128dec6410f391b3e85b87ad21251b3636686410d9d46ee1ea823920e124a64028930920b1a843ce47ff92521bbc3ff89030e71200e4018904a33b10b48ce51a9885246a28dcc419062946de075820ca36b08cc11a8424a3671ea484951b18f7e110c38787e2a35f1adc39b518f8f72463a8d6c7a7216d46ae142907ca3531ee42fc87710f9520f6495883ca34f0514111487d925621f28d2c47508ee178a8d1c5550acd46862aa8574a2fb45f439c519f8dde0b728cec5f90dde1f328cdc33d058a10ec212519983d617e40ff5197887a05941055195841a082421e8170a3270cdc1cd519187ce079a8c7c5f90f9546360f981970445462e340848ea31321448c3c92310b523a63f788e90c7d21e6483887890eb24d443a5185827a008a8c1c1f30449460612582baa2ff1cd43e6917d920645ee4958928a2f324d4423517787fe0b728bac1f101de45ce220820c900b2014421517183d60334100916f824245b641e892b103518a63298643088a181410587e302ca1e12105c1f10415189e31485b30c4d) (ReplayFast.packedGroup 6 0x952996c193028d229633c82548ffb22943fe8244a6570904978d2f110a1466e94b827904ae466c12a53298d0a095a993c74f0d914c9602084d701594c8e3428254a6430104245531f85da095298ec06b03a202a298dc03f04a14c668f583cb04894c5e03682a501514c5630b8592a62747ac12253118c361422987c04109ba02b2986c165087a4c2e301820aa613145424548b58d1a0a2c1324885910a0e6a189c3130d4a479a450c8b511410ba617493078db24bea982c62310462372981c33d06f94c063548278a5ff0b3432e5279a4f24a8297ec64b0e214bee05c82cea5f3114c8ce52f78c064b4239ec73d242d4bd617c833287470e8c0da52ab80c24aaa979c46520fd4bc6909915ca5df19b424152e1830212723fac7f502154b4e020867709194b4621b820aa57f115c10f52b78d364ae240bc60304111fd640b87f4a53349e424e525d854a01b48db474d8e9a1b32920c06f22e148f633b92aca46713d405f4c61879e0f5463042218c36088290cc6650d79480e93b9282a3e7036c01151c38c2a460a8dbc30f0d4a09e2412c8250009467e0d881b508ae467630d9182a32b1aac25551718d3a12aa3edc67b0fb524d68d292d2925711c490c492383ee48f248ec6a9248109ee151827a8e4b017439249138f72480a487c1f1232924362169170920f1a8496848ff885e4972314c7c30c5123de217919e8d9f1b3c85e48ef80d24b82476c699257d2396339929891c7019495b48d98f4e48ca46bc22923e516de3dc85b683ff07ac0ff421583da085210dc1ed0435235630191b68f9f1ee43e742478452091a120c229048109161148244840307ac100420383d6080a0fdc1eb03f507f60f581fc890b11a4242421d83da087210cc1ed0431085e0f6821684d308ac13442638456098a24ec46b09390996115826491931ee48ce48998f72470a3e5c7b90f95127e235849e8f9b1ee43e640679132019a445c8991115211644c88449073226441c48219132208245fc8e511c522f647288c8912f239445f47fb912e1fea409c8971025202646c88088ff323643fc48ad91b222b2416c8d9105922e648388bc9167241c4594869920e21a240fc907103d21fe48e887e904724ac41147f792561fda09dc92b027522de49588b88da724d436945c7926a171a441c935110522d647f89128fdb248c3f64757921e1d5a449c90d0ead1b4e47b86d28c7f23bc31f489191da18fa2e3c8d50b8d208e46b85c689df22dc2774809916a13ba202c89308091fde44884048277208c09d40679012019a002c7f700091fd63fa80048fdb1fb400247f98ff200123fdc7fb000949be3e8867b24dd4bb63298712a543017c950526b80ee49aa272c1dd09c94a0e0329282878311cc1e05259845e4962121c66b048548ae23b922aa2bb01948ae41758f7e05d2446c28f111947f623891fca0b711c482d51e180ee4782188c073062145ce0f89172a3b317ec8ec414783ea051a167c233059d09e6118827884ef08c413b420783e2081a104c1f10411083e0f8820e84b308bc12c4257845e095a129c22f04a50956117825484eb08c413a448b88e2122a248c47109211b763e186dc8fbf1efc3ef47dd8f7e1f72255c47309550d1e11a83468abf11dc2af4251845e0942110c1f30441089e0f98226843f07cc10f47e38f7e1f8a8c7c431231d1236238848c876f01d41db52c78d4e4b1a94fc233253d4a9e03992a6a3bb01e48ee51ed88e247b28d8c60123614bae20c841307754ba6011864f04f14b9e0c78022a3ff074415991fea5cb0da421252e380da08c4152830d04f14b86159812d01514b7e096927a82d705ac00c80f0899f133c23985830781466e22a919a9087210c20288e51125219644b8864a5570a2495552dd8b96164a8f4c3a10849245e350879a905f245c41743b784620edc8f452db8bb2167296cc23107521aa413b427b846209ec13c83a1109d1c6e301871aa5af158c96ac8dd118724ac46152d3a416178c0a2855ea5a349cc3cd52cf84560bf4132448388d2120a133c22b04cd4aae115868d25554a7e36c929ea59b10fc21247ef8d161fba965c11d012109f603a8231076e09f2964c68b0935474e11891d2a547044401151d3874e474a057c1d7015d163e2c792a2899b01dc266452f8a5e178a963c47300ee1644255486180c2218295fc2b725891c96115869305fa1b4413392bf0e494b1639e86c8a58713c493852c183b202be01e80aea57f219444b8900a50319dc940448f88e2011c247488f926a223c20252bd837616b2947c69d251d4aee077816ca5731d643cd48ab91564a8224cc46b09314ade1c69282a56b0764959c03d015549f6032927d25054ac611891d2a55f0734057527da4fa2192956c471091d22ae085881711554a4e33a89258d361b1a44ec89d124a019494948279246209a955c38d04cd4aa617c8722a4d30db41b184248d2b08ac34a46f98da21be2111c2232489133634e8473099a49a2953c30d23f149de93b88aca54b006400580f0a51f19dc94752a38b12178a8fdc4730d3613348fd52a18d22126a94fc30705ce02f4167529d833e079a94dc75d08494a66153920d8e861b1a1dac3af076a1092261c4c30d91245e44b891691d72494475863e8fb71c4438a87db24194a5e118827aa44b4894047529586e61e12949c8a922b9)) (q (ReplayFast.packedGroup 6 0x538e0fa81f7046201e401154e19d8a0a2c77154df8cc20a2c35e54dd8bf210c43e65221896a3ce2412c0792441056e412815aa97f0e5c68e4ad5a97e3b42551cb011546035c56a54db8d3e1b1a76bced109623b5aa6cd2ef1d59535e26f8550a9ab07dc0f9853f023152a602494a8a98b19f4a6254d381ae2b3aa67c67d299d534626994c4a99f144c39d54cd80b21272a65c1f503e201240b654c98daa48baa63c1f503e205b2a62c5130911530e9418863115a127a803d0070485530602a81bd011952fe76b84af1dc5401e42b8811200d52f630682e0a9771a7c13c54b98b060ef2a5bc4730a61085e0bf8216a3371aac03c919aa96b0dc412954b381ae0802a58c5ed27a152be8e2804328dd52b60d181a9004552ae2d88598a9530deca3d54a78ef61df432e54a58f1e1da43d954a3810a0492a50c4570c3206ac284549f8c9a19043c2549d88ae065c10f41998c320664284549b88ae069c10f54998e0e146aa4bc5ed290952562f694852927474431254918c4e0484a47c82111cd52360448124a9171a0429792ad291303ac10742e1900e086a16dc2e107ee0b6aa43c0fb0a614b6e30b92db0a61521621680cd04014a46278851a8e771cec948548384da0efaa40c4450fbd51fe2fa93ab284550863029420a8df1814a37547d82ca0e0a8e0d1c106bd51ee3418258a8e31814a3854798c2e12a42985449887a51222dbc5e923be16daa3bc19d03cd51d68bd93c8a8e717fc8cb547182ca51be222820aa8db11148e2851702e950be3b8842f0dde1f24496892f10fe21c4a17546b910621eaa21c5fd288551a63548276a8cf17ac44c4e0b8ee2382a47fc2bf11fd051e2ae8146a8cb1144199546384720f5435b846521c55186a128d86a8bf00f4056545d88721f9c9cc545b8872475aa2cc43307d6119aa2bc07304e9515615f86f101ae0b72a29c76f0aaa5066a0c892ca8a3506c3db544f884e08e41ea835ea89b13e405f544b846e030416b544982ca081aa23c67f04a94fae0a493eaa88b1f9c3ef91d7270319ec9c08714a8871f9c8eb5441a6b214c2939c64d24e550fe2fa87cca87b1d849c4543b8866119aa16c0c1285950e6447886b05b150de06085e5041950d633f8252a867097417f54318a0e16f430f542f84720b641adc40306b550b60a482068e6710dc2334301857e249c497887510e2200c18082d9050a1ccaa15c873100a080aa14c253284f1a0c33f87e281cf039c8e75425857e0b72a11c6f50bea1f3aa10c44523ad507e2fa85b6a83b05242b2541b91022482a0cc8c50acd505e1389250a82b1fe4448541392664f22a08c3b90776067c483491f917e247aa07c67d2559503619b877927f94ede2f887b3276e1f2aa05c5fd0fbd4ece9d98500a8131adc3da54078bfe45cc105804301ba05740115405866e4ff621593fca807221c42554018d4a09da9d4c441275122f62b388bd123d4ffe42288caa75317fc9d453fd86ba21fc49687caa7f71adc39c53f987de025c0f353f7a2fa1f1a9fad1c50c0a0bcc8eb53f382ca0e029f8c24906fd4fbe43f835ea7db03948e253eb8eca0e029f4c6110b4218d2705c7751c154f9e2d093e5895206742cc53e38c2618d29f0c3d50eea1adc89053df8ede1dc46d953dda31e1dbc5b853db8be222629ecc3730f054f5e30a918ca7ab496c16c53d3a4161e129e8c15103fd4f3e8bd8898a79b17c43b787caa79716f428353c98ede463a9e3c6f518454f164628562a78717fc96853c183020e6a9dfd3b50a054ef621385ef01ae4eee0ac8202a7731a7c13b53b7900224b29dac8b910814ece44b8930a7631a0c12953af925a4eb640087b6a75724bc45c8506a753039410653a7907a20ca9d2c04904a14e8e62680d717554e8633c8252a73f17fc8e6539d84a60944320800704f14e6e2ff820ca733113c1f28466a72f0344082939584364e4e0909391903e21329c7c45523d20c529c6c1cd249d490601f825489a3134492044c38cee130a9c5c04302e607c410285e2a30b01c48c252cd8d2e0992460c7850efe0cf4966456b8b8e23042b55389827e0d1a189c07306254e1e30c8508a00f401c049538586de02ca977c56125dd4e0e08d9222a703194c3c2537f911e21ac16e537d8cee24aa9bdc04504a94de622f8424911322242ba53778c32460a9bac00704ad1d763ae8346a3371a14026919aa6e701d41d39296a6e30124341837b04ad4dbe4678570a6db011c245536b8d0a01342485369859e10929b3c02d01254d9632986430f094d0e1869342a597009c02992caa6c7134c95653618b0a13048ca535f8d0a0134956535d8a1614449ac535b8a3a4d662bf85790bc54c260239308a6af0bf445a53558a52178a247c67709aa123a297c04b231514b6296852ea6a70dbc12b534d86a64d329a8c6750d894d3e3388480a69b19bc122534b8e9e135436453498e9e1b329a3c4f30db94d1619e83bca68704bc1995341827a142299fc69304c94cf603c827aa677137c366410b816a0bf40855339a66e09ec320825704aa0d84171884f084a0e9413a533785d60dac12852218d5609e240ac2e30849023e013811d00a64a84910808e81b31fb440a80d8967b074c907485b871a2cf21edc85b07b5471e24091c70d794cd601b835104890186030838d04cd4cce3418256a66317242cb532f8c82) (ReplayFast.packedGroup 6 0xf84a7d55a5831e044aaa6c4f10a3614cc9af54ff859a55322dfc5ef29fd0e4e8bc8105072616fc10d55a385ba1b7c37881751c615686125837cab3f092c1c1559d8dbe1f4416c823706fd566e21d82f70fa20e0aaccc16706f91c1e3838174ab2f344c12e8da2ab2b097414c55939992041461b559183aa1422ac7c2cb084956360ce84a50b31562e29b8e30ab13172c2ec851aab0f08d4aa5558581f6087aac1c5e5232d56063e182c908490e4e0f6917910ea0e4c447557f820a3282973c19525cd55f63b28382aab301a40564da1aab23682aa4c0ef2a91494e21d842506fa093491d41138226494aabdc0890d760a6aabcc44d04354a8e08a92a2aaef17e4218956903fd55d62d181e6aae709340b38382a76f1dbc9db548982d25222ab8c3cd2ad555be11b837caa6704142269532aadb4054a2b9080aad7097484055699252463aab3c8711081559692280070f45558e03a8278aac31dfc1c0555f82c205a4011555d8d061dfaaadc17703c955660828c9ca577010c95d55578832102c20f92feaaab1064205837ea96f11d4a5b555386fe0e04aa8c04904a9553e3778d4eaa9b13dc36e554b867e008a1c9c2ff07260852aa4c603041d13d60b0802289e713cc27a82ceaa8b082caa2820ca5ff46d497f8424aa8f01144525545808603d2809c20d0416010c3d14f71a022406c14882851ee254e4809554383120852aa0cc0d29c23872a9fc6450c821e821c2d51f0709205621d8361102954f600c81b4aa77180c28b820caa7301b413a5537817a0b3aa9ac3610849547637a951caa67183c10d553181f6460aa97c10502fa0852a96c45708494c7e022931eaa570624a94c60f043145f6376917d287f1bb4a1f55278d6e4322a92c5f92909548e46485f912525212a90c6ef219d547e20c82f6aa3b034416e551b887a082a9cbc0d129454ce62269396853f0a7c99c54df8d1a537a803c031200d54662f38566a67b1aac99e48ab80be22aa38dc0090e35522e340948aa9d7182c8d052118cde4842a60c05929d5085e3078216a93300a4a60542f8c0252629fac3d5285d4fce21e93f2a7e3110c9fa53d188524f429abc43b27e14d2e33b934a9127015c9ab43a382860e8a369c7bd0da51d5e3dd889283df1eec3ab413b83de04ea277c46d09dd20262368808aa0310b4a5954b588625402792c1351e49474e34191d2a69f00e49a752cd80ca4b32977c6832969130e34e84c2806f00dc977538d80d64e32a11c42f28454cde1569336a6c301dc9b0551788a6470a88dd11b0f4e1eac88c48d583e2235217ac67f05e91d761b4875ca66b1a0499a54e388e6538a991c04d2645510e21c9442a9031814a4052d389ba4b4a8cac0792329496602692588333114c0cc435b86b60b5aa59c5f7296554562f684290c464744a585513841a52bc07a53eb886217e441e917b03fe4fac8c755118be2054c21881feaa1f09ac928548b8912180ca45550d8be65212a70c5f729c1162635385890955501e220940681cb0394a24550b8c163a4e2f686229d233a4c74885e2a57f06ac95f5201a40208629c8c21b2722048a0adc0b5005e056aa84c60f02fe0862a83c61b2a0b04348c15503832e115c1dc55018bf20802a7fc1211032206c8bc88b72796086aa7cc603041953de3878174a9c3033c10054d98bd218921c5c38b05fd534603682a50159531e01f82af29e10bd602282f504b10e7e27891f0873b0e7c1fe839c8ebb04fc3ae48b580ae22d299ac04b09214a2e01c8671090549b62c1879ea47319ec94552258c661faa910ce8b023a3a62908c3570489483633e94d0a3a70ab4a5a4f53856a1b327a6c07103713ce65fd80cd1a893c7e0fa81f71392271c01147fd8ce200e497783570ff93c5601c934f09f64a2a787c0390ce2484275ec01724713ab629987109cef39dc0e1926d10ad39de3389334951b39dc5468153154139de0ac8155150d39be42888270319146633e80470a321242735c665090112fe25f940e9cd3477c3e648e59dd239ac78a8e6f1cee3c3c7378e7711ca11947344e7784fe19cc17787431cee192c38a8ea38a661b3273bc673241939be13f94f89cd73ba478388e51cd6538473b4e6b9dd239bc33f827f05de39aca5a8f0729e201340248025008a239478f8f051cee3af475180531e9a3ce47488ead1ea6488408e81bd244a5362737ce6f1e293c160398f049e5b01cca7b4e6f9e0e39bc7a64f2585e6145c07b4f1f83ea175c2ee81f300ea0edc1d391d30b2606e2782c12f29ed39be1488ec09cd723947838e631e9a0a4c7964e699e0a39a473582811cdd3c3e78782831e493c2e02594c69cf73c2ca7f8e7a9e2b23947314f0791ca398c3a48f0708ca3bfa783c27f26763b8e76582931dc53c16783828d050e3c12783cf1505063c1a785d5011e3e0a0c785550185160a4478254ff9cd60a1473454fd8cfa1222a7dc19f03c553de0fb81f3061a0462a7ac1cd01512396a7d94f51d8a1a7c47254f5a9ea3b2c13f828129ed53eea7a827f1d963b8c14794f6a9eb53d40ee8edca9f319cc34f920ca9ef3b0401f94f0a9eb04dc13f80b109c23b72a79cec5050a3b8aa78c2ef288d1b2633c874f05621b22476c8ed0a6153be429888c95a32b4406b8aeca9db462490854eb8962126aa74c04301e1539e3a782b526755396099803b0159))) (q (q (ReplayFast.packedGroup 6 0x4202443c32f110d2e4621793cc910f57e421e84671b4a0414afc843d1216579caf582bf2b164fcc5c98411089e0dfcb198b91046e2124426884b085e21b443c88872c720b5cad9963b8182473ab1cc0d10dea0b6a9f9d3f308225162b1bc5f10f8d58d62b185c30a0113ce2798424ab6733ecad98de6ac6754bc6fd55b382fa09741e695b2ab17093c6d287651ace395c15f94232b1556fe12e8c72ab2f0414af383931a2a2064042811e9723327c5c895972b7d58c615f9422ac5f4c1c212562d820a16faaa0c42d019a0afcaa0959faace0b72a0ac1672b3d097e130825f282906be03881aeac570f6404281caac531ee472b562788661f94233562588a6460ab11c6b50e71504e0a99412ac430f640e45423885e508c92d951cabf71a9c3ce55f9849e57ec2298d67233a57e4610561f889237eab00c61b2319467607d919cabf757ac6d28ca118420414afcce3f0be62432af9c2831a290e4e1c98dfaaa8310b4a869540abe31e4c2aa81890ae91fce3f98092aad355a4a9255eb849e359aaf4d56705ad0e2e424884d0fee21e41c555e7889a32827cfcd65019a307a7cecc21019a359a7c8cf9d1f220a3c7cf55d1abc63e04840828b212957360e58b5cab970dcca375487916e207c283812109d2521aae2c5070b86159aae1c7930aaa48063079200a2db45b409255b1a74e072aa08c5f32821566e9588530aaff065411055738c0a471417987e2a823054c0ff5317850a42026d0c19b282d093e19383191a2a093c1ee8da108b60cac2329411262e515c13a94db00ea369410f957305de55fc7b85573849e0f7498b94571b421194a0091dd2ae54c5e127845b2be548860a991a2849f0c641274f6f87a23392127c24f1a29242e2298466849f242c6d087bf0876046c12781f308a63dbc9109317067a574421295e721020b8caf58f80a62f3c147c080851725488698895b100d61064b0280a9049a00f4acd4f6fab86093a782c3cf07b22db2127c32b121636843df843b0236571422f8f6f067a093c98b95fb24be0b8c17684251e0a4884731424f867a10ec08d83bb2c2256c41278ecb2b963e04178811d1fb9093eaf2824f2bc53dbeaf4825b04ee51a4a2b82752a721a7c03a8f6eab8b10ec2338da112160cac208844f2be24774a0094572a72580492f82ef2ae7580ca2d556d8d4a1cb2485cda10876046c485845308ce0cac68a956d1bf60cf4ae89502aadb369472a95732ada560635b83cf212955ce3df843b03e646d4323877d2ae555b612e92852b89504621d877d0e1a1f72485c32b2ada587c22f8dfb1a2a242c6505253ab021cb2485c33d1b421efc21d811b1b4a29cc72a81050d6e494cafd890b2b9a406a929c33d2c2250440cd81912bf2494aafdd5fb2509587eab6843b273237eab00c69f2c0155b6ab68ca0ac3b1044233556d871234546d2810504ba0f3cab6561b802209d2aefc69b2bbe1e72b0cc0cf03f957067c795c120c9585e21894e0ac2710c48cc4da19b42116c6d0844f1bf60c9c68a845f2c25585612e908cac270f3c84f438fa11a0e3c84f4da186323682b08c33d0771583e30d960d8a1201c48c1560b887605a40748206ac1302a4b02803d040d581e0f98223043d581601d80a8ac0717242e68530ac031b1cafdc43b2bf557fe2788530924b01ac0d7424f849e2492806c03b0155402e08281892019368680595ff05460cac1ee846504ee09d4a2b869f00ea087c81190c91a2a1adc6d055b5ab6a3e8aaffc3271a2a57cc80548ef80d2046400488eeabe7119477f846506564234781881520fe0a1414190c92be63e3aafdc24f0cea0dfa789cf351ebe0a3c7894ee39dc6398aae8c33d2bf65742afec6a900e609e2afdc1f3067a10ec0cb81a72b6247e492f82e3084a399c76782931dcd3dbe7b78b5d1af602141e68f809edf37ecabf8f6f2ada0e4481055f983ee3b14776811905fa3a62af8c11b2be235ec6398b6d020a02141ec90151f0257d603495f5015157c608d83cf2be2420412e8b5d010a05f47c0905900d64794ad85413886246644229412abef01a405695f580120462af9c4e30d9957c6aec8c58abd337ec08d95e916ba316404283cd02fa41647c095efa4ce01ac05455e9abd242041e68b92abdb157c2f155eb850641c2af4c25d1bf5579eaf282e3084a399c1438ec8abcb5794146828720dd57967bf82811ef9578eaf18289050e3e22af1d08705263dfaaf0d0b921761cc485b55df8c8a1b1aab9d5732b4957761b28424abb714cc67d500b865610ec804c7eb08cd3dbe7b790090526402aaecc25d2b8956c621d806b2b6202a2aebc33d032e5744a8155d5a1fa3e8c14690deab4b186c28495a52305574e147906eaba30ef4354827900e6087a98bc43b262e56c612695b0ab9f09741e68f9c92173cb474c48219042242aae6c3110849494e21d842524a6059c91d55cb9d96405421295c980e24822ae3c00b036957161e79080ab87114c21d8466ab83499c98e55bf909a041443c82feab7b021c0e555bb80ea4b6aadcc00704e956de042808719dd56d67cd82851f8556ce17f8403073156c601e837c96e702140448b7297232e446d18c9f2a5e37e2ad7c33f027a0df2acbd5971bf11bfe438884c8df7044c8c146398dfe18e437d55ad8c2e4652ad5c28f1fc956a62f086dcaa3f10eca8f837cab4f) (ReplayFast.packedGroup 6 0x500c7658467064a093c08d87d30fa2395484b8b7328de0da421282cb0612544c84c87311d4642525b9c24f2586359ca018e550de2046cb238b731f014b0e6fd824f1bee0fac08f831f258651c498e95979f3a3f7298ec3cf1a294a463df95990a6613c4003816725224c940f481df24e2169a961cdf728e210fc08f824f02360fac18f92c303ee106cb2f52c39bee047c22883eb087e0c7c08d9471049e03dc30087bf2b1e0cfcacb931d000e059c01d81e903be4b0c0dc55978236093c08f8df70f7e10fca38845107d60c7cac78341236a03dc300965b2b361f8c3859596ab37093c08d965b1bee047c3be9596a63b046c6fb9471049e10fc07b8601263a046c127811f1bee1efc21f947108a20fac18f958f067e10641b480f10022495c05d80f72b3614cc30b80ad0b4e06e40f0558fab1e597aae3d65d2b8e03d2b35c53109421542b34c6d70a612cde59b8085186d599e003816c939f10fc63987e292db25b41ec89ceaccb03e4adf5663887e003ca539661870201241bf565fa9d24deab2ec011000e03d2b2dc01d001e03c2accc4f10a664ab48e5438b871603c40fb84248497092cacc5659807653426fbc11f044a37dab25c43d2c95595e0e69655ab7e00fc1be4df79bee395ab27c6f1212d592e0b2937b289137de2198df707ba047c22a964aab8316c48604df7ac9e0f1412783e92ca6570469e8df719ca37b421795b78d6e56dc9e655c1ac9e0fac1f496530fd6328468a811b172605f404295c0aca70c9408f5651823603dc4778fdcac9f047cb26c43308a2592eaf98466ab37566c18a5649862a4ac4aff56458e2e433aaf9c3250fd5576e1448fa2ab6f1dbc9d74e2d8dea38b25bdc6790cea0e0a5b9cb732b6e0214aed4b73968a2dec2998b72ab9b20d44254f6f8dde3dba445c88b1241572e35487a0a89b0b2ca2647c9885e1bbc47b925b0f91500e7828ce507a22d121ccd403073156fe1be95b304a9568633f8712a50f1f0c94355978e521cac32e55938c961c4a1c5c419059603c402195a0823f0e2c1ee811eaa83180498ec5170fc5348e7c48f7f050a3df2664c4f92a89047e1c58465023d2f766fd8d1504ba369208fc38b07d20fac691843f049e0f1408d93a717ba565c08f96452b9a033419987072a821b7c3ee83731f9e2e4c0a980851a05047eacb811b08b60ccc383811f11df33245e680cf1a9d047e1e28bdd02363db44778b93262205dc035931d001606d430c918301f6047c40e8835039123bea9c8fdb023623bc7e681052b7e564aacbc11b01ee1c1c19953a7ab965202691c433274e093c1c5811b07d60fa46918453278257cc2e4960d04ea565cb2280cd01a21194199908d2b9a1d3c30190c9051633eaacbc24f07160fac1f49596abe74f0410695972c8a0334ae6cb2f010a2eeaacbc11b08ca0ccc7c7853d01614f062328fee9a47093c6918d6701a238c48e78f9ca74f030469195cd0b924f04127838b02360fa422993a72c1a460c13a846506663e3c84695970c061e8c02295f320fd591eb02803b002203c2ae6c0c11a4607cc1c584532b9a546c0b4816108ca3c0c8da85beab9b093c1c583e902365734199564596a6021465a563396da021467255cd849e565e08d853701ed4e9e988924980d65812691c24f07160fac1f48da51ace2e4c15f8e57085e565a664c0cd24912f765ee8d2316ba33246c9808502a654349d395cca913180c21e9488abf330845c981531c7d57ae3ac91bd0efd4f061f5838a94df1e4c9e0471b8aba178a37dc43d02d256821c5c38b2bf257ac30287bf087a07c4229946f295e46d40b085bf8c36469437d438b994257ac1c587e51b4a093c6b396452bf251bc0b08149295e18148cb95e717261efc21e81f1023604145378a731c7e16fc718871b004658cc19e844f084a0ccc167826d0ca6192c1dd9611035a1e6ab19cdfb2c660f440be8831038d5916af5838b0fca3952b21c6172bfd590612d83b88b7f1bc42df5633abce45e4b198ca0ac7f212cb1ec835038d13d621e81f10c064c3446a871b09e916fe06885be89eb13d4a8d56398eca05248d1413b867204ea9bdd5b326f60df2af5c38b2bd61faa1cac39505fd565eacb8ca0abd71d441c555b386fa1a0c1c0552d8a7a16c2983c8b71186140c2e185629edf10bc16e87cfa4b61f3a3a1c33d2a590e2eafc843d121632841278da50e860e2cafc94810ef6508433d8605232e1efc21e890b03e2046c7b791b5066656cc19e88c1260e1b64167820f0022007432e826f2c220eec3cc924eab67579c5c981052c6637ec426884b02fa0f4440f8835038e05241078f71818204827b7cb93020a046c2278dfb02fa0f448e2901520b201c49224743abf210f44858da5071618148cb824f0e0e119c650844f2842520408d810517260cbc3a1946f238a52a4ab28f711ede4052ac5c14928dd221e1bf8425046e0af416c438babf210f44858ca1110e093cafc843d1ace36942338e571216579c2279633020a0afc0f681bb02361ee42178dfb02fa0e2c80a905900e249148f18206910f2e4c08d824f110e0cccafc843d121605949cc930d28925164208837d04960abc07a81df03d2004400c81b92aa7168c2a84c7386fe19fcaa94887abf2562c9f98b93110e0cbcafc843d1216093c2338c3718b21044227955318e6190412e83cd04ee)) (q (ReplayFast.packedGroup 6 0x210440f8121020a0c646d2416b823e37740b58d668f63594c72a814b1a2a047c6ee87b127e245d472b8e31085659023d8c4532ca6047c6ee8c2108521ec4a7b919d1c611ec661084532ca610d472a814b1a2a047c6ee8e5708ce17e41e292310d6e1dc44968931100220143d893d1172606649cc8b36aca7052c08d9651844a0ccab20c6b722f94c5e0599317208958f62299310aaff04149c85317aa624c5c597553182a254c2ab5c3c72ad554be68882391ac5519611c907ea6ff51942334f9f87ca427a0b5c14b26fe05ac08f82391f3e10e483f9329a76250d43ee4f9f82d608e408f907f265250d4a908f9ea6ff05ac08f8c1d1ac6033411c93299fde1e2483f42c1a2ea38c20a5c27f0295031616080c505b9486e07d962e9c5f03ac104487bacba403243cc1132afe008a435c6a7243521363c587b28fef1e0c86b47bd82aa468a1c9c44b1bf5093e15f84270fed052e1278e2f02d60c9c18f963d28421b7ca408765023e0d346fd814b07de47140608d671bba36946509329084e0afc19b81ed1d9a4dfa0a5cdfb069a047c6b38ddd14da29c46d28ca117264ca421382bf066e07b4082952f07262124426886b10f61fdc43c942505b20d743dd87bd05fe032c062823f0296097ab1ec4452c7558be30b966aaa9f0f241ae4e2f82d638bc1274efda8de52bc0b84e2fa842520422287bf03e2114c48591c528de0f8c3ae831f064e58ba127c3271cae0c7c0b5963d069a37ec6d2824f066e359c3dc842f1caa1bbc15f8efd2a9e38bab1ec16b086e58ee22783e308cd553eb1d937e9c5f1c5c8678e2d9c5a38bc6b286f11ca538b671686ed2a9d38b67168d62ac67186c0f891b50c06235427891a70b7d53de22194f6ac3f110c21243db88520f6c7f45289a51254caafcc01b002a0462357c7210d5e1cdaaf1c7930f65568e20183352c820bfa8e4d1c927a1566e3ba8e3cab2f1dbc6e44f9d88623e72ac7c7630aba0d1a1acc14906b1559e1a283baaa83132c05553fd8ef217c40aa93fcaa77308472b811f1bba54ac71f553182aa3032a95cfe912524f6a8cec0cf29c2210440f919d024105ae68a832702d50f6e0ac83daaa1f02cc0a99038a9d300ec07954b38c821cb2a17c34307790e2e2fc838aa80705fc0e353c188e211d4b2d942ea6530f2c6fd531d8eb21e720b5c16b063e34523b9c6df28b505ae6b38c21023e37740b58da48ed71dac3b9863e8b731dd41ae42d78d3a19720b5c2bf019a05acaf382d710363284082812085af033441e82d70b72521298bc15102b22e02961d4252ace52ca0b5c16b1acd2dce3ac949f0f3905ae0b5832f1a2905ae6108d1516e64b0c0b549238c1254c21a6d61f1b4905ae066843908a61efc08d824f02d60fbc232834d16ba05447f7892320890d360668439057e0d320b5c0cd023e046c0b581990f3e37ec1b983cb21394b0e1f180cd023e046c6ee960102d72e4c0a883d702d50d362168e55172605440fd884110e2568a16bc42d03d620f443687f703f60d3416b4b7396e6395a948d63d107d2dce610811f16e63772491c92329d105ae7ee9039008605aa84cc43121314a1e1a1950ea4c3100c1a582d6a49319e412b5231a35237728f2c3d51bb9466633a86c70c9a1e021c5c38b2351426641e917b23320d548c74fe9885217cc0ac81fe9f3b585c494943e9bef112ca954b739ace1dc4ab4496d907a07fa477c04d26510f6e8e4835c871724c440293d086c7002c00980a8849f047c6ee4161808a4cca08fc36307ba047c18f811b049e37dc1c5811f02c20d8a1b4d31721290586a37833d0c0a273ca54843f08aa1efc0f884250596544c0b09287236a52bc8e2947116e6213cb0883db06d241c4840828324923e021edd611067a0eec4b694a700461a6c03595e31a290e2e1b183dd023e0c7c1ed811b049e047c6fb87bf087e0d8c19e84550716119c4778601139e1f447ce81f50bc2146c991923106f93e7619e87bf087e11548da9287084a213c18383bb2c22599400580072cc61e648cf48ef9bee10fc08f836308aa119c1ed811b049e1efc19e838b2ca623bcb288e8b12da46d49438425109e0c241dd96111caa3fa47ce838120b30dfc02480f89f3b1f44a538fe70d361cc47f243db823e0c7c08d824f023e37dc3df843f06c60cf422a838b27320f6c30089cf0fa241647ce8e8aa0b337dc1278363067a18044e7877d02364a421edc3630236093c08f8df70f7e10fc19e8455071606ec1c482f9069223bcb288e8b084a213c18483072c223f6c7f48fcd2cae01743498f6d04d20a1c1ed438ba0b203c41c581f72b1d4166022804306f93a8e07b8fee96e710fc9d3846686c7047c1128362966f37ec1b9c7931c950da621f87bf05f20d241b494a90fa2213c2129071212e420418383090cd6405484c805d0d26099442e91eb048a00e428a908e86c70d8c1b9824f1bee47147ce93c086e737dc1b191c5023e4b0c127831f2806565a1b1c11f1bee114421f87bf049e046c59b8b7303e21814a37837306c61f8c21282cb2a76544a5b9c24f1bee10fc08d80f72a824b0c59b837308ca57e48224b37849e37dc5b9811f087e0c7c96194031d4618144e787e30236145c9308f81166e58cc961824f023659748f2905902fa2e4a751cdf7087e093c08d954101ed2dce08f84511bee10fc3df92c3063e) (q (ReplayFast.packedGroup 6 0x3a22b94ce791e8e12c479d57279e6a1eac7b457259daa12bc76d57239e8e12bc79d57219e923cf42588e7c8cc719943318f40ade310e4b7842a180da00fc15080acae3f18bc9ac4e6982da51640b94b0b8dda39a2584cb0b163a1bd45844b0b8de21bbc585571d886e081ab8dc36f0f115c666918291051641bab8bc15325225042b8ac10505c15c4e21786ef1cd10b8630685eb05c15c460a996132e1f4744a85570d8c2a114c284570b82fa481c1e4963e890700b43348482ae131384a72416186e20582957c06b007a4abab82d70522955c1e20d841507715756aea828705023e6ab82cfbf096244dab81c0690155551e1769546a64f138c99352378d2e48da993c2b7264d54be838908105063e026ecd52f1bb15c06485843506654c5e98b945eaab3556429856678026599a5a3cb4719e15ad621996b508cd2d1e5a3808715915bfe3788cb8adfb524c0fe56fb88721f72b7cc5e70c16468cb7bd2d50c415bd60be96f38896201ab78c7e70fbd5bbe2ff820e870b10ec1248384addb17e430f88d3231d13f635b83cf0f6d0fe63b785f50f721554305920511b62374461917b0ac61f2c3e383f909fa171ab75c7352dd3200c47056e788721f9438353478e024d1ab72c6b7212950669ed877928315b8e03994baacb3094412980070c824a5aab9c4432ae557c630795f0ac3317dcb0c53f387d64fcaaa1c44b2a8520761f3881c826304c4b2c541587da5052a58c4371215484601a9210a89b10a4a58411182225132a7fc72929fd51162fe944486b7109c1ad4f158cf63c52734c5eb1cd15b86a098c92adbf1614b6156dd86fe14bc1be56db885e1f2ab6cc42d04015b5e3068c3ca5d308c4974532d82be4cb2b6ac9970ede2682b69c60d0c16326ab68c1052c515b3e3068abead9b24a4a0f56cb80ea493ab64c61d2a595b1e30b8530aaf30414abc56c58c2e1652ad9c5d32b655b0e03b84aaad83004400380f0ad7f1aac32e56bdacba08321dbc3b70b2559e6b3c848a9f6744bc7d6cfad1f663edab5dc64109555ae621681fead6f10fc3f156b58822101c1bf56b38032002c07a56b1828205b2b57c6050fc51d0e0f98742ad5b557c105512fa25e44cc2589144ad5744bc7d68fb3895e3eca897c4b3096a44ba996c55d26595aa6a8096a7907a5a9646e8626960b17a42f38b04ad4747b424491fd0d020e0ab50c605238a02dca89521d8cf6487438c569f8cea19e41bf416982d2122ab4ec5ed0bd2179c6005679809a59e2b4dc43f294e1f8ab4cd55505ed05a621e8169008e081ab4bc5ed0bce2a9a19fc33f083a0d04af65695887a561c1c0837f045e557ab49c27d0b255a460bb8806ad1f1134403568d845e08c415d568b95622a64a808ab4ad13033c5cd532d867e4cb2b43c04109195a162f585ed0bd230221b4c36920e15a0e004800702315a062f585ed0bce3042b3fd0b7210a0a24849567d907a5402b3dd33506fd54d683882d5212d43de037803f0159201e30688070431437606880cd1745436e55a80d715313e9e01f95589f2f0daca9a4f938c16188a7c8cf971f4e3e4c14282911f213e9e7cb829305123e427c9cf930516436a7cbcf971f4e0a041468f909f4f43dc1418fa69f2f438c86e82871f2d59e621d804700960e12b3bc15f02ce4a8ab3ac76f242959c603880732c21552e21e81f1236a552c212566f8b0a169ab36c64d0c821dfab14c44d297956ce2ec8530aac30e043ac947eaa7b22fc31344b9810e12e2a3fd5b32ac151ae3058570a8730044a9e53ef8dea10bca3f53178026001c0b952c38cb2191c3c251e588ae541a8cec0d70de24b0a7cfd46b06b93c460bf844d2ce10d3683893a121290a5e6ee82972cda0d32433c13523890d3668a8e55086e052c58d83231b4a039c71891e50652359cb2f8239084e0afc378834d05b25204a37886f0eca05249f7434d9c5a1c5c87942979bba3e7cb379505233a59b41948323069a395468a8c211ace36946fd842904720afc1e3833704ba4c5c21c93290d6e0a5c4338f11111d4c5eb148e570dde50e27cfcddd2cda3e7c1ea8d148ee717443b988e49f3f3e7c98b524ba42e1a6492543db8eea0f6ab39c17f2ce358fca8455058c36114ca82566f82962c6ab36c14b065a2c6ab35c19b04e20efab2fc789274a081ab2bc23921cd594e1d7884eac5b0f440e4559b8d061e02acbd5972b36376aacbc7712b2d39de0168e76ab9b0c441da4ebdabf23af432e4f4da8763d320d7d43b035d0ec60b1820682870ec40a14f758ef205647ba554983a21422a9dc03f015150ee00c801302313af675e801d0231050e0a193bb8ec20d1a9c8c4290be64eea943c2752a7201d40ef519d83d607b45d44e2f8c06058c717481d83224a1a3d8c3e928750e4e8e780c10f910b060ce806903cd05ae220954882971ec4650814b02d610dc8ce82c1284253dc36f8e31103a0c648e293991c7e369406083932c592076a7b8e3128421b7c3028319023e377468a8b9307a6021421b8ca11b4a579c0829391024616f42d9881b103a22dc41a85070182083c0a481ca8583395c8ce816b1caa052c08f8ddd1a2a10ac35b917d058148c6ae68214a33b05ac0a5919d023e10dc9948ddd1a2a51946b3519d9ace39540a58d15023e37749fa8e5682d71ec4650811f1bba3084214953b02d653dc71894e1019e) (ReplayFast.packedGroup 6 0x3c8c33180371d1e3aa43e1c2ed2e35120e4e486890da23a24115828b00ae099c1c491d5139219843518f2906e257ec7a18f6508d2120c3b488ea875311cc4e486a30f86177c21185d50b9e08bc7948e9510d65d141d48f1d29be39844804e959eae1a1c7b44e7980c639e409b8e9509c23d1a74ac03f0e3a5cec2ef85d52ab139e6b9d84ca9cc339e42638e609d13149474e4e8580c63b6a4e4d5a11e9e56843438f608997132cba8466380665cd2031c0630cc63afc4e48e7d8f5a3cba4e4cebf0cc6018c3aac6870ea9257e4789213093924763df889d8ea21faa3aac7ad1e691c9e4e485a312bd1a1e3a887268cc75574779449d8d165302014c0590052070c0494481ae76177c2ea85cf0bb6568474240638eaa1a1c351973b113a0dc40318f5d1eca1a2c33183a91e461204478849d0d7a1cbc3938f66893b0a2c75d8e8289030ea479180650d161f048c39213093a15bc3cd879f0d420e247b1928325420a2c7528e8309c24b7a031c7551df6227434386a300c6247473e8eb10ea2120273ece7d1e79247648e8ec907531f0435483a90f392476397875104b60dc4331868b0d465cec2408e95246e15bc3cf83891d424a0c1458e891d5e5d0c8ea88f3123a13840ee85ac9d5f3aec7394e899d76397a031c89d0d0e1a8c3e0872709023a243458eb50f361e742b7858707523abc78c8ea91d6e00dc03192989d6b227439386a91e4e227435186870e4e12047448eaf913a0dc439380650d464b2474ace9511513a8642e8e95a3aa3a82744cf3d1d6239f601b889b242639f4354915d1e4139f63e0879b0f3a15bc1d492371e41120634386a32e761f0474f836f03b64e9432f86410cfe0fc43cd83a90ade3abc7448f3d1cfa3d6c790802d246e22a48ea82ed090213fc74a4eaf89c22b02744ce891e4e0a2cb9f491d9d6a1af244ec75509261a8cb9d87c10baa176c79d8f5706e23d5444e8eaf1d3e19043cd923f0f39227624987c10bb6175448e8f1d113a00da794c3711e653a167a7931f1d091d563aa8ebf8d0e3b9a3aacebf0d0e1d443aa4ebf9d7e1c9c7704f1b8f860c3cab64ebf8d0e1d547af4ebb89c23ae60ee8ac09d6b3a241458f268eab1e2c3aa83712e4d3a867b38f452e863ad274fc04926a53a463938f609cdb13840ec8ac08eab3d7c3d38f668e4f1efc91246879cda137cad08f4f1cda137c33c97390e4e5cec3a792171ea23cec36886790e9e5cec363869b0d0e536c23586691eaa3d5c7ac8f1d0eaa08ac475846510ba3cbc453c287114d3a1627f8e909cdb5cec9a44cbf8dda3baa393c7270cf2124cb9d85df0baa138c73a81371f4e14c2393d73b2e7a1b3426f8e788d4712b43518727197e39b48f697291d0a339cb954e858e4e12b473691ed0d4632fcb948e8199ce3d2a736c4ad26be39b465f4ce78c66339a73ac699258939b6b9d85df0b9e5684aa3851a99cf1efc3a587ea997f32fc39386a32e5932fe39386a3095a4d7c616d72f1cea12bc73948ed8f7e1faa393c6a3095a5cec01f8e6d11da49244778c2d1e925c8c560806d00d63aec78d80691d42177c2ea8417083a02540ee87271e5530b6351973b11da23bc01f92491cda01a4035806d026e30b42578ee6985b12b42ef85d5082e107479e8f191d3e3ae4b91927b0e4e3ca2476c4ad2e7623b4560c137016123b673680690baa005c35187c30bbe1f0411788ed15823d2433c8e810cb92b06736806b0d463aec0368f1b00d23a8404a973b0bbe175420b841d0e4e3cac0ee8e848e4f089c1e28289071a0ee45608c2d020a32fc29886b50e4e339a476ce6d082e01ac036973b083a23b42579733078a0ee4ba69741081e107475f97311d715d36207841d1e3a3c64b98c1d92e615d061c6828919d55cce207841d1d0a07740ec8f292e63487c1c04e858d4612b49af972291db3b9c73680690d4612b42ef85d50cf223b2740c6990a6139b6b9d803f095a04dc05646a39cda5d3435197311e7939b635184ad1cbb4d7c480c7c11e762404ba08f4292031eac3d38f2906e23d02351c22f0f821f0c23997550cba1a8c34385d50b9e177c211886b2d7e5d3c25a866508d212b4ba98e6d1d0a3a042928e5d05fa017411597332b4239fc368872311fa240447588650eaa0994741828906e239c2baad74f096a12b4730c6830cfe199423485252eaa014403b807900de39847368e791cfe3a0c72e868d0a463a0436882fd2eae5d14742575784561d541cb863f04d3219413457558c8212ac34197531cf23a0c2c187a71d095d4eb9d9751826e43daba7cee72e9b08bc33c82d6a9734ac4a5c9194ae9701540e09366ad7f1f0c3e084732d7d55763e087bf2ab95d263e097478d521e6aba2c7c12e8157ee3e095faae8712bc01b573b855a5ceaba0c6a70b061e6a946c665096a4a32acdc6331e050dc63e087bf06e2566ab9fc7c10f361e742b7838924055ceeb9d82b11dcd5cb6256972c8217015c08e810aa407480c91b573d8e963a2216bc7c30f8211cc16b412982521e8aad0c7492b415cee76787c10f7e1eb4aae973a9e6f1f0c2ef84230baa173c7a18f3708e621aab9dc7bf1eaa3d9c3a89224ae731f04b9bc7bf0efd5cd627f8480ab431f0c3df95a0ae671f0c3df872f0e6239fcad0c2ef2b415cc6256935ea6cf12d49b3572f896612d479b572da6be5c82b95cf450962))))) (q (q (q (ReplayFast.packedGroup 6 0x293646e917b149a2a12738ce7114fa195474b853314b2191c3888a850dda15848674e719ce2149c7774e718e9639cc7388a731eb31954327872d044a26ec4d48a590c1a536446e883d2a020c644fb49b1819e3fba4a5c9b1129526864c1971313413d1632a801d084a0ca41674e958bca3d140f891a4940311c474a90a8935f26bcb148a00932f17b42f389969e6712b47994f57929a525c4f84f55acfa23727a8c54d29ee4f0276bc5ab218126ce76b8e6292f726cc4bd4f4fa79e23727a5c5eb0bd229427a4c3dd08cd26ce24289b29e8f05440e34f458bda17a44c94847908e189a7a1c44d2afd3d0630d8eee9e7b17cc384c77523451c1e302844528421c1c3844f3b8eea4102384c7092a253cde00e95129e6b3fa49ff85669e6716c43a54f2f8fd6433a795c7e50e12516a794c79321f53c9e222820e9e4710cc76d4f21887e0e0278ec4b11f113c661e7825d21f53c5e1ea96569de310cc1f5832d28b2104419495be9ddf1efc0f88605234928463b78a109db70cf41ee83809dab0cf41ee844f07713a5623990b51d2a12bc8644ed19e063bfc8d24a118ee2284275fcf8f0506423275dc11b019a596c7ec4eb7a17a3ad6849835320e93ac6af2952e9d5f23748bd93da9d5b054cb7e4477945e28e432a864708ea11dc51f87110dda3ba47b085e28baf175c31a4a2384ba288a754c0d11fcd293652c941f13ed26c64d881051409282e4dd8105141527ae4f58a4d0dea27ba4f5c6ed0dde27aa750c6110b293a5e3a58a429cbf114c9bb4e5d8bfe18d23a5ce5d0e960adc85b8e5f095e11c48514e5f88e642aa72ec473215612b432786470d9611c4531d0b7095e428a3a5c47108e6298c89784ad0c9e191c362847108e6298c897874b2e09298e72e8a630e96397a531c47108e65c1250bca630eea285a72fc47308e23eb272ec6470c9e12b423884732d561b147db4cbf88e611dc98a4cad9306033c4f54a13a14642ac2588f86928f191c32c877e8ac31f143f585410a7615843e28485128e26342ff847508ee284c52dc6130bc5284e29d856114721f1432a86470a6a28bc3888cbe928f07c432386592daa1dfc77844859cba12142b0ce5f128e15846568edc928f11cc76d84af1d2a3b9a2b0c56108ea11dc31686310bc5158665690c0890b3974256847308e23a5424290a1214a12cc7c190a30ac2189c46e917b231e251c0ee87ad211d251e00b800f1d391586242847108e6428472e8e95214a12cc7c18a13026e251a242ce5d1d2a12b400b8e97096212bc85b8f891d42425424280c1026652d495a883d108a40f446e89330c4e463c1aa8946890b397474b84af1d2a12b485b84b11f123a8484a90c90f8a005c0078fe500663aa475692b5167a02ac81e905f037604e424288dd0c4e296a242c5612132476c2424ead9cba3a5474b84af096204dc7c44485a2f615848c7866d09093aa632a864709f613fc86187450e213a8600b800f1d413a5e72e8e95095a11cc00b800f215a12d47c290ab1d2e4244750c1dd1d3b04dc0554e978f8a191c32c877f1cba11cc74a90ad0f5a42c274ac4ad0c9e191c2398e971d2a42d274bce9709623a747508f8e9d4b46249a64ea18c8e193c9934e9d895a193c3238e949d2f12b4327864708e242a474ac74b0d893a3eb6695009d131ae4044873702461c7407d94b69d0b18243124e5b9cb6585a741c44d2e293a062fc93b329b939763038e5d1cfb32b4738ce711cf318c48604e719dc23b7430991a48c0f181c7388e738a66290a303c6070c4e237441e917b296a13fca6e4e718c4e181c46e85611491396e06793be8c0f290c72d853f0c0d396e72f8e5d2d4e52d24a1c5331285181e72f8e5d1486181c29989431cb614f44a54e5b886217e4585943f0dda16f49d94bb58ede5bb2303c0c1176a396c06786069cb7290c3e286550c8e1d147564607948614cc72f8e5d1cb607e43e286069cb711d4238851b1cb63986a9e89309cbf2ed4238862d0c623b5476891a49cbb290c29f8a5a9cb74f245244e1199de188a52dc947142754ac52d4947928e047c5094cef8c1629aa2b0c83d22f6584c2b0918e995b18cc77f86330c5618bc78191a4976b11c48544b3b89c64d224e4c3a523d12406320864b0e2922ae0aa81511771224e66b8bb502a62cea057c06d015d023608e808c8eab01543aa47c3a30e484c97082668eab00ac0e0828d01251a8e05a811d115519a621786ef0bd61f32331c6690cc51a0e35d86b51871120e36a94b30e210ea61d48d110d6a33ba1d4c6b70d763842031c5fd2de10136031804d0d0a47ba1b8c4d926bd018e1b8806307523d240318e811e8d0ea6ba7837186e20ea2240c06b29e90ea674285231ddd0dc61b88e851cf21a244e487310cc21a8cb9d87bf0752120c8ea87550902131c767829319e633c43a88e5d005a198c73586f5195a0bb474b44819392198403186a3045e3cbc14986bd11e2461c2408f410d065afc79b88a71e311206351802d1cd63d5434184808eab0dc473e83710ea9120e34487310da21984351973b11e623f435e94df052621ac78b43a99ce21eb4aae8e8286e33a1473c868913921cc436886610d465cec1d488f311e247548c388fb06e2224c2418e731d06198c01b8e5b0f86397a449d73b10d74aa4412448386e247544e486610d465cec24188931e32) (ReplayFast.packedGroup 6 0x256c52e40218c9e195438c86590c8e24f475e878b0ac20c5c2398021002e11d44bc894b0a62185c23b81b1127f113c49f493d8ac225e42b08e7d14e61c6449e878b08a607cc4a5894d08ee297430c895b8f7e4694300862711ba20f4533494d87ba47d24a5ce7d14e6287452489a88e330c64095456182560c6438c894b0c9e005c13c8197025e191c363878b13be158423b894d08ca549c53b494d93be193c323801704f21b1c3c5800f2ba202b42d18cbe8ac3113c1f283bf07764bacae881d3083610742b086ce832f1e2c0cc819708ed252e193812a8e331c644a3c12b063224f60958021002e003c00e832725d11c6638c893d128b193c32c81990f3524f609583190e32193c32a86590c8e3af418b847308ea24f24a1c3170c9e11cc23a8659127b5b1c3cd4719825e04ac3278647064e0c6436387191386281435b90c6926f422c86882fd20411c66097864f0c8e04ac19386c70e32431c35b89de8e3304ac193812f13a61c640cb8a2321151c66095812f0632195432786470cb23af44a59020825f0cac095c12f135239f4539812b025e1c6449b894311ba20f44a3893d085a50444a249479cfa29cc2f6894311ba20f4a4289f6928739f43138a72926f0c5c239847512c6256c49b85ed290a243441e80fb11ba3a1429847198a721c624a0c42d28211c6673e8a73025e189c46e883d0e3124fe1ee9344825f04bc4338437025e181479b812f1dde39f409585330c2e16a474b45618c8e196422788c0825f15840958e7d1e6604bc29e86470cb21dfc51f8a330ede42f22b0ce7d025e04aca96412f825639f47998e73025e27ac32386550e26433c007801d01ea27ac32a86470e263f9c2b0894d13e20344528412f81ce14fc73e831708e615440978135145d24eeada82830522441249ccebf20fd1e961d184248e7f1b7c8e5412b8256003c323899704aa0664229864f0cb2186c8c687a5002e0084007801d044a4ba423b89df20fa422c1408283213a55247c6419787ca065c1df44859fc241cc16a90ae8257003c323899704aa1cfc0958a39128e121450886078ea2435a242c3eb28f904ae4d48a5d0e7e04ac242965b132e008400b800f003a10e419287e51ea24ba49cc893b1272181c7f7493b927e58544a04939819a3fba242c12b2cb6265c4df893b12fe03342428fef0fca276239fc997025639f4539897b1272250c22884391342119c39f89bf127625fcb6b94948e7f29cc4a1965b0c9e191c363800f04aa005c23a847124be02b427090930e7e260c4cd86cf0d6e1f444c990c28e7f29cc2f6925f09c2250cb2d847508e21b3c3e891cb13de2804b6794930e7d27beb2d89ef0c0e1adc7f24a019d760334ad549a18c9e191c4cb86c707ca11943278017252e003c323825520fe4324846828513bd25ee73e864f0c8e265c3638659086e28e44a387eb27321e74521494392f628ac30689431341265e4cb8a39086e0c7c1f7812b1cfa0c5c239801708ea007450095450b920cbc29881190fd652c2500c32f132e28e473e87eb140239ca53bc64f0caa19643238ebd1296408a51cc4370256003c00e91c50c0a51c407a851725861f8a4cbc12b063e39f453989390332265c4aa4993a396264a4cbccef13ee52544d44939932e24e44aa49438bda1214a498f56927326a44fb8a0b12191cfe49e89392a02250a095c32d002e0084007801d06464ba419881370c8e0954095864f0d8e277c01086591f2239ec1f283eb068e1cfa517d6032399279e8ef86688e3326a452c950113ed181e656893c825704ac3a58e730f7e39f438c86550c8e1c4c4f586068e3314f429b812b0e961efc51f89e70caa191c38c8a2f0dea30b2303c7eb1ec104ae2ea85cf0256339c768412b825629dc2e787bf08ea11c4097860714fa146c51c965a94fb19543238a4d8e921c4a51cc5cf239a145c7754607825614cc53b812f08ea11c409585cf0dbe146cb2d840f002e181c95a820a8c0f11c409587bf08e629344f38a3f0dde14dc51c412b9cfa29f453b874f0256173c8e68a7d0a7a1efc5398ad50c0d30b63a88f608257003c00e812b01e929f632a87bf0c8e1c644f58e9094ef175418b94b68e7f116c23083231e89083e0b8820e862f0c5c39f853d1ec529ae2e4859c8e4f193c00b92970cb21e74239847122ca45048a7916b221243d42578477050a1c9c8af4a49ad4e513250bca171492459c3d4912294931e9c3d6912c942f44ac8b587ab22c928465088a169487436486487a721ad264e4cd86f1132528ae4cd848514ed27ae4f58a7713e21bc4528498d8caa191c38886590efe433c86b876f1491181e4c68607147d26ceb7586268a4f0ffc1f982dc88ef28ac3c98a6a84d309a445743178c9e19543968e710c8e11cc00b800f08e2149c52186330a7618bc29a84770f7e469420686c523ae3c1c39d831714f911de317863308ee26cc8d2864f0c8e1b1456ac47308e25c9477349b38c9e191c239847115aa4c9c23984711365299e4aa8a591352299c4bc81532c31293661697209487193c32a872d14e63d2c2938a430c4e3d6477783191499290e2998a4294fb2b5478f4a4394e6189c470881f100625545218a7d1d120c7c4ef4f639402290a7a5c6550c9e0c8c3964e959d2a1efc7a54f5f885a46727aec6b72005297654284851351292652e86ed1491)) (q (ReplayFast.packedGroup 6 0x7c44be41cd93ba0734065811b0462003411a822f0036151c07880f503e2180c227843725a20ee48da84812bca3b3a2a3c231045e3f647ed82811fb912163b8907a839b032c08d86490462003411980150cb608d4117801b039a03c40f8844f086e0f941ee842501521efc7618ec91cce1e041418ef3138a1dc44eb41cd9d1a3a2c73b40cb92ce27d406880cb12c210dc4e540cb890a046c2a382112bf227d406680d101960304006801507c6405408e81051f0227ec4c28947039a02aa4a3c0d10a6627ea3c3c11d1f1d151e4db861b231a27d406680d1018229544c489a4890b259c18f89dc819727d41e28967046208cc11a822f071203440668787089e0eec1dc895714be032c242894705aa3b0c2a34947846608d47758547884a151c5224485845e030408d800d002a02ac9638485128e0b547c5874f1d09251e1178f7d0e9e5a347399076819708bc52f80cb0182046c0068233002a08d450684250872293405592c7090a3a2416a8f7d12de021c4a3496f92de1bbc4b84e89878a1944118822f20f242247c5928310ba47ac9a690cb26a23a16b4690c31ce712cc4e34a4d8466283411a822f14be29342124a5f9d820b547744a4d819a03442998a449313003400f8988948b10dc4c749578f0e113c4ab49898c06243a4abca45149a1d2406680c10cae192438a8713238a255c04385331311293632b8649046608d47338e63084a10e45264a458236195c324800d002a02ac3a485330e29283632b8649045e1efc761871305aa3baa4e5c0c112c253e44e547878f0e03344d2481782e6077a3c3c0c1289247143c38817142a1dd452f4817818251240f883c5046208d4068801f0cb608bc7398ec3102e180c0e6820d1efa101c08e83b92022067c2af84f126a9205e50687791489073611882350c06205c10681cd1cfb101c1dc4e7386a6283e3b78a0e8f0f0304a2486490cb647143c38657045e41ec16a8a4d2195259e739896692fb113c21b91b492cf27d44be83e512cd39ee16a907692cf034413f811b001a0054054844f08c2259c0428e671cc646d24b3c0c112ae473c4b34e77889e11848da4e7384fe046c0068015045e08c4af280ad1ce641bc14484e320ed39ce13f800d002a08bc11895e5015a0a0414784e3210d25f613f811b0462003400a822f06d254bc27180ac92c326f4066897c92af255c06689609ce309ac8fa4b0981a2033c5e94adda22e1ea48ac4ad796122b5c56e86ed15bd3846008800701e5356694896128f4b114c30a960d2e1a545c0f987bf0872510c3f38467253e1e92699c18907961e4c225919299df1ee42f8882299cf140c2e18564997f0b349a34cad82fe201a616c10d04412b56a47812294ef10dc2ff939b14ee082a542c60b240929f63ba856694ef5c3451b951694e71834abc4a67819a567ca4b4a5d89e2111438791b101de14cca4591ca94b3114cb194a5189425b12521d63f043128fe2f981591e69099e015828300ae53b41334a3b8d361d8432e4a39813e02640114a37816e010c0074a33a306101c106402780a6009c046415bac26056ca5a4a2f8aaa182c2b94a2b8d4a0c3c4e4827694471994344873109fe471a50ec0470a32124434087e2801f003c8c24a11801e5ab2505c00f2d292816007969a9403003cac349f7801e59da4f8c00f2a9527be007955e90f3003c43c49eb801e4b9a27ac00f09e9277e00795a493b3003c9514113801e044a4e9c00f25fd270e0079556937f003ca6449bb801e501a4d7c00f295926a600794a69343003c91d499b801e48ba0b7c00f02dd1976007865c8047003c01149978d1a015c146802b132e099c4cd83d10125266e33393191019265e02b8667051a00ac42e886323d6204412283d70125264e1798128931b1fac0a54983853a466a265c2af099525fe3df832f0fd525ee03682a525811a1e78186871dc125e62aa89638be250624add301077a09d24aac9551d852186346886092ab3b3c1a98ef29297252c4aa8d2b0dda34ca4aac6f50dde37024a5cdc31a6a1bc46ef4947946e1bbc51d4945809a25147848f0d06aa3a9a4a2ceb306a60d5c7554943990e10bc622493da826383245dc6330b6122ae1f4878291271dd4122474b856a1d32393c69700ca530a38cc7751ab119661598ac08cab04cc806464f8d565b7a323c03d00d6073405545618c821e6a23ace0b27be36da239c141234e101c105447182a607f2205c41908160df218bc23905b5085e00780e323e5065e4558892825f002c932412b8eb2559a010c8c5117500761468e76801f04ac194800f12a9005eac8890a801f04bc73e8021002e251c0078197128a43647a087ea801f008400b831702560c6432a864f0c8e11cc32c8ebd2c06465c96195731cfa04bc96181bb025610d43278647001e28443f59399064e1b1c12b8726802f00840958e7d14e611d423882170bca17ac2f48561002e185c52c80ef0a66146c2d7870f0e9628fa00bc12b062e11cc00b8475003a14c418c81188ac339f4539812b22ea186c74a42178042085c0978e7d025645d430d8eef0fd6263454242178e32085a23bc0850245085e73e8a73062e1954327864708e611d432c8ebd0a62185c4bc8e1111b645e44dd8a0b042e26ba010c477004204ac32a864f0c8e196418c8ebd1416250c81044779cfa29cc2b081f30c36) (q (ReplayFast.packedGroup 6 0x42fc260803504cb4d7c83e4035a17e011c84e808d218e00d45378f8c806b0994023909d011a431c133908b006a265a133c047213a410c0e1808d218e223442b881110a2209c14790bf09823bdc77d93612b5a4654831856f0af2015409c9499031a046c1c4851d2e3e4ac48ee839f06410996023909d217e023486390431dee1a2c34686892166422c86884c113064d848ca925d061e41f4831856f1f1a47744468055037a04e41c48e6e808f119486c4035895a0234863828504b6015c25990b3006a011c2918fed06a221448c3826704c90d4685f824306ed00d625f90cd006a0b549848fec806b02348638285208600d412d88d710a2461c132852304cf149449b4241854646da096c7ef0051042e8ae908a811b04b482190bf09b2408424794e71fda427401789f91f1a2cec085827f05620a9c046410b891e3fb43a78677269639d4261869f21a242cc84582870215023683e835121164084029848f1fda0234406880b23d6461c120824504860b4431b90cd04ca533c49b412d825a41f41b890be825b04b4953908a825b29540968f8d050608a433b8ef71df611ac34b848f09aa3fb429590d1217e539c84e8513219a19ac16a82430da2099c42888e9071a1d4c83185290a3e122491591f08a271354289905a9677070c85f9281208504b6034812d056e4c3a537d21f14bf1eb486a4a558a4a42ca3b3c52321a10dde90690cc86df09fc1b7876721aa4bbc9d8837706ce4274b2a886b85263e323b3c6890cca11a43b38891045621ac845436fa6e24e9486a836f0f5a4272526c4e1217d2916036803f053d28ee2f981590acd289622296ae94430f943cf45a98bc64d6431585a8943f002c00381b490bf04e41c881bf03191a6634c867905624b12085c2fd0216217c9664a1999c22efc68a8d0f16922856b87944c935b112c4d64983809a260a238c5f308e128460ac8f3c941f0a4cba54a0d809a3c4a4a6c60d267108d611a8a3a890300f424042a9889e2532057c2a9015d27e615b8b3a930f104c4c3425f8456097a4f2c3fd2b4516fe0f985be93a310e4a2249cda872571a4e3d4fd2cf1106e21e8a10867f106c19f49c387a229ba006c00d2cc526c61fa9260935710bca8e4815809a205214fc04d053d26960268f9684970fb412549878842270a4bec5e71a11259e2f385eb1a0d25861a1819124a125763df961e92af434c17e90228a8f08cc7818eff046a10941178437086626144fc8461039903ce19689dc802b00544a840cba356422a00dc5f71219005600a811b0f7e00341198235003610e44b389572dce0c944ae832b01e6032c1978e8b084a116c2a389cd1382282c4d5495d8fca1c1a4abc95d12fa11444ab495d92ae1efc18c831f0236003400d80f1087211448da86510c9208c41178ec11d16258436394f292af259c4db896712ae282408d95f9020a117c811495792ce046cafc84390f7e195c3288231236a1cb450487a19d8a3a6417e8eec871f10a4a7040158fce005422285fd0236006c9f885352a25032e4f280ca802b0e3c00a8a0d134a033c3198fe2871f14d452a40158bfa184c31a80150b4214d43288a0d0cb625740e981dd12ae1e84118838f130e26c450f495d8ca214ec29a86490a821b14118822f128e25744ee40158a8214ec29a801512bb195c3249443064e1c5200ac22f0462046c00680150156194432486c5128e27444e3895d0d6a021c7c4496783e61efc4b34a0d8236003400d853501e5282e5398105272527f60e881dd0b2d27c62bc855e93d3119484649e5819a033c4f445d7a512549225dc087097517462e885d687bf0f7c738438f871e43624ebc8d31f2525be4b789e493970cdc9fe49c58c1a481a4d6c1892b8526767df906d037a414a4c7c60d0bd6188a4c4c6051e4d26062178b0a92e309fc32886490d8d25be51286ef1441259e22984392369255611c90f2928f5c646919087050641da4a2c6510c9208c4117907f211a0a1414190c9264e3e3a0e6d07f213e0d440e6466f933a1bbc4c0435d8eca0d720e6c3532aed032e4c080d1131d007e08d800d002a006c06581cd12ce25bc3b2866f003e282c0788fdd056e1eb47f2401f943219bc4b7876512ce0734065811b045e0d244a380a712aa251475b8231001a007c11a817112e2101c1dd85870771251608d822f0196259c4b789550cde07344a38765128925f60f887bf088a46d24a2c0a71289255e32882310cb61e6c1df4945801a0d2400f81710036003407a84f101e2180c0f88231002a007c32d8235128a25c420383b90362186caf649559fb20d4c7ee49478236259c337800d12de251c59e822f1d69251e337811b001a0054055822f12ce25bc11882352a06046c92895f9128e1dd44fe81051359251e80a8353202119be11781cd0462259c15d896f04fe032c00a8389128e3f647ed8fdd1eda19bc1a9802b048a21448c39283114e3f847f691fb1fc5251e08d896712de1d940068015003603c4505897d12ae08bc006801b01e21d944aa894692fb1efc4a3496f889e25ba4b8c00d003603c498580f492df25bc065811b0c920034119865b003625c40788e8d1d1623024b8c23112ce08d41dd86490cb65cdc0f88649001a08cc00a8235003627c4212844524a925be08d800d0036032c7f580f11de6251a4b3c3e30399255e5078a14928f) (ReplayFast.packedGroup 6 0x4334319866304561542120c7d12471023e12090d1054600a4863868b006a429c0198f8d005a01548ea8e6b09f647ac131874904ce3fb4150890126861c5c9b99021238a418c351808f05f206f413c90430026001c232845b1cd10a8601490c7006a429c16882ef20fa0a4478742678e920a8c09a82f30aa2240438b965d252e0f744e842638052431c01a90a700aa475486687310da2198c7f6826304cb1d4486c42638052431c0198f8d006a429c02a91d5251a19942348cf1146a0a44475907d0ed2058486a4241854600cc7c68029218e00d4853802d00aa475473584fb251a47ac77b8efb0d4a090418782770022001c1d083a50e82098c86686631fda04d417880f484c700d4853802d0052431c3328ef71df61b54a7887db20fa43541488892845704d47f6405580663e3401490c7006a429c45488fd00aa09fc149828b05221adc358909d211641f40d78ef71df6209499e82f9061e0bac1b590d1286a1c8c36890cc80ab42fc4068035214e00cc7c6802d21b222ec0dd809300ae015402c908b20c6193c85941afa98242ca098c029218e0be418788b5211502be8ea91eb269e3c3c27d82d1243900ce85f8035214e00a486380af21164974868822b02623fb40198a23219a06bc83e82a500da4b0482187fd21aa099484e82630e8e4362132c0af21160a9475c422b8052431c13f822b20fa0a3c84e8eb9217d08ae057908b035f04dc150412d82620a94412811106160be495883890d564b8c81091950ade01b41188029218e25ec2c2904320c604e402d812d213a52e40df8343031a008c414803f23d6223483e412d82623fb405a8035214e00cc2348ef7148a49ec83e811b04521fd2057c0af20fa04b4a6390cc825b02bc83e803f0052431c01a90a7055e132c09b8ac1216602b409691d50cc63fb4176965d2d824c34128412d80ca22a496440af8052431c3468035214e0a1405790b3025a23cc90c81af219a1cc43b341afa17e08ac01490c70d1a0a1405790b300de04b447981af21aa00d485392190e5e4b0482182631d724272131c029218e00d4853888d21b2215c3e888a31e2908ae01490c70d1a0a1405790b300de04b447981af21aa19ec01a90a724321cbc42e82b3213a42fc955906321b216140e996df0fa216bc32585350e2106be01a90a70052431c3fe87ad217e410c84e82b3258104b605790b3006a429c01c8029218e0a1433291d523d639ac94588d7048a04b44789187035d07be9ac90be835f096c291852520420174121412d86920b4427d8029218e1a3401a90a724321cbc3788775219a4e0486a410b8ca61c52057c035214e00e401490c7050a199405782b3213a042c45488af23d6219412283cb2505042e01490c700ca4b22057c065006a429c01490c7026e4b2401c82850d1a22a445788ad23d6219447a88d7259a486416882f90e5e0cca048d27921a100a601489f91f19023609b84e4805342fc01494e7213900a6046908b00ae00d4853802d050e02440148863102222b404990bf0382418c266822a812302bc83e8035214e12b425890b30d3a1b22014c02921660234845828700ae0244291824281232954014c0af20fa08bc046908b050e015c01a90a7005a238c966928320c60be41c4810b115e204c0148093012242fc82181bb0236012409e812d022606ba096c0af20fa0234845828700ae090c26f86988217023408540af811a422c1438057006a429c0168671015e04b4406880b23aa47ac9098f0f048a4d341a5834f03de1494115d15d216507be86a867505a200d4853934f09f64a2c9099187011a422c338822b08d23bd477c902104861cec86682d30dce148c8598697259a48dc47482fb0aaa22540f74243a116434449b933e825b02348458035214e02bc143802d0eaa42fc83184cd216602348458035214e19c43a784df25e209149a6834921aa527c9a840af811a422c1438057006a429c01684ad096242cc85f869d099a14943a7906326a20e3486a934d10a2461c1318523126d0236153808c805312c4014408da692137c85f4035806a0234863867700961354956408d811a134c85f408d806a14bc86a87ad04ca4274057808d0546422a046d09d217e02bc1598f8d00ae1a34133808d006a012c77b8efb03b647f4a0790cd025a14542858511028204f47f685a920c6090c80390b30f862142133c0af006a3bdc77d82b31f1a12cc85f90b303b604b48fe81410a1614442d440af806a3bdc77d80af1f1a099c8458321096642fc85995ad232a15e41cf91fc8643099c8458231011a00d429790d500960c8485f91fd255a503c67686410c8616c42fd876f0eea33cc5028cd284cf00d4133832183b642fa133d0bf04ce02bc7c6803500963bdc77d91fd255a190419084b321664d742554321806a012ca0790cd23fa02bc7c680570d1a023477b8efb167e04b428a850b0a2205047f685a9048642cc42887c3027a418a133c035002604b6025903323fa05b41b685150a220832057c03503ae2b02046c03504fe099c84e808d20fa0a441428f8d015e422a046c6851d3d00d604690c7008e4274096803504cf0a3c1324035808e427404690c714be04b401a90b3008e427485f808d218e410c90f8f8d26be12cc01494ef20f904b601a90b3008e427485f808d218e410c25684db1f1a0a4c02c812c806b)))) (q (q (ReplayFast.packedGroup 6 0x1114b50436b86d63e9414190e086d70a041438f9486c30124924435b888208321a8c411237109a6032826922b90d3e1a78351165205645b8435182a205545fe434f97ca2d940a98db286971b54b344321824e581200ac015146d0c2e00a8a3885f7005453b4217802a085a007c015001d0b5e00a82d6855b005420d42a1802a281214fc01513ed0a1600a89ee84cf005443c4265802a27aa131c01509e9096e00a89de84ab00542df4253802a2762089c0150225094600a89ae848700544d44233802a26ea0b7c01502dd08c600a865c80470054011422fa5361f7a115c23906b507be2e48508839b214c90841af820a3f32079c793001102d63ef86010e29005605a80f3002902d600a8137016a08c41178971128d0586aea90fd21d20a0c7d54131a1920a14846412d85024412065d12321fa0a1487440b58a8a0052057c42f283e1bd49ea4091927656d486f828b21e1005600a8751002a251419789dc803f17ac8ef93da802b29e400f80151501007e00a801f086a10dc219846308c2192432b8713045e433c377866f039a278a00fc091003e1a1c8da401f803e07cc4db401f802a192432b80af06321c4c18f809112a2007c06591b51dfe3ba423286ef12de02d476540cb8c92195c18c8713063e3c0c77584650dde25bc76780b5879e26f2057c2110122254400a86570ca2192432d8ebd015e041474c8e9b236902be32b8649046208cc117854708ca02bc50185eb0c1a1894b8988dd11c227848bd881f064e2704758807d024a030417b86df0e2253748ba8984815f195c32485350e2227ec3768eeb1dd246d2048c65b0c92195c229865108a23af422f8951002a02441938713136e02bca9089e0815f041481b86ef13e9024632d86490cae114c32884511d7a113c22f89510462289c4db8a0913ba041412e9028811f08e483d407983823e1a02bd0230f0e3fba02ad2b1076d011e30087e2806f0ecc1d68424806b08bc01182cb13424cbc13c40338f761e52014c05b016a1fd2004c035214e00a48638009095a12bc25a90b31f1a42fc019812d0996032a019c029218e00d48538009096a3e3425790b30066132c83e4033808e427400484ad006a429c01490c7095e42cc0f790bf096a3e3401981d303b2418c821888d10a2461c030812d211500ce023909d001212b401a90a70052431c25790b303de12d47c6806f217e04b409b908b256a02ac821800b111a21448c3806120c61614292919e801301e47c68033006a429c01490c70012202c909849d006e42ca004c033001200de26390be801300cc29f853b0a7a00d485380791f1a00b40048029218e42cc27380590d16488c9b392c9037622a445788ad23aa47ac43288f51cd648642d58617006e40849658fed00aa1c7409880570de2235c83e82ed06660ab414e909d21160f4493e4057806614fc29d853d0a6601e47c690cd13660a84792811f0e2e5acc77e40558052431c859868b001200d485380791f1a016496488ad11ea486445491eb006614fc29e853321a214c439890cd05423c9428694af0e2d00de03c8f8d006614cc8f580090052431c01a90a7243243648ea928d0a7e14f4016852b21a21cc486682a1015e090438b907d21aa1f643eb87ad006e404c84e93852085002602a90cd001201e47c6400980ae422c13f8029218e3bdc77d829305224274004907c80f3293401940578052431c14582851f1a531c83e4055806600a4863805521160a2c02b4055806600a4863805520fa0a4402bca4d1f190156019805704fe00d48538029218e199477b8055236e434434487310da2291414f8f8d008a3fb433184ff1136227c451921311f623e437c86f705a20dbc0d740578052431c84e8a4d10d5015613f8029218e00d48538ef71df60044003807300da01e48108f8d21660a4c84e933700aa0bb41718fed145602443314055a66e094412a83610c82190c4278277059e2722004c67f05de53c41298009000e0dac1b0827b109e192c16789c904e900ce0198f8d006a429c01490c70cca01548ea808f2166015c0f7822b21aa090c86686631fda058435e88f51022096c84e8a0f217e436483186332cdd096e01a90a70052431c332805700663e3411590d500aa475412190cd0cc63fb40b08265005a39ac27d91eb04b641f4787824505a21bd41a481351c2a27442a8425b806a429c02b80331f1a08ac86a805523aa090c86686631fda058413282ad19e1058601490c704fe0a4c148909d02c241f2121c22b21aa00a48638035214e00cc7c6802d00aa475473584fb21b21d14120422b8052431c01a90a700aa47543d68037217e427486c90430c66076c2d841ef8052431c3448766815f47ac01a90a70052431c33282450eea43543e880ae80af00a4863872f011e42cc01a90a700663e34016805523aa39ac27d91eb1dee3bec86c805721164654291851d21a21cc486682a10e2e1f5c0f74057a17e00cc7c6805704b600a48638035214e00b486c86b7011e42cc31985b1037614942918093245a090a047c029218e00d485380331f1a00b402a91d51cd613ec345808f21160a2c85f822b24321cbc86c863327061542115c68b00b223c447a9213102253349b3856f2579023e01490c70d1600d485380331f1a00b402a91d51cd613ec047909d0f5a0a4c85f895f21aa436490c872f0482) (ReplayFast.packedGroup 6 0x11be3028f2a88db18048d884f10e1e178c3ad95890d0247bc005855e802f185422984390fce1e9400b86f688d7114c3df861b06e20db48c1446981be09921ded3cd11a648121d8c83d11ba481206cc83d22f6036209cc5352c89036600084310bf2584c100943f027200bc06c43979eaa53621c8c177127d00ce10b83b08007168c2cc4001800226e41c88a57000600cc5414003800600044dc81990e8e07cc28084b90bda07ac237846b08da1efc3279305231a527476c85d30b9214b21c8c003000226e40cc8a690e8e140425c85ed03d611bc235846d07222a0cb738f930c9e4c1446d83e50cba233476687ab28d50e463a38501097217b40f5846f08da1ee498240338c6e140425c85ed0e25000e28084b912ee29940a985bf0d45000628084b90bda000c00083fb0b51000e28084b90bda10042d440018ad612e430685010bda0ef4234846b0b52188ca5e880711ba20f410081ff1dbe3b4c76c857f0b0613042bc85b10ade3be40198ecd08d63b640018001037627f4732811d072206341c483971d8e0fbc958439188d63b6431e863b105a20ac48a880f0f2a52641c4839704fe4ac47634033800218ec1c8885f105e00ca3a2c681091115ae25c860d0a0217b42d48401100e05dc31188db119a11bc2358a690ad651ac3c58a6514521d1449f8a1a8e8f12e43058a688e8b140423786508cb7114c30c865b1cbd1d0630c8251044d1c8e34d85198dce1b1a289c4450a32522c28989888df3067437c471181321be68e280eb81be03ac01146e78cea19cc51246c989525b12358c8d50c36460c1bbc10f06ed1a8e234846f0bce159228cc04b0a5e503c51245138a322892280c3bd14e214042f38a648a03144c5418501134e11bc2368671137207b430693050c0a1efc0f8846908d64714a378edf1da63b649ac850f098247f2338c6191cbe114c8e2946f0cb700542844637aa0a254a280c50114d1144e25c8a650a2616fe46196a48b5311bc23681ed0c1a4c122b9c45304b515ae237846b0d61151e2f589d7113114463b291b08a0314045324491888a181450e898900964cd4248867d1449140e22981ef25a114064d3850115060ef4538860b240a237446185128a0311a42378605088a12e430585e72dee196a25cc3bd14e1123e0aa86c8877b0ef453289a70bfe4e7c96880c102921b9c234846f08da140a1dec6a30972183c28883bd02fe25da1dec4b90c1e14440c48a29089e05dc53285f303d614041f2939928ba1024541848f0779144653285f303d611a4237846b0ae618dc46787b911862a0c2888562897326e42808a6508a612e429a950528b2295c4a98a1b019e16fc9da9390897312e43d28a6512ee151c54145018ad61f9c532853b14822a0c4d386f9279219c4280456b94ca07e42ff92d102921c4435185a903da183c2b547118fce2a0a247c7b90f16123a351c4b914d119c68bd88b0891f11bc235848e8cc7184c37b456d82923c8a25cc543097114a63f394f6897312e44a945038bde008628180210ac91406234846b0cc512e629485a108d214d43388501148e25a425c88b11186144c527856d23b2018c4c892d10eca052427245018ce214a42d0846908da14044b584b9116222dc2df8995273e030428185050bea1b7ca218a608b7f11a423680cf0bee140a280c46908de14042f786a3118e15940a493c30e2216fc2b647118a26267a351c6710a521684234846d116622e425c85030182033c9cf89588ce314d429485a10a7611a42368a2d12ca28c42f78501147a151c289898b118e1c449cf45018bde11a4237846d2886018c36f87650a0115b62f985290b4211a423785650ac6054c3b2806312e5144e234846f0a2502ae25480aa8a53184429d85291cba1fa437c8671148114a62a186a309f643043f486110ada1bdc39189a70a522a0a391c94914ea2664389c46908da396a351d0c10fd21a8c29a87e90a7628b4338c6b508d211ac33847119172030428146f98fd229ea37bc5fd0fce18d22b6c5e50c6a1f9c2b6899f0bee293a31bc46f08d618da32ec46908d61972327c64f14d11b9e29a8a568d931dd427246b1831237dc3f085728d571a1c2f146a38a6a292a34cd1fd26da5bba34ac7752179123e247936e897311a423584b88d1b1e7c00446858916122400396ba8ce3428c85b928f215519be36f87651449140628080210ac5198e35a84b68a5311a423685288cbb3b4c76c928f1dc9196ea0e820a8caf17fc2209173002a082a328c775147d193e51486498f3e03ca31bc48f119e15ca2a3c5f908d211bc2a345bf8bf211a4237876f0ac5151e3b785472a2116a64dc82fb134d15ae3dc846908de11b42f8876f0ad515b62fc85f5132115a637694dc8a8f4f1441f45298dda3a02289c76f0be2158a288c76500c513fe04283d3039513d6219923489cb15a42da856c89bb1d943db44d58c4e523ca5144cda2463f0c1439104898f0cf479044c399f232cc3788d0c897f47441c7448f88da11bc41144738e0208c220dd3db12c624c42dd88bf240910464fc8f86876f057410b43b385021a521d2c04109ba48f21d0c7c506921dc43c1909a873f200c434881f0d6e0214a5183d927f60b5616a829a871b183464943778c3613c4301811306ee105c2078509001e082a1bbc1f108e6178a1b8c43714b10dbeb53951086db)) (q (ReplayFast.packedGroup 6 0xab419e83dd04e216ac4e79417210a4dc49c6836b1a1d22d658a889f11d223ec02c96d30c0a473406087e7027e03bc22881f108721efcaa288b50172237447084f510da207c09288cf11fa2e245b38b4316f21bc418b48fda946343a09fc7872da6326c09f862691f70c7c479c0590fce18148e680c1113e2c54478ce4b11d7326c5058d9e91d301649f8832700b218148e6889f162a1f9c18c80ef81de392a471cc9b1b3e38ac08293950b661eea009c013000e05c209fc8db11c245e440f8125171a481c0428ce281df030468788e301de04fc50584d516b5238eb6988b519362384505881f29462d6a467cb51010a32ca45dccf91966340406895c4827f2cd464b8c49186a189c1cf88e08033006409f936889ff420c27f48b590561892457c6271147236c450d17914e6367a44fc0590c0a1efc44dc453112b4b44a578254912751ec17a8a2484ab186c9a0825491231dd43db488d8182203211fc0e9004508f611e823f08d120ae2f385e91c3506360828d9e800b063441580048f2b4d3c450879490f35a9ca4b48578eea0554a8c475f81a21bc416e41458ebe05142af48298bda17a4601429b87ae021435b84ff05360d5c3db470d8e1a1c0c11846e981da11b2359c6b30dd21ce21edc33707960f6a3b0c3b50ec2572a409c6b72b2907562148200830f29cc8bc88db0c1a536202cce51030e0c9402c853503a91c4e32292ec872701040f441d5872607e458a871301ee1c5c0ea8e271d1e357a0eac1f903aa214c7f347138632061e02c8535072601640c387e9065607e431ecb150c6f03dc0ea8fee8b531e0c80241879c9e2c540c38393064e10c471596411a1d0e4e02c85351836016441494730a8214ec7158dd71c9e383c21586b522f9096e21b825a85c3496c47b425ba31a202ca4e41879ac238ac47f8d9e82b752c41f78332812703ac8e7405980b20c9458a809306321c4a049c319012620a40dd8b15044a056c3068c971892548c5d3415b8bd618dc312839311ba10c4a4a883d22f61f2c1de889913da584c3b28d2f02923c8c69d844b2de6060c0c3815b05c1024e18c82251052024c98696d304b5024e18c822510520c7c22880930c1a1faca2c825a8127325c0498c3488d31fe44104393982e5c4c5e5425b8bd6189446e917b04b619a4727425b9aa64f6c697405980b214dc12d43718c3638bc3018377044211a4519425b80b220a412d8b1506e2047c6cd8e471ba21dc41c985a91ab90e4ea9182bf072630522d4cb15023e37443b89175182a46a44968801064e342c2bfc6b707aa1eda1b8cb150afe0dc431e8c5718920afca918669174e24bc8e78871018223da2bfc5eb1b3a5b4464b4371886a06ec58a917510ae15fc1b883e50b5115fe8ba857f10ad1a8e84093b9212916a62f5860d1d06189446e917b0d4616a22bfce612792322a1b8c4310bd6183474183bd0c4a27fc6bc88dd08965bcc41e917b05c2061c0c191a902b50bae14995da84b7114c4148b150fd6516478183711836096c6b095232ad21dc46e9425b88a6186c21a84672b224302047c2e305d6109202cc0590afe023c58a825b1c55023e2bf8b15086e204c08f8dd12b2e1e0c197832b1a16597c0478d5c9027204c58a486b885e0ef2409c5eb19365b446cf457f8afe2c5419580f703aa1d447f7457f905210dc2bf8787293a4634195880b8b92404a2bfc8631c56189c46e917b283e358212dcc9b1836367c0678105101507560ea80d1019e2f2a0eacd4d019a300a02cce4f162a016412d898d19363a0c0ea8327198d096e12d863d1b36389447f8d5c84b7315c64188ff1891024e64a8c83191617ac04941d58bd63a0c6c58d9101271adc376857e80b320a40dd84530fd6186cb00825b0aa2460c284879f004a12b404f852b0a4a00247c790d3216a1a3ca668059115e204c049827f2e020754860486388a620bc12d485f82ca078a42bcbdb1d062e9a429c6ed0dde3532417c16301d25c72416c3d120d120a63ad8e50904f02c47c84823819e202a014c7c123ed0006000802882b700040ad47f380021fca3b5c0010ed5097e000825e800b000400247fb80021fea3f6c0010fd9208600088908c7f000431f4819800223a23fcc0010ff11fc600087f08eb71d6c5c647ef819e1eea3adc7ef0eb520460438122901f0afc4d5480d810e0492405d16f29691fbe31d85410c7614d43f747fd8ede38e23f7c63b0a7618ec58a939f0182393c7158e0f0dda021c3f747f58bea1bb43dd47ef824a2084b1147dba1521f6631990a28f8711e42b147bb820a048440c881b22f222dc9e595788f4b17e49e847879be61e7c1b9c37300111ac63c190bc8c771ac4112863a8d63394431d8b15171a1ac43b3c7eb1dad1ac63ad832b1b3e10dc2298d6111fe1ac4715475b9836504c71c475588562c2a14acd0f1bea0f3412e808505291d4e327907e8e8f17b460c463b8c76392a389ce49023e37447238d5d27ea0c7c685464f88ca41c231dc63b19360c943278e508d470cf49f5463b993618ec728465daac224fa327c60d1c9e5c4c18c8d608c7b183474197131a4118ee6cf85eb2da22c5231bcc492e26325a30ac3bd16fd174e2f585bf9e9e263a2d4c8991add15fe3b793f68ad7515c13a8075044114b635b944f07aa5142280d2fb0849130649f96cb055112e6a3780152389) (q (ReplayFast.packedGroup 6 0xc9c36684650d0e1fac38786010e361cc492f85b100391cc6300870f05da553200ec61d065615443668f872126406485b90b900a62d1c08e87311fc642ec17692bb0a2a148c83a903b2146284c00e49a78d065b4435a8cca8d4b1a9496d499fa48e51ba4ccc799077d262e2ad879c80f7129403d45978c2e14240d1811286d310944b493bb0b2d0a061b482810512574a140d0770502421a096c2e305da43dc9af803f2b1248cc1e496c48197032c0968289051e437a266c98b05d713341758fab051643f2096c12d21e106de0db8f86932f424c7c382872109265632092fc932317744b4498b92ce25da4c2d0b7051242124c1ca63215525eeb428977987a5b44667485983ea21624b9ce11201925c68ee9457280209d4a3495ba92df332cb688c3892d750ecb41817092b3256447849698bb6563c21240bf804608fc05f4965aba2497c412804d05c600dc2ce40ab94a202acb62495f809a10d4171937892bb06944d0803692b32d24670889f1a35254e2d18a5092a30cdc0a8954e89ff055427f8620929b068c1a348fb91f643224a4c0c12921251690291d12a2124ee38e921a926f5444589492389121a044e349158d3a166247ece2302a62df2150c601054123ee25790b48d23378c7228fe9184d12663a890c0892f5a9c7f44313816623e4822405f8932457424b805f211a1a44811831321a5121e24388fb095e3c7247dd0ad096a3e12243d0a1214a12cc7c1441f81da13c4221870f236218048e5954d090e0bdc3c2841f24151c6e0fa871a90ab18742a840e190aa038401148f9951a2a9c549815115dd23ce8ba855091e333146198e831a0d238e0ce819311c51c0e38188eba6ca2892474c6ed0e69238e11f91c49177172c99848b58f06489c86b485590aa008a175c2eb099922be56a86268acf1dbc2b348a3809a577241dc0dd1075083e2e5855d041d22862ad8596913f055420d48938c4e523c0924855934248ca41dc0e904a120ae2e680be905300f44c44813ab665b123c3c0dd079306741e4423f81ba08fa39dc31d172918e62f386388e230d0c4ae435b8882172c2ae835b041603a40b846fd80de5502351d203210919ae2f385e91901193e2d1958c8c7317a471144c3833a4fe21e4c19300450db62f4876f0dda4854496892f1262231445c88bf0c3e16f42dd8507285a54621b0c8df07aa1adc9d642ad832605740f142958b46008c1859476827f0f244e5410b81de032402c94f7162a042c18c836c8217114c58a80c900b253dc0778c1b1c56042ca2c813f0c4d042e58a80ef0c3a032402c94f70216306c22981f30f7e130c2d59001064e0a5419e82f0852b042c6878e39171a37d40a9808508e20f34ad840c980b21f9c72580c901de2c5460d8295044a5b4ca4a8d60852b17b46b094851076228464d8453121a248ca4a40c9863201643f38b1501de392c3f280c9052a113c1f283271c9e343c35b82ad1bae0f5484a89f90d9a137c0f481e706c2066ca5d8eb0855b575c15642959c9e367c2328df5064e343c1e7825d0d6e1a8a064c7e50fce10e414a844f09860f741938c1b01920ab64578c9a81930cf41a482d10f7e1f140f9874305e20b9c17185ab217241d48498fe30cd603240678627048e238442a880311f218e437e86d10e6e0a3c68742959836393c6cf8df5171a189c4708869052a193c15683e91a1d193e1e8808510250a565c6862711c221a46fa83d121260c9c2d784e109be0a54687823724bd130e1568c1a86db5b4c4148c9b11461892156cdd714922e3209fc8dd107a0e3c6eb410b9836033c71540ef80b210e458a8605113e03bc0859399027e0c94b738f2b0a821e1c64d8d611b3e2534715413f80b2042ca40860528b603bc8cb889f162a04fc156836b8a6a4e02156c05902164fc209fd4810c0a516c8cb813f031b51b49c0413f8c0a4734060813e82172c5402c843901de18148cb91cd0fce1f940c6810b089e0f94479831f295e224ca37815d018218140f887bf06d603ac01180b9017600a42af85e30c120ab46e88d0b237635721b5c19b282e59ac1388419068a245c18a80691d62343a156d46f029220ac31288dd11c222dc461881f024a01f41568eb124be09cc28c42ad9056336468084c30eea22ea085c18d00b21f943f3860501de47340609197113e10e458a88f108a2042c3029197239a03043f388f1295e224c23287e51c9e51bc0ae8605239a10e418f919703e21efc156949f0eba213c68786b71d6207643889351216d0ab628b8a24821751bc30281f10f7e551405c84250eba4e2451286450215063602c8605239a1f9c060889f162a04fe18c88f081df016430281f108724734a3780ef0fca1c1ca2d948101721c1409f844f00524a54233413f80b218140778f2b113e5b9c1b68325162a063430e85ab027d06362a08786827f40640c68c9a81df04fc47480ef00b210e49bf93a707e20ccc302945b290219ec8e681f10f7e51b41b695450e7602e49c7413f80b21814077945b0dbe4734060889f162a04fc0a5831f1936367c226853511c504fe18f88ea81df23a402c946f162a1f9c47d80ef170e342c6ae83d9023e4e943278dd081df227c02c8b1528de18148e680c10fce23ec474813f01de22d406f82ad274a0dac5b38b4316a2233e1ea864f8472193a1b5c0c109aa343a156d46f0c0a) (ReplayFast.packedGroup 6 0x58636684cc828f066436683e521923e3c4b889e90516269c20f40ab8c3a570202fc61d0b620074860402593161662001c327003a10d40558003090e01a40128199245204640fb84e3028e4e64a2b820e804b000c4fc80ab000601a419380a92d06114c00e84352a76119ca5083f106920c8419590c920fe199c02f4003804a000c05592a703325a0c00e81ac800700940cc80ab003a0cac19384350c3a25dc00183e528ae43247c7828b2119000eb4182eb141a515c0398f2d104a57344ae80030aa10096055801d02c24a9c0129683035b0c9c77f8f8f211a25dc1438939213e0b8c924845b13490096195832702c21b3425084ad01564a9c00e843505a2114ca50859708ce0fc40128349049a423485a8939265641fa0b0c0ab003a0c9c21a81ad1dfe05820d6c0ab003a0cac193843505a2114ca50859708ce515c01283f1049a251c42a90c913d241fc25684a111ae4bc485a41619e063e3c864897705160a4c846909f28ae0c444e440ab8156007430b832b064e10d430e962f0bb217340d686cd0942138c26f96c50b2609f4949869b0fbe1b1c32286790f3a4afc1d5816111e106b619580ab0c3a58bc27c85d9035a095c2a8809f0792254a12bc1ad065602ac30e962f0bb2007430b8327086a02c41b184a109c25b142c98e5f124a113c1d58466835b0cac055861d2c5e177c2f085d9003a0c9c21a8e5f12ee015c17682e50c2e02444b889c9076a25920cbc697093d02ae29580aa828f0f941f5845b03a2065a014c44f005102ae055819906560c9c926873d04ae051c1768e11236e06b212bc3270656493439e92730156066400e8435105e4e649f8877f12e24fcc12b81ac832f25a44a940ab86560c9c926873d0156051c1768e11236e065a0a3c3270656493439e814708a6113c22d8971064e0074107d09f219242341448976828f0cac9268327003a10d40a384671dfe408c7f7881504ae047401f8f8e828f0c9c195924d0e7a49cc0a3843505ee26fc0cbce5f035902ae193832b249a1cf430b8147003a58940cb844f27e225c424180ab05da06b2055c3270c2e589421a820705ee01240558256832f185cb1281f1064e0cac926873d24e6051c00e8435032e0bb41799421035a25c478d89c9076a13d43c08a16835b0c9c00e907f026225da0cbc6172c4a07c4193832b249a1cf421a819728420bdc0268425041e06b4123c971104a0ebc1d689b6841f3a7cb8e41ad83e201342129273249a06b419e8367120a285a0d6c257007e0bac4ac419786564fc424141478826065c17282c708320074195843508ce3fbc42a9023023a3e3c0eb81d1028e0c2a0cbc2e305ce0b94164832b064e0074ab6819706924934396873d0d420aa4867805f0cc2432202fc2d10ade3fbc83f8855006212b42508247216a2144909805e81570c9c00e8435040e4734b058fef2046172c08e8f8f2bde39b4055419785c60b9c164832b064e007421a924d0e5a1cf425386a1070e397c0cb907f026225ea0cbc2e3082610641938435032e0f0c0d69609128e25220cbc61705c60b94193801d086a0fc410781971291083e2cc859324ce083a1c3d49f0fb9065e0b08387019502fe1398998803b0c640cb8199017e50ecb4180fb003a14f42d18327086a1874232845f123a0b04a6a9209248a10943f58977238a189c470881f024601f40f381e9033e05cc1b289711d6102fe00e853d0942065c2d1843508ca117c36e819f29f6079c4a985dd2c2200f404c85d90aba268405f81728dbb0c9c0cb8199003a25dc23285a312e210420cbc01d0a7a187448e845f08ca007419381970fae1fac36e94572dc601cc79694a104f25a0c9048641015213d412b925e8dbb128423284350d461b7403880690d92166475895d10b964a4c17787e28dbb1194351851f0a5610d4a6a89b91d62574417782e30cf2257c36e86c7046a193493185cb0fc60d9c3c249b989c654ec14047d7832e0074250861d123a117c2328327086a1f5c4b8897d0bba138426f925f05c626dc77183b4936f25c496d9345236e49349ba45dd8c2e16642ca8813075e1aa42ee925292fb25c429984a10c2e09f403a91b723f256ccb1785930bc213844b247d788ca1044351c4e109be5742208d093210a26141438410832f0c9c4bb8327003a11944be851f01f6128430b861d123a117c256843503e6165c28494a112e21fac338861d0fd605dc2b7949101822d240cb824d0d4649c43eb87d32d311a8e84986a3215525f672f897792fa25da351c3d10d4526be2f68eac92df2ecc66693c9198923c6730897d12de23c44db96d1198626bc66649b7986230ec4d7c6ed2ce9065e31388df106a03840cb81c693575b4464449a98c8a46f24b3d2bf2b721d024a4d6d712ce189446e917b1292519c66696d11875252665e96d1185503861e883d719a10076193801d01c2121eafb81990161038600e852b01f61874195855109e20c9c36684650fd61c3c8d8873124be03840cc9683231625248e5441f99825b4461740e18d9a18744578b470b62578200ec61d06561544278861708ca0c9c00e807d01621fac38791b10e6203b48c591cb0182224a00ec6170c3a0cac2a884f1064e1b342328687003a1fac8d886010e621c6c92f80ed01c2462c254848719e903b638780ed083e059ca8f401d8c3a0cac2a884f10c2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24fcaaa966104e2069401a47d7a7a2540469b479d885a035c3adc6f10e7b1cc443994248e6317a445f889728611be6a3787bf086e07c422783a710b23bf236ed1d11d25170637893c686c71bd472c413383d6210ca4240018002363c31c800116fa04cc00083630b811a9673086688b8300040998003161a35446058395ad4e52121b1c395161a0d8c4d543958c2e000c3dc8b0d1aa20afc21796d11912589407d8e2329420ef49e68deb0b82249c22483d1111e21d41ca93b68d430ef464043638ce238d2099c0011b1e18e4a828001191200045be8001066238cc30696f52d1e0d8c0008deb000214fc31188df10022384401861d1c1238d435a84390d42302c302820d0e721b7c51287650b621edc09980788d43188c46f880111ba20f40bb95151b8a0f7419e893f0f161ed43d783d9037e1d9467f81ff26ae10b46a843638c1a188c46e917b0cd200041948d5081572ce4b708bae8003000405586a10d4a1be436e80d106c6369c3788da70bd21874313949111ba26cc07d88b70e3a141c274962e86c717a41b146dd8df21a9405580010dba2b9a37cc6a50d4202ac00180011a4a349c376862711ba45ec90a876f1a3d1a9600080ab0d421a9437c80d10bd25b44a4880fb1cbe23fc65346f98d4a000c6b686f9086e35ac1b68d5a8df3189c46e883d22f6585c5e786ed242a1dbc5e446a580062b5c3528b210dbb3984a0f46a580062b7c31388dd22f648543b78ad88d47199c7f746a1ad92126234bcb21283e2b82333c0d12d111986653941f18a117766d5941f1a5102ae29f80aa8bb3137c92f4527865234a2266c4cd194d02ae2a280aa899b2264638449faa02292469b40ab8156187400087ea88d71bb43788d4080bf03dc2358fee800300043f2805f0155000602f800110a904de5fc95011a850006433805f0c3a16c4860862711ba20f40008c252a020ca46b54001aa0a046c24f8001093e017c31388dd107a18742d895050bd20ca4232813708fa424c2268079100d12de19686cc893f189c47088b311ba20f402f861d0b6254142f48b7716722cc45b18b850d6a183422694bd100e0e5c7f48b5508f612dc07d817716d6124c4098923295649348df9132890f0f5c7a3405f8a7a017a23ecc512a022eba02fc53f0006128430b85e90c4e017c5748da91a521bc4068849f1365017e29f84870c4e238440180030942185c21c85e90c3a1334b68847d163e2b8402f8605062603ec38e8cc92c5d13364708803157e32942668c5089eb1bc40688526899b0c4c37880d1093f1c7418844878a7e000c338841f08fa189c470881f0c2e120e09080fb2c4911fe5d78c511ebe3292000cc5f140e2f8c0008d9888fb2abcb548ae088d711ac06780d1178111aea698a9e883f2c2455780d715c110463ba8a3a8067002c01943df88522542070c3d901c10dd61ba88a287870fac42f43b58f8a1d6a1d6d50508d50eae0c986f884d31a5c13443a7889e13d2085c00302150e1e22a83de86cf10b4533417988fe11f423440018c1a17a431288dd107a236c8bc8471282203541f994bd043205e400043638b6e507c37a85bd27550d6e37896228643030423843138de21cd2128c2510a110c4646e948711c10bae6b586ed1ad909668c18413105628ca022c259009201144c442e5807620a2164c61727a50b1eb2e91e284fb41c492c908e80070c6400140cba3ba032cb624279adea2bfa001c32b0005095e34e8592828f515c0a3424796422ed4589412da236454a076c9572119000e193812d01da000c56682470b464302123c6cd21921adc58f40ed825a0c9c07685a304ae14cc1234257886a25c42278278848f03b40018b0504ae0c9c0968acd0b461194b3f40ed8c3a1fac30b812d064e000c3668acd10aa09f44b883e5048e1cc407694d084fb000c30e87eb064e2b3436684650e620a0213cc19f12e220942ee95fd0b31095e09685a30942185c193924b04ae254c2c9819f2bbd095e250812d0332000cad980fb00bd06b630683bc80bf2afc02f844d15d105862278f48825b04b41938003086a05844b8844f08ce06b41ee835b062505860968327000610d40b094f7159a215412b844f27e2119c1ee831282c304b41938003086a18740b090c10b62095c227846707ba22d212bc12d21820c9c35183f11dfe138422d8815127106b64b88617104a4b641d3859c825b11940018327035a2b3441284350c3a25c4a508257016201b4afa897d0259095e0018465064e06b4566861d0fd6095c13c84df048f25c4a50861708be11943df843524be0bbc1718ee312be0ed427a824712ca5a0c2e593330fc509e68498f8705260a3485b90750cf24a1212bc6cd10aa1cc492f420f816641020d6c003064e2b3430e846508221a8c2d8416195922b145448acb28262a6c8ba836d1585051e95f961b12cd04b698086a504f1032e8ee969280bf52f455f40038632000a00ed2772599000e00e85330005007600184f10c2e0c9c0a38487003a49744128530803b05840a3805f06560c9c366801d0ade032c0ec81d32192427c846904520ca0a2443040cb82c20c9c0a3848700be000c8ba819906561b3400e94f7035a032c177812c835b5a0431388dd22f630f4b68896e82c3051c02f801d03ba43020a3c01d00060c9c02f917529ee5a040cc832b086a051c0b0939912e1) (ReplayFast.packedGroup 6 0x45e4a998cad07fe0fcc270c75f099b0c7c69443f5863e149a14dc5e90c16188446e886d1a3232ec6708c3d0de2034421391771959072603f800101de09140bd86bd01e506969cb808518a20f640bf81c881e717a4305862111be20d446e917b0002187414d81a507ea0f5c07983e3099a1fac38b8137224d13362f4860b0c4223748bd88df106a0a6c19783f481e7182c3cf80f310a905ee1228ae1000201fc077860b0bd2133458f861f0b6e1bc44708b2110064fec56684e115ea0004077860b0c3e236c466817b162613b41d68abe89db05fc33294eb15d21e2c1c344e1899a2c7c1228ae10de2000403f80ef0c1617a430f88e110064fec56688dd10da16dc5908427238a0304a12831f15d11336122800100fe17a426680ef0c1617a430e862302f623741ee917b0d2e1f9419785ab159a0f6488e44cd95ea2b8400080ef0c16188c2a388dd164221b430287e5238a516c19780c10dbe0c5c56642558f7e181444a424580fe17a419584cd048a138433e87bf0c0a13b422992d12c160952276c32709d919f6000863689c3000407781f10c3a113c19e84e10fd61efc178867c89c30c641ee832729621382122c07f048a0cac2f4800101de182c31188e1103e1874a5180c10cfb47143b344cd800201fc07782450bd213343df86050d121e7c44d867d0c16188c46f88352dea36c41eb958b28051a2630287bf089e2254077832b0bd2182c31181cb064e0c6427044cd865617a43058623099a072e46f883511ba45ec042829b093e0f640e481cb02fe32922bbc79319d513b661e96f519d513866678665187913560c084e0899b0c9c1facce10a8e346a14dc08507b2072c0e4817f099909162f4800100fe03bc305862306562c7c1228b21064e127c566424587f22c4a0bdc0ef0107192457f407f80021ed414d841f0bd21f5c1fa83490e7a309460d89a317a6182c7c986f109aa224c4d988db11ba2384041807f119a21b445b880305b6141c28286b30e72091427584ed0d12214490988190fda53043c6817b0aed1cf6b548d610c1626bc6ad43f58c3a0fd46128bef17a6109c37884d50e7a286418f8be28faf107c3eb84d5065e2efa3ebd6a72a0211c46ad43f58bd25a9c3eb429b8bd21ed4085860b0c42237c41a88e1103e237441e88db11060a6c3ee83f5064e2efa1fad4e107e60fd44e1832719d51f7604283d9039206043ee8bf885370cac2f487b50216182c31088df100220d446e883d00020a6c4148327177e58640a98d0890530214b1583d90292072479181770eca213449f429b8bd2042c305862111be200441a88e110d2207c30e829b064e286214dc0850fba309414d8bee8fbb033c09247b58bd200045578b152a16237441e917b2a022b841958b1f0ad22c845578001162a542c46f8801106a236c44187dd15fe06043c983d1073a07243da828b0fbf0c9c56647dd80022c54557950b11ba20f49e88af506562c7c21a88df10020f7419e8327159a0f6435b87b50f6e1e2c3b2893f20b2131a35ec61d0fca3b5a0e5c6bd03951cd63f585ab22b51af60e4814902ee140a31bc61d0ecd11f658a80c9021618da1e9c54508fa54141e942cf859e0ba447543d380020f4a345d6f51be917766ff96f519490f4e2f48329065a0f4c19196d30bd21a2c30f88df106a238440188dd22f61774a3781490d7a31441388c3c8d7b05fc33281c707b2333a2eec5e90bba1982345d6d31ac2343c37894d908071f7447043d39c9e0c8c2934359884e0f4c11c831705b2030420183588a4f32943328da888fb5414000868b0bd25b4c31188dd107a149c194847c8a4f17a4332852706462f8a293c3970646149a345d6d318360e5c1948d608d0352bc4cf45dd8cca177233ec0f318ed19962268cac8b7345ec3344001806a00045be44e1810a0f340e440018fbe20a401a8e3309c21f7c31388e1000600d40008d51073e0c7c67f44e1806a2c3226ec98f11a619a2250c3d1084e0cdc0aa85b8806b000411284a1006a2ce2269c67d0d025bea250c8290c1a00d42f4861d0fbe000c31288dd11c22e5454b8b55116e207c40184d2893b0cb45a4426b81663f3a01ac62710521f7c00185e90c3a237447088b7103e200c01a826b18a2134c652426b806a1f7c55f403590be20a43ef80350002000c46e860d11b645e4903826b11c2200c40f88b70bd2187424e831f0942134e06886f10a0e048439a84e91275128665d849f91be2004470880327f61adc1ec86df09b91276470881f1ad64e5c18f8d1884d7000c17c861d0fd61c5c42a813722b6154426984df095a1284270913d22c645347e28665093a1a2c1348085115a441c47a826b0d7a346cb898cba826f0bac2db86f11cb100d642f88db22f2183490388e1103e237441e88290fbe000c00082f90c3a03dc41587eb0f7e10e420f81371d16154425684a11fc209a47ed826b006a54049cb8bbe806b237c40088dd107a2f4c6b5849f006a0e9a415c00301ee20aa42fc7df10520004470880300062c7c57086f127f60c7c566485988aa48d242ace010b6e350a421ca9901ae2ac2415c41f1fdd20a6192800086b30d644c444dd89ba28920d2c1a51bc51f7e19180008fbb200c9fd42718de24fea0d2d41f113234da09bc8db11ba45e441e9207026d00d61ee833d08a232ec1ec86b70f6a1edc3c5876523ea)) (q (ReplayFast.packedGroup 6 0x43430d9507185a101c0c78195042e00cc12c8266905b1e7c0048d810f26367a415c3bd17b120a66b087931a85206671587931bd51fbe1718b968fdb0b8c5be47e185c62d8a3eec53705c51f5e1de8d988f9f179c6cb46e98f7e1ba23e1c5ed0f6b179c60947918eca1f0a3b3cd5b2a4a304a3a9cc271ada525c5904249849210ec1be935702921d94b7c4227844e0712127c3370892093c44247419a66222caf1473d886e597a39ac7cf05b10a5e3f582968df34f6c3bc815923810e660c483992a8506460c8942e851f14e4147832d1a290a3e14783291acd0a3e2a2813b05a21c5c7168323051e377409d82d11c5a1c5c11c87eb21e50a3e13f931b273a0a5c9d08465050d0a26005800703710a1e37c828705120a4c7d04287a2060a1c7e0428d8e6a1cf4146828f1f811cf67d48291223d1cd687290ef05263e6237cd11f1f520a2c87c448d80961232363cc4b0e6a31aa09dc329027513d6a7e84f48827104c20c83e7077116760f181df014a169a2a4c61707921672234d41b1121028e0ef80a32ca90e7621f959c869b102473e42cf8212041c2344261816640e209dc5450276395210ac3dd067a5a7c36394db0d360aa20e3c42d28a904eea828d67064604ea0bcc42d067a07fc0a4965503d215242d3413b827605e4a38826082f30cb40bc8d151bba08e41ea86b7069904ee6b38ca10646071c5c98da51bf605f41e8813b01ce308421697171c7d04ee1e88a6d1c623d7c610946f027638fa0e3c323038e2e4c6d282cf042a3082167c3dd0f7e07c419680e7074e471468a8e3105d20f64b2741c78646071c130cc211b4a08567af873c838f0c8c8e280db238a0b3c37c417988ca0a5a09dc1490bde05f42258a43038e09842dd883110661e3c3c891790586230c10a8565020e042409d817884c317bc0be844b1486071c2dd8831106620e48bc88830586230c490821507360e742b294a5020e042419c826102f11cf629c8e308e6b08e461b43738f3e0dcc6fd4005829a0012388ccbf04e6090a371c70b0541111627c8740808b1114302942700891b66af887e12a851b5e05295748dab08e4672467d87c219f2369c23921c51af63e88c728d134e449ff8a108cfb0cf4b2546498b4e078a31bc15f02ce008a275c3830fa2547a161c4eb0e3e1b8c16186d28c43155432845dd8c221efc2fe85dd0ded09ee9cf8063288619ec3f385fd08721efcaa289010e2a02e405d86530daa09ea2b3c5550acd149e23d8ff884a31864128440b97261504205447d81ae57a4a80440b972611f420544998bba18d223ecb7d0a86149c24c83190c26510c36f87e70bfa1efc31a8b31152e17dc067847d167207cca8b970d002e177628f92708a4f510c24c82f3273d12665ca8b7d09321efc2fe84390fce510c48080630cf61c5432986d50dae1b642938b6316623d7c5aa44998f7e17f421c87e728862404031867b0e2a194c36a86d70db2149c19180f709322a445a78b2b019a0c7c3638f5d168112663df85fd08721f9ca21890100c619ec38a86530daa1b5c36c8527064603dc24c8fee8a4f4e7c13dc27b05f64e7c0f886130a86178c72e96b32aca51042af427b83e2114419184672cba404c13d831485330a6417e91ae89eb4dac17b44eda0b6284a270c2c508aa1c4222bc5f70fdd102e5c98b7d172a2e5c22b8b55085e45f429d840a8933126406880cf1649126654380d71515115e5be8b950932115c17d8b3888af2e5c2a1845689330c645cb86ed0bea150c22b939f018211f65b187bb152d115e54b8f9d1661102e35a8b76857b0af49e843d387ea16d4b7a4387870e2f9c0aa8c00870f05440a98dba85c7000403f82e31bd6192471542e3889e000403f83d308ae0e1c64482e304aa302a171c07f00020f4c22b8387191210e43df8e2b0bda542c46e883d11864f446e283dd067a1d0c71188fd1282468c6a8876505c60dfa1c3ce2b0c1638cc0bf847d1816102c31c8e231f2619942aa88db1b1e23342ba878b070e127c67f440b9c5611f46058e331b8a0f5c2058b0d0c4e236c24f917919fe54cc18f8d8e881737149f6832d238a354467f8789081511f62f6950b195a23741f9883d2822388a22bc00107a618da205c2390ea50fd6225879324010f4e00086bd00fe38d4000807f1c56182c71183bd085e0cac6a842db95ee033469c422782ee060411384571c010af60a8929085370974837424587ba4c0a0e5c00101de11f20e4c0852c410696171840a82f70b2c42c4137a48e50bc0b840f38c3a3b5a03fc3d3048a000403f861d039203cc1d6876681e7072407985e9000201fc077860b02f6188446f883511c2207c12281a5026e072c1f4829b0f3e17740d982bd18ee06043c9882c857b17a4305862111ba21b465696f507fe0fcc3af8d4285370fa43df85e90c16188446e88c310da10dc0f8833d074e0af414d8c51194a324c06886f105b608dcaaa963906f90a6e2f4860b0c42237443688db22f254cc65683f309c20fd20e5c5e90c16188446e886d1a3230f414d8cba826f182c000861d0e2e04dc39a41c9800218742d5849881e7000403f80ef02f6091407981c9075a072c2f4860b0c4223744368d371bc231c414dc4f51959072e2f4860b0c42072c14d88dd10da0fd42768c5101a2109c3789425063e317a276c5e90c16188446e886d11b6) (ReplayFast.packedGroup 6 0x34a46c0833d04de090c023877d0a6656644468d8684871efc36f87010486221a137c79904de0aa2181d179138a07c430087bf100e52f40bb8d8100cf03ec219844f067a0e9c49f8ed5021a1e5c2c79643249a1b6c4cd401180220c0c033424b8f26092a181c1992c0220b2133c5e717b1019ea8280111ae6004403341d183a22f82033c7e116c6019c8ba82638c4e042c46e88c308662f8c2f68263067a0f749f58d991b561444910426391b62334305825b9b32099c6c0406780ce096c5678b1505322a7ca8588dd107a2504571406784b6019c31388dd107a2f8ca4b8d2884b72ba4001825b10f234a212dc43303162f8a0e8cbdf0d4a2f020c7cd2710f22f82048cbe315d25254694406784c6063c4164011aa0a0044001830300ce042cb00879f0121056e3f59398812300243c98db0802300440338af480230c0c03381990022056c0e8843904b60fbc48580c900ce024212dc0110665074602c809181222fba0adc3030c3a056c1d687ea8023019c00881d12dce1f9407b838517dd074600883030332019c02c853707ee024630594951a6d00461818453086e0244a3787e50e0e47144858011039e581a048c30300ce0fe412d8437080e0fbcb2f83fb0ad60744232809083a307440eb8502880f1d44a5843fb9952337c47f8cd487f30dc418140918e9e02421fbcbc317da23fc5f343859fde0dde06780cd1a550c865f68bc32e262faa181c06706420ddc0858b6b17de0b8c31385ed11ba230c18191b10eca48846e7430386062daa1bbcb6b22ea0b8a190c06706420d9e57a8d3710f22fba190c3ad06ce019c1908af51bc234dc6f1952317dd0d9e033832106ce2dac1b7d6e705c50d9e5b58de317de504c6e7433f97da525469a432180ce2dac14c82e28027491c00996068607378c5f7836f1b9d0a6630d843711aa0ddcb1242678aaa087a125c3cf2811087e0c087930ae907ae54e8669155505d64528eb080cf5414033861d02ea114c219819928b2032410f81eb065e0c9c3f58b1f15c215cc30d96010496505457f879f0fa21f4c3c9833f219a13c43788b0c84bf1e4c57f41eb88a651640cc80c907d62b34aeb856b15fe1e7c0f5421f88a651640cc80c907d6187412f87eb043e542c470881f0ae6186c0b3824d230613ac07d8f70843f114ca2c81990192580410f425f88a60fac0cc832f0656575c10fc79f0012182ca4a882882eb07cc30e8453033251640648175043e0cbc4bf87eb0ae6186ca0a850923061f4c28f8934843f0fac0cc84532bae15ac5df879f17f207ae1e7825d1e5105d622994590c3a51c444e4067aa0a019c0ba845303d6095459841eb82ea0b8cb7381eb184a097c17184f10c36180431388e111ba230c22987bf03e6304c19f85e7043e0bc4236421f88a6304c40196e7184a087c36f82670e71087e27887bf03e6180430d85e30aa610fc02387650ef624d42b1855f043e11e400592572395097e557862711c2200c12f871d0e6e099e35a853317fd097e31388e11166207c2998bff10221ad407d84bb0926590a0f5c2e322ea0eb20bac175086618745988b9703d618ec113c18b000107ae5c285eb03d60fe45be41eb970a1dbc8ba860316aa546cb6d814928a5063e22983dd2ce2526a0bac2e30fba05d20c5c60325a2196c10641758c3a1fac0c58c25184e05d43058627021623742dc8bd28317114c8ba87b1066505d66128aaf184e189cb8988e117a6207c4348803064e0a645df410d8bbe13ca033d50500cd020629c82e280cf019c1718a9716fa00045c6860b0bda1894470881f019e186c24140678a6e099c30d84fb00ce10fc040810b162a03246b08175057e1b7c1b340818bda542c46e883d010210b4a4b81ff152e030e0a98b128103099ca8588dd107a1efc30d81f3021a02045ca8e43018635aa086c7bf15c22a5c58980c3864211b2040c6010f7e13c430d81f301022d54229846d2362030449a95852921020630d84f103e618043df85e30aa60cfc27d808108da114c1784081aa162374461883d0c1617b40f58d5b13e6054c23894112df2159406183fb0eca4c14b5b84770dbe26ca033c0592a16237441e8067164224dc54b40678bda542c46e883d22f6237c41a810d080e239c30581eb031e25d45cb8b8516aa10c4a5a96130f961f342aa8cef018200bc0618149029a1d943bb876d0dbe1b847918385101213bc5b78b4910421fec12f80810206062c24a8066831f542c46f883511ba230c41e88db10ea182c2f681eb031e29fc722855502a611c4a0896f90aca030c1fb83f307f64c1423b830301f6047411344778cda1c8438f88090ed220820c7d50b11ba20f40fc9511031e0c9c3b3429988ee021435b83d90531101e5ca8b1f1ad6396421894b52c261f2c3e680c102921d9436f8f23070a37fc26a8d18821b0434a4b8669163d099e30d81f304b3000c27885ed032a1efc30085e30aa609646b58d5b16aa054c31388dd11c220f4461880308e2159406084790a361b7c29987390d6a352a12cc25910f22a5a12cc87916265a9c4a04195800607e40ca82591ab60dbc5aa425983f2000c0ca8259172a548c54b425984b22c7c58986691252250212cd5232826390a0cad6a70ea5063e21885ed2a1623748bd87cb0eca20f4b09814911be20d4b888b131a123c8c26a8df0821b182ca4a8b208067))) (q (q (ReplayFast.packedGroup 6 0x5b4458f8ae11ebe2aba069c0d301aa03947478d3f2bb232da072cdfd2bb2345a06ac4fb0e2e308c5e78bbd1bfe1bd41e7909681a7113430685e929b252f446e88e1107a45ec40180d32a0215a46a095d91971034e27d871701a62f445d886ed27f5034e2e0831305fa4222033c0050122004403380d3065211fa069c00308fd019e00284fb006a0fac048801128e20394a2480e30182329c0338ab105c22aea033c8ff18a100160028331000a019c048826f01a60354001860d1aa2388c4358e3481ab000c306947101aa3544a4a8b0c81ab5a74b688aa481a74c34b73968101aa034a0c1cbb51ab5035630696d1048d034e001860d013655e4424883d04b21d4a04dcaad04f22a9a002c06704de024404d85391c6614e41f580e32d3a302c19481bb089a1834a5e8623100e041c08488dd11c222fc6a88a531c4614fc41e88031c120014b6c86b50d5e060c06a80d30e6e1ce43fd871f0669020646e883d11b645e421696d903fe030404040e3a65a0594a2480db01c6085c1e4809503bd026e033826f0122004404d83fb2d3a5b4458643fb84de019c0088091013606ec3e183fb2da22c4a1fdc3fb2da22c7a1fdd6d1155e5b44001844d0c1a52f43118807020e042446e88e1117e253c5708533107a200c2168b032db207fc00286b501a6053406a86af0e721fec37283358dd618fa13cc86b1539026e001861d232e4c342e694492aca58bc939924d28e21fac3bf93f280cf09bc04d806684b3304c4358bd283d711343e194bc832b2f14b898dfe80cf024419a825900ce17ac2f38e4480cf00040ca8003089a1834b6894bd0c46201c46e817722f61a1c59081eb03e2180c03342598002185c30e83fb0bce5b4413c85330b623b7412c8aae84f300043df860103e2000c22696d1297a201c0bb806780ce09e21fdcb1307eb1834423957884f309e454b426f80220fd413743f98ffe19a21fac3f50a7232221fbd471190e250c35043f59912000c986830287231a945d54385957a313c43c8bac84df004413783358a6e0002137c09b04de000c181cc51157e21e45d742e1857e0b84334426f84de000c6288ca70d4a329216fc3bd191d09be00084f1194a2afc59c862711c2207c40182678a66144c63f880d0d6a030439f873884c7249c497888f10e20cd4ab782de80ff01fc5c6425b85c62de2072c0e50215092615f9432848717b42f38ba484370b8c5c4420185c62cd20fec5eb0e8d0746ab2962e82af17ac2f38c9081b359b49a840d58ed2155c3c7833b0ead016e2f6844d0c1a201ca5e862300b6041c46e917b11920362063c0d502ae07f204dc539000102460178d728103052404d402f810200bc0088c5f0122183406380e503a1031e3068331018d07465f184310fad031e06381d108620ef468f97131b2907465e0842f1055031e3e2861d02ca5c7407187eb1de102460088081005e317c048810b0bd63e4c46d91791bee237400183eb08660804063832b03a108068bd93c927d60cf46bb40c78bd63e4c46e88c30c1a10cc3e28bd91056031c2b383f3067a0524403956107210746219930d02f237fc6bb836d1ae905e68cb85cf02ca07c41f58433089e0cf404793028123004401781d118bd00be040801118be36aca38802f06620242063c24317b50246195825a805f024406394710c1a0fac219861d105a0cb41948be3005e188c46e883d1a5254040bc8d8e818f0244a38860d03da0fac5f185ed0c46236c46e88e122f220f4461880304b6042c6fb8d991b5236045748555067a092466786b727f61cdc36f871d018e0fcc200820103fe53842e380c10292363c2748f230c021e4428d40c78866086410d817701f624fc76a86a9104a028e95c96030fc50246a38802f01222f8c194860d0c46237441e88db22f20fac2198d29085a5404b6c81ff1b1e03040a4809b0896360419e819f0145026e1f584330432086c0bb80fb03be028c04a809b083248cc50040918c1a000c048402f8bda099a002c42d2db2031c0ff802f0009090e5ec89ad17a9063e0c483f4810335cc0088b6301021f8429b818e83a31834694842f0fad063e3f08385048610cc0c7810b0c1607441318b2716c2542cb7688db11ba1d948bc883d1bee584c5ab81491db5098e0e88243070a063c001810b086605fc131833d07ba0c9c31388dd11be20d413793eb153e07245d9426f95ce0724666426382fe18740d9905d0a6616ba0e8c243070a063c1318b32831f10cc137860d07ee063c2f5898f2dea2374181833d07ba4fac0e8418f831e2b9a1c2c24307f2042c0b5860b070a052431188db11ba237c46688c322f620d41fd83ff16c2159c5ac43ff870a05fc656940307e60ffc3d494eb1b310ffe8d187cb1b2d0fee62e856718a90fe6137860d1a5236a4b898daa87ef2d7c5a5971316c10f4e0bf83d2870b17ac3e743039afe347426e8d7c84df317462d86a5187d090e62f87bf0c3a090c12d80030b5620b476e844f067a0f741d38327034a599c927895b1da9096e3068090848745d45b186270486179c6cc424391c2090c5748d291b520e7c667424391ba21b446d88cd22f2317c306843307d2090c077817f2a12096c6948d9907fe111c1f994eb0f160aa49a2826d0362493cad7944b1311090e1f488db22f22714470881f11ba21b4a4481f108660c0c22383f315d2) (ReplayFast.packedGroup 6 0x3da10cc45101c60fac10c41ff87d610cc19e816782ea5952006c00d11b9057e33390dd1889002e07183eb0015003641e80e480170894071861d001a079c0f4815f02ce086c11895f30f7e10fc0ba800b033a07fc94b86410d3e554492f4231801a430210dc0e3001a07a40718165044a087a0bac33d1b4205ec31b400b8372002c03a8174801b08940718325001a086c21f9471043e11442338231053e4cec92f95d106f60d94958830f2c06273a118c0e30c3a077c11885a30b021b34ae8830f061a0c14b24855084630a240058b7b114a4a14758421fadae2b3465d9495177d086e30e964c801b0c9411280e308aa0cf46d0821b0f7e10fc0bd86372b7e4dec4c481df02ee067c10a84670d7a0324b69800d05521e2c31388db119a53acae88ac517725254658400d887e1efc19e8273061e213c18295a90019086e22a8219864a1874219900882f707dc0bd4217a8924c34b59965d0371002e92f95d100ea06e494b800b265d08061bc92e48397179c542855525ad038e071834906320202071c34901020c94071416b99262e4462840e5975e2afca428c5081c703940b580e30396182c0c141cb85c600041008b7904362d445c5860d130105ae21f87bf01ca0004071834901021874191831f02d60cf41ee85ab1dba0e9c09a82cb025e599407a91c482d70d24040832303960b8c0b541fd82d62e32072c53901c9070632086430dc5039630e80e50b5643040e083dd067a0e24072861d0b560d240408451086623b43f58601063e085435e89cf1dba424ca7f90b905421df43bd88c1109e26143958307210a42ec39290188383039430e85ab2182039407181b30c3a16ac1a4808101920c7c232909320ba05ac0c083d919d5039607183490102187429985b10d0e43043f5846503fa14cc2d884f10c2e0c7c3f584651dba18042f1871b01ca0704186830f256256ca072c61724ce094c07241c18b6202c48498f87210a41744cb81c110b507fe0ba95d083fb180418f833d139e1df43bd81fd061e1c420fec33d08a210cc1dc82a90b0e1e6476e89d2838f25b446e418385c62d541718b7d0b6e1fba0b6c5eb23be48520b5c56f0f3e116400440a980da02a20b0c42d0bda07fa09ac33d0866213c76a40e58c021efc27885212c86178c39587290ab60a843858230804b00942ca40e386920894040c08100ce0244008816101c60cc40718135167205ac072413587ba113cb1340e387ba113c219861d201215bc09a80e316721134305816d11b62a14a858b2c82db1efc1ee833d089e10cc2b79179043205dc76a893f0d524ae43cd8f2306fe598432994cb02da0ca400c40e38f7e0f7419e81f106520cb430283a7238a51bc4e792fb01c6130209acb39026a05ae8bc9533152d058604080670ade00440d98b390ade18742d5905d03122dba09ac8db150a2e12079c8471bed039646d8a850c16188c2f58b82815710cc0b0408180ce024400880ab0cca039422780810bce17b42f292d11825039605586650bce0f4c6f840e38c964ae2055c2e301c65b9c0ab8f9311ba230c653860b0156324c1de8567085e05240b58c5081c715bc30e85ab0c1603941ee80f30f8a17ac3f58f93223a23741ec917b01c630f41938c5081e70b8c07982431f262ebc65388dd107a230c64989412442144462840f381ca0b8c6498ca722ea07c4227833d05c610cc0868a8511c2200c40f80e7194a099c55f40e59926182c542855511b6233410f8c7681c719a421782de81ab179c5c2408182921134305856f0cca05fc2da8a4324020f143c593452d9647d2033c0670656019c002808101aa0cc402c40d5a8e20cc43f296e70c790206008800500ce0354071808101ca18340fe862311ba45ec72887fd231d039600280d51835038e5d38081166a3264b69894519150356033800501020164073807e81035b9c03fc2e31719019e03383290215019e0488011000a326c226860d03da10cc033807f07d6020406a8d5f1c9a0afc3dc8e8f182e0594a2480c101c503566b080591ebe5c4c60c813528910206a38860d18360e5c6b0407f89f601fa033c0110122001464d80671c563584226860d01aa17b4b688b150102188a06ac0d51835019e0088091000a019c64d40d581ce03ba033c25b1ac2019c2f680d507ba1a2c5c640d5885a11342f6860d171a188c40396f511ba05dc6fa883d089e0cf41dc893f03fe1aa495c856c80cf019c0738c1a80cf0324079403590e2071a002c00500ce0cc401a40d39ada060c5e940358022024406980d5006a000c2f496d115c2000c2f496d10c1a026c747950107622c4201ac0030122004406985e92da22b8404885e90022034cb6884fb006a5124060800302ca035422681ed07d610cc15f80e481c7038ca0f40e596421a5c3dc80e3885e1bd413140d58006034c27d803528e218342f496d10bd22b8455794932a01034e198800301a6189c46e917b0cc1034e27d803528e20cc43f2800301ee189c46e883d0d465a2a033c09100ce001407280d509f600d41f5821701c610cc30e87eb27320cb44b880d2842f13ec06a87170bd25b4430e8ad71e5d035606a80e58652000a06ac4fb006a51c406a8c252d4e54046b540d589f600d4a3880d50c1a0faca6c88e1100614fcb5180e51ebe356c6a5847b0d6a12dc85240e597a60d6c5ff40d58bd2)) (q (ReplayFast.packedGroup 6 0x484062822d02021fca164c77507aa1aec234944e85571dd41e5874084fb2a1446e88c30aaa002c0e5856506aa0d5c13e41298066314206dc19f232102560108c7e80f751bc8e283b7012a52bc06d83c902ba12442d1864f0a9e0a5425284e702521c8c155807a804317a423d82a111ba187c2de85bb00410a8645b88c319cd0a7e6ea83bd1b8d09e63778e3484e731c43848c9284df0f54abd426789e20b22131ceaf150904360f681890219096e7028e8f1c2909660058d36849f00cc127824684a700cc5d7424f80662ebc24b8c92848f002c63841eb897e18920c7c41f161904ce5e98c252e26309a086c449066e182c1e58793049e0e6c2e28888806700cc0868225031e07ac5898e451ab6388c47f8d98821b0664019813301de182c112801103d6580400f860b1c02043448f920483d70eb4099418f86e204ca0b5c8c30e1100ce0198132821b1dd40864133833205ac099818f1c72356c3059494831f04cca828b1282d7304c099d50502d6002c0c7883d11ba2a140f5952b044a04cc0cc8e510192091a099c00b031e20f446e8a8503d6179c0cc84291ac2367c0648b151bea0afc7808337089204ca123c439273107ae0cc8dd6831f3fa457a950d1a6d05aeb0081990c36306c542845311b61424466817729d6055e3c98bf8821b0f2caf1400d801a4812072c29d0775034e3068c0b0147026c1968bbe81371bc4201861e801b5ba439c400b8692002c00880e300ce182c00680a30136034c98681570c4623748bd866107ed034e5d28b9b10d62eb204dc09b0692038c05180d3001600bc226800d00ce182c2b7861d0c46201c46e81770312230c072814902ca043430e843327320cc43f5410d97ee159c5f9409b81c6028c04d80d3ab065a0204dc34901c60fac005802f089a028c00680670c1615bc30e96d1100e026c0bb8165261a5c741e1965d0432169c053970881470d240058011014600340719471175d028e1a4800b005e113421f800d00ce038ca3883eb01a60cc4051833d27320cb410a86bd0f6a0d24033802f089a028c2b7861d100e05dc49f8907184a091caf040a38146201c0c48bf881a70d2400580e328e200bc0699697020a07aa069c349001600bc00680e328e25b4455740a38b6a179c0c78bf2801b0d2400580670022028ca8588dd22f600340b58ca6801b0d2400580670ade0044051950b11ba20f42f6800d01a65ae40a496d901825404216802f057e10fc43688db119a182c071861d07d603940bb8c93191246843c98c77067a4e642279303065a0e7499191cb0bc20432069c3490016004462840a381460d24005802f089a00342f680670ade038c30e950b100e23740bb883d2d72052407240a383f20d2400580670146182c06940a38692038c05185ed0016019ca8588dd107a5ae40a4861d0ade0034017844d100e05dc072c3eb0b39028e00685450692038c006800b00ce15bc072802f089a17b44038177297a03ec05142478a7e169a118c8cd0c1615542b885ed018e0b0c3f887fb11521acc357863f09361da423d81ca81470f8419e843f273224fc76a832d120e1aa441286bd014503961a4800b00ce00bc22685ed100e06246a1400d83f20d2400580670c160044006823101ca10b4a4a8ab7077a2af2072c349001600440724231801a17b41a4800b00ce00bc071844d048e0cf41f082312a16201c46e8177107a5ae40a484330cb908c62f681f904625b4446e8ad928ea2b7a123c44d0bda094ca85880711ba06248bd8afd27922be2006c5ed03f20d2400580670022091c00642538bda5b42123c253048e0d24005802f089a038c1f085ed00ce15bc7c9880711ba05dc41e8ed5127e5ae435481492572131a129c349001600bc2f6824bada22b82123c5ed03f20d240058067002200bc123800d801a542a123c5ed03f2182c12580f3048d092e22696d1100e06245694243887a0fb4121804d2605091e57f949517f1090e1f6843d067a20740bd8da10df6008a10cd69103bd07fe1758d50838351c4071400b86460c7c0054167814e079a072d681188e059c498880501c9059e5cd93c9189d002e071821928e207fc0058219044a2afcb4b8aaf01c61efc21f81670c1a188c46f880115c2237441e83eb064a54040b0814915fe2b345868b1f038213f4920957c843f1834a4a421b903e04920ffc0e3043251c4121860d048e52540718219087e0c9431388e1100621a440f81ff265a002c3df816700fa0894125821b184a087c5ff86b727f60f3c16a948c84971834a4a8dff176e1adc9fd88af0e6e1b7c37880fb0e3a53fc5f886172bfe129c150424797a6038c1f58219087e0c9431388e1100607fc996800b0f7e059c112824704361b346b59581043d091e03e8cab1a7e1adc9fd88af11261cdc36f80fb0182033c16d871d2c8613c40e0859b2395090e112830283ff038c00582190f7e10fc0b381ff0c1a090ca4a83eb0c4e114412388db22f237dc5fc424383fe038c00582190f7e10fc0b383eb08a2090c123c0c908cd090e11888db22f237dc6a14231aa162a145e44167867a0f840b341ff801601f4112824304620c940ff8247174e033444942478c163e4ca4a88df17322eac5cf8801049508c61128c4918523e4c46f8801064a07fc626824b188507fe071800b0c3a07fc781832511d9086e18581110a66) (q (ReplayFast.packedGroup 6 0x4fe418792050c1216ec27895190bc6231c461857b1006246439b88910e3a0f2ca3c8c77067f01cc1df430f8bce51bc0a491c501820084644877511ba237c461880114fa154c18743358bce03bcb69816b82d6246a187d46f02ba4714a5780df01d6329435a8302843f025458180950066002c10f8abf15ea183418743038f5e1e2c1814313865e2b2a187c01f16410c0e254854884a71fac86b421f82da0254019800b28de47140a480c10042087c19796e715da0b24561421f957e2bd4306946f0292179c30f88dd11be230c40082c90e122c5458f877528de05248e280c100421ad444887af078a0f2c3c58b0d28de05748e280eb07562b34a418afe82db087c0b685e7072a094c30682eb003e309a175c00b10d60cfa10fc16d012a00cc0058aaf085a2afc30680a3077a2bca0b6c09502da002c019821f092e2ffa0b6c5e7012a00cc17587e52dce03dc187816d072a0c0c2f3860d0c3e23741ca800b17de302c3ba80d104590c0e86e8527174505b6b738033001605b4213830301462aba187d6e70fca134c24440a38bce056405143039532436c55a815900410bae16f85e70066002c170860d2da20bac2f3861f11be20041ca8c2517c61dd435a87b707aa0bf618f8bbe85d70e545f742e18bce0e545d742df812a00cc00582de82db05b455042df8bce5b3c31188dd107a2bd47f48aae85ab36d4b898db6843f2f94575821f18c505b6559816d15d909c62f381592a56028c1c241938326067c1a342478d3e14620e3c00b1b9d02966ff8de9013633a2051c60d038e188a04ac545012a00cc005861d0146039c38b87eb065a1cf4123860d04e20b54a3280a485ab18743f594651a3509c630e87eb0e2e002c4a590ce849f377c16f8dc2848f18743f58c711912329c37a8955187902962db8cfe8147002c04a861d0fd6028c052878321ae03ce3b887751c89029630696811bc6279c6f040a3812a18743f5832d00161e0c052803301e60f940cf80a30dae0b543668683194e1dc48b240f380162ebc638842d194e30f411c8c610df2324a051c033048d025619880950c1a029400580a301ce51bc8e28149018201ec079832d02c318e40b0824f1c86008470b424f8c3e237445b86f101361414684847b19e905867118e09059233fa079c0e71b9e37140108db8814703cc0518c25092e390a051c0950c1a05842f4816d014505860798161092e14e471140f3812a002c13885391b89025605280330016093c073946f238a31c40a480c100f6322404a8c8f071a03ca052c33101490b66722829f85563802069ce4d1c82345c3ba82ab07aa08e46ff83e521cd0296170860d014a16dc14f80d31cb10a7e069832305c2183414f80a50bd21bc42db861f11ba21b41968dab084e0afc68d823905b10b8606980a500665b4c2db8ca685bf17a42db809b19bd0a7e0058033014a034c14f860d001616dc6f1429f98d2182c2db8c6e81a70cc4069427182da2fba069c0a50066002c069946f238a5b4c0a480c104e20a7c727946f029217a472187750e12232c1968881289e346214fc4270bd21bc404d875b0c3e237445b88c30a0e170c14f8a7d1a020c7c6c8429f8e120cb468442719bc217a404d832d19c10866af88db081e7109c2f486f101361d6c30f88dd116e230c28385c314fa0652069c0a501e605b4612816d0bd213ec069416d8c1a0e5a079c0a50066002c079816d174e325c3ce80d70de2315c398831f121209c461a416d8bd200cc305816d174a323c3ce809b032b315418f8c3282db00cc0b693a30d122eaa0b6c60b0bd2026c30f88dd107a4ef41968b9881e717a45ce8c6d18d21e74305809101360c7c61540a58662029407380f30016187438b816d032a36f470d8e271c52214c3bc87830fd645a20cac0e70016065410c8e1f1c424fd41968cf684331874155843701ce1fac9cc8dea832b18340738dc12e26370a0b6c0f3014a039c019800b18ca32046438263190503ce052946f0292039c0798e2b01ce388c07385e70eea1c244658881289e0cb467f40f38016039c6e240a58066002c052968102da03cc24b81951c6e16fc6454195ad02182c311854711ba20f434840f381e61534605416d97de10b40ca816d1b9d0656634860d053d05b630583bd1bc503ce00580a52d0200cc079816d0c1a065431188dd107a45ec8d48690832b00cc052800b01e605b43068195181e5c4c60841958066029400580f302da18342138195077a30620cac033014a002c079816d0f060aac0ca83e504310b6e1ea82390d6e439c9d0912084331dd430e87eb065a44ac1ea8bbe832b18340ca8bf682db05b46488c8f27ea0cb4619416d892e2e9c5d58bad0c165c4a079d68101e618345f7842d0c4623748bd8de3279a23246e540f398da31bc6348c670dde1dbc305816c814b10e400580a501e6058424b821907ca0cb47118d090c020f5411c942920e108662f6860d0c46236c44184971c7234cc6f841618a72302a079c0a500662ebc1968c9319361dd40ac8a1111962204a278c3c814b00cc0058c710c1a2fbc2f6862311ba20f40b08149014a0f9407940a58c3a0c8c048844d100e08640bb80a50c9103ce0058dd701e636c216acba118fa54ac63c422d88f64c1a0a7c7750ab2053ca8c422b87aa08aa062c0d10c46238440f88dd10da1bc404d875f024a) (ReplayFast.packedGroup 6 0x34073861d0eea1c5c3f581ff22d1008604a91c5018251bc0a480a301ce00346a8802102c2352c03d8d608147003412c4095801a096424b800d17a5014e21480a280a3092c694403382520036005800d00a200cc0628dcf0f060cbc21b800b2cbe3914052848480670254006803300161874062878301a6183407e80531c821dc412940538016003404a80c50066014421b80d30c1a03f4b898053063e365cb6894371415014e21b965f1a0e014c06f40fd9b9a5c4c6e540d398ce323c64893f507f2065435a88ff18f214cc64040c5801a014404a800b008a471406280d30182282c6cc831f1a12029406fc8cf20fd034e00681c6818b00340198c9280a300cc0068c93012a18340284095812a003458940a59b9e08e468440539b9a08e46834051a92a304a006c03300160034028878300a602942d18694814b378c21781ad18e1009630b802480a7014c02880950066016405280c5085e182c1de40c58bce329cb6883251b5502960528051012a0164305800b00a600cc062801f15e9031621b8783157a2bcc91382ab06262bf413f823907aa0f94b2f90e6814b014404a8059014a0314131860b05d5031602c860b292a309a052c60b00160404052897902b22aba052c4971559014e098860d10d6014400587830262031400680df00a6168c34a85a30c1a179cb6890c10122119418f82ad021a093a029c13101be01440058783018a10dc2f396d11bc6014c6d3831f2cbe034a029c00b00a2031409880df012a01642f396d11bc61e0c006815b0e2e014c18f8d8d0eea1bc486540538e2e2a1446d91791bee183421b85e70016597c02983e50149014e54288e1103e237446185e7037609f402980d12a6a0f5467e4053895a0494090807d005a014c07e822d13aa053c3f9415b886e180c105814902c1037e028800b0f060314006809515e62c74913815b0b46037c38b8ad722b1037e21b86031c5e473c10580df0292057401183c90a5a4fe4565415b812a002c0288af30262031421b861d00b20aac0ad8afc826713e4b174131818a10dc028800d012a00cc005878302621dbc099826300b2168c85e413398da0db42998c64826301440198ca6821b38bc8e780df0529031602880c50c1a0b7c086849700a203143068132821b002ca4a8320820321ac57940c580a20254019800b018a0404213827107222eb2080cc6f18da548c5ce40c5957a2a64559815908350146006853d001a179c04a803300160144086804528de52bc8e2814902ba03040988427018a32940f6860d0eea481446e88bf10da230c3848a7d01de17142d190c120ea42f493790b905a611948498295079626c405b8dff080a40640cf821320b903160058033012a0034028810d008a04c421391c5018251bc0a484ad0bce06ec10f860d0c4e237447088c3103e0494090807d01fa04043ba8161029e08b427280ef005a05b43f980c514a508b611c907520fe11942ec421f80a2002c0198095001a0434098842728de05243ba81610a5a03bc2d191c5018230f41f780a7063e079c62f83ab0eb63222098cde10bce31c430696d101220c7c670809b0a663712086c0510066002c0868131092e3092098c00b0066014408685e702621834b6894950c4a237c40087750afe0bf45f1413180a200cc170410d821a1834a4a8bee821b179c1ca8b9c80a3025458f800b012a003416f8033157e2bd4022813100a24714a37815d07de029c21380c1295e2ba43ad8b0d01be03ac14a80ef021a2bfc227826d03360aec1df841307721b9c11a8907268d0146005809505be51bc0a4805115e904c6005809505be04c457a416da8de05748e294af01be03ac28b82950c9e28941f28b7282630c7ca37814900a31dd42968acc801b179c019800b043e0034028813118fe1834b68920511ba45ec5c883251b0904c63c1861d0262183416a8e0b04a504c663e86a518f50146019800d043e05b421b8095001601148e280510fca0cbcb738325284252049cc907f2cba1c14a4f82750d9604c467a4051a38a0304a3781490bce31fc30696d1240a237443e80510eea513cb688cf5063e361a028cdb501220c7c44986cd19a601f492f86b703b642da006c21f02da179c00580510f0608b430696d10c3e23748bd800d1722378c3ba8606801b1874006877504a500362f3861f11ba45ec5c884370016024418f965f0d9a179c30f88e1103e377c66f86b5001a39eca46422d801601440b6803318e21dd411e814925a25c7430180c1045a16f465393ef191108b62f3861f003e23741168c86847b106c65341618bce182c0b54051843e05b42f3809500160114a3791c50292030401082c90c1a5b4430f88e1103e5234028832f2dce0c9466140518bce183430f88e1103e237446196d128de05248e280c102ba52bc1878775234603bc2f3860d0c3e23744618a7d0aa61dd446f88012da203040108051063e36a46c786b501be0c0c07540518bce183430f88dd118629f42ab814f0eea0304470881f291a237c40088030d9a34640b089db0d6a03ac00694910e6e1ebc83b80510dca03f4347823c861f5234048831f19c10b260b6946f0292471406080210066002c187832f2dce31941648c30861f05b404a946f02ba47140198149018200840058c710592322407587750c0a07c43438ca5187a1ad41f783350756))))) (q (q (q (ReplayFast.packedGroup 6 0x8540854003800a000c008802f04262f8a017c27d00a62d8a009c19901f9000e01780050022000c009889f0716304a029c2990145004e029811b000a004400183490376028c009806702161f0c03f8c27072a35b203fc0530006028c30087bf000a00441a481bb0236004c0f9861b09e2178c2a996a500b7016c3e1883d1186513453e8c1280cf28541138c128027114c3018437239e4b4446a801280b705540a88c1280a700140179505000a00445578497162500be00180a305320012001c05b0006014c5988005005e004202dc0050022000c006821504dd000e029805b00062cc40028011092e2e12001c00d000a0c9c00196011a360014008856b1c0208d412e89e88007001410a800d000607cc30d86e90ae5016e002801100a6016cb4e809b00022cc45be8a97048607aa02dc09b001a042cb4e8001000a016cb00800501360034085800100221e7c7c9800911ba055c41e842929c2206202dd6010105014e002801100a6016c1388b8504c603f45c6405b80a60014008809b0002151c0774053800a186c229962504aa14240878b9704ca20bc006402faa562e12002c1fd005e014c04080051672016c638400580a600bc0028ca702522ce202dc89f192500be0028537005e014e002832b001900be0518b7d16c6061c54b4005800a329402d810b001a019c01784fb00a6001462f8c9318e2314459c862711be200441a88e110062374461887d02aa109c3ba8857091e12841eb86af2b7a0d7c2ab87950f65016e0178053000a016c0718c93150a23748bd807f194e4c349e48bae80ff324c54288e1103e237446188db119a179c00580e30ade187438791b107d61d948d181cb029211e427891cb0a66030463f85a7024a12c403e955b145d016e01780050c16324c6388a850aaa237412788c3175e09c442b8b38805f00bc129807e805f0004b698053000a1874335862511ba238441e88c322f6200c02d800b01c610ec644802f194e3e7447486ed175e1c7490a8165105e465c1f594490eca172406080dd07020c4450084a30aa100be00280530cd60004b69862511b6237441e88c300b600bc6498c89136a2384401881f0382092406796190242040c07f883d018e1acc357814c80b731c402d8c890eaa329a02dc66b19120e3c5d7958b04e5014e55f800580a600bc033800500b629cc8bc88db150a390a02dcb1f000b014c01783f5005e11341a4800500ce038c4a78b130bce201c0bb818915fe02440838b2100b609c45574107801646c43bd8ed52e8e24fa048c0670bce00bc226880703122bfc4a780e300160244590805b02f22aba048cb0d00ce179c017844d100e062457f818502ee52f40838109150a238440188dd107a236c4a780e328e22abc10f893e80a708c4029816b1b32024430685e70c4a237c41a8295021600345b1815507ae56f42998d86852b024430685e70c4a237441e8fe917c645d4048800d044e2d8a08cc1f7023108c61fa805395d205ac57a8053164208c4085800d152e227c589423184c62c4a029c231162a042c30b84f1001a2a5c3008b130f7e1834902805311ba2abc46181f10bc6154c42b4231889a08c454b8cad0bce2c4a118c00d14ba0a520b5c60d04620ab40b580911b1e1d546d4416b800202443068d8f1b56367ca6c88dd107a0e3c5f1860501224b440b58d98855b18e4b68423180022c54118854715e908c65908001162a183457a8231052b2abc0298b12846318149688b1302d705240b5414d858620f40a687f904621e34410427d90c60032138d175001905ae2f3816a80030004001800c84df151c0854259a35a0022129c10b0019039e073809a80f701ec1a8424f8dba3fa2125c69f077d09262f38be32da22eba121c60b171908f6b60900c846b3804ab58d1a845f52147f48d5a83ab45bc0ea41b180d606c2104c789274a08220b0c2bf02c108b62e4820c844f182c90285e70eea4b543de41fd8a72026e10a81fd0c1a089c04d80010146038c5b38b8b08561852113c21501c6028c5b5809b042a028c113409b8a8a07f430680a3042a2df45ca85e901360c6c10a822d00ff000403f422d845a08543f6422d8a8a07f430680a3042a17a47c988dd107a2e54116809b96aa026c24e422d842a028c0408b6b27da2cc47f48b84844f2e5c1318b8483fb08540518b39042a000405191e503f9087e3c58230842b0ca40064213892e36620d6c337078e06b20e3c23904dd05d61f08174835b112c1cc419588521be20c5d36d09e905b6219821482c310b423e415b8be2159a0a7c5f1281901eeba4807a82630594121412983760dba086c449049104062f99220818f17bc06340fd886e089a047c04d011d00162b7800481bf10dc0c540d383ea1382062c0911ae102960dd80e281030d2404040678692019a017c349005d028e0dd82e2812b179c27f407b88321d8200cc1f5003101463e0822e80672b74866401f8d6e007a010c07523f1007e11c946321e100360068d5b001a00cc3068021003e0962010c02100a200cc2f3800d00161efc21c87e52dce02540f8946f238a0cbc192942129024e643ae965d05d209d4212844716e62b84b68908d001252fc40340218146003401980210c1a007e00f8d6c80a300346b580a300f600cc00687750c1a179c028831f240a0d8465d407b812a008400587830146) (ReplayFast.packedGroup 6 0x461408cf48007000c1128001002251cc08f801128e6020c001802f026219f2017c34900ce031a008c0110a6a000c00880812786058c9cf831f064a00bc2ff80830412597438b894b19c2024429d93e30d9a02b4232828c8123169496081db0d9a0a32041c319000500be001801101024f0c0a482fb005e020c215877112f237c4649833707963e7c699408385b2329a040c3250fce510c0318319031900be9e18149063e0c94a2e831907ca1e0c017877112f2390c68482db1ab500be72c8d1b1c8a00bc6b6401181ce00442b7807b80020dca008c00300221f1421b95f327310046001832507ca0c6418f808128de05741f28437000615bc0f8801101263684b358345122e045403d401180060c7c18c800d064a0004a378149002239540178d14810300046898d651ca6565c3c182da805f1dd42964013800238fa006c0011acd000e001802f28e635cc01794730006003457a82fb28e602049e18149273e030421b947327321fa46e78de10ede17c40ad8091118a34dc49691750f8e1bb46e2400d800600bc041809b05f651cc0068c6f1b5e004c6e6400d805e00342a0802f00c6510ca39836a801b00bca3987e722ea11bc006409ba8e651746f14083805e51cc0018af30fce150429a800c810331c4a99884b11a208646e7402f8002000c01780c501aa2b9202dc3eb28e2059421e8179067a4c0c227867d2ac20392017c02f0002016a017c0011c7e000400180d3014651241f5930d02ca00bc3e2856f0f3e020404d898d0656085cab283c303be169c04180a7250e402c78c8c368137000404d40a38002028c6e4402f8002038c0519471193e00bc58c40d38002000c06987c5086e4e643f5832b065e19f46ee40d38002034c073c0011bb9038e0008dc928e238f2069c0d301ab000408f40d3a8e22c62063c001161d02960008dc8814700045788dad002631aa033c0670002047c04dcab9135a2bea033c0011b5a26b4635400380060bec0334095800238c4b188d66810700046f388ff1a79019e000800300b715bcb0083728007000c2a0805a8007016c000834900060cac3e295970106316455c8c8d18960afca118c850c06019c96840838002000c195856f0052020c1b9400b8002002a041c00106921f143c19597086e10ac22783e5065e597c041892727b6355478b8d028107000430781ed0f7245e443a80532bce041410e817713ca223c15f8d668103000459b405b8102016c00193c3029225e46cc408180b6000c041800301024f0c0a4939f018225e46ad82bf0ee21f22048c2bf1edd020604080839c86019c9e14081a2ea4f0c0a4842b12f2388c8be86b50a763832033c14912f1016e00080030f8a016c4c68ae480b7000400187c5131a00043b8842b0f8a2c5c587855527b624b44978963100221c40a4857f2e3a4b4456380c10c060c9c716942515b5014e0008da48053000458d400b8daa34f2001c0030016000429a8e568017473c30192d102ba03ac8ba96e70a6a00041a48045086e15bc0f88e3f00160f940cd833327f2025c13684130576169c1df80290d7e1e6a017cdf90027041436c400da7e22742001c0010006003421b87e5065e4e642a08001163632846d28bdd1a2a37ec08281ac801b150472b40038692000c0068e45002300044e88e3e801b00345908ca71ada36ac71a860f267100361a4946f029227440008b1b1caa38c46d28d670bde109c15f875f10de2314384400380063914000800d1c7d000e0018011053e329a008c00b001b1f9c9f8400b800237ec1558ca080070d241f283270006002c9cf853b0f06386471a8d1b26da1dd41ea847b2219002e00083491ca6344c3c1959707aa1adc88c94d72241000e00083270aaa51bca2e9573029239547188d150eca17bc45e857e80030004029800a800307f4029800300020d9a002c5ab2075000e0fe96a7001a001400880032d490046085800500021f0ca26822f152d000e0008003155e304c598805b0b76025417e400d8002000c033800d166218845c24001805e000400880a518e2004c306800300020c7400880a51b9e34dc094886b1bc5004e0098011000202940518c711bc213748ba8d3680ff13c49214013802200040528c711bc2378c6e7860d240a004c24f8ce080270c7c0014011800206ec00880e70a8e0ed40098001113e174c649401180220c940014011802201fc72c80010c4e2384051800322ea35b41cf831f1a3501fe08d807f01de004c000800301023294306831f1a320254721408180060c7c31388df106a000405183d7093e34240aa95bd0a6633d203fc0010ade028c0dd861d0b560f5ca3684652125004600080a3002215340948b208023039c0088b21163e042c57080010006189c46e88df10da21f4400831f159a02041ac401181ce00041138b12800300440008b39005f089400140018022035401780110006000418c807f16a90206337857e80ff183431288e110d2038c5b58003063e2d2429981c716ed0006306801101c62dac0018b7d00022e5c0c187550e750006008802f023600040778b7d0bd2183431288db22f237dc5b788dd10fa21b40718b6b000601fc5aa80d101022e543f29481065e1d941158b488103038c5b580d100061bc418b831f169101fe0698efc80a70c64001402f81ce2a5c008c003001b0c640064005801a)) (q (ReplayFast.packedGroup 6 0x844a2185351b1e03ecb418993273e006c5f14101918604020f7c7e7087258ec41686130dee1f9c2fe87bf26b6274420a87b08327184c37b84f70ca617f4a2184390f7e07c49cf90130bc65acc4f8834a82730c9c26640d3863e0c9c69480d303de1bbc3e28327065e04e2069c32d063e2ba40f786ef0f8a0c9c197831f0a6a1c5c069939f1d52548c5eb40d38a6a0c7c193832d03de117c2328463065e1f1438b820d04020bac30986ef1dd210bc07b96b3278617fcaa28003232e058c05d80b900b21a1c2d0842527161d8c9c4819301b60a941df80d30e3a244c8bf85f11b1108063778ee9085e06ec11080f72d665974ab293c30bfe551402180bb017205c41ba822d1b121dbc7758201219508b6309891322fa1c7435686870a620e9c8ee853b0caa0aea110d5230dde4e7c7548bd6841b1bbc00780f72a462f5c06886331ffd081e7c58fe7023a40720ffc6412b2504660f9811883df0cbc18f8da8834f107c0668c0a834307fc0d086f104f106861b18e32822f2f1c3778c0881d32f3c2e08c0681bf2b5ca21828d042e1bc414f40bd883a01341be40938eba4d94280402f886e18143f2874923ad005617280a8801f0bec04980290662114ca83800f0ce203a406f871705f60b7c049819905d61864229960d1cbe528421b82d3029e031c80985cf022e0f443b7813f002a08c4b8e83e91222070a00ac1f1029200bc00a8285224a02f4100411781260bec0078671029e03a410b842f01be0a7c06394a105a60664175815b079a56da074c093001e066406f82eb08a61864284867129420bec21b883b041a1794193950505a6053c063815b079a0cac14f83130ede1adc9d787c681270bec049843708a6003c30c8509107608342e782070236066406f82eb2c1a397c33894a104de0484009813f01ce0c9c00a96090136021418c856b2b9e014a049c00f01be19c417d8093024a003447f8120818b11940e14093801e397c17d811700a501c6156827d027e031200ac1f1050a02f4934400faa0a03bc00180932c7a50e400a81a7086e0a6430d89cd001e081a00ac0932a0a03bc0018453086e005450f80e9045a142200ad50501de000c8ba82eb044a024c17d8015064e15acb1e943900e20b4c164957102b501c621b8071027a003c181822c80e30bec128971c802b114c988843708a6024c0d0950501de000c0f892f9002a01c496883a30b9e0bc20d3c0932a0a03bc0018453086e287c46a8221101614220d0c20d03de1724b06409388a64c44a8280ef000606840d3919f2a0a03bc00181a1034e024c17582fb09720c44b8e823f12220c3a0e1d0971f16070c81f430f8b5606dc1ee830e86270a7c0a786ed05190c460d384b92a0a03bc00182fb021e0a1418741ef840e083481781ee801f114cb12800f0a11094606e845301d20944a37811b01de000c06a830f8b560b84358430388a6583c11f41d5819e17dc0ea42fd81aa08ba121c0d5005104b6096824f048615a412442ed837607e4a874001800254c2147c001051d04ee000813a85d7000420542e980022632171c0011bb1052e000814a85c30004acb42df800238b216cc0011e090b560008b5285a7000457d42c980022b92160c00116b90ab60008da285570004536429f80022c5a14bc0011ca50a560008c1e851b0004583427d800235ea139c00117e909c60008dac84df00046fd426580023872131c001170109660008dec84ab00046c94253800238f2127c001175109260008c848487000464e4235800234c2119c0011b7d08c60008af0845f00045b4422b8002376a113c00116d9087e0008b92843b00045c7421980022cba10bc00115b508560008d6484270004625420b8002353a102c0011ac507f60008d5483d700045a241db8002336a0ecc0011969072e0008d12838f00045e641c1800230120d6c00117d106360008c0c8313000455441878002340a0c2c0011775060e0008cfa82d70004688415b80022b1a0abc0011529053e0008b18829b000460e4131800238ea096c001193d04a60008ca0824f000472a4125800238c2090c0011cad047e0f980172e1a1774a8b411584b242f2085cf8f037a4112084ca13020f0d3c81d40b7816e049ca7441039c22539207fc53523f903f603784aa81cb000461040e3825a1d9446c911b22a9034e0f882052cba491407a88130176163a051c0011c25020605c836880cf000436340118632000c07780670b4218442ff82330c6a06743f484a927ce004493a881308ca0b02008c00301de019c2d08233033a17fc30886350fd24fe429d86c90aa64f9c3668687278605248b986f703e2113c1f282f105da0ebc0088081216d020e0418d070ee2335a041c76f0eea337a040c6bb0d6a345c682896319b9019e033832b0105019e0408067105e000c077846f11c651bc8e2870302ba037401180a316e655ca051c3e50f32079c160872d00de204a041c001052d020619591750006554c07740678002000c07780830f06565c051806702ba034c11f91cd0b96498c04040d38146000c9f280ee8147000404187832b2e000c07785a301030cac040409b80023452048c19d03b201bc10585cb14d5020619380808107000c07791c528de057411f864f08de23ca040c00107521b348624067905e110410582070f0e22ea017c00115e22c6457d814f161d) (q (ReplayFast.packedGroup 6 0x25c43668fb3064e0292065c32b0c321424a5081f3084a172c31885930196062c233814323fe205419386cd1f6602964a38cf480ff01c4a8386190a1208940f9842500fe173431881710a82119c0b5833307d2050a03fc0712386186428480a503e6109403f8465026301c430c81f3093101fe03885352a0e470c30c8509021e063407b853b08ce1fa4319807f02620644584871703423f9a0c8c71701ee037c5578ae101ae3ffa098ce330262381c5808bfb2a4635120c6c5ff0cae551203fc4892d46191403f417b895e41220b8c62f24e105ae96e863482631ad485b89f9142503ee13f882681c32c241c340a5823e01c203fc1ab129901c600794a100e203840c64071833201c417580a501f601fc3d2883f10fe1dc41ef40fb833201c4175807f014a0e2c13940e183320294070807e80e301fc052817b02d6066429b822501c21f140a58071031a0964098952303fa0c9c23289712ad6061a070d52b043204fc1394071858201c412a40a582d606b40cc822f00fe504c052407f81ca01fc0bd816b03320c641958327002a052c23294a10ad602cc070822f04e202940ed83cd05d9038607082272ad607aa070c15101c240e203fc0fb02f605ac0f98171019a085411a820b0f7e180403f81fd0aa619420b8c0fb02d606640f98171042a08d416a820b0f7e1804214815100fe07ec0ca81fc82e303ec0bd811b02d606640b8872f02960644175823301ee0f5c2328fdc832304840cd8190837b054c052419b83e61efc300807f0aa605ac073842d02a207ec41f88c50822004a0c8c1f30f7e180403f855302d606640bd822f04c617cca868159107e231453e4171833205c4216816b03e6064429b82971bc21efc300815100fe04c40fd81958aa620fc46284108323049407dc1911cbe03ec0bd81d501c906460b580e68307021404d417baa0a00a20bac13b005105c61758537043905aea82824282b71ee409041578e1611ca0a7d1fd091601040f24139a19e48e486b4137a0c23e2c0de903e826b0024088c5771a1d03c681d8f87037a417205fc55d02e1013630885a10ded00ee18c8325009a00ec6b4404d86320c9401d8319064a01341d08de08077013405f803b0e3234d205fc6b72136466484a404d87aa34da01dc7710ede34b200ac053002a055c19282e8802b014c0ab8193002a026c09c803b017e0534192814b08c61efc02683d5029e039a05fc03b07aa0bf201dc139064a052c3df8463029a013418c845102d600ec16a86b7017e03c4a3794af022208bca318723026d0446192816d026903c635b831905aa118c0a6804d064a0c8cb2388cf045e05b419e8f31109e3e4205fd1c5043203347f88ff3047205b4117403b829a02fc01d96e5009a053419286cd01e2027c7588f811fba0c3408e901481e30c940a586cd08a2053423187bf01e201340a7811100460c2c0cd881681e307d44b09653032100ee0a680bf06460c64b7292a5064a052c366832306321efc231814d009a00ec07881f7059627e40a78817006e3ac201dc0430076137c0f440bf829a0c94191800301de067c05f85192dc904e6192814d009a0c640a580d502720f5411a88cf079e09c209cd0710272003200ac05302ae064c0a6804d063200540ad800c82d70354171907082b706ec04d82d901aa41c409cc23901cd0056029832502ae064c0a6804d0632035400a8139010a0f648388f8105c61adc4fc9094827307e40dd813903b500560c9805302ae03540dd83250296053402683230632026c00a81ad119e071a00ac0151d62091c92f4015a8de005424082810e460efa09ac17b26060cf40f88285026a213c0358f9082af07fc029414f82ea4c0a0a6c323064a031e23280c5829600a205ac42d28560b72026c32506460c64228804d018a119423091d302960a7c0ad814d11ca031ca1a867f288e2694003830706120b3405a81d0818f085c0ad83c52df6053c21795b7018d053636f8200818b0c9418c81ef286a1e249d093a526364ec40ab814b08c6597c062816b030608140a68de1019a08340ac8130830750d49d8816b26364e949d0823703061bbc0e3823503fa06543bc8f7502b20a4c82a4183a86a4ec40b593a1030608d49f081fc830750d49d8816b26364e949d087890de2060c1158295019a094c0ac820d9faa3f441498f6a8307011c11982650eea0b6a0b5c16b03b21bc43778183008e072a062c32502ae052c18c81ef0f1250d423193a526360314106965f274208840c280cd1fcd08867c590970526430a106d4351dd24c6c9d293a1009a076416a828703be5964182803682af0c640f793b1286a0c9419181570403085c14f80df0dde053c21c804682af07bc191823102b60c649d8931b274a4e84a1a804d050e59641828157224e415c1aa916882af3ba423180c5006e077c0ab41ff864600a20f7c32304850746228871303fe261c18a83a7252d008692480211d61064e18f801b00a504e60a883d704c1017e3df81f1238a52bc28686050c2e178ca37815d28e2074428b80eb075628942619479012615ec19f401b863e006c1968139023e064c9cf87e7064e14d402f8c52832704e4196944300c619ec193832f0a2e3c940c987148273034c18f8daa8037034c18f8dab064e0cbc18f8063288619ec30985350e2a006c0f7834a80370cb418f8ae90272) (ReplayFast.packedGroup 6 0x5deb5a86cf05621b32080c01701460134029878308ea435a070c7c508724e6408940538202028c3f487e71c12014c70c803717fe352c70b83291f3a2c0a029c2d102ee038401b8bff1d1e014c7af83231b0905de01b825b17fd00de08080a30a8200dc70b40d387b256da01bc0a31c12034c01b817b273e03040bb8b032752352c0c4842f125e21c419194608313507c3e3876f1a8d034e0698e1882f74e7c060800f01a605dc0bd8e091c3217d40c4941f0f8e1dbc18c8d46831324bc40193fb063e33d20bdce091c3231fc6c385f50f7505de0bb80d38fce034a0bbce190dda3822069c72f0a8605dc007939f01a60c6438b80e1219d034e06080d31c12386458187f518fd034e3978d851b06034c376833305e6433a0bbd1c50182508436f85430e5e38247068b03023e17bc63f827b06321eec6c340e181c21bb43778d4482e3150405141018a6a028a02dc93d1c3100de2f885f51c05007e29a82ea8037457c8ab87a722c1005e00d8bff1c1e016c5bb80a3003e36e40a8842907ae005c63f817f2ce6121c6ac83fd1066386443e835d00c5005e02d8b77003e36e41eb801b17fe054405180172e1a05c470c401f80ea2c0c00d8bff00b62ddc0518433003e31fc00b970d006e02ac70c8177067a0f743f493eb1c2e20cca9181c91a960c9c67a401f80ea2c0c00d8bff1c1e016c5bb80a302fe040467a81c9106220cc8bc883d2a520fcca70801e8203028c18f8d872a66212441e817b1c32018c3b281011c1905eea9283271a9501d62a180a280b7028c00d8bff1c1e00dca2e8e1900b62c0c1948d4b1d1e14e4704405b8146517470c93d718fe016c70b8f9d003d016e1958331064a352c58185d71b0d007e29a8e08803700dc05185ff1c1e0e2400792d1086e31fc0a4801f16ee006c0bd8e1900ea1f9cb1d401f814617fc02d8003065a0cc41948db9041233d470b86cd003e352a00dc0a30bfe4b440a4800f18fe4e7c06083891c1e2ddc0bd8b0300ea0c9c1978d4b0036385c21795330dde1bfca1240759606383c5bb8c7f02fe052467a80b107b20214b398f77089a493c03b80751f0a09a47bf417b865a0c8c67a8d8707b23c420bccaa116122f9a0b2c37715a103c60af88431569029607882ea8003000410c822f02b2098a000c001037a06b2048d35f2db901ee23287f680a703dc38b80a51fcd00de3468e0f0f263792010c091065205d41f2807b02f209fc0b28091065210d418c81890252014c0bd90151d9e3b2cb41943b102e572401b80212ba106261948091005201ec18c83e502f209fc0b280e70252039402981d5024a05ec80a85332bed05ee0b280e707aa05e203dd60100f505e6193809a82cb0ca41214091865220bc21a8011000651c40b29449232e05e41f580ef01ba173499683c900460f0c0ef809100d255841a0890528f101ee0cc807a82eb0394137802901aa039c1ed801282e305dc6ac416b886609120a3c23b0eee1bcc39a4107820e37820a1c5a103c1044e0908113024e050c0a3832b00ff026c06a802f00fe046c07b87e508720c9400a93291fb205c40b58fda82e315aca2b81af00cd05ae12e800b801609c20a3c537024d050e197812680ff046c03f4131823603dc03f8fdc822705d4090407f961201fc105410fa3920f7a029c029020a014a084c6450ac1041e3b887751c8103ee07383d5013503462fd84f114b5032e06580d12dfe33f2068c6ef0dda32ba065ce33196e1bd468b407f80fe0a3406b818880ff034406681c080e30b440d3818e809f1a4c967404988a601242cb80490c321114298404980e2047c03880490a8214eca8381990a6a013c0078433086a02cc1a7871701ee01fc7e780a51e7101fe07b80df15463f5a027c0cb03e601c4024840f0c3214248e1851f02e214eca8381990a6a0bac0078433086a02cc027804108c206da027c0f70a8202cc3c1807f0d8a19e44fc804e819707cc0388049081e186428491c30a3e05c4a83819901f6032c231813081c3381c3788d48819714ec29a86410912172c2ff85fd0c62164c34d8433086a02cc03f834f208901fe07b80b305d601fc7f180e1019503ee0f980710092103c30c85092386147c0b894a101f6172c2fe95eb0b2503ee0388049081e186428491c302621f54b36407f80fe412a052cb09154501fe0bd904c809307cc038807f0842470c28f938702e2165c29a8543021e063411280490a8214ec0d481ab0832066408f80a501f60424323803f020e0fa41be4109821222ac3c1966d23ce4602084c10901660fa4b30410985d606dc1f4810681f70bac4fc905b01f60fa4059810881f706dc05980d92cc10296038853503e601fc21091c30a3e4e1c0b8853b014a27e427640a580e214d40f9807f08424e1c8e1851f02e2165c024853b014a01044c140cb91f2489c82840a5844a3ecc19395370c861222024c0710a8214ec2a19387034606ac03f8421033214d40f980b10d9a01241f89517044a15ac089851f02e20ccc12680a512463eca052c6cd0149012603885410a86594403893870352068c03f84210a6a0b144d081ab028e01c429d85410d9a150c0cc80b105d607cc8e1851f02e206dc02580491f6603ec67a407f8d0e01c429a853b00fe01c419591c30b2e18642849507294208940f981990a3e05c406585e31322062c193824d0162)))) (q (q (ReplayFast.packedGroup 6 0x423203fc85d23d64d3486b40618d26013c030900e808f1b0c01982b50cf219dc33986750cbe09fc89590e9221e449c01c82b7054e3eac87e819522261494291902d00fe44a2019c0470c2619cc1028ee90d8619dc32286330a6a150c0bc93c3273e10dc02183270a1a03d4b2e81e5017200cc7748687056e117c08b842522e24e2406d80be806719cc33c82b50c66081477486870cea080401941798a8614d4319867500c6081433b86730d821b0c356832701ee0adc08b8525040e2c7c39c890322f62c840bc94dd287e2a92019c9a90065081602387e70d82011c29a832703410806aaa83a6808f19cc33a86c10d861fac21c8046839307243ed41fd83fa3f220ffd101032a3e8a0fed141032a453a0fdcfab1f8e3f247d88f9b009e00e475241ef9f4a442c0ca911083db06548a5419780ca065a023c13b008e15420f5d35b0b59079631886aa83c318cc0db41db87aa1b4a0ecc9470105075e2d080da80ab0a8c02a41d1a2a2451c0cd8fb880ab184495880551d41072e7c790a90393065485a41af9f8a45340ca913c835b37fc2358de90dde34e20c5cfb9030f44d40d19150822f3ee489a8195228d04463cf8009128e0442074c0e917a61bc408b4151982205440c2cdcd02a62fb20c1c3dd08660cf4b4f80370d9a46fc15382a882c33b5496382a882b706547d5408981123e220a3c151014504c697a8014824702c4091412d85d614d410f41238d9a026a090cffd1fee06447fd4113acda038a077c009236642f2070c00921261eac85b4003800603ba04dc09b01c1043680b819b203503867c18f8903223e12033c4cf00cd02be0db804b0725026e04d90a5032a42b204dc19b0346428204acfe103363f9203fc2290d26013c368885d10ca1dac9894067a32a0efa018c543006100de198800b005f1504014400b8a6e00dc005832b015e00bc584833101ee1cbc03387c502721f940708113000202cca5085ab1fa5019e0338037002a0cac198802f01ee02bc192832f012a11941218b0905c21e0c03f8ff507aa08d204ac037065602bc017833101ee090c04a407f961258c4115823900fd025658482e10b51019e01b8015065602bc0178b09066203dc19781d9030e0afc03381cb0ede508a033c72f02721f94070800104d5002e2a0800b065602bc0178b09066203dc192832f002a019c121807f9fb24e749d0931b1fb63f941458f6c80cf06140b081d88017002c19785410135002e0058037865602bc0178b090fd20cac1988ea280170cac057802f16120cc407b8325065e005403f82eb01aa019c226810500160a0c00682bf04720bfc0d6967d10ed002e195832f005e02bc584833101ee3db40058037026101fe0dd808504863db403395f5035d00be198854104860cbc04a82eb00fe0f9401782e10f0600dc84d407f8a8201fc00a40958a820054057832f012a041408681830245043600a832b103621b4017800d101e048204ac541031501fe19580d5065e1cbc089807f05c2025200bc18f002d00d62ff8034815f1504092403580064fa407740318662072429c801302760ca419680150662049c16f9505006a00340928121085e0afc0ad844d03da17bc096941f015e23dc04d82ab04de051c4938301006221d4161888f0e420432096c871125e507c0904035824e062c0968249049e084c01a892e821b043419c833b059d0726147813b0fd602aa0bcc431085e2f4a00bc053002e05e445841c7886a4e620d4c1a9035707740d586cd0392071c0d390b6838f002c0e3804d07d6075c9e183e5078a020c68d8bbf19c233ac2fc940502b234220e4c00b07d606ac0e3804d0d9a1e0c0838d19031e43120e3c00b0a6a11940ee800b03560fac33193210d9a06dc3c186cd0782006a0e0c8bb27d106f60fb81f5061506de85b90ab0322428a0d5c541001506a629d800a829b063c0c68c3880170f94005802907d60a3a005c3eb00424c6c0d4800b0136053400a9539053506a61f580210016026c0eb8465029a00540a5953904ba1cbc07081752e3a003c97b80670f060b844888105204d05d608d8174801700841f5800b26364bca00bc4bd002d069e35c8016834712d400b40898112005a0cdc4b3002d06562588016832312bc00b418f8d76005a0c6c6b5002d01c620f80708317003c09440df8dbe037a080c4d920b501762718100809f017402741458b1a051205ec40f0179046608c8222831319dc246417b82a205f40bd85b32e1505ee1eb82bc810f021c00b41798bde0a820bbc53504f501c60388d5082cb05940bc417183d206dc17540a583c2029209cc13b0485040615c874c81f7005c47d90a881470354073408b84be2c5203ac08b002d016e7d9801680a711ec00b403781aa03ea00bc07500a6028c00b803717fe016c3f38101160638340a989412c32352ca7b8e08820300dc5ff82eb16e22a3ca7b950d1699016e00b805b16ed014e05180530202047c63f41018146005c0808543107e20d418f803717fe2ddc7068b0319ea054cb15410180ea028c02994430dbe00dc5ff81011b0e2c0c22b8e088203028c02994430dbe1f9c4208871006e2ffca7b8d4b085a361c58180cd2849014e029805b806e016c5ff4053908a24cc00b803717fe4f745ba40178146014c0b88017009a4fa42d085fb02020fac0bb87651c12386470b86ed0271) (ReplayFast.packedGroup 6 0x46c05886cd029a16b47db403980fa0114030803700be046c0078093017e02c43668081023602c400f93c3273e010c2ff805f1cce3ddc0be803922ea037405d851d23fa048a05dc6110e36008c9b684a9024500e608d80b100be399c9e1939f008617fc00881f1018e1c5c07a8f8b017600e40d640c78162031c733850d26b23e1a063c515024502fe03e804500c24e7c01b805f0022046c19385350e2e21ec0d08f8a817314d443d4093808a01f403093c3273e010c2ff805f0022046c0f8864701260c9c05c83270c2200dc31a84650a1a07942c581452612016c0f78fbd01b21ea47dd40b982364f0c9cf8611008617fc0f8857d248e0fa405c84170bbe079439940b983e214349384093823601f402293c30c8e4e7c030803700be10dc7338f870bfe07c42c292710246143c34c4081829a3e2203ec53b0089018602293c3273e010c08d843703e2018401a947300060574286853b0c22119422f85a103ca0064984899101720f2401181e700de27e40f0405f80be0112039c037018d017e03e811b278601cc00f80350c66017c049845d039e000c2ff80350c5a18cc9e1815d28e601849cf843703e214d4aa286870101024e039801f023601f400180350c66017c316939f2786010c030850d28e610dc0f881e7079202e40f2845f132101ce29d8086807318449cf93c3008617fc0f885e3007202fa02fc00307ca4a72022c011006e0ba2008c011023600dc0228177018901169f880118fce181408d843700221f8cab980d68023017c3f3845f238a12e408d801505f204640398069295e51bc23281390c0a1efc0f88011008a1e8c069809305760efc0158267256d004602f87e70236005417c800f28de04e4008896a80bf017c3f3800f002a04e4094810508ca4054073821e812710dc0f8809280bf1f9c3f2811b020e005417c8a25027218143df843703e200848e68629293e51bc396805f08be024a02fc7e70042000c3f28437001e113c1f2805f0261041e3e895730fce041a073c3d701cd041e08d80d7806e04e430291cd05ea52bc06287d1020e035c28b87a2820f003c01480eb802a041409440d7a022407c232901506a6039a061c5a302cd01b6221940b23ae1c343ac88a080330064036801303ae02741f3819f0a82035c343810701d618c406190c8820f004c0cf85a10a6a01b41f3814f036d03ae28e858f29c65c1a00cc013003201b40eb809d07ce067ca6883be8187004c061819f0b4214d403683e7029e428a061c06d002614d400c818d01862c7c7198053064e51746ab8e4111fe064a061c541002501b600985a10032067c06183e12b4e079c036945e8187004c2d085350032067c1f281e729f64c5ca2f85ff00c210dcb5e40198a86004e083813b0052004c061807d0332067c2278021002a00dc09480d3012e0a941dc8343003203948e280eb0aa100660828f430b6624340064013820e10e409c87bf006200841f2844f0332067c00a803701a60be406280d703be004c29787d129524d9415d80192ada09b409380e5238a058c0758132824f07e40b9809b008614748e585508027067c01b812701ae041c09c812b00261dd40734133a48a04cc011412b831a4312083c031113a00dc06240db8106069c08340d78d9a0f9c01580bd04961b12069c031002a00dc97a40c387ce06a205ec6cd005646fa017c2eb005e02f458f84311626034c3ef40bd963e2c342b48931100a10c42fb8ae101ae030c10140498a56149402440a980561b3203fc79f0116002203cc029018203348e780e480eb05f4b164065a226056c8874061a8e60042002c0791f490006b0095050486003c059800129420012027c0532c69011e06f8717219900b6016936b067a0f74219967b02d500b6014853b008e00a405587e7006e0cf421986870306013c38b8ad7005a3ba40b0884f104a0a940c585850b0624fa027c0290156060c18c832703c220940b04047867a0f74219804f00ca011a027c04f1e460f742199303005202ac3f38037067a113c03081710b4a0bacb36947f2ac248e4095893f03860a74ab1831901bd01861ee8433260602f419e82af007e59540d2895f0e8607d40de81b101523b52023c0290156013c791804700c20782016c02d0051013e01480ab0fce00dc19e83dd0866013c0c1806100ca01d4016c71715ae00b203ac0610052060c193863300b6517c957806d80da3b52032d1ed2db900b6319802c80c346540b0404f8a7600a2023c03702da0a9c95b82a8807307c4219844f067a0e9c17880b92a89005e01493c316262c340078abf28e60bac9cf80c1029200e4055853b15fe05a4029801707a205f456683e920ce0c9c16340398bde00a42a08b1f278605243f38b210ede1bb43e3892d118a139429d8052802f01d400b4033828e0392016d13522a206448a3402b808e00cc15a86790cee19d436086c304fe00c415b82a7005a3ec48a090ff21d600ac9a68851230e484c4539143007244c42928523258e018489f40398c821914941927f032d00b633a86790cee00b40ff81fd00fe3e6c7da8039269a0194027407f83920312027c851230e484c1d99283032e3f2c1c4856f2a7d00b633a86790cee14942918179005a434c29286750cf2190403f804f211901fe81a902523c2036a027c04f00fe41fa0bccf7303f63e8a06dc07f00c2)) (q (ReplayFast.packedGroup 6 0xc0199321024100560168009006200640018033006e00540268047036e0f0403784cb232a03f44ca805900aa3f8a02cd2f9001201340188019006e02b4a2f81e30512113c97583bb062a102417b833280ab4be4193819301e204148154047a6420022016c0090a4627e4016403381ee0c9c081402da64206da00ac07d018e00ac00a8019001200c401b8b1f0f3e022c023832713f2455435b8acc802b00640048031006e2c7c001804d018600ac0168015064e2b3435b89f9222a0f5457a40158e2e03dc06f80711ffd002600f807d018e00640048015232a00cc02f852508ca4be40f481e7027a4b1c03b96c30372193432082a90f02038a019c01900fa031c00480590066079c03696c28067002403e80c700320fac51087830035005600c802b0012005401980590e8a122406981e907ca54fc00d40338056002400a807d0032017c23281e9091a14bc07f4009806600dc00f8008806713240914019806e024c00c801f017a044c006858b0131006600f803300aa0064249806a80ab00ac26b9320809b0fbc0d4403380660fac1f7808f11de0f94026809308ca03542e5805503b2013401983eb00f5023e019804d020203d49ec808f08ca435a047c03307de0fac0268083020203d401983e507de024c00a92b107d6251c232845b274a0364073943d011d04060198093002a0fac02685910f06119400d4033820e0404019811501a9040604981e903ce0674083863703ee1a1c00f96a30202025a083c09303ce07a4026802b0f06007c8fe810700290456015809303d2079c0ce863703ee1a1c00f8101ad46005402c852080cb019485b40ff8212038a077cfdf1fc206447f240eb9e16012a062c031056e02c2014c0290a3e031205cc34d2c75028e0c2834902aa0542030c05b1f1d009e0138f8b00c2074402d916303364532025c045014647f402585150a164d8c355864501720504049855e80c30184013811700b606ba030d05b01c2009c030800980120032070c02b0201031602280a30bc648ac32284888173012c0a0890f2d61009e01381231f16068c86140278056009c05c8f5b1e7e19dc16b40b9804e3ba428e80b90d0a031482d9150817300dc013809f2271009e01380b91f5d03460158744814b00ac96391fd014902e67dc80eb0b0a02e48fe813701c102e607585791cfe3ba40684027817242e407580270b0a00ac8fe813681d700ac342402781d64d7c876829126be43b49848fff0a4a00ac06990310e8a413c01381cd22b103ae01580e185d6024c34240b98d5a061c02d913c815f0114051926b0a3a48ac35540a789b64c8204fc69d0019027601c816e812f3efc8ab81a3226d010e85a80430322066c7d840439f86065489d4013a26e07b47df400b80b600dc00594fd0026010c85b81a31f0d010e04b80370a3a010c76e80ff048201bc2c48114812f53f40db400b801a1a74a62800a80bb04bc907400b80b6025c02e800a812f016c00689950fa219cc8df80ee80cb3e1c0cd90aa801327e4015807d0012016404b800a80131d3c7a98641005601f402f803913f21224004966d00ca1ea48af40998e9e1b3404c82b7001502663a786410d9a0ad415b892b03d1025e9698189012d002634d8008812f017c3a5817080430fbc0d5401980420064053809d004b00ac2454021804a006401080988047038498e86ce80430acc0498021012e0274075851d01721c6c01181f70b1e038204cc0250032029c035c093036d009615b8019813e0464049806b00de026400c8025036d027e04981a9023600f40f1809f015e164407081238d3a047e01b800c815f027c9a481a9013e024c057411b8062007c0564119823600c408c81a92121046e1d2809300620464020914509ae462c3d691488233010403784c5015900962cc869b004902f605c800d017a095a089c00d017a2452083c59101c501b63538112800301b400040ff83ca000207ac1430001015602a800081d739e40004035806a0002073c1c100010396331800081bb14a400040d98ba20002068c0d10001035e08f8000809b013400040d5a7d20002069c0ff000103263ed8000818f1bdc000406380c60002062d71f0001030ea2e80008183510c00040bfa73e000205dc9d1000102e63088000814718ac00040938b420002040c59f000101f6309800080f3169400040738fce0002030c54b0001017e31a800080b718cc00040598c620002022c62f0001010e3168000807317f400040338bf60002015c5350001008600085d50846177c2ed85cf004100a6acd80008043079431a401f8a76000200ac4e700b5004e3ec8000801b1b3401586c480173e1c855819521450006000803100510006005801f014603940068175000203ac0ea8124801b00cc010814b023605d400083e502620034064819f0186004a006c0330042046c00a80eb02521134307800d00f24e52019c12d01aa06ec00f803301ce046c00f80d5016601cc81c401f8236031400887ea800b017c008811b008a4e7c9e180c10292018400f803900b200140bf81c5043620da002c07d008a018400f8011023600e49e1939f006e017c21b800f00860c9c040963b07c602e408d80050126493c29a965c800b18cc00240938b5a3de2040c11b00b206cc0408093030231da049cf7b0c663de2040c327023602e2021c05f001e) (q (ReplayFast.packedGroup 6 0x13c5ce40118f064d9421c8073013900360dd8ac1056e0424006400f801e00040dd8ac100060adc0028c93004a002a007c1bb0006003c0378e9d24ce01cc009400f800a06ec0018ac1056e0c9c032801b00560004193800500aa03ba006c01900565a1a005c001000600a4a09803a800f00040dd80090006324c560834907ae00843ba878320a2411c04683e320aa063401483db0069000e00180d7001e00ac003400380564be400780b70006003400592f90376019c01f963d00a605ac00a8a1e801b000c00784532c1e58f406b81bb014203e4006843307d20abc15b95af26060e0c0da966d0102008a006c00325f2003c05b800b864e035c007804300a2015c7f340038376007c5604001803e000c096800d0006084402c8025024600ac000856f0022002c969802c8023004c02e8f8e8017016c7c34001801a009408f869f00564d2413f80590002004400580590e4e00740be844b00ea012c9184011824642d409180168017000c05f80111efd000600f8047001a000402c8025269200ac00582b71f1d002e0058073064e00da012c18d2192063402d90b6801b0004002802e8003000400f802b03f201240018069001a3fba000c01f0056000400182eb00b200c4193831926923e240c6818f004a010401e804b00bd00c600180308003007c00182eb00b201cc0008f8f0006084402e80128003030403580730f7e00e40198045000101ae00182eb00b200c47314039864e4d22019c003006600c61938ac0801b0bac02c805b1fc601ac7c34001894e00e43df85210001001e003800c801300c4004405d80620172000c07d00010016002800c80d700c44b94069806201c2033c0312e050196018823c80bf208c0064059810e003202bc03102c900de01b80e880ab057c00640538062191a028c0371295013ea91800c809b00dc05d404b820a0032024c03101ed010e01b8716807700dc6514035806e31d2017c037184900a601b8baa804b00dc719401780b642aa005c00b00b642e2008c03101620c9c43d400d806200340398b21000600ac0088017004900460188037001a01cc590802b161a2c7c3768b130ede58dc496880100060bac57a878307ae04fc2bf8aff00762b32006c031006e00ac0248b210182018c21c867b001a113c055963b159a00d405d878505ce010a006c07d006e00c40248b2101ae2afc015800305d62bfc0be8029163e004403180c1161a031c906808116260634029804b15ea527c0bd800d155e00bc835404b806e00c458f818d214a423c1f49348809300dc0188b1f00562c343768b130ede58dc496892f118a22e400f8037006200ac58685f5163e1bb4027403380660192022c04526b5010e01c8050805f00bc3404041806e332a01ec0371a2d00d60398772805f00c40398034800f001c1a4802f01461e0c00180b31e75001e1a4802f01461e0c00180b31c4230441eb85f7000e341c079810f208e0f8c6f74007810a001a017c38b005e304a01dc3e3064e1c5c892402f8ef205541a487830006083a00cc3c1003100a6018807e804b00bc557401d803a065a009c047002606ec32c81bb007600c40128013005200f437e80fa805300a4832403b8026000c0624029a13e06fc82240258026006e02080248027004c001801b006e00ec01490c88077004c02280030d0e1ab401d80431d0e07aa01dc1a30191006e075812d02164192009c013012e455c00d8fbf033602948a5401b81a2006a009c03b0926004c023937d1339011e001812c807700dc04f914a8023000c018812d07b20f446758e0115fe035c0608011063e31dc36f8bf91be236040a985f30076350c06e84571bd500ee15f80cd016900b60628019803206da013c05b01f500860aa81591645006600185ac802b012497c4009acce4aca003c0cf22da5862001c0150042002403c800313f203ec00380210012000c0e9802700f200648ca85230a4a019c076882c800700b4003800900f2006400a809b232a57440108031004e00dc0018333038e49b409a4003801201e400a802d0136148c010802b003214948ca80070062000c193819301ee1e8405780b900ae01fa016c009002a008403c80370053003434e81ca802b0024070800900f200540f9963d00524be200ac00900f253140608007004200540238783006200ec984935f009a103402581df015e00b4014c02b005101360048079298a03040038021002a011c3c1803100764c249af80270032119c9cc84150096077c7a680af0059011e2198090805b3e3c01696b5012a043408e92268077002401580a68043016c00440078062009c0048079003200dc1f783e500421b34003833300760304177811080770fac0048783006e0fbc018846500f2008401d80db21ad00ee3c186cd0076020c044922680771b348b240078d9a209413b82750c82001c956809a800700640188002804f114401b802700e60c64a2c802b017500ce906809a804f00ac013402da18a42c40cd8f8e804f0c6401b8717001201e401681a1004d00b6004845100b651640ee831f13f24c6c18f800908a2516401b871700f2433c4a580cb0076063c0ed400981ca007c004401588125872004c00900560052004c009003200dc26880a901324c9a00ac015005a0024018852500d200640018071064e4c940db402d801200c400a85250032) (ReplayFast.packedGroup 2 0x23801f00b20004030801f00b23e1c000c01f000606ec560832705660a9415b800f089e00048fa83bf2ace017400d80050f06527c0608157009900160718585004d0006000800f03762b041578327000a000c0068799192600240b5801100c6001c0058c6f1882)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34275 : (runProg 6 (evenMask 217) (s34275,get4 s34275 0) p34275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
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
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h60 h63 h64 h80 h88 h96 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34275 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3333,(R (R Z7021 u44 44) u64 64),(R u1 Z11 1)⟩,⟨(R Z695 u16 16),Z4400,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5158 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2363 109),(R (R Z5707 u63 63) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z147,Z3570,(R (R Z7412 u16 16) u80 80),Z147⟩,⟨Z991,(R (R Z4730 u63 63) u127 127),Z991,Z991⟩,⟨Z1735,(R Z5278 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6016,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z305,Z3825,(R Z7604 u64 64),Z305⟩,⟨(R Z1170 u24 24),Z4859,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1945 u40 40),(R Z5397 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2768,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z522,Z4130,Z522,Z522⟩,⟨Z1356,(R Z5037 u106 106),Z1356,Z1356⟩,⟨Z2222,(R (R Z5531 u63 63) u127 127),Z2222,Z2222⟩,⟨(R Z2994 u124 124),(R (R Z6782 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3399,(R (R Z7080 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4498,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z5800 u106 106),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z183,Z3637,(R (R Z7444 u16 16) u80 80),Z183⟩,⟨Z1018,Z4755,Z1018,Z1018⟩,⟨(R u103 Z1796 103),(R (R Z5306 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),Z6136,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3864,Z7720,(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1234 88),(R (R Z4903 u63 63) u127 127),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5425,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2794,Z6428,Z2794,Z2794⟩⟩,⟨⟨Z550,Z4184,Z550,Z550⟩,⟨Z1388,Z5063,Z1388,Z1388⟩,⟨Z2275,Z5577,Z2275,Z2275⟩,⟨(R Z3049 u124 124),Z6813,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3455,(R (R Z7199 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z904,(R (R Z4587 u63 63) u127 127),Z904,Z904⟩,⟨(R u93 Z1534 93),Z5209,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),(R Z5848 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3707,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z247⟩,⟨(R u29 Z1050 29),Z4787,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1846,Z5330,Z1846,Z1846⟩,⟨Z2667,(R (R Z6294 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z441 65),Z4004,(R Z7767 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z4943,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5452,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u104 (R u88 Z2876 88) 104),Z6560,(R u104 (R u88 Z2876 88) 104),(R u104 (R u88 Z2876 88) 104)⟩⟩,⟨⟨Z573,Z4258,Z573,Z573⟩,⟨Z1411,Z5088,Z1411,Z1411⟩,⟨(R u45 Z2305 45),Z5621,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6869,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,(R (R Z7302 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z954,(R Z4667 u106 106),Z954,Z954⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5235,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2523 49),Z5968,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z283,Z3761,(R Z7515 u44 44),Z283⟩,⟨(R Z1121 u24 24),(R (R Z4812 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u104 Z1862 104),(R (R Z5351 u63 63) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2736,(R (R (R Z6324 u16 16) u44 44) u80 80),Z2736,Z2736⟩⟩,⟨⟨Z491,Z4062,(R (R Z7832 u44 44) u64 64),Z491⟩,⟨Z1335,Z4977,Z1335,Z1335⟩,⟨Z2156,(R (R Z5498 u63 63) u127 127),Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R Z6688 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4314,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1442,Z5113,Z1442,Z1442⟩,⟨(R u109 Z2326 109),(R (R Z5649 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3208,(R (R Z6937 u16 16) u80 80),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3349,Z7057,(R u65 Z20 65)⟩,⟨(R Z719 u80 80),(R (R Z4418 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),Z5163,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,(R (R Z5760 u63 63) u127 127),Z2382,Z2382⟩⟩,⟨⟨Z160,Z3578,(R (R Z7418 u16 16) u80 80),Z160⟩,⟨Z998,Z4735,Z998,Z998⟩,⟨(R Z1759 u106 106),(R (R Z5284 u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2576 49),(R Z6028 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z317,Z3831,(R Z7631 u64 64),Z317⟩,⟨(R u88 Z1178 88),Z4872,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1950 u40 40),(R (R (R Z5402 u63 63) u106 106) u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2775,Z6360,Z2775,Z2775⟩⟩,⟨⟨Z531,Z4150,Z531,Z531⟩,⟨Z1360,Z5043,Z1360,Z1360⟩,⟨Z2229,(R Z5552 u106 106),Z2229,Z2229⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z6787 u16 16) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3424,(R Z7106 u64 64),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4511 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),Z5193,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z5805,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z188,Z3644,(R (R (R Z7452 u16 16) u64 64) u80 80),Z188⟩,⟨Z1023,Z4763,Z1023,Z1023⟩,⟨(R u103 Z1809 103),Z5314,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),Z6184,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3874,(R Z7729 u64 64),(R u88 Z382 88)⟩,⟨(R u96 (R u88 Z1241 88) 96),Z4911,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z5430 u63 63) u127 127),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u103 Z2829 103),Z6496,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z556,(R (R Z4188 u63 63) u127 127),Z556,Z556⟩,⟨Z1395,Z5068,Z1395,Z1395⟩,⟨(R Z2290 u106 106),(R (R Z5583 u63 63) u127 127),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u60 Z3056 60),Z6834,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,(R Z7250 u44 44),(R u65 Z69 65)⟩,⟨Z920,(R Z4596 u106 106),Z920,Z920⟩,⟨(R u29 Z1564 29),Z5216,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z5855,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z258,Z3713,(R (R (R Z7478 u16 16) u64 64) u80 80),Z258⟩,⟨(R u93 Z1077 93),Z4795,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1850 104),Z5335,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2677,(R (R Z6300 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z459,Z4035,(R Z7779 u44 44),Z459⟩,⟨Z1307,(R (R Z4951 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u104 Z2069 104),Z5471,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u104 (R u88 Z2882 88) 104),Z6580,(R u104 (R u88 Z2882 88) 104),(R u104 (R u88 Z2882 88) 104)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4276,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1416,(R Z5095 u106 106),Z1416,Z1416⟩,⟨(R u109 Z2313 109),(R Z5633 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3180 u64 64),(R Z6882 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,Z7351,(R u65 Z115 65)⟩,⟨Z962,(R (R Z4691 u63 63) u127 127),Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5241,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z5974,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z3765,(R Z7521 u64 64),Z290⟩,⟨Z1131,(R (R Z4825 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1871,Z5361,Z1871,Z1871⟩,⟨Z2746,(R (R Z6330 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z502,Z4087,(R Z7847 u64 64),Z502⟩,⟨Z1343,Z4986,Z1343,Z1343⟩,⟨(R Z2160 u44 44),Z5504,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z2949 60),(R Z6712 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4334,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 Z1450 96),Z5122,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2331 45),Z5678,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u96 Z3310 96),(R (R Z6942 u16 16) u80 80),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R (R Z7068 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z724,(R Z4444 u106 106),Z724,Z724⟩,⟨(R u93 Z1489 93),(R Z5176 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z5779,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z164,Z3591,(R (R Z7435 u16 16) u80 80),Z164⟩,⟨Z1005,Z4742,Z1005,Z1005⟩,⟨(R Z1763 u106 106),(R Z5296 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2587 49),(R Z6074 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3854,(R Z7698 u44 44),(R u103 Z342 103)⟩,⟨Z1186,(R Z4887 u106 106),Z1186,Z1186⟩,⟨(R u104 Z1961 104),Z5408,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2781,(R Z6399 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z541,Z4155,Z541,Z541⟩,⟨Z1370,Z5049,Z1370,Z1370⟩,⟨Z2235,(R Z5566 u106 106),Z2235,Z2235⟩,⟨(R u60 Z3008 60),Z6793,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,(R Z7153 u44 44),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4563 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),Z5199,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u104 Z2475 104),(R (R Z5810 u63 63) u127 127),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z192,Z3653,(R (R Z7458 u16 16) u80 80),Z192⟩,⟨(R u88 Z1028 88),Z4769,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1822,(R Z5320 u106 106),Z1822,Z1822⟩,⟨(R u60 Z2637 60),Z6212,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u88 Z391 88),Z3878,(R Z7740 u64 64),(R u88 Z391 88)⟩,⟨(R u96 (R u88 Z1247 88) 96),(R (R Z4920 u63 63) u127 127),(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨(R u103 Z2029 103),Z5438,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2841,Z6510,Z2841,Z2841⟩⟩,⟨⟨Z560,Z4240,Z560,Z560⟩,⟨Z1402,Z5073,Z1402,Z1402⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z5597 u63 63) u127 127),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6847 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R Z7275 u44 44),Z88⟩,⟨Z930,Z4616,Z930,Z930⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5221 u63 63) u127 127),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2514 113),(R (R Z5862 u63 63) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z263,Z3719,(R (R Z7484 u16 16) u80 80),Z263⟩,⟨Z1095,Z4800,Z1095,Z1095⟩,⟨Z1854,Z5340,Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z471,(R (R Z4046 u63 63) u127 127),(R Z7818 u44 44),Z471⟩,⟨Z1321,Z4960,Z1321,Z1321⟩,⟨(R u104 Z2082 104),(R (R Z5480 u63 63) u127 127),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u104 (R u88 Z2886 88) 104),(R Z6640 u44 44),(R u104 (R u88 Z2886 88) 104),(R u104 (R u88 Z2886 88) 104)⟩⟩,⟨⟨Z599,Z4298,Z599,Z599⟩,⟨(R u60 Z1423 60),Z5100,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2317 109),Z5638,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,Z6906,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R (R Z7400 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z979,(R (R Z4707 u63 63) u127 127),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5246 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z5988,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z294,Z3793,(R Z7556 u64 64),Z294⟩,⟨(R u88 Z1135 88),Z4833,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5378,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,(R (R Z6338 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R Z509 u106 106),Z4114,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1348,(R Z5014 u106 106),Z1348,Z1348⟩,⟨(R Z2210 u44 44),Z5516,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z2959 60),(R (R Z6733 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4364,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1463 u124 124),Z5129,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2335 45),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3319,Z6948,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3392,(R (R (R Z7075 u16 16) u44 44) u80 80),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),(R (R Z4466 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),Z5181,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R (R Z5788 u63 63) u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z176,Z3620,(R (R Z7440 u16 16) u80 80),Z176⟩,⟨(R Z1014 u24 24),Z4751,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1787 u39 39),Z5301,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z347,Z3859,(R Z7715 u44 44),Z347⟩,⟨(R u96 (R u88 Z1229 88) 96),Z4896,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨Z1969,(R (R Z5414 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2785,Z6412,Z2785,Z2785⟩⟩,⟨⟨Z545,Z4175,Z545,Z545⟩,⟨Z1381,Z5057,Z1381,Z1381⟩,⟨Z2239,(R (R (R Z5571 u63 63) u106 106) u127 127),Z2239,Z2239⟩,⟨Z3045,Z6801,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3439,(R (R Z7191 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z894,Z4576,Z894,Z894⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5204,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2491 49),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3672,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u65 Z226 65)⟩,⟨Z1035,Z4779,Z1035,Z1035⟩,⟨(R (R Z1840 u40 40) u44 44),Z5325,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2647,Z6256,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z408 1),Z3980,Z7754,(R u1 Z408 1)⟩,⟨(R u29 Z1266 29),(R (R Z4936 u63 63) u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5445,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z6542 u44 44),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4251 u63 63) u127 127),Z564,Z564⟩,⟨Z1407,(R Z5081 u106 106),Z1407,Z1407⟩,⟨(R u45 Z2300 45),(R (R Z5616 u63 63) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6864 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,(R (R Z7296 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z934,(R (R Z4620 u63 63) u127 127),Z934,Z934⟩,⟨(R u93 Z1593 93),Z5230,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),(R (R Z5871 u63 63) u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z270,Z3756,(R (R (R Z7488 u16 16) u64 64) u80 80),Z270⟩,⟨(R Z1117 u24 24),(R Z4806 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1858,Z5346,Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R (R Z6315 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,Z4051,(R Z7824 u44 44),Z478⟩,⟨Z1328,(R Z4972 u106 106),Z1328,Z1328⟩,⟨(R u45 Z2090 45),(R Z5492 u106 106),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2921 113),(R (R Z6652 u44 44) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z606,Z4308,Z606,Z606⟩,⟨(R u60 Z1433 60),(R Z5108 u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2322 109),Z5643,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3199,(R (R Z6932 u16 16) u80 80),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R (R Z7406 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z985,(R (R Z4718 u63 63) u127 127),Z985,Z985⟩,⟨Z1712,(R Z5270 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R Z6004 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z299,Z3813,Z7583,Z299⟩,⟨Z1148,(R Z4842 u106 106),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5384,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2757,(R (R Z6343 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z513,(R (R Z4120 u63 63) u127 127),Z513,Z513⟩,⟨Z1352,Z5023,Z1352,Z1352⟩,⟨Z2217,Z5526,Z2217,Z2217⟩,⟨Z2965,(R Z6772 u44 44),Z2965,Z2965⟩⟩,⟨⟨Z671,Z4370,Z671,Z671⟩,⟨(R u29 Z1471 29),(R (R Z5137 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2339 45),Z5700,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3325,(R Z7000 u64 64),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R Z7026 u64 64),(R u1 Z16 1)⟩,⟨Z696,Z4402,Z696,Z696⟩,⟨(R u29 Z1477 29),Z5159,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2364 109),(R Z5754 u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z152,Z3572,(R (R Z7414 u16 16) u80 80),Z152⟩,⟨Z992,(R (R Z4731 u63 63) u127 127),Z992,Z992⟩,⟨Z1736,Z5279,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6020,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z306,Z3827,Z7618,Z306⟩,⟨(R Z1172 u24 24),(R (R Z4867 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1946 u40 40),(R Z5398 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2769,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z524,Z4132,Z524,Z524⟩,⟨Z1357,(R Z5040 u106 106),Z1357,Z1357⟩,⟨Z2223,Z5542,Z2223,Z2223⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z6783 u16 16) u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3403,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z4500,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1498 93),Z5188,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z5801 u63 63) u106 106) u127 127),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z184,Z3639,(R (R (R Z7446 u16 16) u44 44) u80 80),Z184⟩,⟨(R u88 Z1020 88),Z4758,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u103 Z1798 103),Z5308,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),(R Z6142 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3866,(R Z7722 u64 64),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u96 (R u88 Z1235 88) 96),Z4904,(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5426,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z2810 u39 39),Z6440,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z551,(R (R Z4185 u63 63) u127 127),Z551,Z551⟩,⟨Z1389,Z5064,Z1389,Z1389⟩,⟨Z2277,Z5579,Z2277,Z2277⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6817 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,(R (R Z7200 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z906,(R (R Z4588 u63 63) u127 127),Z906,Z906⟩,⟨(R u93 Z1535 93),Z5210,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z5849 u63 63) u106 106) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z249,Z3708,(R (R Z7474 u16 16) u80 80),Z249⟩,⟨(R u29 Z1057 29),Z4790,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,Z5331,Z1847,Z1847⟩,⟨Z2670,(R (R Z6296 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z446 65),Z4016,(R Z7768 u64 64),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z4946,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z5453 u63 63) u127 127),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u88 Z2879 88),Z6564,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z579,Z4260,Z579,Z579⟩,⟨Z1412,Z5089,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z5623,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6873 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R (R Z7305 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z957,(R Z4668 u106 106),Z957,Z957⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5237,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2524 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z284,Z3762,Z7516,Z284⟩,⟨(R u88 Z1122 88),(R Z4819 u106 106),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u104 Z1863 104),Z5357,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2737,(R (R Z6326 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z496,Z4064,(R Z7836 u64 64),Z496⟩,⟨Z1336,(R (R Z4978 u63 63) u127 127),Z1336,Z1336⟩,⟨(R Z2157 u44 44),Z5499,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2939 113),Z6692,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4318,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u96 Z1444 96),(R (R Z5114 u63 63) u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 Z2328 109),(R (R Z5652 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(R (R (R Z6939 u16 16) u44 44) u80 80),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7062,(R u65 Z21 65)⟩,⟨(R Z720 u80 80),(R (R Z4420 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5164 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R Z5772 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z161,Z3579,(R (R Z7421 u16 16) u80 80),Z161⟩,⟨Z999,Z4736,Z999,Z999⟩,⟨(R Z1760 u106 106),(R Z5292 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2578 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3832,(R Z7690 u44 44),(R Z323 u39 39)⟩,⟨(R u88 Z1179 88),Z4874,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u104 Z1951 104),Z5403,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2777,Z6378,Z2777,Z2777⟩⟩,⟨⟨Z532,Z4151,Z532,Z532⟩,⟨Z1362,Z5045,Z1362,Z1362⟩,⟨Z2230,Z5553,Z2230,Z2230⟩,⟨Z2999,(R (R Z6788 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3427,(R Z7121 u44 44),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4512 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),Z5195,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 Z2466 104),(R (R Z5806 u63 63) u127 127),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z189,Z3645,(R (R (R Z7454 u16 16) u44 44) u80 80),Z189⟩,⟨Z1024,Z4764,Z1024,Z1024⟩,⟨Z1815,Z5315,Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z6192,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3875,(R Z7731 u64 64),(R u104 Z383 104)⟩,⟨(R u96 (R u88 Z1242 88) 96),Z4912,(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5434,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u103 Z2832 103),Z6500,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z557,Z4190,Z557,Z557⟩,⟨Z1396,Z5069,Z1396,Z1396⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z5586 u63 63) u127 127),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u60 Z3061 60),(R Z6838 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,(R Z7258 u44 44),(R u65 Z70 65)⟩,⟨Z923,Z4607,Z923,Z923⟩,⟨(R u29 Z1565 29),Z5217,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R (R Z5856 u63 63) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z259,Z3715,(R (R Z7480 u16 16) u80 80),Z259⟩,⟨(R u93 Z1082 93),Z4797,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1851 104),Z5336,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2678 u124 124),(R (R Z6306 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z462,Z4036,(R (R Z7781 u44 44) u64 64),Z462⟩,⟨Z1309,Z4952,Z1309,Z1309⟩,⟨(R u104 Z2070 104),(R (R Z5472 u63 63) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2883 104),(R Z6600 u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4278,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u60 Z1417 60),Z5096,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),(R Z5634 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),(R Z6883 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3527,Z7356,(R u65 Z116 65)⟩,⟨Z967,(R (R Z4692 u63 63) u127 127),Z967,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5242,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z5978,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z291,Z3767,(R Z7530 u64 64),Z291⟩,⟨(R u88 Z1132 88),Z4828,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u45 Z1879 45),(R (R Z5362 u63 63) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2747,(R (R Z6332 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨Z506,(R Z4095 u106 106),(R Z7852 u64 64),Z506⟩,⟨Z1344,(R (R Z4990 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2161,(R (R Z5505 u63 63) u127 127),Z2161,Z2161⟩,⟨(R u60 Z2950 60),Z6714,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4336,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 Z1451 96),Z5123,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2332 45),(R (R Z5679 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z6943 u16 16) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R (R Z7069 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z741,Z4452,Z741,Z741⟩,⟨(R u93 Z1490 93),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5782 u63 63) u127 127),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z165,Z3595,(R (R (R Z7437 u16 16) u44 44) u80 80),Z165⟩,⟨Z1009,(R Z4744 u106 106),Z1009,Z1009⟩,⟨Z1765,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z6076 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3855,(R Z7704 u64 64),(R u103 Z344 103)⟩,⟨Z1193,(R (R (R Z4888 u63 63) u106 106) u127 127),Z1193,Z1193⟩,⟨(R u104 Z1962 104),Z5410,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2782,(R Z6400 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z542,Z4156,Z542,Z542⟩,⟨Z1374,(R (R Z5050 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2236,(R Z5567 u106 106),Z2236,Z2236⟩,⟨(R u60 Z3009 60),Z6795,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,(R Z7156 u44 44),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4564 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5201 u106 106),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u104 Z2478 104),(R (R Z5813 u63 63) u127 127),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z193,Z3656,(R (R Z7459 u16 16) u80 80),Z193⟩,⟨(R u88 Z1032 88),Z4771,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1828,Z5321,Z1828,Z1828⟩,⟨(R u60 Z2639 60),Z6224,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u104 Z392 104),Z3879,(R Z7748 u44 44),(R u104 Z392 104)⟩,⟨(R u88 Z1250 88),Z4923,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5439,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6524,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z561,Z4248,Z561,Z561⟩,⟨Z1403,Z5074,Z1403,Z1403⟩,⟨(R u45 Z2297 45),(R Z5610 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6849 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R (R Z7277 u44 44) u64 64),(R u1 Z89 1)⟩,⟨Z931,(R (R Z4617 u63 63) u127 127),Z931,Z931⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5226,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 Z2515 113),Z5864,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z264,Z3722,(R (R (R Z7485 u16 16) u64 64) u80 80),Z264⟩,⟨Z1102,Z4801,Z1102,Z1102⟩,⟨(R u104 Z1855 104),Z5342,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2705,(R (R Z6311 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z472,(R (R Z4047 u63 63) u127 127),(R Z7820 u44 44),Z472⟩,⟨Z1322,Z4961,Z1322,Z1322⟩,⟨Z2083,(R Z5488 u106 106),Z2083,Z2083⟩,⟨Z2893,(R Z6642 u44 44),Z2893,Z2893⟩⟩,⟨⟨Z600,Z4300,Z600,Z600⟩,⟨Z1427,(R (R Z5101 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u109 Z2318 109),Z5639,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3196,(R Z6910 u44 44),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,(R (R Z7402 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z980,(R (R Z4708 u63 63) u127 127),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5253,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z5992,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z295,Z3794,(R Z7560 u64 64),Z295⟩,⟨(R u88 Z1137 88),Z4836,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1905 109),Z5380,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2752,(R (R Z6340 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨(R Z510 u106 106),Z4115,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1349,Z5016,Z1349,Z1349⟩,⟨(R Z2211 u44 44),(R (R Z5520 u63 63) u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z2961 60),(R Z6747 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4365 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1468 29),(R Z5131 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),Z5693,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3320,Z6986,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3393,(R (R Z7076 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),(R (R Z4467 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5796 u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z178,Z3632,(R (R Z7441 u16 16) u80 80),Z178⟩,⟨(R Z1015 u24 24),Z4752,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1788 u39 39),(R (R Z5302 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z3860,(R Z7716 u44 44),Z353⟩,⟨(R u88 Z1230 88),(R (R Z4897 u63 63) u127 127),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1975,(R (R Z5417 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2786,Z6416,Z2786,Z2786⟩⟩,⟨⟨Z546,Z4176,Z546,Z546⟩,⟨Z1383,Z5058,Z1383,Z1383⟩,⟨Z2240,Z5572,Z2240,Z2240⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6805 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,(R (R (R Z7195 u16 16) u44 44) u80 80),(R u65 Z62 65)⟩,⟨Z896,Z4582,Z896,Z896⟩,⟨(R u93 Z1531 93),Z5206,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),(R Z5843 u106 106),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3674,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u65 Z227 65)⟩,⟨Z1039,Z4780,Z1039,Z1039⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5326 u63 63) u127 127),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u60 Z2648 60),Z6260,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z429,Z3988,(R Z7758 u64 64),Z429⟩,⟨(R u29 Z1267 29),Z4939,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5448,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u104 Z2869 104),(R Z6544 u44 44),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z565,(R (R Z4252 u63 63) u127 127),Z565,Z565⟩,⟨Z1408,Z5083,Z1408,Z1408⟩,⟨(R u45 Z2302 45),(R Z5618 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6866 u44 44),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3498,(R (R Z7298 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z936,(R Z4656 u106 106),Z936,Z936⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5231,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u113 Z2519 113),Z5956,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z275,Z3758,Z7490,Z275⟩,⟨(R Z1118 u24 24),Z4808,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1859,Z5347,Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z483,Z4052,(R (R Z7826 u44 44) u64 64),Z483⟩,⟨Z1329,Z4973,Z1329,Z1329⟩,⟨(R u109 Z2121 109),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),Z6656,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z607,(R (R Z4309 u63 63) u127 127),Z607,Z607⟩,⟨(R Z1434 u32 32),Z5109,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2323 109),Z5645,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3202,(R (R Z6933 u16 16) u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z139,Z3563,(R (R Z7408 u16 16) u80 80),Z139⟩,⟨Z986,(R (R Z4719 u63 63) u127 127),Z986,Z986⟩,⟨Z1723,Z5273,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6006,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3818,Z7586,Z300⟩,⟨Z1165,Z4844,Z1165,Z1165⟩,⟨Z1924,Z5385,Z1924,Z1924⟩,⟨Z2758,(R (R Z6344 u16 16) u80 80),Z2758,Z2758⟩⟩,⟨⟨Z516,Z4124,Z516,Z516⟩,⟨Z1353,Z5024,Z1353,Z1353⟩,⟨Z2218,Z5527,Z2218,Z2218⟩,⟨Z2979,(R Z6778 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z692 u16 16),Z4386,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1472 29),Z5148,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2357 109),(R (R Z5701 u63 63) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3327,(R Z7002 u44 44),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R Z7035 u64 64),(R u1 Z18 1)⟩,⟨Z715,Z4408,Z715,Z715⟩,⟨(R u29 Z1483 29),Z5160,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2365 109),Z5757,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z158,Z3574,(R (R (R Z7416 u16 16) u44 44) u80 80),Z158⟩,⟨Z993,(R (R Z4732 u63 63) u127 127),Z993,Z993⟩,⟨Z1737,Z5280,Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z6024,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,Z3829,(R Z7622 u64 64),Z308⟩,⟨(R u88 Z1175 88),(R Z4869 u106 106),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1947 u40 40),(R Z5399 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2771,Z6350,Z2771,Z2771⟩⟩,⟨⟨Z525,Z4134,Z525,Z525⟩,⟨Z1358,(R (R (R Z5041 u63 63) u106 106) u127 127),Z1358,Z1358⟩,⟨Z2224,Z5549,Z2224,Z2224⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6784 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3417,(R Z7094 u64 64),Z35⟩,⟨(R Z774 u80 80),Z4506,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5189 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5802,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z185,Z3641,(R (R Z7447 u16 16) u80 80),Z185⟩,⟨(R u88 Z1021 88),Z4759,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1800,(R (R Z5309 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u113 Z2614 113),Z6160,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3868,Z7724,(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u96 (R u88 Z1236 88) 96),Z4906,(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5427,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z6446 u64 64),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z554,(R (R Z4186 u63 63) u127 127),Z554,Z554⟩,⟨Z1391,(R Z5066 u106 106),Z1391,Z1391⟩,⟨Z2286,(R (R Z5580 u63 63) u127 127),Z2286,Z2286⟩,⟨(R Z3051 u127 127),(R Z6832 u44 44),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3458,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z907,(R Z4594 u106 106),Z907,Z907⟩,⟨(R u93 Z1536 93),Z5213,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z5852 u63 63) u106 106) u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z250,Z3710,(R (R Z7476 u16 16) u80 80),Z250⟩,⟨(R u93 Z1070 93),(R Z4792 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R Z5333 u106 106),Z1848,Z1848⟩,⟨(R Z2675 u124 124),(R (R Z6298 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4024 u106 106),(R Z7776 u44 44),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z4947,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5464,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u104 Z2880 104),(R Z6568 u64 64),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4262,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1413,Z5090,Z1413,Z1413⟩,⟨(R u45 Z2307 45),(R (R Z5624 u63 63) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3158,(R Z6877 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z959,(R (R (R Z4671 u63 63) u106 106) u127 127),Z959,Z959⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5238,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2525 49),(R (R Z5971 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z287,Z3763,Z7517,Z287⟩,⟨(R u88 Z1124 88),Z4821,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1864,Z5358,Z1864,Z1864⟩,⟨Z2738,(R (R Z6327 u16 16) u80 80),Z2738,Z2738⟩⟩,⟨⟨Z497,Z4083,(R Z7841 u64 64),Z497⟩,⟨Z1341,Z4981,Z1341,Z1341⟩,⟨(R Z2158 u44 44),Z5501,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2946,Z6704,Z2946,Z2946⟩⟩,⟨⟨Z615,Z4322,Z615,Z615⟩,⟨(R u96 Z1445 96),Z5117,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2329,(R (R Z5671 u63 63) u127 127),Z2329,Z2329⟩,⟨(R u96 Z3305 96),(R (R Z6940 u16 16) u80 80),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z7066,(R u65 Z22 65)⟩,⟨(R Z721 u80 80),Z4434,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5173 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z162,Z3581,(R (R (R Z7422 u16 16) u64 64) u80 80),Z162⟩,⟨Z1003,Z4738,Z1003,Z1003⟩,⟨Z1761,(R Z5293 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2579 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3840,Z7694,(R u103 Z335 103)⟩,⟨(R u88 Z1180 88),(R (R Z4875 u63 63) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u104 Z1954 104),Z5404,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2778,Z6392,Z2778,Z2778⟩⟩,⟨⟨Z536,Z4152,Z536,Z536⟩,⟨Z1368,(R (R Z5046 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2231,Z5557,Z2231,Z2231⟩,⟨(R u60 Z3002 60),(R (R Z6791 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3428,(R Z7127 u64 64),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4555,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1508 29),Z5196,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u104 Z2469 104),Z5807,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z190,Z3649,(R (R Z7455 u16 16) u80 80),Z190⟩,⟨(R u88 Z1026 88),Z4766,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1818,Z5317,Z1818,Z1818⟩,⟨Z2628,(R Z6206 u44 44),Z2628,Z2628⟩⟩,⟨⟨(R u88 Z385 88),Z3876,(R Z7732 u64 64),(R u88 Z385 88)⟩,⟨(R u96 (R u88 Z1244 88) 96),(R Z4914 u106 106),(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨(R u103 Z2016 103),(R Z5436 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2835 u127 127),(R Z6506 u44 44),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z558,(R Z4226 u106 106),Z558,Z558⟩,⟨Z1400,Z5071,Z1400,Z1400⟩,⟨(R (R Z2292 u106 106) u124 124),Z5593,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u60 Z3067 60),(R Z6841 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,(R Z7272 u44 44),(R u65 Z71 65)⟩,⟨Z926,Z4608,Z926,Z926⟩,⟨(R u29 Z1567 29),Z5218,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z5858,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z261,Z3716,(R (R Z7481 u16 16) u80 80),Z261⟩,⟨(R u93 Z1083 93),(R (R Z4798 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z5338,Z1852,Z1852⟩,⟨(R Z2679 u124 124),(R (R Z6307 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z466,Z4044,(R Z7790 u64 64),Z466⟩,⟨Z1315,Z4956,Z1315,Z1315⟩,⟨(R u104 Z2072 104),Z5475,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u88 Z2884 88),(R Z6630 u44 44),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z593,Z4294,Z593,Z593⟩,⟨Z1421,Z5097,Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R Z5636 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3182 u64 64),(R (R Z6886 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,(R (R Z7382 u44 44) u64 64),(R u65 Z117 65)⟩,⟨Z970,(R (R Z4705 u63 63) u127 127),Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5243,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z5980,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3773,(R Z7547 u44 44),Z292⟩,⟨(R u88 Z1133 88),Z4829,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 Z1880 45),(R Z5375 u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2748,(R (R Z6334 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R Z507 u106 106),Z4104,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1345,Z4997,Z1345,Z1345⟩,⟨(R Z2162 u44 44),(R (R Z5508 u63 63) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2952,(R (R Z6716 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4345,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1453,Z5125,Z1453,Z1453⟩,⟨(R u45 Z2333 45),(R Z5688 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,(R (R Z6944 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R (R Z7071 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),Z4462,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),Z5178,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z5784,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z172,Z3596,(R (R Z7438 u16 16) u80 80),Z172⟩,⟨(R Z1010 u24 24),Z4746,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1785,Z5298,Z1785,Z1785⟩,⟨(R u49 Z2590 49),Z6080,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3856,(R Z7712 u44 44),(R u103 Z345 103)⟩,⟨Z1200,(R (R Z4893 u63 63) u127 127),Z1200,Z1200⟩,⟨(R u104 Z1963 104),(R (R Z5411 u63 63) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2783,Z6406,Z2783,Z2783⟩⟩,⟨⟨Z543,(R Z4163 u106 106),Z543,Z543⟩,⟨Z1375,(R (R Z5053 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2237,(R Z5568 u106 106),Z2237,Z2237⟩,⟨(R Z3025 u63 63),(R Z6799 u44 44),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,(R (R Z7157 u44 44) u64 64),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4573,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5202,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R Z2484 u80 80),(R (R Z5816 u63 63) u127 127),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3668,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z195 1)⟩,⟨(R u88 Z1033 88),Z4775,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1834,Z5322,Z1834,Z1834⟩,⟨(R u60 Z2645 60),(R Z6232 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3881,(R Z7749 u44 44),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1254,Z4931,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5441,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z6532 u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z562,(R (R Z4249 u63 63) u127 127),Z562,Z562⟩,⟨Z1404,Z5075,Z1404,Z1404⟩,⟨(R u45 Z2298 45),Z5613,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6855 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,Z7280,(R u1 Z90 1)⟩,⟨Z932,(R (R Z4618 u63 63) u127 127),Z932,Z932⟩,⟨(R u93 Z1590 93),(R Z5228 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R (R Z5865 u63 63) u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z265,Z3733,(R (R Z7486 u16 16) u80 80),Z265⟩,⟨Z1114,Z4803,Z1114,Z1114⟩,⟨(R u104 Z1856 104),Z5343,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2708 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z475,(R (R Z4048 u63 63) u127 127),(R Z7821 u44 44),Z475⟩,⟨Z1323,(R (R Z4965 u63 63) u127 127),Z1323,Z1323⟩,⟨(R u45 Z2084 45),(R Z5489 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R Z6644 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z601,Z4305,Z601,Z601⟩,⟨(R u60 Z1428 60),Z5103,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2320 109),Z5641,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3197,Z6911,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R (R (R Z7404 u16 16) u44 44) u80 80),(R u65 Z128 65)⟩,⟨Z983,Z4715,Z983,Z983⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5254,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z5996,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z296,Z3799,(R Z7565 u64 64),Z296⟩,⟨Z1140,(R (R Z4837 u63 63) u127 127),Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R (R Z5381 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R (R Z6341 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4117 u63 63) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1350,Z5019,Z1350,Z1350⟩,⟨(R Z2212 u44 44),Z5523,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z2962 60),Z6761,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4366 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),Z5133,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),(R (R Z5697 u63 63) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3321,Z6989,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3394,(R (R Z7077 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z750,(R (R Z4468 u63 63) u127 127),Z750,Z750⟩,⟨(R u93 Z1495 93),Z5183,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R Z5797 u106 106),Z2435,Z2435⟩⟩,⟨⟨Z181,Z3633,(R (R Z7442 u16 16) u80 80),Z181⟩,⟨(R u88 Z1016 88),Z4753,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1789,Z5303,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6120,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z3861,(R (R Z7717 u44 44) u64 64),Z354⟩,⟨(R u88 Z1231 88),Z4899,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5419,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2787,(R Z6424 u44 44),Z2787,Z2787⟩⟩,⟨⟨Z547,Z4182,Z547,Z547⟩,⟨Z1384,Z5060,Z1384,Z1384⟩,⟨Z2241,Z5573,Z2241,Z2241⟩,⟨(R (R Z3047 u124 124) u127 127),Z6807,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,(R (R Z7196 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z900,Z4583,Z900,Z900⟩,⟨(R u93 Z1532 93),(R (R Z5207 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2502 49),(R Z5845 u106 106),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u65 Z232 65)⟩,⟨Z1042,Z4782,Z1042,Z1042⟩,⟨(R (R Z1844 u40 40) u44 44),Z5327,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2651,(R Z6266 u44 44),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z434 65),Z3992,(R Z7762 u64 64),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),Z4940,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5449,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u88 Z2873 88),Z6548,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z567,Z4254,Z567,Z567⟩,⟨Z1409,Z5084,Z1409,Z1409⟩,⟨(R u45 Z2303 45),Z5619,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6867 u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,(R (R (R Z7300 u16 16) u44 44) u80 80),(R u1 Z100 1)⟩,⟨Z941,(R Z4660 u106 106),Z941,Z941⟩,⟨(R u96 Z1639 96),Z5233,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u113 Z2521 113),Z5960,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z3759,Z7495,Z281⟩,⟨(R Z1119 u24 24),Z4809,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,Z5348,Z1860,Z1860⟩,⟨Z2731,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z486,Z4058,(R Z7830 u44 44),Z486⟩,⟨Z1330,Z4974,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z5494,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z6664,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z611,(R (R Z4310 u63 63) u127 127),Z611,Z611⟩,⟨(R u96 Z1440 96),Z5110,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2324 109),(R (R Z5646 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3206,(R (R Z6935 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z141,Z3564,(R (R Z7409 u16 16) u80 80),Z141⟩,⟨Z988,(R (R Z4720 u63 63) u127 127),Z988,Z988⟩,⟨Z1729,Z5275,Z1729,Z1729⟩,⟨(R u113 Z2554 113),Z6008,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z302,Z3820,(R Z7587 u64 64),Z302⟩,⟨Z1167,Z4847,Z1167,Z1167⟩,⟨Z1930,Z5388,Z1930,Z1930⟩,⟨Z2759,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z518,Z4126,Z518,Z518⟩,⟨Z1354,(R (R Z5028 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2219,Z5528,Z2219,Z2219⟩,⟨Z2990,(R (R Z6779 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z693 u16 16),(R Z4394 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5150 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z5703,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3328,(R Z7016 u44 44),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R (R Z7053 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z718 u80 80),(R (R Z4417 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),Z5161,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2381 u106 106),Z5759,(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨Z159,Z3575,(R (R Z7417 u16 16) u80 80),Z159⟩,⟨Z997,Z4733,Z997,Z997⟩,⟨Z1757,Z5283,Z1757,Z1757⟩,⟨Z2575,(R Z6026 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z314,Z3830,(R Z7626 u64 64),Z314⟩,⟨(R u88 Z1177 88),Z4871,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1948 u40 40),(R Z5401 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2774,Z6358,Z2774,Z2774⟩⟩,⟨⟨Z529,Z4142,Z529,Z529⟩,⟨Z1359,Z5042,Z1359,Z1359⟩,⟨Z2225,(R (R Z5550 u63 63) u127 127),Z2225,Z2225⟩,⟨(R Z2997 u106 106),(R (R (R Z6786 u16 16) u44 44) u80 80),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3422,Z7104,(R u1 Z36 1)⟩,⟨Z776,(R (R Z4510 u63 63) u127 127),Z776,Z776⟩,⟨(R u29 Z1505 29),(R (R Z5192 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z5803,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z187,Z3642,(R (R Z7451 u16 16) u80 80),Z187⟩,⟨(R u88 Z1022 88),(R Z4761 u106 106),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u103 Z1808 103),(R (R Z5312 u63 63) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z6180,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z380,Z3873,(R Z7726 u64 64),Z380⟩,⟨(R u96 (R u88 Z1238 88) 96),Z4907,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5429,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u103 Z2823 103),(R Z6448 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z555,(R (R Z4187 u63 63) u127 127),Z555,Z555⟩,⟨Z1394,Z5067,Z1394,Z1394⟩,⟨(R (R Z2289 u106 106) u124 124),Z5582,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u60 Z3054 60),Z6833,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3460,Z7245,(R u65 Z68 65)⟩,⟨Z908,(R Z4595 u106 106),Z908,Z908⟩,⟨Z1553,(R Z5215 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z5853,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z255,Z3712,(R (R Z7477 u16 16) u80 80),Z255⟩,⟨(R u93 Z1076 93),Z4794,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1849 104),Z5334,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2676 u124 124),(R (R Z6299 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z455,Z4032,(R Z7777 u44 44),Z455⟩,⟨Z1304,Z4948,Z1304,Z1304⟩,⟨(R u104 Z2068 104),(R Z5466 u106 106),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u88 Z2881 88),(R Z6576 u44 44),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4274,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1415,Z5093,Z1415,Z1415⟩,⟨(R u45 Z2312 45),(R Z5632 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3179 u64 64),(R Z6880 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z113,Z3508,Z7343,Z113⟩,⟨Z960,(R (R (R Z4672 u63 63) u106 106) u127 127),Z960,Z960⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z5240 u106 106),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u49 Z2526 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z288,Z3764,Z7519,Z288⟩,⟨(R u88 Z1125 88),Z4824,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1868,Z5359,Z1868,Z1868⟩,⟨Z2744,(R (R Z6328 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z499,Z4086,(R Z7842 u64 64),Z499⟩,⟨Z1342,Z4985,Z1342,Z1342⟩,⟨(R Z2159 u44 44),(R (R Z5502 u63 63) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z2947 60),(R Z6708 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4332,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1447,Z5118,Z1447,Z1447⟩,⟨(R u45 Z2330 45),Z5675,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u96 Z3306 96),(R (R Z6941 u16 16) u80 80),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R Z7067 u64 64),(R u65 Z23 65)⟩,⟨Z722,(R Z4442 u106 106),Z722,Z722⟩,⟨(R u93 Z1488 93),(R Z5174 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),(R (R Z5778 u63 63) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z163,Z3589,(R (R Z7434 u16 16) u80 80),Z163⟩,⟨Z1004,Z4741,Z1004,Z1004⟩,⟨(R Z1762 u106 106),(R Z5294 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2586 49),Z6052,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3841,(R Z7696 u64 64),(R u103 Z341 103)⟩,⟨(R u88 Z1181 88),(R Z4884 u106 106),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1957,(R (R Z5407 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2780,(R Z6398 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z539,Z4154,Z539,Z539⟩,⟨Z1369,Z5047,Z1369,Z1369⟩,⟨Z2232,(R (R Z5558 u63 63) u127 127),Z2232,Z2232⟩,⟨(R u60 Z3003 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3430,(R Z7152 u44 44),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),Z5198,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 Z2472 104),Z5809,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z191,Z3651,(R (R Z7456 u16 16) u80 80),Z191⟩,⟨(R u88 Z1027 88),(R (R Z4767 u63 63) u127 127),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1821,Z5318,Z1821,Z1821⟩,⟨(R u60 Z2633 60),(R Z6208 u44 44),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3877,(R Z7734 u44 44),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u96 (R u88 Z1245 88) 96),Z4916,(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,⟨(R u103 Z2021 103),Z5437,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2840,(R Z6508 u44 44),Z2840,Z2840⟩⟩,⟨⟨Z559,Z4232,Z559,Z559⟩,⟨Z1401,(R (R Z5072 u63 63) u127 127),Z1401,Z1401⟩,⟨(R Z2293 u124 124),Z5596,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6843,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3467,(R Z7273 u44 44),Z87⟩,⟨Z927,Z4615,Z927,Z927⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5220,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2513 113),(R (R Z5859 u63 63) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z262,Z3718,(R (R (R Z7482 u16 16) u64 64) u80 80),Z262⟩,⟨Z1091,Z4799,Z1091,Z1091⟩,⟨Z1853,(R (R Z5339 u63 63) u127 127),Z1853,Z1853⟩,⟨(R Z2680 u124 124),(R (R Z6308 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z469,(R (R Z4045 u63 63) u127 127),(R Z7795 u64 64),Z469⟩,⟨Z1318,Z4957,Z1318,Z1318⟩,⟨(R u104 Z2075 104),Z5476,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 (R u88 Z2885 88) 104),(R Z6636 u44 44),(R u104 (R u88 Z2885 88) 104),(R u104 (R u88 Z2885 88) 104)⟩⟩,⟨⟨Z594,Z4296,Z594,Z594⟩,⟨(R u60 Z1422 60),Z5098,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2316 109),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R (R Z6902 u16 16) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3530,(R (R Z7398 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z971,(R (R Z4706 u63 63) u127 127),Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5245,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z5986,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z293,Z3774,Z7552,Z293⟩,⟨(R u88 Z1134 88),(R Z4831 u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1894 u39 39),Z5377,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2749,(R (R Z6336 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R Z508 u106 106),Z4106,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1347,(R (R Z5001 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2189,Z5515,Z2189,Z2189⟩,⟨(R u60 Z2958 60),Z6732,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4356,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u96 Z1456 96),(R (R Z5126 u63 63) u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u45 Z2334 45),(R Z5691 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R (R Z7073 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),Z4464,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1492 93),Z5179,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5785 u63 63) u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z175,Z3613,(R (R Z7439 u16 16) u80 80),Z175⟩,⟨(R Z1011 u24 24),(R (R Z4750 u63 63) u127 127),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1786 u39 39),Z5299,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6100 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3857,(R Z7713 u44 44),(R u103 Z346 103)⟩,⟨(R u88 Z1228 88),Z4894,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 Z1966 104),Z5413,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2784,Z6408,Z2784,Z2784⟩⟩,⟨⟨Z544,(R Z4164 u106 106),Z544,Z544⟩,⟨Z1380,(R (R Z5056 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2238,(R Z5570 u106 106),Z2238,Z2238⟩,⟨Z3041,Z6800,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3436,(R Z7166 u64 64),(R u1 Z44 1)⟩,⟨Z883,Z4574,Z883,Z883⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5203,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u49 Z2490 49),(R Z5841 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3670,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u65 Z221 65)⟩,⟨(R u88 Z1034 88),(R Z4777 u106 106),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5323,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u60 Z2646 60),Z6244,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3976,(R (R Z7753 u44 44) u64 64),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u29 Z1255 29),Z4932,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5442 u63 63) u127 127),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z6536,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z563,(R (R Z4250 u63 63) u127 127),Z563,Z563⟩,⟨Z1406,Z5076,Z1406,Z1406⟩,⟨(R u45 Z2299 45),Z5615,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6863 u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R Z7286 u64 64),(R u1 Z91 1)⟩,⟨Z933,(R (R Z4619 u63 63) u127 127),Z933,Z933⟩,⟨(R u93 Z1591 93),Z5229,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),(R (R Z5868 u63 63) u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3735,(R (R (R Z7487 u16 16) u64 64) u80 80),Z267⟩,⟨(R Z1116 u24 24),Z4804,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u104 Z1857 104),(R Z5345 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2713 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z477,Z4050,(R (R Z7822 u44 44) u64 64),Z477⟩,⟨Z1327,Z4967,Z1327,Z1327⟩,⟨(R u45 Z2089 45),(R Z5490 u106 106),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2916,(R Z6648 u44 44),Z2916,Z2916⟩⟩,⟨⟨Z605,Z4306,Z605,Z605⟩,⟨(R u60 Z1429 60),Z5106,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2321 109),(R (R Z5642 u63 63) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3198,Z6912,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3538,(R (R Z7405 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z984,Z4716,Z984,Z984⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5257 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6002 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z297,Z3801,Z7582,Z297⟩,⟨Z1146,Z4840,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5383 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2755,(R (R Z6342 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨Z512,(R (R Z4119 u63 63) u127 127),Z512,Z512⟩,⟨Z1351,(R (R Z5020 u63 63) u127 127),Z1351,Z1351⟩,⟨(R Z2214 u44 44),(R Z5525 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2963,(R (R Z6764 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4368 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z5136,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),Z5698,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3323,(R Z6994 u44 44),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3395,(R (R Z7079 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4478,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1496 93),Z5185,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z5798 u106 106),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z182,Z3635,(R (R (R Z7443 u16 16) u64 64) u80 80),Z182⟩,⟨Z1017,Z4754,Z1017,Z1017⟩,⟨(R Z1791 u39 39),Z5305,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),Z6132,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3863,Z7718,(R (R Z374 u16 16) u24 24)⟩,⟨(R u96 (R u88 Z1232 88) 96),(R (R Z4900 u63 63) u127 127),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5424 u106 106),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2791,Z6426,Z2791,Z2791⟩⟩,⟨⟨Z548,Z4183,Z548,Z548⟩,⟨Z1385,Z5061,Z1385,Z1385⟩,⟨Z2273,(R (R Z5576 u63 63) u127 127),Z2273,Z2273⟩,⟨(R (R Z3048 u124 124) u127 127),Z6812,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3454,(R (R Z7197 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z901,Z4584,Z901,Z901⟩,⟨(R u93 Z1533 93),Z5208,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3677,(R (R (R Z7472 u16 16) u44 44) u80 80),Z244⟩,⟨(R u29 Z1044 29),(R (R Z4783 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1845 104),Z5328,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2664,(R Z6268 u44 44),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z440 65),Z3996,(R Z7765 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z4942,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5450,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u104 Z2874 104),Z6552,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z568,Z4256,Z568,Z568⟩,⟨Z1410,(R (R Z5087 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2304 45),Z5620,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6868 u44 44) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3501,(R (R Z7301 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z953,(R Z4666 u106 106),Z953,Z953⟩,⟨(R u96 (R u88 Z1641 88) 96),(R (R Z5234 u63 63) u127 127),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨Z2522,Z5964,Z2522,Z2522⟩⟩,⟨⟨Z282,Z3760,(R Z7500 u64 64),Z282⟩,⟨Z1120,Z4811,Z1120,Z1120⟩,⟨(R u104 Z1861 104),Z5350,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2734,(R (R (R Z6323 u16 16) u44 44) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z488,Z4060,(R (R Z7831 u44 44) u64 64),Z488⟩,⟨Z1333,Z4975,Z1333,Z1333⟩,⟨(R Z2133 u106 106),Z5495,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2933 113),(R Z6672 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4312 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1441,Z5111,Z1441,Z1441⟩,⟨(R u109 Z2325 109),Z5648,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3207,(R (R Z6936 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z146,Z3566,(R (R (R Z7410 u16 16) u64 64) u80 80),Z146⟩,⟨Z989,(R (R Z4729 u63 63) u127 127),Z989,Z989⟩,⟨Z1730,(R (R Z5276 u63 63) u127 127),Z1730,Z1730⟩,⟨(R u113 Z2555 113),Z6012,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z303,Z3823,(R Z7596 u64 64),Z303⟩,⟨(R Z1169 u24 24),(R (R Z4848 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1943,(R (R Z5389 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2760,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2760,Z2760⟩⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,⟨Z1355,(R Z5036 u106 106),Z1355,Z1355⟩,⟨Z2220,Z5530,Z2220,Z2220⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z6780 u16 16) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4397,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5156 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),(R (R Z5704 u63 63) u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3331,(R Z7017 u44 44),Z3331,Z3331⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34275 ok34275)
