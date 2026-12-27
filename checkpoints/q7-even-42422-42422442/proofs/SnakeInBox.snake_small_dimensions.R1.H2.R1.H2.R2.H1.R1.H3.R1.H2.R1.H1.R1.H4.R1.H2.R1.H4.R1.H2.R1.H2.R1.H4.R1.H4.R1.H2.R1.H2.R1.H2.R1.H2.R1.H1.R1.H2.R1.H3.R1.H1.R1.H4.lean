import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s27393 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12886237248) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 11543412780) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 9003074035555431710734) (lf 1614019) (lf 1614019)) (lf 1080994218402152652)) (node (node (lf 10268778629) (lf 8264925050528321617936) (lf 10268778629) (lf 10268778629)) (node (lf 1062952877763674252) (lf 131953610063926) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 118758396592166) (lf 121509793800333) (lf 121509793800333)) (lf 16577880279)) (node (node (lf 44531361898505) (lf 864774696976515096) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 1044920335634071572) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 8560118002699601379364) (lf 48934106603545) (lf 48934106603545)) (lf 3195173)) (node (node (lf 7896026202252887867526) (lf 7084324430306089467934) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499763) (lf 78074452492296) (lf 499763) (lf 499763)) (node (lf 1892515) (lf 9076843038133824847960) (lf 1892515) (lf 1892515)) (lf 3309933))) (node (node (node (lf 1597579) (lf 15033172035) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 8855301942174068244526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1468229559387742274) (lf 747678907372978196) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 132507192058031)) (node (node (lf 81000834017446539126980612) (lf 7527136352371890192400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 13690896460) (lf 131403384938639) (lf 131403384938639)) (node (lf 15973531790) (lf 108864805060676) (lf 15973531790) (lf 15973531790)) (lf 1693418338862825560)) (node (node (lf 14161191059) (lf 123155503644696) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 655387) (lf 101717107957911) (lf 101717107957911)) (node (lf 761931) (lf 9003074047650059616292) (lf 761931) (lf 761931)) (lf 3408193)) (node (node (lf 10330573028832560971784) (lf 8264961087021922041886) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1466523) (lf 135249057988616) (lf 1466523) (lf 1466523)) (lf 15638241445) (lf 3187075))) (node (node (node (lf 13221568645) (lf 6346382602065745772560) (lf 13221568645) (lf 13221568645)) (node (lf 7046897703) (lf 8264961099116549947444) (lf 7046897703) (lf 7046897703)) (node (lf 15638143173) (lf 127553416003606) (lf 15638143173) (lf 15638143173)) (lf 7584194665)) (node (node (lf 112711552966797) (lf 5829873772398985314328) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583686673) (lf 738675560167014408) (lf 7583686673) (lf 7583686673)) (node (lf 64327403610181) (lf 15838576720) (lf 64327403610181) (lf 64327403610181)) (lf 17248952513)) (node (node (lf 6641530511650192507012) (lf 774704903452196892) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 1044925283906158628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 9002902921859335503928) (lf 6241820701) (lf 6241820701)) (lf 3457357)) (node (node (lf 237595) (lf 117658348077086) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 972852292208951304) (lf 12684992669) (lf 12684992669)) (lf 16040927463) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 86871082516496) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 123157382692916) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 9003074039953478221846) (lf 15772246155) (lf 15772246155)) (lf 16577880275)) (node (node (lf 9731956871) (lf 8855211858086892765208) (lf 9731956871) (lf 9731956871)) (node (lf 16308953267) (lf 891797947766325260) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 130857722298476) (lf 119311441748167) (lf 119311441748167)) (lf 3162391)) (node (node (lf 87421443301511) (lf 864776895999770652) (lf 87421443301511) (lf 87421443301511)) (node (lf 466997) (lf 1071957876786708536) (lf 466997) (lf 466997)) (node (lf 1585320401323098192) (lf 9003074065242245660740) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359067)) (node (node (lf 8117414155484147122316) (lf 8855247897879028072492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 135249326424076) (lf 1564847) (lf 1564847)) (lf 16040960235) (lf 918828892922937388)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163272949836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 123156845821996) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 90169885884436) (lf 1613893) (lf 1613893)) (lf 1067481769849749676)) (node (node (lf 9597722763) (lf 7084360451406527102992) (lf 9597722763) (lf 9597722763)) (node (lf 3154468903) (lf 112163071557696) (lf 3154468903) (lf 3154468903)) (node (lf 990904631520952460) (lf 135251071254566) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577650871)) (node (node (lf 5435957261) (lf 105563317338136) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 10067337238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288981) (lf 8560172045895129923620) (lf 6510288981) (lf 6510288981)) (lf 3359023)) (node (node (lf 13745439023113) (lf 8855211861385427648542) (lf 13745439023113) (lf 13745439023113)) (node (lf 516147) (lf 675614716265152520) (lf 516147) (lf 516147)) (node (lf 1990851) (lf 9003074085033454960744) (lf 1990851) (lf 1990851)) (lf 3244399))) (node (node (node (lf 1089541) (lf 16107724912) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 112161863598126) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1761479) (lf 1098959680724140052) (lf 1761479) (lf 1761479)) (lf 1958123)) (node (node (lf 95118293049483) (lf 8855301925681393827856) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 1008923970718318676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418129) (lf 129755526299716) (lf 62127843418129) (lf 62127843418129)) (lf 1693417238545760312)) (node (node (lf 1220629) (lf 6641539521041959993372) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 14496522328) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 8560118003799113007142) (lf 1810643) (lf 1810643)) (lf 3547567)) (node (node (lf 101715094462601) (lf 864777995511398430) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575925) (lf 9002749773083725561864) (lf 4362575925) (lf 4362575925)) (lf 16443547845) (lf 878287698908119056))) (node (node (node (lf 11074183301) (lf 7526974222785304559632) (lf 11074183301) (lf 11074183301)) (node (lf 860197) (lf 7896071253637961613364) (lf 860197) (lf 860197)) (node (lf 127557845958852) (lf 135249997512726) (lf 127557845958852) (lf 127557845958852)) (lf 141303419363565)) (node (node (lf 7527046286980976582794) (lf 85772107743256) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362444817) (lf 85221278613512) (lf 4362444817) (lf 4362444817)) (node (lf 102762089264516544363790356) (lf 2097232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3293443)) (node (node (lf 810733704834072708) (lf 7084333436405832597532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655861) (lf 828753601303609382) (lf 3825655861) (lf 3825655861)) (node (lf 14832738461) (lf 9002983986652628320312) (lf 14832738461) (lf 14832738461)) (lf 3293521)) (node (node (lf 1269907) (lf 7084333445201925619756) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 9003056017858387312648) (lf 4362592287) (lf 4362592287)) (lf 16577847527) (lf 107212853379100))) (node (node (node (lf 13355835527) (lf 7084324422609508073488) (lf 13355835527) (lf 13355835527)) (node (lf 3020201997) (lf 8265006136212335362102) (lf 3020201997) (lf 3020201997)) (node (lf 44535388921869) (lf 108862657576996) (lf 44535388921869) (lf 44535388921869)) (lf 2007157)) (node (node (lf 96217938911371) (lf 783709903683698712) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 1062934733606715404) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 135255903092846) (lf 119311441649815) (lf 119311441649815)) (lf 3424537)) (node (node (lf 118207768879239) (lf 8855355975473992138780) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543129) (lf 972885282054144068) (lf 4362543129) (lf 4362543129)) (node (lf 17181712600) (lf 1062968266563715152) (lf 17181712600) (lf 17181712600)) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 7527136367765052981292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197744825) (lf 972854491232206860) (lf 141300197744825) (lf 141300197744825)) (lf 1071986469458493610) (lf 13087637548)))) (node (node (node (node (lf 1335429) (lf 13691805772) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049378) (lf 98967723868206) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940565910645915652) (lf 9932767252) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13503521126143666995246)) (node (node (lf 7453250302387237781643) (lf 8855247882485865283600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449468943) (lf 8265105220901695832128) (lf 7449468943) (lf 7449468943)) (node (lf 1062970472097415308) (lf 12348686392) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7986913337)) (node (node (lf 79724123619464) (lf 963853888913047576) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633258023) (lf 1044920335768289302) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691792317210438565912) (lf 9076689887159191650340) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3408183)) (node (node (lf 48929945346057) (lf 7895990176750040891422) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564861) (lf 101164197019656) (lf 1564861) (lf 1564861)) (lf 7047258181) (lf 3252619))) (node (node (node (lf 4630585349) (lf 6641512492847125954576) (lf 4630585349) (lf 4630585349)) (node (lf 319525) (lf 8265105211006091182126) (lf 319525) (lf 319525)) (node (lf 15503909063) (lf 1153055654958497812) (lf 15503909063) (lf 15503909063)) (lf 16040911023)) (node (node (lf 95117487743109) (lf 112159850332176) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362461229) (lf 16107044948) (lf 4362461229) (lf 4362461229)) (node (lf 1513271053890756624) (lf 118760544075846) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 17248936127)) (node (node (lf 46732801187861) (lf 711654508668895260) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 15973179502) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 972868784883367974) (lf 1728667) (lf 1728667)) (lf 3293509)) (node (node (lf 119309428007061) (lf 105563719991326) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074909) (lf 7969741112153366380552) (lf 4094074909) (lf 4094074909)) (lf 7449944167) (lf 9664225296))) (node (node (node (lf 1543577607) (lf 6420178585559972954128) (lf 1543577607) (lf 1543577607)) (node (lf 466953) (lf 112162266251316) (lf 466953) (lf 466953)) (node (lf 127557845958792) (lf 9002749780780306956310) (lf 127557845958792) (lf 127557845958792)) (lf 132507124990184)) (node (node (lf 25840603766799) (lf 86871619387416) (lf 25840603766799) (lf 25840603766799)) (node (lf 925761) (lf 140747891343368) (lf 925761) (lf 925761)) (node (lf 48934106488855) (lf 134154915053656) (lf 48934106488855) (lf 48934106488855)) (lf 3383707)) (node (node (lf 30238650343447) (lf 7084360458003596869660) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543159) (lf 972868789379727398) (lf 4362543159) (lf 4362543159)) (node (lf 6376054815) (lf 9076843020541638803512) (lf 6376054815) (lf 6376054815)) (lf 3473749)) (node (node (lf 10478164998020038606868) (lf 8855220876281263800364) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 90169349013516) (lf 12953575607) (lf 12953575607)) (lf 15503777959) (lf 10469531676))) (node (node (node (lf 1122313) (lf 8264916043329066860560) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 7896125297933001785398) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 129753378816036) (lf 59928820162573) (lf 59928820162573)) (lf 134706416615604)) (node (node (lf 10671480967) (lf 7084360455804573614104) (lf 10671480967) (lf 10671480967)) (node (lf 101716973740181) (lf 882790748645785614) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068102) (lf 6789149506826970382372) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3440925)) (node (node (lf 118209782145171) (lf 10469670940) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 1107993270875504708) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892581) (lf 1071984262045827152) (lf 1892581) (lf 1892581)) (lf 3473761)) (node (node (lf 855771350710796430) (lf 8855301941074556616748) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 1153051256375050252) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 110016382146554406048989228) (lf 11677491246)))) (node (node (node (node (lf 1335431) (lf 688195) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 7527136368864564609070) (lf 1368103) (lf 1368103)) (node (lf 15369543813) (lf 134150351650836) (lf 15369543813) (lf 15369543813)) (lf 16175194347)) (node (node (lf 42333143965709) (lf 819734302656217104) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 123158187999296) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040648847) (lf 130854232637496) (lf 16040648847) (lf 16040648847)) (lf 7852597337)) (node (node (lf 9731932296) (lf 8265105198911463276568) (lf 9731932296) (lf 9731932296)) (node (lf 93696104730989123407855638) (lf 12349300792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272217) (lf 1153040262869221412) (lf 15101272217) (lf 15101272217)) (lf 3359035)) (node (node (lf 48932092846101) (lf 8855247890182446678046) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564851) (lf 127552476479496) (lf 1564851) (lf 1564851)) (lf 6778560549) (lf 3424633))) (node (node (node (lf 4630814725) (lf 7895891089861657165840) (lf 4630814725) (lf 4630814725)) (node (lf 466983) (lf 123156980039726) (lf 466983) (lf 466983)) (node (lf 13356277897) (lf 107762206408726) (lf 13356277897) (lf 13356277897)) (lf 7584211053)) (node (node (lf 112711552868493) (lf 9664364560) (lf 112711552868493) (lf 112711552868493)) (node (lf 385041) (lf 131956428636256) (lf 385041) (lf 385041)) (node (lf 16309215443) (lf 135253218738246) (lf 16309215443) (lf 16309215443)) (lf 17181884606)) (node (node (lf 86321931657349) (lf 6420241642551826022428) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 747687708499165220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 1153040263003439142) (lf 6510321749) (lf 6510321749)) (lf 3260743)) (node (node (lf 972878684850667668) (lf 1080950779504394270) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 7231952413996934955016) (lf 12953559213) (lf 12953559213)) (lf 7449927751) (lf 83568521404440))) (node (node (node (lf 4764917767) (lf 7526983229984559317008) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 12080283700) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 9002893895968383074326) (lf 15772262603) (lf 15772262603)) (lf 7986913395)) (node (node (lf 96216999387275) (lf 7084324427007554584600) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282405043) (lf 738675560435449868) (lf 12282405043) (lf 12282405043)) (node (lf 103366625961301253300994070) (lf 130857453863016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3195149)) (node (node (lf 84023517546404981246148614) (lf 8855247889082935050268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543157) (lf 1098969578946330662) (lf 4362543157) (lf 4362543157)) (node (lf 12986944728738600517712) (lf 9076897063737167347768) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424599)) (node (node (lf 846763051944411276) (lf 7527082324569524437036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 9395896332) (lf 12819292335) (lf 12819292335)) (lf 16175145189) (lf 10603749406))) (node (node (node (lf 9731907719) (lf 7084333429808762830864) (lf 9731907719) (lf 9731907719)) (node (lf 130303739076749) (lf 8855401025763917086774) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 17181212708) (lf 130305886871749) (lf 130305886871749)) (lf 2023543)) (node (node (lf 1187857) (lf 7084369463003828371480) (lf 1187857) (lf 1187857)) (node (lf 134702859493557) (lf 9933119508) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108003719927611542) (lf 9002758795676143108132) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3408159)) (node (node (lf 118209782145159) (lf 131951865233436) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717040857240) (lf 134150821412944) (lf 101717040857240) (lf 101717040857240)) (node (lf 1876131) (lf 1099008059235991632) (lf 1876131) (lf 1876131)) (lf 3309923)) (node (node (lf 303139) (lf 8855355984270085161004) (lf 303139) (lf 303139)) (node (lf 565315) (lf 118756785979406) (lf 565315) (lf 565315)) (lf 132507057823949) (lf 13087703092))))) (node (node (node (node (node (lf 90117) (lf 12885450816) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 8855401020266358947884) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 82473304375316) (lf 1630403) (lf 1630403)) (lf 1080994218402152620)) (node (node (lf 10268844169) (lf 8855220860888101011472) (lf 10268844169) (lf 10268844169)) (node (lf 8707709974640019669132) (lf 918839882737614912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 127554489745446) (lf 130305886822541) (lf 130305886822541)) (lf 16577880247)) (node (node (lf 5435957263) (lf 7896071238244798824472) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 1098959681194197012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288983) (lf 9002839860469435924516) (lf 6510288983) (lf 6510288983)) (lf 3309861)) (node (node (lf 7896026205551489900678) (lf 7527046288075924013086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499755) (lf 81372987424776) (lf 499755) (lf 499755)) (node (lf 1990891) (lf 9003074076237361938520) (lf 1990891) (lf 1990891)) (lf 3342701))) (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 105564793733166) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468220762288046086) (lf 9002893894868871446548) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 1974511)) (node (node (lf 86321394720907) (lf 864770298930003984) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 117661435084876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130855441318030) (lf 13153992772) (lf 130855441318030) (lf 130855441318030)) (lf 1693418338862825528)) (node (node (lf 12013723795) (lf 131951596797976) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 1269840) (lf 135802102669491) (lf 135802102669491)) (node (lf 778323) (lf 7231952430489609371686) (lf 778323) (lf 778323)) (lf 3440961)) (node (node (lf 84122774184073) (lf 8855256897381701435422) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 17180983304) (lf 1400987) (lf 1400987)) (lf 16443613413) (lf 3219847))) (node (node (node (lf 10000375941) (lf 6420169578360718196752) (lf 10000375941) (lf 10000375941)) (node (lf 7046750217) (lf 100067638165556) (lf 7046750217) (lf 7046750217)) (node (lf 14564237449) (lf 129752439291926) (lf 14564237449) (lf 14564237449)) (lf 7584194641)) (node (node (lf 6346382602072256233604) (lf 7084252369413516525592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 532525) (lf 747682759421771784) (lf 532525) (lf 532525)) (node (lf 48933972254741) (lf 15972810832) (lf 48933972254741) (lf 48933972254741)) (lf 17248821441)) (node (node (lf 702645114753925252) (lf 7895981168451274506268) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 1062939682415673380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 1098979471933440056) (lf 6241755165) (lf 6241755165)) (lf 3178833)) (node (node (lf 253979) (lf 8855446048566051340318) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 1071931485487497224) (lf 1564735) (lf 1564735)) (lf 16577798375) (lf 878288799225069596))) (node (node (node (lf 13355786375) (lf 6420241635954756255760) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 131953475846196) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 91270471270436) (lf 1679437) (lf 1679437)) (lf 16577880243)) (node (node (lf 96217938927759) (lf 94568200896536) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308920467) (lf 85221547048972) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415315) (lf 134156257230956) (lf 135804250415315) (lf 135804250415315)) (lf 3277079)) (node (node (lf 100615985504407) (lf 7896071240443822080028) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 140749837656120) (lf 3825639449) (lf 3825639449)) (node (lf 141302345474265) (lf 1153040265150922822) (lf 141302345474265) (lf 141302345474265)) (lf 3391835)) (node (node (lf 1302559) (lf 98967589650476) (lf 1302559) (lf 1302559)) (node (lf 1564831) (lf 17181016076) (lf 1564831) (lf 1564831)) (lf 15906726059) (lf 918841537910636588)))) (node (node (node (node (lf 1106053) (lf 963882483530252364) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 131952938975276) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 101165002326036) (lf 55531042086981) (lf 55531042086981)) (lf 1080994217999302828)) (node (node (lf 11476770955) (lf 7527082309176361648144) (lf 11476770955) (lf 11476770955)) (node (lf 4228243495) (lf 963875879145603136) (lf 4228243495) (lf 4228243495)) (node (lf 1062962225558880396) (lf 17181229094) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1112522164304265398)) (node (node (lf 5435957257) (lf 7896125281440327368728) (lf 5435957257) (lf 5435957257)) (node (lf 9002857884217955877012) (lf 738675561106538518) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 7969885242734605287460) (lf 53332287332377) (lf 53332287332377)) (lf 3391797)) (node (node (lf 31337759301653) (lf 94568603549726) (lf 31337759301653) (lf 31337759301653)) (node (lf 516123) (lf 9002686722688942260232) (lf 516123) (lf 516123)) (node (lf 1990819) (lf 1153051262549065832) (lf 1990819) (lf 1990819)) (lf 3285391))) (node (node (node (lf 872488965) (lf 5756068777307456864272) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 963865983540953134) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1892551) (lf 1107966880113098772) (lf 1892551) (lf 1892551)) (lf 16040943791)) (node (node (lf 112710479093899) (lf 105562780467216) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 1080981565829988436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192721) (lf 135253084520516) (lf 62128917192721) (lf 62128917192721)) (lf 1007723)) (node (node (lf 29139004497941) (lf 6715326497336932417564) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 15570526312) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 8707691956389057855526) (lf 1810635) (lf 1810635)) (lf 3178821)) (node (node (lf 119307280507017) (lf 7896071241543333707806) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575917) (lf 1153011673687425032) (lf 4362575917) (lf 4362575917)) (lf 16443547813) (lf 918841536031588368))) (node (node (node (lf 13221666949) (lf 702640712344371216) (lf 13221666949) (lf 13221666949)) (node (lf 3825508361) (lf 8265006135112823734324) (lf 3825508361) (lf 3825508361)) (node (lf 118760544960648) (lf 17181098006) (lf 118760544960648) (lf 118760544960648)) (lf 141303419363561)) (node (node (lf 7527046286980775231620) (lf 7084261376612771282968) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583834157) (lf 972862740790706184) (lf 7583834157) (lf 7583834157)) (node (lf 102762974726248130400632852) (lf 127557845188696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3350935)) (node (node (lf 810733705035423876) (lf 8264925057125391384604) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339772813337) (lf 882796796832153638) (lf 31339772813337) (lf 31339772813337)) (node (lf 123160135041180) (lf 9076770962947600744504) (lf 123160135041180) (lf 123160135041180)) (lf 3375445)) (node (node (lf 1269899) (lf 7527055302971760164908) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 1153049057083326472) (lf 4228309039) (lf 4228309039)) (lf 16040911015) (lf 963877533110681628))) (node (node (node (lf 11208417415) (lf 7527046280379342618640) (lf 11208417415) (lf 11208417415)) (node (lf 7315234853) (lf 8855301946572114755638) (lf 7315234853) (lf 7315234853)) (node (lf 42336231399437) (lf 11006509092) (lf 42336231399437) (lf 42336231399437)) (lf 7852679253)) (node (node (lf 10671480971) (lf 7895990173451506008088) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593337364) (lf 10403037198) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 17181818990) (lf 135804250415255) (lf 135804250415255)) (lf 3490073)) (node (node (lf 118209782161559) (lf 112160655638556) (lf 118209782161559) (lf 118209782161559)) (node (lf 466969) (lf 1044942876092203076) (lf 466969) (lf 466969)) (node (lf 843877) (lf 1098997064119550032) (lf 843877) (lf 843877)) (lf 3375457)) (node (node (lf 10551960982613777399822) (lf 864785692092792876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197728441) (lf 8707836057283482812428) (lf 141300197728441) (lf 141300197728441)) (lf 1941613) (lf 810743601377476654)))) (node (node (node (node (lf 1597573) (lf 117653516222531) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 7084369475098456277038) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 118757188632596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1648379043718709294)) (node (node (lf 1155085) (lf 98965710602256) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 8855401031261475225664) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 118759604551736) (lf 16040681671) (lf 16040681671)) (lf 7986815065)) (node (node (lf 79724123619464) (lf 1008889885857841176) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633159703) (lf 1098960780705824790) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 1153030367264423972) (lf 15101272279) (lf 15101272279)) (lf 3424567)) (node (node (lf 48932092846103) (lf 95668115193886) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548467) (lf 107761266884616) (lf 1548467) (lf 1548467)) (lf 7315693637) (lf 3277175))) (node (node (node (lf 2483134469) (lf 6715299469142098378768) (lf 2483134469) (lf 2483134469)) (node (lf 3825524773) (lf 8855401021365870575662) (lf 3825524773) (lf 3825524773)) (node (lf 14430036103) (lf 90170020102166) (lf 14430036103) (lf 14430036103)) (lf 1958063)) (node (node (lf 112709673787525) (lf 963849490866536464) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154485265) (lf 8855446079352376918102) (lf 3154485265) (lf 3154485265)) (node (lf 12396716473473078755344) (lf 127556637229126) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 16577847487)) (node (node (lf 86321931657363) (lf 7895918118056491204636) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418967) (lf 16510050422) (lf 135801968418967) (lf 135801968418967)) (node (lf 1663131) (lf 1062940778772955174) (lf 1663131) (lf 1663131)) (lf 3162439)) (node (node (lf 119309428007049) (lf 7896125284738862252062) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094009373) (lf 8707610875103090622472) (lf 4094009373) (lf 4094009373)) (lf 7047274567) (lf 13087408144))) (node (node (node (lf 4764803079) (lf 6641539514444890226704) (lf 4764803079) (lf 4764803079)) (node (lf 860217) (lf 963869282075836468) (lf 860217) (lf 860217)) (node (lf 127557845942408) (lf 9076536757075279380502) (lf 127557845942408) (lf 127557845942408)) (lf 140753663541484)) (node (node (lf 9961448974183116652550) (lf 6420241640352802766872) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 925713) (lf 698139315498287116) (lf 925713) (lf 925713)) (node (lf 65426915254295) (lf 135254426697816) (lf 65426915254295) (lf 65426915254295)) (lf 3178761)) (node (node (lf 47830836387863) (lf 7527082315773431414812) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 1044926383417786406) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 8781713129760258621496) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 10478164998020038606860) (lf 95669054717996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 91268860657676) (lf 12953575599) (lf 12953575599)) (lf 1908841) (lf 13087506460))) (node (node (node (lf 1677860873) (lf 8855211853688846254096) (lf 1677860873) (lf 1677860873)) (node (lf 130303739125901) (lf 112162400469046) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 130852890460196) (lf 59928551661581) (lf 59928551661581)) (lf 16443654324)) (node (node (lf 11745222791) (lf 8264952076524132401176) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573477) (lf 1044920335231418382) (lf 134702322573477) (lf 134702322573477)) (node (lf 972895731106496662) (lf 7969741127546529169444) (lf 972895731106496662) (lf 972895731106496662)) (lf 3473693)) (node (node (lf 100615985488007) (lf 8855401011470265925660) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703129) (lf 1044943975603830854) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925349) (lf 1099005860212703312) (lf 1925349) (lf 1925349)) (lf 3490145)) (node (node (lf 87421510402190) (lf 105564659515436) (lf 87421510402190) (lf 87421510402190)) (node (lf 140750441922748) (lf 82472901722126) (lf 140750441922748) (lf 140750441922748)) (lf 132507057873101) (lf 13087653934)))) (node (node (node (node (lf 1597575) (lf 1597524) (lf 1597575) (lf 1597575)) (node (lf 3691372583) (lf 864786791604420654) (lf 3691372583) (lf 3691372583)) (node (lf 125907840311429) (lf 135249863294996) (lf 125907840311429) (lf 125907840311429)) (lf 132507192090799)) (node (node (lf 42334217707533) (lf 8264961079325340647440) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 131954281152576) (lf 131403384971407) (lf 131403384971407)) (node (lf 15973564614) (lf 134152767569976) (lf 15973564614) (lf 15973564614)) (lf 7852597305)) (node (node (lf 1543675923) (lf 8855401009271242670104) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 13154607172) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866687640) (lf 8781695104366632828964) (lf 123159866687640) (lf 123159866687640)) (lf 3195197)) (node (node (lf 10330428896601853558792) (lf 98966650126366) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564843) (lf 129751499767816) (lf 1564843) (lf 1564843)) (lf 15906709733) (lf 3449251))) (node (node (node (lf 9463472261) (lf 8855121781696298680336) (lf 9463472261) (lf 9463472261)) (node (lf 319497) (lf 131953073193006) (lf 319497) (lf 319497)) (node (lf 15638143175) (lf 108861718052886) (lf 15638143175) (lf 15638143175)) (lf 62129856913489)) (node (node (lf 95118293049477) (lf 117657408552976) (lf 95118293049477) (lf 95118293049477)) (node (lf 925743) (lf 698134917183275016) (lf 925743) (lf 925743)) (node (lf 14430134419) (lf 17181491270) (lf 14430134419) (lf 14430134419)) (lf 17181819070)) (node (node (lf 99516339658901) (lf 6641602571436743295004) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 828752501791981604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 9003056034351061729318) (lf 6510321741) (lf 6510321741)) (lf 3293511)) (node (node (lf 7969822186296669536392) (lf 10603888670) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559197) (lf 828737103596027912) (lf 12953559197) (lf 12953559197)) (lf 7449927719) (lf 1080971123154092056))) (node (node (node (lf 4765048839) (lf 711647911599128592) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 8855401024664405458996) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 972859988790345750) (lf 13758980235) (lf 13758980235)) (lf 16577896691)) (node (node (lf 9731956875) (lf 7527046284777389129752) (lf 9731956875) (lf 9731956875)) (node (lf 12148170899) (lf 747682759690207244) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 134155988795496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244301)) (node (node (lf 87421443301523) (lf 98966515908636) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 882806692436803640) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401457348696) (lf 1153055657374416952) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490135)) (node (node (lf 990878240020267148) (lf 810742496564248620) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 118756651761676) (lf 12819292319) (lf 12819292319)) (lf 131957033582820) (lf 13087522846))) (node (node (node (lf 10268778631) (lf 7527055287578597376016) (lf 10268778631) (lf 10268778631)) (node (lf 846771849111306380) (lf 117659958689846) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 101166210285606) (lf 112713566560397) (lf 112713566560397)) (lf 7986896951)) (node (node (lf 1140973581) (lf 8264961083723387158552) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 738675560972320788) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1153012775078117412) (lf 1777753) (lf 1777753)) (lf 3440927)) (node (node (lf 6715326495144419672198) (lf 6420241643651337650206) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532897432) (lf 135250333057104) (lf 105565532897432) (lf 105565532897432)) (node (lf 1925351) (lf 140753326932048) (lf 1925351) (lf 1925351)) (lf 3506539)) (node (node (lf 319523) (lf 112161729380396) (lf 319523) (lf 319523)) (node (lf 581699) (lf 130851414065166) (lf 581699) (lf 581699)) (lf 132507057823917) (lf 864791194952532022))))) (node (node (node (node (node (lf 90119) (lf 13087801408) (lf 90119) (lf 90119)) (node (lf 3557138469) (lf 117659287601196) (lf 3557138469) (lf 3557138469)) (node (lf 1663171) (lf 6051207677487115059220) (lf 1663171) (lf 1663171)) (lf 8855504637150434525356)) (node (node (lf 684626317392527492) (lf 95667175669776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062952877763625100) (lf 7896125303430559924288) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629901) (lf 129753513033766) (lf 130306960629901) (lf 130306960629901)) (lf 16577781975)) (node (node (lf 1140957193) (lf 8265006119719660945432) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 1107970730417373204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 7305793448880598712356) (lf 53332287348761) (lf 53332287348761)) (lf 3326245)) (node (node (lf 7896026205551422750854) (lf 774706002963824670) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499739) (lf 666607517010395144) (lf 499739) (lf 499739)) (node (lf 1925315) (lf 9076897081329353392216) (lf 1925315) (lf 1925315)) (lf 3162479))) (node (node (node (lf 1597587) (lf 16107462768) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 918829987132964910) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468229558381068294) (lf 972858889278717972) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 16175194287)) (node (node (lf 95117487743115) (lf 7896071233846752313360) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 123158993305676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 118760409858116) (lf 62128917192781) (lf 62128917192781)) (lf 1693418338862694456)) (node (node (lf 14161207443) (lf 6346391615862070296604) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 1007696) (lf 105015777091751) (lf 105015777091751)) (node (lf 680011) (lf 828753596270444582) (lf 680011) (lf 680011)) (lf 3506497)) (node (node (lf 101715094462613) (lf 100066161770526) (lf 101715094462613) (lf 101715094462613)) (node (lf 855787295240175770) (lf 7969732104954111623176) (lf 855787295240175770) (lf 855787295240175770)) (lf 15906676933) (lf 3416479))) (node (node (node (lf 11074117765) (lf 6641530507245635469328) (lf 11074117765) (lf 11074117765)) (node (lf 466981) (lf 7527136372163099492404) (lf 466981) (lf 466981)) (node (lf 15637979273) (lf 130851950936086) (lf 15637979273) (lf 15637979273)) (lf 7584161873)) (node (node (lf 7526974222789667537028) (lf 8264843990133075312664) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 368657) (lf 828747552714588168) (lf 368657) (lf 368657)) (node (lf 64327135043605) (lf 16375513168) (lf 64327135043605) (lf 64327135043605)) (lf 141303419248833)) (node (node (lf 810733705035423890) (lf 8855211860285916020764) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1515577) (lf 1071946881670430756) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 140749837041720) (lf 15101305037) (lf 15101305037)) (lf 3211601)) (node (node (lf 1286299) (lf 123155906297886) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 8560262102494514708488) (lf 4362592311) (lf 4362592311)) (lf 15638257863) (lf 783715955829489692))) (node (node (node (lf 10134610055) (lf 6641602564839673528336) (lf 10134610055) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 7527136373262611120182) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 101166076067876) (lf 44535388921925) (lf 44535388921925)) (lf 16309182643)) (node (node (lf 10671497359) (lf 6715398552731947221016) (lf 10671497359) (lf 10671497359)) (node (lf 8929043885775664726162) (lf 972862741059141644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 135255768875116) (lf 119311441748119) (lf 119311441748119)) (lf 3375385)) (node (node (lf 118208171548823) (lf 8855301932278463594524) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543129) (lf 891820488761327684) (lf 4362543129) (lf 4362543129)) (node (lf 15101296856) (lf 9003074066341757288518) (lf 15101296856) (lf 15101296856)) (lf 3440987)) (node (node (lf 10551816850382935736334) (lf 7084369473998944649260) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 9002749775282748817420) (lf 1581121) (lf 1581121)) (lf 16040943787) (lf 11544059948)))) (node (node (node (node (lf 1138821) (lf 1080976073842098252) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 7084360467899201519662) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953868503918561476612) (lf 107762072190996) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1957999)) (node (node (lf 11476787339) (lf 810727103401459728) (lf 11476787339) (lf 11476787339)) (node (lf 3154436111) (lf 1080969471202066496) (lf 3154436111) (lf 3154436111)) (node (lf 1062970472097464460) (lf 107764488110136) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7986913385)) (node (node (lf 79724190736521) (lf 8855355973274968883224) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424645268) (lf 747682760361295894) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385241) (lf 8560181053094384680996) (lf 5973385241) (lf 5973385241)) (lf 3522869)) (node (node (lf 48929945346069) (lf 7084333437505344225310) (lf 48929945346069) (lf 48929945346069)) (node (lf 1007679) (lf 90169080578056) (lf 1007679) (lf 1007679)) (node (lf 8929278100447367282850) (lf 9076897090125446414440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309935))) (node (node (node (lf 1409359877) (lf 6346364587667236257808) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1080959575597416494) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630343) (lf 9002983966861419020308) (lf 1630343) (lf 1630343)) (lf 1958119)) (node (node (lf 112711552835723) (lf 918813494458548240) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 14362001492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513262256791060496) (lf 17181474884) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 17249001711)) (node (node (lf 46731190542357) (lf 7084261378811794538524) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 15838961772) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 9002839861568947552294) (lf 1810587) (lf 1810587)) (lf 3195205)) (node (node (lf 119309428007063) (lf 8265006123018195828766) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575901) (lf 7231871349203642138632) (lf 4362575901) (lf 4362575901)) (lf 15369543845) (lf 1080971122617221136))) (node (node (node (lf 13221798021) (lf 85771570872336) (lf 13221798021) (lf 13221798021)) (node (lf 7046897701) (lf 8855301945472603127860) (lf 7046897701) (lf 7046897701)) (node (lf 127556637982856) (lf 7231862349700968775702) (lf 127556637982856) (lf 127556637982856)) (lf 141303419347177)) (node (node (lf 7527046286980976582788) (lf 711652309645639704) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583670289) (lf 1044920334828765192) (lf 7583670289) (lf 7583670289)) (node (lf 1761367) (lf 129756868477016) (lf 1761367) (lf 1761367)) (lf 3449251)) (node (node (lf 1237015) (lf 8855220867485170778140) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 891803996086911014) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 1153040264211398712) (lf 6510338135) (lf 6510338135)) (lf 3391829)) (node (node (lf 1286173) (lf 783720898799976492) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 78074720927756) (lf 4228309023) (lf 4228309023)) (lf 16577781959) (lf 1080971123422527516))) (node (node (node (lf 13355901063) (lf 774698306382430224) (lf 13355901063) (lf 13355901063)) (node (lf 7315234829) (lf 105565330604086) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162629) (lf 118758262374436) (lf 59928820162629) (lf 59928820162629)) (lf 7852433461)) (node (node (lf 11745222795) (lf 95667712540696) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593222676) (lf 747682759824424974) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164807) (lf 135256305746036) (lf 135804116164807) (lf 135804116164807)) (lf 3375389)) (node (node (lf 100615985488019) (lf 1008892084881096732) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 1062957274601717828) (lf 106115288719541) (lf 106115288719541)) (node (lf 876647) (lf 140751984590928) (lf 876647) (lf 876647)) (lf 3408225)) (node (node (lf 86441664369572064459407374) (lf 7896071249239915102252) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 1153040261258608652) (lf 106115624304824) (lf 106115624304824)) (lf 62129722466349) (lf 918829992434565166)))) (node (node (node (node (lf 1138823) (lf 131954482479188) (lf 1138823) (lf 1138823)) (node (lf 1026919682161262724) (lf 8264961095818015064110) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15369609413) (lf 129752305074196) (lf 15369609413) (lf 15369609413)) (lf 1648379043718676526)) (node (node (lf 42333143932939) (lf 7084369458605781860368) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957943849737030778894) (lf 117660629778496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13624729743) (lf 127555697705016) (lf 13624729743) (lf 13624729743)) (lf 7986815033)) (node (node (lf 9731948684) (lf 1080947480969510936) (lf 9731948684) (lf 9731948684)) (node (lf 93694038668630720082395158) (lf 11007123492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509721) (lf 8560262117887677497380) (lf 123709622509721) (lf 123709622509721)) (lf 3506487)) (node (node (lf 31337759285257) (lf 7084360459103108497438) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 9127460872) (lf 1548459) (lf 1548459)) (lf 7315693605) (lf 3375481))) (node (node (node (lf 4630618117) (lf 7526956208386795044880) (lf 4630618117) (lf 4630618117)) (node (lf 2617548809) (lf 117659421818926) (lf 2617548809) (lf 2617548809)) (node (lf 14564253893) (lf 91269531746326) (lf 14564253893) (lf 14564253893)) (lf 1974385)) (node (node (lf 95118293082253) (lf 1008885487811330064) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583686701) (lf 123159664394326) (lf 7583686701) (lf 7583686701)) (node (lf 1728595) (lf 130855172161606) (lf 1728595) (lf 1728595)) (lf 17181884654)) (node (node (lf 99516071190675) (lf 8855148809891132719132) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322663) (lf 2097307) (lf 135802505322663) (lf 135802505322663)) (node (lf 120960373571738) (lf 140748629082150) (lf 120960373571738) (lf 120960373571738)) (lf 3211591)) (node (node (lf 828746454143238280) (lf 112160789856286) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11658630518499183001628) (lf 9002758780282980319240) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 7047274535) (lf 878287699444989976))) (node (node (node (lf 1543626759) (lf 6715326490739862650896) (lf 1543626759) (lf 1543626759)) (node (lf 860169) (lf 1008905279020630068) (lf 860169) (lf 860169)) (node (lf 1663051) (lf 828744800177422358) (lf 1663051) (lf 1663051)) (lf 140753663541480)) (node (node (lf 9961448981879765196806) (lf 6641602569237720039448) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 7583834129) (lf 10403020812) (lf 7583834129) (lf 7583834129)) (node (lf 65426780905495) (lf 17181638744) (lf 65426780905495) (lf 65426780905495)) (lf 3211529)) (node (node (lf 47832447000599) (lf 810733700471226396) (lf 47832447000599) (lf 47832447000599)) (node (lf 466999) (lf 1062940781927301158) (lf 466999) (lf 466999)) (node (lf 53332555800657) (lf 9003074058645175894072) (lf 53332555800657) (lf 53332555800657)) (lf 3359063)) (node (node (lf 85837127663780156267462668) (lf 6715425585324827770924) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 101164465455116) (lf 12953575583) (lf 12953575583)) (lf 925801) (lf 918841536971112478))) (node (node (node (lf 9739988966106397196292) (lf 94567664025616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460010125) (lf 12214501430) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 134151425392676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 134706416615604)) (node (node (lf 11745353871) (lf 8855247886883911794712) (lf 11745353871) (lf 11745353871)) (node (lf 103916265447589) (lf 1071941932995690510) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270019068054) (lf 8560036937906308562980) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3522845)) (node (node (lf 118208171532423) (lf 117658213859356) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532897460) (lf 127553751547984) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990885) (lf 140753058463824) (lf 1990885) (lf 1990885)) (lf 3514795)) (node (node (lf 104464276209814) (lf 918828887621337132) (lf 104464276209814) (lf 104464276209814)) (node (lf 140750441922744) (lf 90169483231246) (lf 140750441922744) (lf 140750441922744)) (lf 132507057873069) (lf 12080930868)))) (node (node (node (node (lf 1204363) (lf 14362001475) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 7896071250339426730030) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026932878448541828) (lf 17181081620) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175194343)) (node (node (lf 42333143932933) (lf 8855256889685120040976) (lf 42333143932933) (lf 42333143932933)) (node (lf 105015105872015) (lf 963882476215369804) (lf 105015105872015) (lf 105015105872015)) (node (lf 13557612686) (lf 135252279214136) (lf 13557612686) (lf 13557612686)) (lf 7852466233)) (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 13154345028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778333) (lf 9003056033251550101540) (lf 778333) (lf 778333)) (lf 3350935)) (node (node (lf 10330573028832560988180) (lf 7084369466302363254814) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564827) (lf 130851011411976) (lf 1564827) (lf 1564827)) (lf 16443580645) (lf 3506553))) (node (node (node (lf 10000343173) (lf 83572547584016) (lf 10000343173) (lf 10000343173)) (node (lf 860199) (lf 7084369478396991160372) (lf 860199) (lf 860199)) (node (lf 14564253833) (lf 10066984982) (lf 14564253833) (lf 14564253833)) (lf 7584211049)) (node (node (lf 112710479093893) (lf 123154966773776) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362461201) (lf 698139315229851656) (lf 4362461201) (lf 4362461201)) (node (lf 16309182611) (lf 14496235600) (lf 16309182611) (lf 16309182611)) (lf 16510730430)) (node (node (lf 99516071190661) (lf 7084324429206577840156) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 882795697320525860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 1153049059096592422) (lf 6510321693) (lf 6510321693)) (lf 3342663)) (node (node (lf 972878684850667656) (lf 8265105202209998159902) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 7969822176946659196936) (lf 12685058221) (lf 12685058221)) (lf 7986798663) (lf 10939990040))) (node (node (node (lf 9597689991) (lf 8264852992934283558928) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 117659824472116) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 1062931982679932950) (lf 1925323) (lf 1925323)) (lf 16443662547)) (node (node (lf 87420906365063) (lf 7895981166252251250712) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308936883) (lf 828747552983023628) (lf 16308936883) (lf 16308936883)) (node (lf 103367511405016791359471638) (lf 135255500439656) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162383)) (node (node (lf 100615582834835) (lf 100066027552796) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543157) (lf 101165472284728) (lf 4362543157) (lf 4362543157)) (node (lf 1585320401457348688) (lf 972885277557784644) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3539287)) (node (node (lf 990895282651873428) (lf 7896017206044386557996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564855) (lf 129751768203276) (lf 1564855) (lf 1564855)) (lf 7449976939) (lf 783720904101576748))) (node (node (node (lf 84122371432581) (lf 783705505637187600) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062952877763674276) (lf 8855446061760190873654) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871693) (lf 107763280150566) (lf 130305886871693) (lf 130305886871693)) (lf 7986667575)) (node (node (lf 44531361898509) (lf 8855256894083166552088) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 747682760227078164) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 7305739405685070168100) (lf 53332287348821) (lf 53332287348821)) (lf 3490079)) (node (node (lf 7895918115861830975622) (lf 6641602572536254922782) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105565532881048) (lf 1071984265065775208) (lf 105565532881048) (lf 105565532881048)) (node (lf 1990887) (lf 1108019656671526992) (lf 1990887) (lf 1990887)) (lf 3178861)) (node (node (lf 1351843) (lf 963864884029325356) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 135249460641806) (lf 614467) (lf 614467)) (lf 132507057627309) (lf 878307492667850806))))) (node (node (node (node (node (lf 155659) (lf 112155823800387) (lf 155659) (lf 155659)) (node (lf 88255274414894044026257412) (lf 8855446056262632734764) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 675621313334919188) (lf 1728707) (lf 1728707)) (lf 1080994218401956012)) (node (node (lf 1006739467) (lf 6715425569931664982032) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 8855355995265201438784) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 130853024677926) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577781943)) (node (node (lf 44531361882121) (lf 8855301930079440338968) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424759956) (lf 10403102742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401625) (lf 7969876235535350530084) (lf 5973401625) (lf 5973401625)) (lf 3326247)) (node (node (lf 1253401) (lf 7895981169550786134046) (lf 1253401) (lf 1253401)) (node (lf 1007677) (lf 82472499068936) (lf 1007677) (lf 1007677)) (node (lf 1925283) (lf 8781713156148537688168) (lf 1925283) (lf 1925283)) (lf 3211631))) (node (node (node (lf 7158066364012550996100) (lf 16107044931) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 8855355985369596788782) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504384708614) (lf 1044916484390387732) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175194287)) (node (node (lf 112709673787531) (lf 8265006115321614434320) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 131955086458956) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395921) (lf 127556503011396) (lf 53331750395921) (lf 53331750395921)) (lf 1693418338057388088)) (node (node (lf 7748434236364146507923) (lf 6420178592157042720796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 14496784472) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608356753915930) (lf 7969822193439333613606) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522881)) (node (node (lf 119307280507029) (lf 7527136360068471586846) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548349) (lf 8707601867903835865096) (lf 1548349) (lf 1548349)) (lf 15906676901) (lf 3383707))) (node (node (node (lf 13221601413) (lf 7084252365015470014480) (lf 13221601413) (lf 13221601413)) (node (lf 303113) (lf 864790090139303988) (lf 303113) (lf 303113)) (node (lf 15638143113) (lf 134150485868566) (lf 15638143113) (lf 15638143113)) (lf 132507192107241)) (node (node (lf 7527046280383705464964) (lf 8855139800492854706200) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 925741) (lf 882790748243132424) (lf 925741) (lf 925741)) (node (lf 102762974726248130400632900) (lf 16509747280) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303352131776)) (node (node (lf 810731505810817156) (lf 94568469331996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558581) (lf 140748495478820) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 8560262128882793775160) (lf 15101304989) (lf 15101304989)) (lf 3244369)) (node (node (lf 1302683) (lf 131951999451166) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 1153040260990173192) (lf 4362592303) (lf 4362592303)) (lf 15638257831) (lf 918841536836894748))) (node (node (node (lf 11208351879) (lf 6715389541134645952528) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 7896071254737473241142) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 107763145932836) (lf 59928820162635) (lf 59928820162635)) (lf 1108019665060905138)) (node (node (lf 11745239183) (lf 7084333434206809341976) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 1044920335097200652) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 17181802604) (lf 135804250415303) (lf 135804250415303)) (lf 3408153)) (node (node (lf 100615582834823) (lf 105563585773596) (lf 100615582834823) (lf 100615582834823)) (node (lf 532537) (lf 107762542051396) (lf 532537) (lf 532537)) (node (lf 17181712604) (lf 1044953867785797712) (lf 17181712604) (lf 17181712604)) (lf 3539291)) (node (node (lf 10551960965571011592206) (lf 100067101294636) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 7969876222341210996748) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15772246187) (lf 11543273516)))) (node (node (node (node (lf 1204357) (lf 13690830915) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 810743596075876398) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953940561512599404548) (lf 108861583835156) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1648379043718709350)) (node (node (lf 13624270987) (lf 8264952072126085890064) (lf 13624270987) (lf 13624270987)) (node (lf 7449468967) (lf 12885590080) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 108863999754296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986913369)) (node (node (lf 79724123619464) (lf 112160387203096) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 882790749182656534) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 9002902910864219226148) (lf 6510288921) (lf 6510288921)) (lf 3359031)) (node (node (lf 31337759301641) (lf 783713202218582046) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558540946620442) (lf 91268592222216) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876069) (lf 1153055660595642472) (lf 1876069) (lf 1876069)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 6420151563962208682000) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 11677630510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 9003074038853966594068) (lf 14430036103) (lf 14430036103)) (lf 16040911023)) (node (node (lf 86321394720901) (lf 8855355968876922372112) (lf 86321394720901) (lf 86321394720901)) (node (lf 385069) (lf 15033172052) (lf 385069) (lf 385069)) (node (lf 1513271052884082704) (lf 13288210502) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 17249001663)) (node (node (lf 46732801155093) (lf 7526983236581629083676) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 15838699628) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728715) (lf 1153022670817132582) (lf 1728715) (lf 1728715)) (lf 3227973)) (node (node (lf 101715094446217) (lf 8855301933377975222302) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 747672310303211528) (lf 4094074925) (lf 4094074925)) (lf 1892455) (lf 10939924496))) (node (node (node (lf 7231862348606289805445) (lf 6346391609265000529936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046733833) (lf 105565196386356) (lf 7046733833) (lf 7046733833)) (node (lf 1044953874094915720) (lf 7969732112650693017622) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1153054011731837160)) (node (node (lf 1171471) (lf 8264852997332330070040) (lf 1171471) (lf 1171471)) (node (lf 532497) (lf 1071941932593037320) (lf 532497) (lf 532497)) (node (lf 65426915254343) (lf 130856380121176) (lf 65426915254343) (lf 65426915254343)) (lf 3547567)) (node (node (lf 30238247673875) (lf 95667980976156) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737953558553) (lf 91269867634726) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338079) (lf 9003056044246666379320) (lf 6510338079) (lf 6510338079)) (lf 3424597)) (node (node (lf 10478164980977407000588) (lf 8264925065921484406828) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228243487) (lf 81373255860236) (lf 4228243487) (lf 4228243487)) (lf 16577781927) (lf 10940022812))) (node (node (node (lf 13356032135) (lf 7895981161854204739600) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 918834385179476022) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 127554355527716) (lf 44535388872717) (lf 44535388872717)) (lf 16443654372)) (node (node (lf 96217938911367) (lf 6715425574329711493144) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740197) (lf 828747553117241358) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 17181868148) (lf 135804116066455) (lf 135804116066455)) (lf 3391773)) (node (node (lf 118208171532435) (lf 1080949679992766492) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 1071964473856475204) (lf 101717107974297) (lf 101717107974297)) (node (lf 106994141370981130044981282) (lf 1062977062656868432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440993)) (node (node (lf 105014031999119) (lf 8265006130714777223212) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620231151800) (lf 9003074034455920082956) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13429734148749317144652) (lf 11678277678)))) (node (node (node (node (lf 1204359) (lf 1335380) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 100067235512366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931077) (lf 130851816718356) (lf 13758931077) (lf 13758931077)) (lf 16175194347)) (node (node (lf 24740957921293) (lf 7527091316375616405520) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 8855446067257749012544) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681615) (lf 129754720993336) (lf 16040681615) (lf 16040681615)) (lf 7986683961)) (node (node (lf 9731948680) (lf 10201235480) (lf 9731948680) (lf 9731948680)) (node (lf 93696104730989123407855654) (lf 11141341222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 9002983975657512042532) (lf 14564384921) (lf 14564384921)) (lf 3522871)) (node (node (lf 48929945329673) (lf 810734799982854174) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548443) (lf 118756383326216) (lf 1548443) (lf 1548443)) (lf 7852564549) (lf 3408249))) (node (node (node (lf 4630683653) (lf 684626313834856464) (lf 4630683653) (lf 4630683653)) (node (lf 7046750245) (lf 8855446057362144362542) (lf 7046750245) (lf 7046750245)) (node (lf 15637995717) (lf 101165136543766) (lf 15637995717) (lf 15637995717)) (lf 62129856946257)) (node (node (lf 112710479126669) (lf 1080943082922999824) (lf 112710479126669) (lf 112710479126669)) (node (lf 532527) (lf 131955757547606) (lf 532527) (lf 532527)) (node (lf 5839167571) (lf 134153707094086) (lf 5839167571) (lf 5839167571)) (lf 140753999085758)) (node (node (lf 99516339626131) (lf 86871887822876) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 2097275) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 8560262118987189125158) (lf 1810525) (lf 1810525)) (lf 3227975)) (node (node (lf 972861642219094152) (lf 963857187447930910) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 1153012773199069192) (lf 12953559221) (lf 12953559221)) (lf 7986864231) (lf 918841536568459288))) (node (node (node (lf 4764852231) (lf 7084261372214724771856) (lf 4764852231) (lf 4764852231)) (node (lf 7046897673) (lf 1080962874132299828) (lf 7046897673) (lf 7046897673)) (node (lf 1679563) (lf 9002839852772854530070) (lf 1679563) (lf 1679563)) (lf 140753663525096)) (node (node (lf 87420906365067) (lf 6715389545532692463640) (lf 87420906365067) (lf 87420906365067)) (node (lf 3691421747) (lf 9396248588) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 129757942218856) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227913)) (node (node (lf 47832447049751) (lf 8264952078723155656732) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 1071947981182058534) (lf 3825655833) (lf 3825655833)) (node (lf 12986944728738600517712) (lf 9003083065844430651448) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408215)) (node (node (lf 103914386137229) (lf 7084360466799689891884) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581247) (lf 107761535320076) (lf 1581247) (lf 1581247)) (lf 16175145191) (lf 10940039198))) (node (node (node (lf 84122371432583) (lf 6715398548333900709904) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304812884133) (lf 8265105215404137693238) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 135250937036836) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16443539636)) (node (node (lf 6420178585566483398790) (lf 98966247473176) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447573) (lf 10403086356) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270018969750) (lf 8707610890496253411364) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3359007)) (node (node (lf 118209782210711) (lf 123155772080156) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992472) (lf 129752774836304) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1876163) (lf 1071986461069115472) (lf 1876163) (lf 1876163)) (lf 3539297)) (node (node (lf 104464276209806) (lf 7896125292435443646508) (lf 104464276209806) (lf 104464276209806)) (node (lf 140750441906360) (lf 9530114062) (lf 140750441906360) (lf 140750441906360)) (lf 130307900154029) (lf 12080144436)))) (node (node (node (node (lf 1335435) (lf 14362894422) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 8265006131814288850990) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 8707601874500905631764) (lf 1630279) (lf 1630279)) (lf 16175194343)) (node (node (lf 42334217805837) (lf 100065222246416) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458746023) (lf 1080976068271833164) (lf 131404458746023) (lf 131404458746023)) (node (lf 15973564558) (lf 17181376568) (lf 15973564558) (lf 15973564558)) (lf 7047159865)) (node (node (lf 12013707411) (lf 8855446045267516456984) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 13288562758) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 1153049058962374692) (lf 761939) (lf 761939)) (lf 3375425)) (node (node (lf 10330573028832560988168) (lf 7527091324072197799966) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466539) (lf 134149546344456) (lf 1466539) (lf 1466539)) (lf 15638241477) (lf 3539321))) (node (node (node (lf 11074084997) (lf 5829873768000938803216) (lf 11074084997) (lf 11074084997)) (node (lf 3825524745) (lf 819754093865517108) (lf 3825524745) (lf 3825524745)) (node (lf 15637995657) (lf 118757322850326) (lf 15637995657) (lf 15637995657)) (lf 7584211025)) (node (node (lf 112711552835717) (lf 131951059927056) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583834159) (lf 10402988040) (lf 7583834159) (lf 7583834159)) (node (lf 1089988771729391762) (lf 15570108496) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17248952545)) (node (node (lf 99516339626117) (lf 7527046286976412385308) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 891802896575283236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 9002893914660080746552) (lf 6241820749) (lf 6241820749)) (lf 3391821)) (node (node (lf 972878684850651272) (lf 8855401012569777553438) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058205) (lf 1153022668803866632) (lf 12685058205) (lf 12685058205)) (lf 6912794663) (lf 10201096216))) (node (node (node (lf 10134560903) (lf 8855148803294062952464) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 8855446060660679245876) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 1098960780235767830) (lf 1663115) (lf 1663115)) (lf 16443662515)) (node (node (lf 96216999387271) (lf 8264916047727113371672) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282388627) (lf 882790748511567884) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 17181769832) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244303)) (node (node (lf 118207768879251) (lf 7527136358968959959068) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 1044936279022436408) (lf 3825639449) (lf 3825639449)) (node (lf 1585320401457315920) (lf 8707836088069808390212) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277145)) (node (node (lf 990895282651873420) (lf 8264952087519248678956) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 130851279847436) (lf 12819226783) (lf 12819226783)) (lf 109412288176133265261412394) (lf 810742501865848876))) (node (node (node (lf 9731907717) (lf 7895990169053459496976) (lf 9731907717) (lf 9731907717)) (node (lf 1062944631225090188) (lf 123157516910646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 11140726822) (lf 130306960629957) (lf 130306960629957)) (lf 13798700558169410289718)) (node (node (lf 1140973577) (lf 100065759117336) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025301) (lf 828747553519894548) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 7969822192339821985828) (lf 5973401685) (lf 5973401685)) (lf 3522847)) (node (node (lf 7896026205551489900690) (lf 6715389548831227346974) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516157) (lf 76974940848136) (lf 516157) (lf 516157)) (node (lf 1892547) (lf 9003056061838852423768) (lf 1892547) (lf 1892547)) (lf 3195245)) (node (node (lf 1368227) (lf 1080958476085788716) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 17181032462) (lf 680003) (lf 680003)) (lf 130307497500845) (lf 12214362166))))))
set_option maxRecDepth 524288 in
private def p27393 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dfe3d1877e8f43115c29a46dd8f421b723c4c7910f113a9e136859308e63a9a756c1ad1d591c6635f8566871f1e9c38c838e9d8b0f5c36083f29d870ef418546058b36178432386048ad715ac212442387f6108a760c1ff1bbd3afe2ce864b0f313af62e187049d77109475cc0d30dbe1cda75bc59d1d6b170c2ed4eb38bb61634130861b05513ac601b84c3023610440ac872b0dc31e843704eaf8a5e13c217bc2f706f93ab62758eab865a05fa178c2f705e20e92754c457093d3a9e2ee85f09d4b167c2ed44818afe1604013447b890211ec29a4ea38bba18e42dc8610866b16e4212433186620cd41d24ea183fe08b274fc01d0195381e195822c834b06947034e939d26180274ec6ef0df13a6e0eb81489d33171c70b4e9787c607d270ec68b0b92387274ac4e50a693a4e2c1866e9d230fe42cb84c108213a3e26184109d1b10a428d442781b604521a0c5bd09aa109a19fc33f07320d02745c03b021a39a2744c3d71b991b7e3c886de9d0f003c005817a8dc7002c0be430d8f161b8a184c30d07260c22742c42909e1377e0378dde9d07188c35a4ded87c237b2740c3a90756278a0c1c3dd0d7105fe0c1801702fd09361268e8118de092c64a4e81849e095c632424d97322e441268b8c9cff07f4022820e9cfb0dac1b388f09cf7115c24e46778cee304c649818b187d19de33b8c0b0326300a33bc199031a30da339c6770aea19ca305c01d015636ba303c60b0ae6181a73cc66d151d023e250849b011e03da73bc5ad042d39d604480c283ef0e5c1c881f69ce703ac013422f87b60f7c1174e7187b20ce2737c11d02f939b608e81469cd7022407b4e698112031a6dfc1c71b7e14d2733c1ff1ccb173c1174e638a8a1592730c3d31be1397e2b28e5d8a56126a3cdc4010a8a1072389c79b0e25396e20085a90839396613e828504b603126f7c3df1bdd395e19684f283bf07140ef4e5581120312729c20104b6009a6c2c3d307d9356600c858c9a9716fc212c3fb08491a6e6ac869b0d32352a6accd590d3e3612728c3fb00b6109a727c40100821072726c2d90749392e348868f1a8d392602581429c8f07fc2e5858c9c8b049427284be9c87172c030822a9c8301747154e3f912619b445c47498ed21d2271ece2d0e851cce39987a10da538ee12c82a28e9f1e6c3a74e39998e1a346624e358b1a198429a44798aa61b1a056c5a30c92180405684830c061ab423c867707460e5c13d82fd0f322ccc58c869516551e662e085da85e70da41ab8a6a815b168c3248601015a11f4358860305e608041ca825904e2115c71a470383f21c0c10346cd8d9a1e6271ac4890a8a1b1c33b866f07da0db42be82290bb611fa207c3f9081d10861fd84209c5b1e84399447f88fe092411e8c6288fb14b4299848885e702b435885a30c92180430182f308f9197e00280a085e7168c13b83a50cbe0bcc338447d84f60ee470086c6815b168c32486010c0602fc23e80ad090a38b40e4866f0afa16242c580270bb638d471bc05d00c6127271ac42d089938ce5998b270d262caa718c3f90b22103a717cc81047a332a23fcc83046231ba23cc5a308f211fc716c66f0cba14d2715c259011a03da714ce29021203ec5fb4e29979a040c5ec4e27823a050a066c3e30d750326064800d019936ae1ed8daa9c4b1a2435c4e238d6e0cac1554e2183860f340a881e89c3f1dcc3ba872483eb071c0fa4e1d8d860f5c35d4e1b89b6052e3ac86fa828b0514007814a87ef07f401f85ab05fa08521fac3f707220fd2374c79b0dd138661f086bc9c2f07fc194822c9c2b0f7435b4e13811a0a5c07b4e118b3a176a707c2e10749383616c833a9c17012c0a34e09803a05f2703c11d0301381620081fd009a009a701c5a508fe10723c2c7a10f092bd657a85348e631da439847018f461c02382c65b0d15047e08f83a48d971b2c3824091839602423afc78b0ebd38062a28dff88ae1222367c6ff0aba1b3c3bb4df3803a061237bcdf30ded37f611785cb0b9e1af26fdc5cf045937e60ff822e9bef048c0bd4df5823a05ea6cdc5471b3537ce3d3876a9be309641544def838e03d40fb4dd9838a37626f6c6330d7537ae0ff85d1045d37a61dd83f29bcf0ee41f84de58d822a626f1c72f0db71e4436d4de18cb619ba386c6cf0e191cb63d1872c9bbf174411647558f4e1d526eec6ef0ed91d6e3ba875a8eb31b343ac4ddb8eb61dd438a4dd98a920eec0ef47038e621da43814dd78772371a6cec5491b39375612c82a49ba7374c34c869b1925374e64a869d1995374664d8cd10d3e336a6e7c3b907d937361b98da0855b0e7c1564dcb817a077a6e4c20104060e926e3c25905013716348868f1925370e347868d1995370639086ef8f4a1bba6dfc12503e91c2e3d2870a9b7b101420385349b7713fc25b84ca9b7312dc26d4db785b236d612c83bd074936ce1df8db182760772368c6d10eaa136a6d7c1df03b60efc0a34dad85ae0c626d5c1c702c607d2393c6cf0e4d1c263d387089b5304740134da7838e07da6d2c71f1b471e9c37b46fd8eea1bf26d0c3b707d9367e1de827c9b3b07140608d9b8782077a6ccc5830af6071c0fa816502c61a2a0eec1c503b9365e0e0853d075a07426cac1c30a9e0f240f4456188b2121a2afc5610a3a157a6c9c5e9074614d26c8c45d0935) (q (ReplayFast.packedGroup 6 0x17a26dbc2d90679344e193837a9a23174411541078b72014c0158107084a1cce399807484eb0bd413a4d0f8e9e1d82686c5ab0429342e05c848a9a13057c0934cfd807e01846294c698b42084a13ac275041d314e2e385a1189f3a8411582150532084a626c5ad042930ce2d68212983f00fc1074c0982760efc2a481dc89231b1c1f486bc8917122c2958490881b00dc2064bf58ba2039c11547a58bfa19423c4c5cb1bf10a1608e82851cdd0a8615087a68ebf009c0b680f68e6f12f433181268e0f0dc41f6400380062fd21f7c3d107dd0cd601a846f066915ae2ad86c90ed90cd625787450e861cb4716856a861b015c19a82911d710bde08e8e0a84430b64181411b8b9e08aa06ac2610b19000e001806118d6088420f80570e0e1c7458a8c770b7a109439b87390f120c3406a84470b8e3a64636822b1d423bac619868f050e0c3c08d8c7518f230242ce81af05ee176c116864d18e63a8c63840d580ae31bc06a8c6d0366040c7188e228e0f088402b8c6b083e000c6328707088e31b434b8f028e0f31940308c6f0b661a542128c7718f21cdc2e786ad0f1231cc31d8615050e08aa2dac53309390be62bd86008443000c11085b50e0e10242e9875f167e11243d281b30e3a34443468d0f1a26128411682f907d60df23d2c5d319f90a4e2f2808b81160992110c221052631a239ec4650d911c1e3838d0d088e342a383c43d087e345206ac0d518dd12b66fe846f1a090a4e21f8c6e8443000c2e980d59d621a4c38e8c7680072fd46318c6b02061e9414984ad088e11146338c6d00ae352c39e87070b7e0a34110830f0e6e1b7c06a80d300061cd43968e9118660c4c75e44ad847a31ba06ac4ad01a930162c98087006a09b40508de3081d1e9677e847e8ebf10f4636474787aa369a256c1e30f4a0882149cc6318d6040c041818718a606cc0d481af052610fc2228c6918da352c39c875f0e6e1d1c39a872d095a319a288c5c10b36191c2ed429385263c2c6db429398a606cc63682931df608f468444ad98d622cc25684b108da18d460285110942130c3cc859b183d30162688c4f180a170c62685da9167140c28488b29e073c0c63c4ebd98ee3af463a4efd887e31a2718c5530a3536de63681b31dfa31ba683ce311a0b3bb425745b58b6a10f468245b59a1610e4683429398c631bc63585b50d263ac463b8c79035e1ab46048c731b6e0a4c31d872b0f0a1852785c41f18de31e43498f039e06128277dc4391a1a1a4c77d8d10895b352c71e84ac881b130c2064f098b36176a783c3dd07493c163778d969e071ab463b4f018b4a107277fc32103013bf61208c649a0b110c6824efb9a263be635684a09073143c28188389def19843454ef58a8a121a6fec0351bf93bce2cb84109de30b641824eef87760772626c59f0b3a313462880371d21314e11c8c64989f313c2678c529a030b6c0934cf585be049a678ccf51a0208f46784eed8e8e1cba775cc6918da13446194ee98b4a3b6a758cc6f0d3e3192753c3db03e1392e59f85349ba711bc207456b8ad6103a3c9c05f0f2533f66e98cfc9c4716cc32284251c7a12c268dc6450c7e346a6fec46f1c613796297849c9ba7094c6864dd18146009a3c8c11d0f2239ba6e5c54703b533d6129823919e936be76f85648f4f172c11547a5861e05fa3d1c3e31b4d1e4e0be879183020f6c6d3478f853e15923c5c18d1d611dee1ee8e228ef307146d740ad8bc202b23bac1ff1bf91dce6e98dd08ed318e4753434187f60d023b3c68d1c951ca635f8de483a307040e841e5838607920f5c1c303d5081e2a48dca83f307e410341d38382074a0eac1c103a9073e0e081ce881b0fe4206441387f2104a0f6c1c303d907a60e181e883cf070c0f3422183f6088238bc7290e2d1bfe39486fe8deb1ca437a47658eea1dca375c7750dd500263b480088e771da439d47418f1e1d02364c7a50d911cfe3d2873e8e371e9c38d470f8f4e1c3a3b1c78b0f251d1e3c88746876b1e8c1da46d98f461b622efc77b0bbd15be3bc856e8a4f1d9c29347618eca149a38dc7610a4d1b263b18526876b1c6c1da40098d920022773c5830c050cd602b83349dcb151c2b2422f83fe08ba73bc1fd1ced39162038e449a97016c6a54ee387a6373a701c4011c05384e0338e129b3707146cd41278392049a132c20104c908ae0ff822a845307fc11441d9838a07620edc1c503b507860e281e0842f07f410b421583fa0852108c1fd0421084e0fe8212844f07fc113441d88021072172c20305c912fe20384be841f07f410741f3838e07ca0f8c1c703e137ee0358dfa9d3301ac74c4e2587ba38926f5c06f1bd53b860ad8026850b035c013427f84fe0e541424edf8a56127a76ec6270ca13a3e09481b89c87021c0694db7806e3a3a14fc52b09390a661ec8db6845b01840ff8e430b960a6414f822c85ef0fac17b471d80c2381a383c71d0e0d08b6116831f863e0e9276dc45709193b662f08d909bf707fc19b8dfa9daf07fc19585cf04513b5622b849a8c1715243054e0783fe381a769c76d0e9b1e943a64e8f87f216447474ed1824214d2208c3f90821399603581ff066e3992767c5a31bc1377e0ff8dde9d9b03b40134ddf8652377a703c5cf1c0d3b2e2f086009d9318cc70c4ec78a8a1e8208dc11b031a0562003c00701a5) (ReplayFast.packedGroup 6 0x14cc1ce852d074214c46c98595054a16bc123825504a21b2c0838b4516fa18445b046cb874214c456c8ae715ba18462d085c71c0e1842083c52d0a661f841d1839d0b2a0a942d7824704aa041c24782a9072e0a040828fdb04da039c43546118b1a17c61088666820f01340258ad916822bec59c8437167e041c63545af8a661f842d785f108122b041248acd086e126a2f8c5af157609b41cb83a305020e742ca82a90a6614b42478ac708e6039c5a1886a8b5f0e8c1ce85950552039c3f0803f15d214b42998041091e0e5c1d18281073a16541528b31038a14c42d78ac115be09241228b6b16b61c7474c844716e22c3c5b484f509a6250c4fb809910dd16be1d1839d0b2a1f8401f8ae90a5a14cc020848f007a0a941438029072e0a042d78ad908e621ac0848c6a8b5f18e41228fdb0b2617740e2893f0be21df43c087830f0a1cc43658611082607e42d785b702623a8457f832b16092d0e55d810915912b065a1804d00822b025a1cac7007e2cf259dc10b020a2b8a39dc73b0f192ce60e481c7030e06540c48b3b16160ca40bd459596862c542ca8b4316ee091c124822b0b8e2b3246dc54f1f65165656a852d0a661f84020848f072e0e8c1408b4316622ba402086390b2a2cf423989cb13f20a3c7ea8b388b2b010412482310b2a11cc5b58b57169516561188595007a18e42ee8029038a272c49f85f113f20ae43c1886b0d9601f47ea81f911b604ac57e4b4396862cc25abc5c704552d0e0e581c91c0a1f8401f802916862aec11d8adb0456171c12a8ae696872d0c5ab4fd58456171c3284b57958e08ec5a5822b0b8e09545b54b4388e6164c3b4c7690f021cc42074af58806128a574caf51faa2ba257ac26904da2d0a576caed05220a345ab4aed8a6614b42988aed051e2bd27ebc40309392d560e481cb1fb91f865aa839707460a047eb85330a5a12343f08adb046208f456c8c6915cd1f860e481cb04da1f847ed84711c0a2d3c7efc23118d53f7610981fd0aee009a3f1c3c907cd1f860e481cb0fc21f8c0134fdb9fb611c42368ade9fb72b8c2398b669fb32db42228b7796ee08c41238ac296ef2ce411d8ac096db2db4124823d16712db65a0823116a52d561cb83a305023f5c0e481cb16aa2db401381fd04622d0a5b6c39707460a0457485330a5a10042478b6d1fb22ddc5a14fd98aee084a7ebc533039214b40e581ff004e10042bb848f1fae2ba47ec821316853f662008b6d16ef09a43f1846f16ed3f5e29685330802123c7eb826b0fd13f5e2bb84011fae09b43f1847308e22d9a7ebc21315b13f561358ad89fa7054c0f34eeb8ba201bc775421185fa08427e8c09f03a53f3e28488b69f9b17cc2fc858c8e471c4c3914fcb8a7a3cea7e4c16f02ea009a7e3c25f055119ee2008405090d19ae33d866b0d493f161ed817703e9058e1ed816303e13f0e0b281f29f8305940fa4fbf87b605cc0f84fbd8a7a3eba7ddc53d1f5e3ee66ee855a9f6f14f47d78ddd0ab93ed605e81e09f6707ac7d8c6f70ab53ebe1d9809703a53eb6070843309411386270849c9f5712dc28084ca8a4b149423284c8855718cc153c2ab07360a9a7c7c3bf1f1d3ea60738fa78c4e0aa27d2c6bf1f4718947d14f958d123e5210bc5a1042d3e8e1f086ba9f43151c6d94f9f816e076a7b0c2d71ec108a62e782289f3b12ec0934f9b8a5213d27ccc067044d3e5e76084a09f2b05ac19e4f938e1a1aa2176c3af040a0d841764f9188be02427c7c13b03b13e361e98dcc9f17198425f4f898d86159a7c3c06b044d3e162a385669f07151438c4f818cf21a9a7bfc5390a12155a7bec0b71bb13dee28484ca9ef3115c2434f778c4e039c24f4f67896e13fc26d470d8e1a1e7a738c45f1ecd15be1118e70801300242b74f758d061a1c7b9c5fb0bea1632383c3d10e0d3dc63b2879c9e9f0f0405a81d9026604e403b8e531e9d3dbe31186ba9ed302c47b44f6d84b2039c31983e105513dae2ea8d469ed302940134f6781b602423a9c70d0ea53d8e2a38f629ecb1afc2b44f639b36077402180a90266009a7b0c3cd0aa2055c33e81ed06323d7e38986fa9ebb08a46f5862d09413d6e2e582289eb3151c0ee4f578c4a0f84152806705513d461e08f509eab189c1524f538dea1d4a7a8c5471e453d3e05a81d9050209ec09c8f4a9e9b09ec7a5c5a704293d2609d83069e8f0ee47994f458cda1a927a1c21b062d3d0628a85649e7f019c0134f1d8aea3c72795c3df1e553cf6281855e9e7704ac0e84f3986163cde1cf827c9e6b0f5c36183f29e670f4c1f94f3187a60aa2797c5471ddd3cb60aa83188de71bcc23a41d582620752795c0e31b4d3ca636183d71bd13c9e2e382288de71d043794f258d9a1aa2791c0b503bd3c8613d8f1f84ba180278ec5830c013c6e1e88f1986da368278bc049041d3c562d082109e27151c0ef4f1187a20dc41f84f0f834639ba786c5a11e1700fc1094da980ca36a2781c5a10bb53bf602281189de7131477942a180ce0a8277dc0450425185602486149d37010c74d4eeb8b5a01346274e1780d6385a180c0490b560c0410a4ebd8b5a013420e4527896e149a2f2c5e504c93ae609084be89c3138429a4eb184de0e92629c04d18a53a8e24a85348c2b1684309c2fb042915b6309856d0c2938c62cc840e9ba716646e94de388b2))) (q (q (ReplayFast.packedGroup 6 0x31a42cd80030bb617f475e842d0895272e29985110876126a050c04501411d160018b770b8e1d140ac8ad08e8b000c5bb82470b8e2d1c0acc59b0e89001e00381588f07000c55f4605962a093c595448183460212050c5a704f2084a001c481162e0184001802901421812240c00304722c62001c003036612043c18e071c6614cc21f8ac28f071e0c21f85b28f072b142d94733821a00a2240c05d00c2018c2d985330f05000e299800309020174030806300be2c3411e89ca8903000c0e481c7005200ec24080a113ee2c1c0be817b065a1cca4fbcb6d1c2e2c2c1248b10814309e405049cb96221e0e28884a28e6714c421f844709e1000e001800b007600a2001cabb157a27dc0a68531010a00a4086878316da10fc22384f30e66272c11880028f0714cc0e481cb03fe1e0a55ec9f715762b3c0ff8fd8957714cc71b49f78a66169c10982791c6e00a24e5c531029a13cc5a88b4d16962bf426884c3031a2442445c865013e222a437c3a3072e07140e580c50192011413e47ed8392072c0ff806f004d121e29981c50a5a072c06480c3008e121a3eec5c50bb51eae6d283e68b6b01bc68845b3965608f458b448f847609545a9447d88d61c6a083c02915aa03ec0828aeb00ba2afa014c1070052123c23e851116e911f6437847d091e16cc1298b5d1c0e0fdc5bd868d16f116ce108848f8fba123c23e80290b9608ac1438ad50212183443781ff159e08642da8b65157a16cc02b89f68b6b072c0e4847d03fe16d4013802905422b5408485330a5a21bc567848908de04543d545b5891e1914083847d10de07fc56780290a222b5408484ad0b691f76247847d10de07fc0e481cb0806009c01f8249162916d601f87ec891f041c23e85330a5a21bc0ff8acf091200a428882a115aa0e8c0e4839703962dac23780350b6a100c013803f007a09ec5a08b0104d2166424747839fae009a014c9cb10de11f40ff81c9039600a45ba87830806009c01f8211849231aa014c86f08fa07fc29981c9039600a401f87dc805321bc23e89cb005214cc29681ff159e12241d18397073a09ec3c18d1105522aec3f680e704211fb65b5824916791f7601387c58806126a014c267014200a43f640a1807e2d52014c1ff159e1f740e481cb01421f14201802700522aec084826908de2d0468d8d0695772b641248ae6939714cc437843f09351fb6571826918d51f764e58ade800b11bc00247458c9a176a302cb15048a2c6223ec86f0e8a11f43c1843f16d911f623e874515962b1c30247c58a6614b42988ae104d2392a302c5330a5a14c424c8e4b04922dca23ec39707461d1413d81070f8a2bb45b685330c0a11f421b849c8f8b2aec1ce83a305462b2c1cb874504f6071456687dd0f8a09a404f8b3f0fda11f421b8b6c959b21bc5668acf8392072c2008041004d2b361d183970e8a09ec08385330a5a12245b68605093d2aee3a28aba9597107c3a2878316da2b1e083839707461d1413d886f0c0a111423e4abb95b608c456c49cb84d22cf23a2cb230396072470285330a5a12244378ad5039607240fe803f004e381458d846f162e08f411c8b2b1632111c30a8b2715ee130c40446d987460e740e581c701ee126415240a1883e1e0a002c035095e0cd43a280050db20282437c9cb157621bc5628106957b2dbc55e8af0958b14cc561c51109352af61508b4a90df2b340e481cb048e21bc5a04abb93962cac083851115762af47038ac2957b041c55e8ac50c9a09445b14ac5957617447848106957b041c2cd8abb0ba22af42ed4ac3873a1af255ec64d15a12aee5748ac315922aec57281070a660e8c0e4839d0a5a072c11c8b77158a381430a843b09122b1c55e8acb08de130c28882a5159e0a3c5124ae995ca14cc0e4852d03962cec11d825116ee2b6c5a78b491c0a185421d848916962bf45a8846f098604644564ae593962b3411d8b5295bb09445af4ad38b8e176a431c863158221a415a88a895830ac415f887290c7218c44182cb10f127de0438eba9397095455f486f9c0a11323f0c2fd0ce51e0e299849a861b021c07d830c8f0307240e2804902851df62f08e468e6707240e2814286831ccc1a047038392071c274817c8d97082413d44818392072c24046118b8216562e2849a891f1654381840e84230424237886a820f2cb43f0839707460a04299852d020e0844365826d0c220104247807f0efa2d9c7ed810910d51df6136847310d60ae416989cb0c4e27e2308c39707460a043f082110c221b2a398c08701f60282308c26d072e0e8c14085330a5a1234564847102121842365c5330a5a2aec020803f007a123c5748ad904922b9c7ed844715a62b7c57284c313e917c6682840e84232b54299852d091a0844082826d00e20e5c1d182810be2184608c886a8be311c412a8b748423091c1084595838a24fc09889f4842316540388b7704da1f841cb83a3050214cc0e4852d0396381402485a1091e09442f8821104762d2c57e8b5908e613144fa45f184762d222cac251020e1704082826d0fc20044009839707460a041ce82a1045617c42d085950b063aca2f8c2a100e20e5c1d182810a6614b4246811318d611c443545958542004c0e481cb1c0a1684723859515de2d6c2d7c473180916561d085311c0e17c2083c7e10022004c1cb83a30502) (ReplayFast.packedGroup 6 0x18a45b0504d81520242825c627054d41261288d2984aa08ec6944bad84722eb2823c42b094138ce7b98e330b192f2e25b8ade97572f2c1248baaa08b18cc76485cf1bc5410e5db823d1795410616c8338a07f196c185503d84e20e9281dc1f500ca369a81cc3bd027e02ec0ec4eb19d62076281bc03b010940d673981f0a0671e642ed90318b861af2817ce2b1cd60a02816c429093540ae1cf827aa05319bc18542579eb608a435e424b84ae092c11f8c6284af2e3c1198b8c8483095c120823f1731095e6418257171d409e2e1868b0aea176a0ddc12903753ffe0fa8fff1b4d40861de8209027e0c0a80ec05f03013fae80e902105a63fac55c50258c663752811c0651c5540861678a991dc6407280fc20b158d407615c8a38a037003c0c0501980c23a823c4c0610f1136d61ef8db48c4317ec3104db98a0236e280bc151063140560a681f4a0270f743449000a02303042a48edaa01f3794279500d845237ac113806b09ed402e1e2834f07cd3a9e1f18ea6a0130b6c08e83029fe33fc453f5007873e0c2a802c6890d79400e1ed81f5065a400631186bc8c5f18bc70c4fff82b639ca7fec5fd04fd09861308e329c0b38142794ffb88ba18a42f44ff98852112a7fbc3e10c5e0a942e78b649feb0b245044ff3875a2aea7f8c21b14713fbe31186b69fd709643138f5707c23fac7644fed80ba01940db41ad835a07d27f5ce071ba93fa621484a09fcf05a421784f69dff189477f4fe58c4e03d47544fe3840638c27f0c2251ba938de3198e369fbb14dc6d94fdb84ba0e92770c1611dc13f667398da69c37030470d4fd7808a031a7eac1f31ce703c47394fd3879e07aa766c0f31d993f460e482db1b692db628b81bc81df2db454b40e981de03a27dac209027a0c2239bc3bf05b604dc18387370cdd3e5609f8fb49ef7189471b4f6381a20f3c5ae4f5d9f323d727a7c2091ca939a6735800b1cd13d267b98ee90b193cfe337830485070ef42fd820b05052cfe59f8303041619bc2be868306760cf479dc06b04553cde0e585330936127c21680f69e4719bc1834f0f826e04fc0134eff838a115c2a48d9f09353bce1e483690f562b6a774c5d90ca13aee2ec8b609d673f240fa4ea78eea019c6d34e9f87ba1af274dc2bd05aa28da749c155033939de1cf839507460352467c91902ae233a733c39f072a0c12074c0e9004d2bd609a802694ef101457a49a19bc60e7c1ca8e4691f723ec53b81531341392e16e86669c8f0c141838049042538de1f080f51be138ce22e85e89c630b6c0134e238dda368c0f54e1b8a9207825b0c68716c1385e09b80269c0b14bc24d4de3854a3414154445988b2116c1324dd38b9a1a2a6cfce190a6a173433084ed0d15121e2968533090e12326c9c04708a530ce0ee8c3303bd03566e480d50749356615e82c9139d346e0228c689a23086418d4d0780ce381a682c0671d4130ce02180c6980b077c0ee80431cd12fd631183dd1eea1af25bec3e11be11e3616e83a48e931d243c64b7b82ae07925bcc5750ae21a2a5a6cb4d06151f1620287c496eb02142264b738f0a183a5b8c04708392dbe00e818096db0b0450f4b6b80c2089a5b4c08d04c92d9e17783a496cb0f8c35e4b638c5e16325b0c6830b192d7e12e8de296bb15440f54b5b878203041404b5987b60e925aac1570aa207a25a9c2591b3d2d465878213007e114a5a7c42d09412d361cf82828c33186430f858c96970efc0ee4621877a082c12c827c8c37186c310858c96932bb47a745258206388a290c5210a492d1e29c8f7a8c1700343054af188ae2bc2568c54d15a12b0615e8ac0968b0f747ca4b438aa23f4a5a0c0fb0b5d2cfe1df8f48967b0ec479d4b3b80de2fd2019c0331ba51aae0918efe8bbf1aac2ef4b0187662c0259cc5451db52cae01c8e308e0701b43814b1b806e3bca58cc05f1e1d2c461e08f2284eb011413a469b8d361a3434a86931a91081e0e28206905716a441547ed88061fb2587c04d18652c360268e7696170f547e04b058a7612942ae4b018a863f4257fc54307ce37047e84afd8a7a0ec4287855b1bba3f2a57dc5411f5d2aee2a18aba95e70f7c07a81f095e33ba42444aef87823d8a576c0b51f1d2bae3b5855a95d31b1c6f64ae782a23652571c54d0a7a156a570c1771d4d2b7e70d81e895bb0e4413e4adb8aa2054c0f44ad9819e07aa56ac0e51b4d2b4627e8db8959f0f8c35c4acd8c460332565c2a50552022479f4ac7877a3cdc1824ac580ce399a35bc6b7093d2b0e2a481de957b1b3c0f54abb8132074a35bce6b00d2126a1c4c53b0ab90c761f086250d6d0c6e18e8389063508be11781f493ef010c0eb8e9f1d35272e2d38277042520ae025841c8f07017c08e81a303010e860e481cb07411d162d18e928e67017439946df8172180236cc10d09391b5e03486d88c23006c6ac46058c0202fc301448f891e20c40968844891f04c4097882a874307f4022802681a7169402384830839021e596800380061e0c2478605014200a403780030f0618140508029091e019c3c185330946178400183a10a62123c2e586111c2e09541238b7315e62c445a0805301fe169c050802915ce006c005802b010e391c10a82fb05fa2c0433381891dae0a1c06986df0dae01d2308c25515b9000e299861113961d1405080290016)) (q (ReplayFast.packedGroup 6 0x1f1484a51378c460f7435e8683038a0efc16c83a51b9203548998137011a09942c2802700d23642899c2d9077e3ac419691310aee15cc5b49095024e14a45a55131842640a206ac13f01aa42242958b4a81ab004c31183dd0d7a1a1c34183bf038a372406a8f73041202ec13f40d5877e04fc7ca80d51d16076246ec5091201083628188dc81ab0efc31183dd0d7a0b6409f868300261a1c0e2873722620354106830b1d9e167476e51318016003407b80af023140267ce9003856e0b0c4bd4f9d8a9e0f247d947378e6e1e8a758c3070cb63c8a39bd137227e400c89983e30c462d941df81c51b921cdc75887c51ce53ac61df81c505b604dc75890088e6f1cdc3e28f9c8e6f2de439b91311ce544ce1f1862316ca0efc0e28dc922661b041bd5003a27e44dc1df81c507c637243118b6505b21a0c89d83a501e2400c79181370f8a394a488c509122144fe81c91379bde44fc89b513b8c4629dc89d513fa1c644d689f9134a283143c3535133a26607d246bc36911ae23961a8883291af0d4446b82b311c93e7673982db1f3944fe15e913d8592274a89dc1f302e6117c24f4f238b563c8a89cc54d09ad2dbe00a8b6ea26f438c3608def225d44d615b8884a26705947ff91318b1215fc345512f91560b1415c89c8a25b284c44a82b313c944ae1ed8ad4a1c703943d14a0787ae438c5038ded22560aec503512b858e273a503cded146e0f5c15790e3140d44a614080491e95449e1b883f4a24b0f441f95123833a1b94373870f0dde0c641c0905aa243141c0a9908315b543e61ea8ad491f739fc78b81d8919f233c47d4713879a1c4a709d0f914c11846709833080330064308858c937b444c83f48cf937a233a88fc0bb223b04e40ec510d86ee327a850c32d06ed0cce199910c8cff428433f511b835207d2850d0fb21414466861901ca22f00fc04251158a2e417a889c01d002e03da888c5a119bd1846308802101ed443e24c8448a21b048c885c66305c93d7e1e68f5e83ab0ec42a081d4a20f152409c91069c370f0470d4df780d637da884c3d503e925b6095896c833705440cd81e8a20f02f40ed50619ce641840134e358b9a38d280bc12f1f551c4e37d8713202d2d6e2fe8b5aa02f0b5c1a59016a20b033c2504723954a28242f68ab8840f07146e48549040e115c6df8fd8862f0b5c1e290c90e460c5a881c1250a6944060988c188837106c2454019803e006407b50ff8cfa13fc35250fd8d5a2d7c5b050fb87ae438a749c5071d2543e63368aaea1ef16345b0862d0d79199633284bb05c943d61a390c8948343d45208a4aa1eb0d741a68a68a1e70b8419d42e985ae0ba2878c4bd0ccd43be5ea810919210b8e17183a4a1db00740624b6383fa0e8401383a505c618ac5b150eb885211424b6c12f12d943a61ad8dc11679439e0a2812d1815439601d80c4a1c70ee41f950e18d123b2286fc153033940161ee9004a1bb04c4175c66d05d529061a88a40a1b71b046f650d98d820fd2859d0b31411420684086f08bcb0d741f3429b8536179286bc2230545435602290d38b420852868c03f0429433e2d0827ea19b171c68250cb8762150409881d0a1930f141f3502584b240925aac3cd16a940968229024a18f1bbc0e84c4d809a31327afc1570aa20c647af81e8a18b167433850c3801e005c04250c1808a343285fc01f0022031282cd059192942f602280430605406e85b901b018d42ee0058142a1730c1c0248304a16f005400580c6a16b0efc85850b385922a6284dd09b007e0c0a7f5cfeb214142c609d8efb1f1d36861f08da0a15f15f42ed50ad81ea42ae22b8633093d42a62d0859d0611429e214900ea09703d48254f9d826e3e724dec15502a226f2852c12903c13e5e7cb82a6a147160c2bd868aa1430b1450447178e2e1e7a84fc5cf0d15427610081ff054942567669094a1370c0c2d5821296c709842c6462b8c562d8a0b9c17302da009a84cc631212f01ac1515095854e3f1c11180268c6318c4154509397322e3c11b8b8ca123391c35b908f8a56117c61945e5811a1792554c50d1551423631186509f2b15241df8f94a117115c844c623093d421e482850715213cb633e8f2ca10b12ec29a4fd99b7a3f62841c6fb21031ba40ce4e17877e07142a48c09040e182c70b506b8ae619ba70bce1716953bee2d58efb060516ae18185ab060d391e31184570d6d2d6616c8b58979715442808bca9ab30c142d38e4683371bec374819a843f00f40a1421d843e0af410e421f843e3fac6ac8a1e843f3fac694906b1fd6273c69482cd146d087615989ee8013087c10e8008a0ff01940bd507d86d601cc0d04d2987ae34a283dce6b001639d283cc369172141de2368b2aa0eb0f54694507386d6067a838c3d707d941be33e84b709fe055c26d506d85b22d12835c2c10566281a1f8c3d707e141a61ea8dcca0cf168c2ce864ea0630f5c1db83f18d820fc2694c6c11edd09061208d29172117062e090309b8337041f350658cfa12dc56fc55115bd416e2a0905aa0c739ac0058e548cff0b3c83146598cb219fa831c2d3152d41860b081f2a0bf10a4279505d8a820eb482dc12d03a1416611b8c7a8c6318c475082a28adf059c2b7503d877a0bbc81e5057825a3eaa82ac41d1d7a011c13d5053802600940a1505187aa0fc2827c6bb0d72) (ReplayFast.packedGroup 6 0x3aee16d8eba8613163433781fd061113b62768ea29d7704d409340f18c462d941f181c7041a1f1403185531dbe0ef46e480f108521a143408d911e9103c61f181c7077a37243118b650a961f1436090a316f203c425f8ebb035a3ffc6f08fb49d770f8c0e383bd1b92188c3e28fff04120204228844b0c9a011c13f44bf892a38d2078c0f103ea060416d811d06f63ac2106c55300c6152c31187c520260f7435e86830d0e3bec10684bf04b2188484e8e329ab301940339040841b1b040318efb0c460f7435e86870d06404c2a9854b019e1f1425f80f301da09843268ecf0192154c844820d09f6146c1b78d59115637f67ce8fd69ab343bc1678a89094e2bd61298cbe841b427414382d90c6a1e1c459820d06de35641ca82a5066e06f40dc808115e9083628788dd059208323c3cbdb197a333c665856d04921e1c636872d1d7a37f465242618c460f7484e86bd0f8a19441308eba897f188c8898f37097e14d4751845d011e006402e85d90ca216942264efb8c460f7435e86870d060b643e28063038e3bec0648e55217e0ef47ed804304123dcc8998b609df7071c31183dd0d7a1a1c34182d90f8a3b7c1de8fdb1b923dcc5b090cf0ca13b7e07a86c11fd938c632884490b4a18226e9c87b056221aa6d8c0991279367e29d89b48faf14ec544419b892a367c35b40d58d7a1e346e940638fae188c0cd86c101aa018a53bc3bf038a1cde6e48e310749018e24f852b1b660dec24f845f0a56128453b83bf0e6e018c0f080b51b61018e7878063022d36c61df81e11df602bc1cc82db05ba1af401385cd1f5a1a2a0cdc6230fae0efc0cd8edf1b614026148828d190d3fb689a912e9f2b10a44594e698a1222e23fdd13d1109066e31187d70ff6066a2bec57d0ae219ba3fdca77093e1284295845f169610b4787850f0f791cde0fe82031cd1066e39b86c10c461f5c06a87fb16fa154c24f84a10a563a346f58b4b199e32f45fc8c810252040c148882f10ee214443c823b04720f142a7819a8ff7188c3eb8ea9077e423c24f47d78fae1fec3fec5fd20211fee7f687d72052422406780d50e6e0efc36086230ff623744528db1085239723fdcfed0fae40a481c9089019e03543608f9511b60f344c683c30ff61ff47e88ecc9fdb1f5c81480d50e6e42c427d912d02763e3c7f690091cd544b685887d72072188c3e2912d07c23f4484e8ecca25b13ec3eb9039225a017403484510896176420e512d8e6e1f5c81484fb20720efc715902f1cd609ec3268085228523362878509119942c63eb90292112033c7ce8f94a05340e41df8623016a038406d87c503b204dc7878e5303fa09ea804c3e120493e563eb90390c463e541f08fd1213a1f147664f958e6e1b0446b4f3f8a1226ea745c8d7131b263446d4c33857a129c514498d9f3a0f3c1e68a1291af263416788d6931b214415b885691af0ae44c647d781aa1cdc1df86c10c4630cc1cc83c307c2235c3eb8ac3816e2b0a734c58b0af23cfa723c1fd0b1615e481447d7a112033c1df87d71b6214ac8588e47068a13ec745814d1cd2140c8168a1d055e27b2734d00303ca368c38f83e707560adc4e94e4791b62a16804898d055e26023ebc7c501b6038406783bf0fae23745428f0f03fa162c2bc866f06f60c12542d15516951f5e84487c50aa6236c3eb8f0f169614ac24d8deb1d1a333c6409003051e263246bcc3307c21cdc88988d718123e542a48e470ef1235e61986af07c20f0c06780d50e6e0efc36086230aa642248478e691f1e077c4de852909363a3427a912d11ba143c8a8820d11ae2a128aac52b22a740b428782c30419450e75e8452a25b236c8a9912d228626328a9d15312f60af4427515385620b2442851518e3e368c89f854f03d544fe28189c0986703541df81c50c46372435e913f18653a2e09d8f8f1d1606da89fc0e701c2036c3e2914d1e1e2d2c295913ea29f153c1e48abca123142442d4c338c4603541df81c51b921af48488eff01e603b46194fd78586213a619c3bf186614ac89f87c505ba196c787830b1fae0762848c6230d7a035439b83bf229a188c89f90910a56077a8a6c3bf038a160c5b4878ca297452c46d83cd112a0b144f2514b93020b1442b48dd8a1e23728a4c7ab03d5451e1e788daa28b0d544ce45738a9e15ca8a1c3cb11b6215c1598980a27f40b46e9849a9e870f2c7a151378a1221b2844c53b0a722a82542c3ab07ce432416483c910a92296844854f226e0f340f58da30ed6157428188a5094e2a1289bc50314cd422628189aa9f67422489b89e513da3ecc4c051379f3a4256167884ea1130b0c1628895114a215c7d9c5510ae70f347d940d5a12a42243118a7707ba03541df81c51b9215cc09b80270c462d3a2b9d0890c4629dc1ee86bd0d0e1a0c1df81c51b920b641d28eb106560a9c2b98fdb1ee62d84105913386161674328508988be42222b9c2650ae644c284ac1c5077e0f7416c83a5011a188c35e80d50d0e1a0c6e48737226604dc89b909505323f6c89f80b5023144fe00c85fb1dd144ee640823b172d44de311805d0f8a009a899c1c5077e0f7416c83a5011a188c35e86831b923ac4899832d053244dc0ec8b4b0a561ada89bc623016a03843e281e1004e14a4093509581aa188c1ee86bd0d060efc0e28dc905b20e948998137226e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0449640b38166009a24ac5a71e15121616d8d0883cf153c7d881e6890721dc5aa887e81ff03fc0818b94861314f429d896a85c7019c2e6420d8a7622c20d8c00d001603da06ac5a50ca1018e3a684c68033188c06a8ea90032115c24d84291676018c35780e101ca033c7bb846301f21b0431a873b0106046405c87490362083427d88a4841b06fc0de8135030906c63a486230032035410686350d82018c07c846308ae126c75480e508522cec39d8083023202e405980db01c2033c7bb87c5068a0b8c2f5864d090a120c043849508a63a8c35e81b107320e447239131097a009a171c651087644ec14182e32006153c1e4830907cd1d26311801901aa083431a80f908c6115c24d8ea908522cec39d8083023202e4059821306de092e12588b28e77154c7468101197a333c64084af051e1d242b646af8a7a14e44b8433594da2d5454a42e3875a09ce281897481ab188c00c82e3094210b40318117087e194406a8e190b9a0454050847e81ab188c25087c5093e14cc22f8429022e10fc328807f0d5e045406583bd066a09cc06a45d78dde2c022e6cf5d02363a7a2d7c3bd1e71125675185cd09da3bda19ac3dd1b922fd2171c0190c460b8c32880e701ca033c84480f90d8218d424a8083021a01fc2d78f010c6a154c22484fb0a36404c7ae837b131a24446488c7b17aa323c19a8c8c8b5f16d4214843d02021e1a24ac01905c6188c32880e70232028424a844d0b6a11fa24ac5a516e10c2638f8da303d644fa171c64d0032036c07080e701ca033c84486230f8a018c36086350aa6175c2ec822b092a126c6c8852f0a660b8c184844702321cec1de827d0736080435e858d0d02378428d85af158d1cee27d855301962294008901307ba43dc39d851a8613126c2978d9101ca033c3e2892f1342020c086807f088a233446e827f0f4a153c1e486d70b1a07ac0118da302861c7c184834507cd268608c8b71089524be640823118d90b8e07380e10456036c07280cf03fa3af42c682dd0f4a13ec2238119008a31a401383bd04de0b8c2e286af131a43c417e88b312230d9c8a248b398f608ec5c847a581f2112c3d28083021a040465e8ca5190232c45ed833580b60cd2452c98d15091e963408e848e770f741b7868321e5125600c80e701c2175c11585d90c9a036c072855300c6152c31187c50d821254214843b087e04643d2913b050622941de827d07360e8c100873a914b032c8a9800f008606fc0db836f03091e962ec85d70c4607f41d08045004e3a8c63484bd04de38ca027c13d009d1cee12e8e350d791c1615888748daf0eb41d589468be71cec30745af872a0e7c0d8836f0e0a0c2a080c50f0be503f607e810116fd098637b81e88033188c360806300323aa425085af04c23fb42da849f08ba1f14823847f077a19342ec8e5904fe09f40088043073e0e6c2c6830b0cb61af2130c62307c23b241538f9705520cac7338ecf04c116be0fe86230032127c22e87c50b5e3b247cb8b610b4e09822d7c62300323aa475e86c100c6154c3d1849f08be422425086350b6a3fb410480c51c523e542d787871d1a188c36080631d5212847f6849f08be08240628e290b5e194413881fd0f8a2fd4297842d0dae009c1cc83c3026a049c0a688d70c43153c7d881e88b5f193421d8bf9199a2f6c2d78ca48c13026c04b892e8bf32d8435e45f38a06244217ac2f516cd171616c8f068ae704f409a8e72897f12fc2b98237049e2ec22b9cba5048633ca25fcd15178a08d469b439d8b5219ba078c3bd008e012c5a640198c461f140788457093601a41ce8019077a1e942fe8e2b0b8a40bc140827d07c2188407680bf16c5066e0cd8bd9020a2e520cdc10902162dfa00cc6c100c60e7431180f1041a066c32685f30c1217ac0438457093610ac81680cf0f8a1abc76780190b160b7434184bf0a6e3fb46f189a1072a0dec7da830b16a213ec7d9419b8c46115c24d842b205a066c83d8e7507c23b241308de3008a010c345839f072a40fa1cec62301e2115c24d83e316ca0e7427781f4873b188c078845709362d942e683e3038e1f14360820d1dbe0ef42fe8dc9033643f405f868b01aa39cc16e865b04de2b1c185813506f50a0e2818509151508362fc8ee88337194421b848a81e315cc1de80f10c461f14031819b09363644299845f05061abc1068dc90d0a1a047b98ee900310a0e1de8e190d7a418c07b839b0506017482a82810c9a1132106c19b0ae603c410686af204a2de4311849b08be422406786c101ee002c02e841d1166112a0cdc573077a1b0403180f10aa608342a59089019e188c31a8069085238ac36b839d07c2066c6f5902f0c9a2294459c4fb1d1522968448787116622948448f3f1866453a3c3cccf19020a3c3c346d788520ef431180d5204a3cda2b9c6c10ae6188c304ce191fd915ce35780630d8203c42a9820d0a96422406786230f8a182421486850d02364400c85d90ca238c42d384fb0dae15cc8448dfc8ae73d2442b857311293d262538a888daf084465f46618592218200cc58d213a0062304d089019e428c5bc86090ca2175c682868b0b160b74330865b0dae3fb44d08de306f60e547da830b1e9213ec8a58dfd859e37f27dac135027a3b327a4cebd1e1a112a36bc6d71d453bee2d0859d1cb209fc13e8043200d) (ReplayFast.packedGroup 6 0x1c6a172c3b707dd00d668f823d19f500967e58d228037024c08a40138026208c172801b10221294414402188de11b45ee401b903e00d46de80030cf5004e172881f0806009400d8405080238ec009840700421f1c3e181c3093a146428980cf0f6a1f247d8817d0f962d0c29f8b091872154425b873d0df1101e2038fb28043004c172881f0a32144c71d90530802101c01087c1181a11b460a4021804a006c0be87d510121edc207880a802738ec172881f002600840e387f907c62b547a78545018a14b481490530aee1ecc25488108aef203440a87bb0f5a02640968bce8a5b1ea43e344078b0a15dc2f586010a8a4302190c67d15a10b9617287f3100a20a416587e885cb33243f982e50d860c84411881f09f6101c40d855f0eda1bbc3d987e915f61f4a190c5850aee180c2a58321181d101e87c86c310460b9435787f30b0a15dc30186ad103e13ec2018401080e15fc28d855f0fb613e43b6814d09161bbc310809306fe074c3e9432190521fa42f6881085cb42741eb9047080638ec1eb82e50afe071440f851b1b7a0eec87c80250036101c6f486ad09f205ec78d83210c6614b22bfc57f0aee100c200808322590b9601085850fe607141eb83bb05ca0e94319826485cb0eec1eb8b75004a16243838dcd05c91fce87e8ca91f2a444c3f983e121fa15fc2bb8403080243bc896c5db089943be1dc82590aee004c877810d0e6609ec77182f5042943be1dc8b2321dd1fce7ca881f104613ec2af8405080612743b58da3019e1f6c2a781eb079e1fca889c6c7199143f63d986330fe60b044144b758afe15dc201801b002610045ba50f387723cd27cacf95103d2dc66518b71198143c6041811696eb176c5ba50ef8cbe08b4771504787760fb26d2cbc51b4a1f8a296c585004214b42a583a5208e09923b8c7410ee13e9e1f08fa69c3f387c1f350c1810e36f285dc0191edd175e2eb876ca0532b3c6d59028a163146c66a43f1872a0fc2754c12f1d5142760e285491b79423e0aa8edea0630db481846f78dee391a837c5410cda36ea82ac66d1831132e8658f530995411e0128013078202d40a381d8a08304a4777503f8a9202dc0f043ef86da0fba803c3b7200d40a62bf85890d1640961f18fc09f3f15247cf4f5f85ae0d3433e8f5ea03f33e411d8ba8a03b0dcc1fa4ec587763b12808c083037d401e16c836d060d3f5e16c836d07a20ce27e9cb011f9737742af4809901204b43db47c1903604b43e04fb18f6a1f2c0a987c28f9b2e8c11a8c8a8f531f3425487a8903f207c2bf85770bb51fe620284070ff138ee0e28fb0981f2cb46de481f8806100422447f9838e14d2337c4d3187d197e1e98e3a898b0ee476242618a9e0f34130440f82a6300a01ac81b0a8a208c26285890aee19bc414840f1f961db43778034881f20a42a487d30a8a13ec40f851b15c61db437790cb0ff2100c202849b0c661fcc15f8e89100900d62a487d308c614dc201802500261004266851702861f04096905b181e303460c81cf0766165c01a8c11081e12ac395872f1c5a1b6c32f84229f9713ec29b855b0abe153c3ed84c521c620a425587b29f6b0f7c6d34fb38a8a19ea7d8c5471b793e565918f4f19911316201840509891bce04c86f29e9f158c6de4ca9880610146544d938de21d3c2644ca981ca12721f9c3b707e5178e2388ca8898b188c24d4413898a104a192c03b1b250c7e192831e8bc317842f182a89e9306a480e434180a20d0279ccc6d048e2e5a775c3bb1e65134e7758c3b09a632e2775c4d1099e31223f6c04d0fda3baa240c05f09011dfe25b8d0f1f55184e02486128bdf1dfc2f74f37823a069c0c04f0b917e17b44584f0787760762000c46d0b261094000840e9def424c127824318c53b7e096908120b517e61ec85f89d670d448644ea982a238841a590829d170bf48604e518b7e39423b4c473006a1da273ac03903f1399600b90ba9cb337742ac4e478a1e157a71aced30ab138ce1ea8eb29c6305441e686209c5717541aa86a89c330ee4383479d87ce387c2af475b8eb61e722f2c3a90bc937f62a685030ab5374e2a8906e8a4b015c292460b838a182a619c3ad18652dee1e68b7a9a6f16745694d2387623f2a68ac3a3010e17ac1cb828095974274565428580ca0a123afc0650ebd1e2e1fc878a97730eb45dc4d0981ca045a679c59d203d333e065801d028531ee1d981d298670ecc4f9404f8412013a5fcc0150016032a5dccdc103a5121609a8484975b2eb4691823b17712eb61288bac97b703448a34bc587922b6a428c06b1cdd120e2418850970303447e9426184c215722f4c54f0dda1bbc6d1876d03d6040c2ae40ff81fe2e040858bf684c7098c2f44bb18b1a09747194b7f87660742063c01d001e031a5b8c47317b12d9e090814296c708c41238bae950b07f45424b59877a09f47a7828096a33af42264b4d838e2d6257fc3b315fd2b1e78781dc95170eb40e94a85840209f2512c53b0a722892242c4bb090924e6542893d057a24e2542c2c905662522182c59d0b420c124d0cdd31141263629c8a8e916722cc4808505151522ce28584fd120503c602680f0914b14f429c884a8be311b42c985f090ff0efc7f18307060a07f478747a59cca13c23c3c14d0c411d261e786208b9f173c732822e8e77026449245cd9302)) (q (ReplayFast.packedGroup 6 0x34326e4c00f001606026dac1c91022345267dcd231bba3b32679cc4d0915320e7078df098e30d740614c31875a1c7c3908da30dde36540c681d0862f0ea418b4beb8a9233ea3dec3cd0f791fa61d487e88fb715043ed4be5826241ba5e9c1c71b69104e01b8412890300f42404bb187c2413a3d4c3d10f512dd62cc8e7496930e6c5a44b5f8b4243420fdc5f716bd00260fd800896b7071c7ec4317868e0c5a563cb6f20352a161f09044902f0efc56347e58c322ec23d7c3dd17d51b7e1ab8f2c8b0f0d5c74945798b3633ca136c3dd16e9080e77086b8840307d478787a283fb09645ad40c39c3e156a060c0b91ff900461c88ad480071f9400183b9150a17ac043820104060f5c1d240038006200415b87ee800700443f28003100100463f2802303fa080406086030dbe0ef400840c181821ebc0ff81fd018617f413640c383fa080485f827b0722030a060c20103fa0f0413d80c1150a161c2bc80230c01180e1e086028dbf161c2bc820103fa09ec36f8a848feb14642b447cf8462092469e46cf8a9e39cc25586ce8ceb0f841d2402383fe0804011400387a6000a2c5c3b115750526289856480470f847aa40118fea008c00881490f9e41642bc858b0cea440440b47af904a0b543d74b158252431a56ec6bf159909b63138adc84d741845ee826d04d62f423efc54f1c411ef60ab8fd48ce30eb42a7853d07ce2ee438f80931b4607ac06781128b03141c6e041418a163562061c1ff04023d5200fc3d70af2162c5e98581162a0edc1dd83eb003e19c40a090590f7a30c43fa812b0f9d007e5e98b1507760edc3f287df20b215e42c58671002207f400f8be50106030a58ac7e50fbe080410183a503fa09ac58a41418022008c0d781408b030fd436081fd03fe14b42c085790bb52f96136826b17c92f4e3ef8bd303fa1f941358c7897a71f7c100820317a60e940fe8b1504d61f925e9c3eb076e07fc2c581fd0a5a43140fe81ff20b21fae641901e8fbf021c6e483b70b0215e40ff820103fa11fc2ed8ef70fbe2f4c6388647055e0a943f54bd38fbe07f40ff847f00220804011823104d20abc6428bd30fd6191c4144ef783fa07fc23f85810af208042ed87e5040a31c432382af054a1fba001c20104060ee454280030749320e1238231176931be77b9093190608d463750838a02423a6e0c55102a63702832c3b121d12fce0a98bf2a0c309b41348c70a0b31fd433688169c2b2bec70a50538d0a1ad23e3c3d904b20aa40e283c1074a0b7c17087c7015202ec013504f8c4a1af2785cf0b10e940d63b287148efb0aa43be82a29fff3ffc31850299d8219ea7ffc015001603127f1c4291cf536b60ab834d0cfa0f346d64fd589fe41923d5c7ab03d13dd600a800b1ee93f3616c836f060d3f2664e8c930d2632527d9c1530a0a18827d8c0e503e53e561ef80e303e10e2625383889f23033c5be4f7597ea03740f94f738b3a37827b4c5091ab139863198e609e9f14142ad4f0f81ae004a73bc3bb0a8e3c4c73b81dc9e0b15346ac4ee18d0a1a0417b4ecd8a0a2b8a73bd1091ad21d1a739c54f1701394e1ea82068df73eac37d8ada8f8f09643e34df184b237c43e3c2a31b8e1f1c13d40ed84b202a40768f909c771b0c719c3d70d712df63198b7c9c2f368c6ca4dd19b4e004c0fa4dc1879236fe84181e89b7b0eb41b48dc120b5132e2a0813109952f2e0a98bca8df71d3c37d46298c5a18a417b427784e209dc1d24da9810201ec0134d698112010c0094d5f9b4e0e440ef4add84b22b746ea4d598a72156a67dc417017a1222678c5450acd32a62e2868a8027004c6d445f9802617e261cc0131c652b1e0098ac690ff004c43f4bb180262ec2607c0131fc515ce00985728e6f004c39b4a77802629da606c0131e1d05ce00981729817004c8304bf580263b825f5c01321ed2fa60098fd48c57004c3154be78026385a30cc0130c312f3e00990349733004c7ff4b758026413a5b1c0131d992d860098e7281d3004c0744b49802639da57dc01316c12bbe0098f749597004c5fa482980262b2a3bec0130ef9208e0098aee903f004c7b9461b8026186a40dc0131f9120560098fcc9023004c7b4475f80262d22142c01305091636009875e867b004c72942f780261632013c013004d069e0d382f6844f046c19e8226901b29444f185ed14c5202e2cd86009013171c80c4805824236fc1c881dc8ff3071c2a38ee51d2a07d23f9c1f309de12822f4c3c9075a14f42f481d28fd30d6c6d247db825a073a3eac3a104f91f4e00983d904b20b6414c8fd10396345485e80271ab2435a059c013014e02ca3e6c013015e37423e5cc371722062460547c99166421a3e3c0130b4e1df21d0c013074200a2371c00f0dc511c63e3847117d211b45f3447188e211cc6ae47c79ad22fac2378d5e8f8b1f145cc823b19051f1612a823d171d1f0e26a8cb08f83038c0b147bb8956157a3dbcf050ed91ed61d4835b07cd1ece1d487e28f5b0f7435d457f87a215fa3d4c36d1c191da628780248e7b0f5c35e467b87a63752301c0b504f5164e0a882608b13441446d45858dde1db4723457f86da36da2bbc7cd18f114b6678824520b1148607382a6881f143c2ad440787761c1a202c50311b5100e2c987688027004c3e2440196c631aa009c62300250fbe25b812d0a42) (ReplayFast.packedGroup 6 0x203a379c6f309521afc4134be189f614645f08be70f7d132e33684ca97cf137440c83f907fe15040968d9320b92f863d88be109b91b7e1c086de97c31f442a3871905aa209a5ebc2d906de2d1230cc42909e6381480784b90976192c88786190832178a5e7c52920bd2c6e58d875709b1137640184dd1f12151c3e84bbd9ea6416a26ece3b0cf21b0c34683f907fe0fec3ec91091f1215a40a68537103213ec2898519103a1efc26e812d0eae1d3426446f387f20ff47f985430de52dce7fc859f08a11a36346881916e613fc40e4b7396e615a42b2852b0a522e9681686ad1d091a36346881d16e62e661fd8b989743020c0884b99885232c2346c55117322dcc0e1881907f20ffc1fd83fd165232c465286c90ec210dc3ab874f1996135c34684c6973314dc2b28b738a321efc2898b73103a13ec2a88b6b0eba1bfc5e28b990a6e3e244014b998aa22dac3ae86ff03862c6c1c68ada96e7144c5b9855110392dce3ab84fb103a2dae1ff83fb02a613625b1c3b71c992d8613782f496b73fac45e4b5784b20e4c16f827d1b8e01140134b419da2382a599cddd0b152c6e1fe83ff0d912bee20f8e7a95df0f0405a8dc683ff0d441ab834d11e100860ff8020959704cc3e649cb808643b40a1482982e607d2402c4570a92178c0e288050a6908fe1dd8e52846708cc5de823519fd08ce119823f174920961e081de855b0e64156482381c60a9a40fc4ab1f6d199e33385290a5e123475e481b821a40da001c0031b69080e00182028403000c1004817800635a240ac0031ee920460018e149003000c6d44629800618a23f7c0031dc11f960018dd08f8f000c3e347e1800639da3e9c0030fa51f3600187cc8167000c05940138006004a2fcc0030bf11ebe0018c388f17000c40b473180061f922b9c0030ae51cbe0018c0c82e7000c0b9472b8006302a36dc00317e91b5600187ae8d3f000c5f4462b800618aa34cc00317cd186600186188c77000c5e7461b80062e62309c00316b509b6001826c8bdf000c5b145e380062d82074c00301d117460018afa8b63000c577459180062b2a2c6c003103d1256001861a881b000c40d440380062052186c00310210bfe0018822850b000c14242f78006163214ec00305ed009e001802684d309dc1094023872207d200fc5471e81000e00f880104d2000c15880230fdd09a6400826910490a5e33e800084eb0064566401f803e099c00142698596000a122c3bf158500860108bd6845b02dc2a480e51abd085628488da83ff2dc401085e282070d8473e40519b4639ca01bc3bd0b8900ce35f8f84805b14642b240058412303a000c00500022e82002c005020500060028cdd0bde00046728033191201840168ce9000a337459980a10b4e00fc24a8be1042a313c4e5827104a6174464e8cb9207a0c7c1868b6b053a2ff2019c005047a3372016c00519ba2ccc12a823d0492094c5d08c8918ee327401f89cb045900060028cdd005a32ac12a823d0492094c5d08c8918ee32740008be11682100c5b98bfc80030fdc676800519ba2ccc13a822d19d2000465c843d0b210006663800519ba00b40008caa800b0014644861300662e8439580511836185401b4051998e00cc5d0843f19720014644802d1956352c39a872d0b62103201bcc9d06021a62019c63b000b00145d08cc7006e00cc34f4037998e042c5d04033800a2e8474c8c4900a200b4655824503fe306c01b80750daa1cb458d8ced00662f847458c52806700b465580330fc231da122c005174207fc60d81950312327474c8c48800b00b465581ff183600dc5998cfd18ee09140028bfd17c2331c0168cab08de09a439886db0e5e00ca002c24517c22ccc67e8c77054233a46638269005a32ac084863f000a3432122c02d19562ccc67e8c770b3201845ab85c720320f6418781ff183600ec12282a1052e0434414843f010a32e4223815d19a6312402c82fe848b2ff4122878b1a1b10fc65c478b989201540168cab166633f463b85990b8e406418781ff1836107c17f872b888e334a17fc4d30f1509165998cfd18ee3a6412241ff8b8e07fc17f84cd1a1a2e842238061203200f421f8cd316ae0f6426981a309022c641428da68b6311b42378ce501422f8217fc72b0c2a31dc17f8b5700c216c217fccc7005a32ac395861518ee00e474c8c490b8e34345d08447035e334c21f8cb900b2108c39a872d20ee3a446728ced02b20bfc1be8eeb02893436395861518a7091c63b472b8e561a7c5d0472b966633f43954245848a3272016c02d19ba314c2228ba0805b17bc0168d0d060233b2686cc531742110c2c84c53805a095466e824718ee185434fc25119391a6634e8cec8c2708c463b45918d32334a02bc5ad0c2500b62c88443005a33742c88cd30d3e31dc02b83f718a5015e02b8cdc98a71a6467645918b222e825b9c2a119d11a7e016824919b917be1248c768b2300b4081c25519b9015e34f8cd2805b164466385ef17fa015c60d8103083e2ccc22284411742334c016823b032e322403a86d31c5a108c269806b1d32314c395cc9d048a31da2f7c5ef00ba019c31d8ba08bdf17bc63b844517422ccc629863b847632222f7c4450b63091c5d04591886e32e2000c46d0bba18ec2d885910e5600042f787348e5717745b9872a8d3f1a7c64e42fd85fa))) (q (q (ReplayFast.packedGroup 6 0x32ae19e83a49953023c0b48e0495b309ec13f859b1e3d1d763ae874682eb178c0ba840d067a2b623aec16f0eb932962848a8e842b0f3c06882149553005c00581468e271c4c48d491982022aa448c4ca1820242c264ec0bb004d27f628489fc991304bc0ce45858b0a3ef25a3c66d025e2d1a5ccc07306be067a3ecc8bb19121f6450282cd1a522ada3eccc89117632745cc87d8993b0ae451a4c89952a0b3c45d4c77880e2cde12c8b3698a70f040e28c4f84b20f8431283a51baa4004198c3310cc6427a074c3df17fe03a2624c15b03e930361d881d2871339cc6d1876b0a9e0e225fac50917e9302e2ba8ee68c370f8c30d8bff8782447a5ccc6c11e8d2dc62a48eef02662d5e22b8ec91f1614d259bc633150a19ea594c3e121751aa62ea83610d512c7674e8fbc963704ec0dc4127827202ec7834011824e009a004c01100112bae1e483c7132100860108b70958b0f74401c6bf1edd1fde12c83df038e2ec43128ff7074a375433183310d1515662ac88bb0fee2a54562880295b3117c8264ac5952a0b2415e8a051ef628d20c0cfd105320602515c3c720c920a616b8f42904f19cc668478d8f1a32a240ec539155917a629e89748ab32ad43fb88bb0bd2270454a8ae90792153c48e82c9140a09647d380cf03d6368c38f876b0f6a156452e83e7077a0d141a787d314f52066067908a90070b5455b45e991762a5415e8a348ab30eb44ba8d9d1546040484484a70ab103ee2f480fb0212453a3ffc50b14551fde69488bb0fb30b4c55b47bf8a1e3eea3d8ceb10afd1d8673984ab0ded1c6e2878e308e27142c555468d887a1282176c5d505da0d847c940e99f6a07d40ad80e887b70f6c41480891b4d175e81c8f8f01121b6a2b5c58d16ad13763898e2089270ee42e2836d0ba2082c73343ff86d2030a1fec2871ede188c74183dd19d60a441478bff158a322a1fdc71f1b462b6484543f98d8637b21c6c5d716090e163e6911c80230e1462787b100210e1662780110e360f8c249401187f2200c00883ad189e0e142a684dd07f21c6c1f186b9103a1a243ff8eb30e4a1d9440c868d15d61eec3fb90bb104d0e1626e83f90e360f8c35c86790022313c29e81c107fe0fec1fe856b0ab60e341c3876b1006030c3aa838516391a36346871b8e361f62263c3dd0d121ae21fcc71b0fb20fe46278b0b0f620fe474b814d16160044627853d03822074263854d16350fe662787bf0a1e1c6c3ec8c4f00221d8483a88270956157c3b6874d07f220623dcc6890afd1c6e0088c4f0a7a1ee4263871a8f731ee46274b1f8b3e18a258ed1391039124e7e0849287f304b41fc4aeb80220ffc2654821875a055c2a887aa90270f7434186bc901f0f245dc48078972392a3f8c6891761004626e801110411f9e2148ed48fa3071422b8fe30a6a2fac25d85e283e310340f840118f720042219c43309e51ee628488188927143c249420187c608023d8c5030a12204a274c13b090a3e3c3e6816900ee06da249c5090f710fe61fc83ff0a721322008c4dd00222082031c68909264012008c0110a722062008c06300210e161a2835106ba0da43ff87f720da1efa031c4e91006137403187d90a9e1c6c1c28b3706a21b1c80987fe80c713a426e83fb07c63a5c03186c7173213ac80044e987f6131c38d87d91d2e018c360882717320fec2748c0d0c8a32ba249c49309f10046008881c8ee30064363475da072178a35cc6b90d7a188c363473f97621b1a38dc3ff07fa070c2a7856a82df12ec0b781371a0111d6094903e80c72b3c27584ef1ac500463e88063002213741fc83ff0f62203c41084a70a9a14ec23a8129103238d4264447589ba208429d854d094e0fe41fe871b0ab21db439f847501361f9c1e081d88e371374410853b0a9a129c1fc83fd01261dc20b3c15d02ce1f32008c75d0e36004409c81330fb2035c3d140118fb2004405780a30fe1004600881d88fe31b6c7d8471b80c6313c38d85390a76201a38dcc4f0aa22bac2a881c307fe0ff438d84c787f20fec26340638eba13742a48063016e077c7cf9107072220843f88b1c81bb357c06bc0dd01ae009a58ec2010fb11fc62a6812907f20fec0e188191892131e58e8b1f086a2ca2031c75d00c61f643d88d9d0fce131c1648802898f441c1ea861a80c7313c2a683f907fe0fec40c87b10a72302c3ff87f1098e19e43fb9139077e04ec7e680630ead302e1ff83fb1815131e29c83f907fe0fec3f8867922721d5c3a6866d098d1fc629c854d0ab61dac6d18e731d921fc2627c4dd104131261fc83ff07fa14e45f440638cd2018a3aec75d0f7d0e2e06e8fbe870b0ffc1fe855b07161dac1c383850e350e2e1ff83fd01860e2c1c6856a8ee3155c3b884748ebb1d7440c4b6b8956391a3b0c7d921f21ec23aec75d09ba0ffc1fd88210fb215346ac876b0eaa13640a68e968437086c18d475d89ba0ffc1fe81c30aa2054c5b5875d0eb21bfc0f4838d0ec214e44104c398a8a3e2260dc6c30ad12c6e1ff83fb163530361fc83fb196232842208cb29817055c5aa814b09b12ff688383e30c352fd63368cd097d3343c2644be78a8e0f046cd80a903ba02ec5f0c3e30fc91a361f18ad50f61137634687d921c61372379c5470782366c40b81dc89bb2f8426e8ee50fa113763d88be10ad213745f086f31cc6) (ReplayFast.packedGroup 6 0x10362a987a301d6106c05f840d1d2d106e3d18e9701d610341f186c70d72033434286810c5217dc20d48378a12030a07dc53d01f51f4629e853912c108ce1a686a481ef08cc07b863b8c461f9a20cc0451ca903de11984190fa218ec27d80f68fa300bc20c82332026188c33983090852128406780f709f6145c1bb81f11936324425389b51f3a364a07bc623205a117c29784291b2212847428e050d021a143f780650b1a176476e80f689db157c5708a22883308cc2a98623005e152c0e387a307c62d9407586810d0a1cc427685d903ea13ac2068419089108ce11987d10a2e11e47348cd4904b153c2ad47fda196224a3e8c4790ce633bc1678d928e03072484246b388ae126c57886288ceb154c247c6c71c4908ce2a982328733123c425883702562232017c02f07ba1a242a986b8868f1144225859f0839099e12c867482df0f242f2402f805e40940b783c104ce32e431183470c7604ec00c90bb1d06414c1cc86810e62082c833830a8c773434430854f0c76156a1a3c4fb068d18ee3bb872711560f24270c5e51125099e017851709c2099c82f85290a5e12e466e807b0b1310a48168ff9163e1142133c16f005e40946ce820d029a099c8488899115a09842528fce89c307141e0802f204a145c270905f097610a427b910b0b11163e1e08c9d067a04e40f04589a0be12e421484f7214e38143598629074a39045b944e182de39a4133c02f204a05bc2a9814d1a1a2ba443081ff8c420f241e7887883f32eec11d8d24805f05bc687802f1a1a404c3e881f90b1216ea0fcc67303e20ddc024ce3f193500be02485530fa218ec746816f1a1e367410684cd0d8e218462581ff1976016421187350e021384340802f0fde18a46c8402f85ce099c2c7820b18f207e45ba802f195a110c5d144e18aa6071435c84f9078614a429788db019e13823e8c0491d2d17ce2a487d082eb0ddc0f88c9280930124275816f1a1e05340ba8d9d041a154c3fe86b884671b1c0ff4175809213ac2a983e30d7101262f9811d02de343c214863b0c46404c02484a100ca37d2024c3e31c6e05d4753813f007a01241bb81f10466349a2f9c16f1a1e05342a98e1b0be6083421486190d8e18ec27586b9159e1ff61e1862110c118ee2a9816f1a1e1b1c66a46198c4639722f9c3c103b9080e2a78abc82eb05d431d41ff9c4a35040f8c1ff0be505be0b784fb03e2080c271d0251972188c1a3c4291951080e0f8816f09f6138c1018cb90f66188c809842920be26f42504203840607c40b784fb0c4618642148ceb1cba2092101cacd03e305bc2a981f1204a2ba46ce908904060b5415e8d008407334c6b1854f0aba1dac6d18e730a12286a0f8c16f11ba142428782d5122905be1e0816f0ffa0d140f88203197236748448911202623f46a2854f1f3a156c06887770e4e0d1a6a2c2bd1325244684483450782404c47e891115c2157c2ad84a70a9e269a570c76b1b4639cc4d8491194260d3450648fd803242ec09d8e8307323ac2101c5530d8e080c6ce8ae9199212ac25388fc8407154c3638d9d02ed07c63fe816f1b3a42240f88cb915c2404c2c481ff83fe080a2c4d0130c46154c00c90bb19aa0f0c746858912212b866ce9089202617cc8098019217633241e184a71222236c0688a1891df05e40b8802683e3154c3638e25222607c46b147fd82de138c4778ae11972404c3fe8d452112157c2ad84a70a9e26d26a2c7770e4e0af41a389929a83389488648ef89c619cc2a98d9319de1b1c64d901306e9138e1e084e311de2b8616a855315d20af451d48fd857a289a271cd9d0782138c477c0190c4642ec741905307361a042c68731041609f2324c4a7154d16ee00c901306f6327a271c5530d8e05de6b18cc882df154c1f190250b7605bc0bb81ff0d721a24101c36906ba23ba0bbc16f0b760f8c2a982d50d7205dc10186230d0a1a04774873082ef40941f185530d721a241bb81c50d8e03346a684e309d607cc24b8d450a6a129c2a48aa682df16ec81283e302ee05bc85d81f186d20d4416a88fc82df0f8c2a986b90d0242ec36380cd0c52082c0b781f10b760b5413f85ff154e129c324417787c640143448ae102ee34b615083428b7740941f185531ad2364c35c86890b7617ce0ff8db48b7738dc1f186b90d123a9c1bb8673099a36a46a48d2d0d8e1ab474686350406355c6a08d550bba16ec2f98e509b6b23e41b18a3c9b5338941bb8d5a9b2739e45274d69a04a0f8c2a9816f1c6e1ae485d868903e235a46c9835711ce0b044834d9394d60b0450941f1815202ec2f181f09ad336741f190bb1ac6154c36386490d71358e25584a7150d192634080cd0c52082c3448679204a0f042af876f0d9a1a94334837b1cce09ea101c3e30bea17ec3f782030c922d926a5c50f106922662848898915b14244564cdd878204ec2428cdc9a1f1424287883686870b641a145f78bfe17dc14e4d0d8a7222e2227d0d3189a113a680c509145933ae0548cea99db14bc8164ceb81761032674c52b012133961d490f499671ddc39385e482d305a46594cdd83c232760548c9c8f670f0429484bb104a077405d8146868f285c50883470f65334e28489a88e7b145c7f342299eb608a439e4cc78b82056265cc25907c218945d890050d0a378a659c15f004d32c61b085d51e49)) (q (ReplayFast.packedGroup 6 0x1424474460d8c1a33b20ffc3ab13f5035606a81ff0f6e154c26390890a1e1ece539852f9c6226d20ffc7f321c607fc06a87b30a5d1ede06a890e8317062c3db4821879a20821c2c00f070909a62d38268913b14f461840d588c6035242fc89d01f2217a425c64310952c6e1b98b1a96c713f47824a2787a22d8a197c32f1bed05de1d481769343151c016481b805e1f622cbc05d1035104e2cb8412820f03e408347af9dc609641e98d1507721eba3d5c3c90f551f4e1de87d28b770eb41ff452f90be268206accbb1956035451387f3094e143c29d86231fd2033c7ce88610a5e0f1c4c9452f8c463eb48098fe90852364481686190a5e143c29d80cf1f3a16ec49b9003078202d40f08df509f21a1434087ef0b1a3ba22ddc3690a7636f483285bb132d32ee5138cab01aa12942a984c70a1e14ec5408e31138d32ae3d98a27094e438c017886281ab289c3f984a50a7632ac49184290c463fa48168d91019e23447ce84fb1d5e1fbc2ec80d5089132ae3d98a27094a129c871883a90d700bc4354ca987920ffa640c3ab07ff143c1ff48dd8a7a0eb406147f3951224243eb87f30aa6131c46e8bbb936238c453647f3944e2eec3d9c7f30f652eee2528a9a91fb188446d814d019e23f2031c42900c5289e5dd8a270a9e3204512855d0ed6368c4768ae70aa6131c50b4c9d857e248a513ca271326320615b8bba98b70afc4e34c35857e0ac44c44bbb8aa6131c5dd8bed8fae153c2ae876b1b4624245dfce2114d92eee51389b091b30ad446c4ac1935e0ad44c04abd925a2cf44ca4789822e330c3c48c7e8f3b0f1c3ce47f387c6039431187f32001289e87187b291c30ac4470409f813e21a24e4cb01167a275a3cec50f06d21e7245bc12d148d04fe1df813f03b1227644e8a21059a272244ec2c1056627c2446c2cd13d111866d3839b19d2357a131c46104c5217e16a8ac1059227423d9c02f1fd9187e6f58df90c3e12823d2cc3303a518c674080c288670f4c12c843309e6223431842e184b20b822b5c0870ad63452042cda106da2cda017c02f144e02123aecdeb0f4a13ca056c0ad0f89172e34d8d7e845319cc71f8cd0810b00bc2628084817f34e41188d18810b00bc05f83b9010a1c1c1144085817e145c017808507ae1d74284887d057622da276c4ed1a5e08ec5df44ed84a213b205fc0bf15790e6641d889d1c62217a05fc0bf0b6a02140178229200a1a242e58f3b0c9215fc33987b3073121de65f823d18fd02fe01783d7010a343c05f875d088e11fc88b805d00be23f23aecc811c5e08c42e08f0318d902fe01783d707720fb43e285c102b210a42ed85a1011e167c2ce87eb0eba36743f38bbb1ef202fc35685af0a52389c27c475d8b3a16841a280851a1a343c01783b91c7e3c6c77d85af0eba04a4430854f0ab61dac3b78da30dd22fb40a688fd019e236c1e683cf10ed2fb60f4819d079e20ba3dcc14d0f712f1e8858caa8f4b37ac3d24bbb9b3a02141ccc399028a38fc60c4bb784aa08ec69e4baf84aa091c68f4b758c8235ea5b9c41708992c7e5e3810517d92bc60b4911495c30cf413d45a38b460c2a566c3b9224902160428abda1f600ba170c22305c20e841d247c78cbe088c3e3423984b20ee411c4107810e041c2b5c5eb10dd0b8617082250ad502160178085144f438459b49bd933619b44dd48e5970e08ec61a47af85ea09ea056d11708fd023e2cd90ce810b00bc36088e5005e023c042805d07722c2c0408e411cd640bc13d8e891e950216472808f00ba00bc1dc85531036021488b81b1007a09fc13d83d5137a0e7c12e83ed0616168c3f780ad0921106625c86b2811f00bc1dc9071005e0fa4472808f0852066c0448abd0f8a0ee451385c10882176c0ac85a104fa10643f380bf1ef21ab43d78529204613e255ecb95047631fa047cf991f8a023a472c42911ca145c07f88fd00be40dc71448fd885223f2513c42908a23fe42e08ea4937b0f545858fc506f20fb2047c5b50542019c04742e385420b8a31ec63d198524461dc907080c712746f2806291fb12846f2864891cb128424e86ad1d5d22b60978c188c931ab427c44198956192211ccdd7083209f20fcc1f904a208e244cc25907723d346eb42f98ae20be220dc5310835223624c90288bc30f4c12c83b91bae139c2f0860090f3212c6b7863d1aed212e31c86411ae1047e0e4811e8ccb3c8413f45f78a76243a11cc239175d13de6128bc10312316a276c239176d139e14085a704f5106e33283a4842b12ac2538a2682ef0ec44b340f78c5a414a017c4f7115605dc2738fa302ee03dc017841b08ae17f47f785f6805f13dc0178309083613b42538a83143208544d344ed89ce332220dc41b02ef05dc2738dec82ef05dc27b88aa82ef139c27b884b02ee13b42558a9a881b288473989ae82ef10340bb484b999212ac3b8c509151905de273817709ef139c6f681fe89cf03dc2a9877089c7139c76a41ff83fe145c42584e3059e404c27b484b81ee0064271c1ff0a2e0b3c23c8e2509ed07fe42584e303fd212e23c8cd5059e142443e82bf116d13de1bd8c9f06ca23920ffc2cf1a1e07fc344884a83ff0b3c687802f114a10a427b814d03fe235c7e2884ba01a0dec64082391925193e2a98ae88a47148c7b445f78c46006476a848b086e193a20dc27501ed) (ReplayFast.packedGroup 6 0x13241c3847c8cd7141486f45939356164c53341f587aa02d47839047207606940fa45bda12e0602130c53b14f6054413084a5156d103e25b8b468817038c84c8f948407038420541ff879e3eca004c203121e21ac20782030b7a19d41b48009005e07fa1c7c3ab07522762004c0091e56080c20785bd071e225c004855315d219d41b48bb10d021a1437b81ff83fe19aa33ac3c50792267a335c3e70e3e368c5398ae71369103e335840f0406225c33a8a87111a228233ac0091bde225c101850f0cea269a207c0091e56225c101850f134e16f420746758fe2103a335c89704060024266881b0cd63cac4d3466b871e133440d80b50782225c101850f0012153c335867514ca05441e68e3106ae14dc8528dbe8ceb225c33a466b8e92103e3eb8e3114c90e3e207838f040619ac424802f059224fa335c203071e103c004818b1bde00bc42c82c91305103e44b838f005e080c00488a113d2257c29e8faf0dde1db46f7840f134d062e1d6853d0a9e0f24335855b0186062c310438f80120e3c2a9889715d11fc63f88008871f002465c838e881f153c20748978406225c487489d80e60d4c0cf4897801237bc10189b5119a22741018aa7112e12ac2a782031c8e1dac6d18e21115d225e1018009041a352c71890e1112d233600488cd07a6411c073811705561c7476448cd840626d42878203061238c4457c00921c229ca454c2c713f5227686d800886970d2c64442eb86ae0ebc16b812f05d521ae6f78008840700246f78202876b210459e886484070ed410188d0881701e408b43b58406102c1da892310d60b3441e486b805e238a3c4c9091246142e16588e2881700242a7820321b61fc4205802f0a16129c41e450b8a76157448487770e4e238c1d58eb311fd080e1da802f0406142c3c4886a91070b544c4486b93160b244d847898a16080c00490db138e0b341da802f0406262a285c203076a2182101c3b5005e14ec004854f0406129c2ae876b0eee368c3938e210f1221ac28582cd21c20b544f2486b8a9e388400483e10fe22fb41e487b505921ede85d89d48f13080c0048789059a00241da802f040643842a7853b094e15743b58da31c42279a3c4d0db0a1714ec2a784a70aba43842854203876a00bc29d80090406129443587b7005e14ec3f8871b0f1121ae25290db117d080e2a7853b0aba1dac6d18e21076a00bc004820321c21e223dbc54f10e61edc45447898a9e22541e487888407002486d88bf058e080a433c3d91c991ede1e48c808f13219c6408894834306843bac07102251d8e0738f96891f1fc4247474987b207141e08259016a371c2738e0f0b1a12547f0473b81b2037c01347098a9e1c2239cc3d9038a0f0412c80b519051c263b58da3177d1bde2c68aee8cd70eb4335889d0fc61bb40c98e168cd7365c1d6889d03321f8a32cc4a51c8d192649d82cb12b1183629d840e8b9b1db430686ef06d217321c7c3e1071d18363b687770dde1c9c2e686d7219224ac580897e8c070d7c73e43b5876a00222ded0e10011035612c85bd01a9177e78d825901a9102e20580088b7b02d43d7428b8a9e0a2a28ecb3d1602278a285c76b1b46388454044f995fa266a22fc54f15f9108659e8b0112f9102e07386271fd10fae1b68da0876b039c3198fe8871f039c3138fc70077045408b803b01950e0e15d89c686270fac1d24311894a129c441430f8bda25e2145c50b1d5103561dd80b50c0644a47834063853636445b440098012018c514409d895614746cf86f71701018e0048063005e027406a82b3058227e206ac86b056a22ba031c0091452422406a90f9001226d4004890f0a1e38c48a38749019e0024539814d00c5002600484a5094e0a2c04e88be85170024252828b013a28ea145c09d0012129429d80d521f2248c4e3850f079e23f47188e251501002604e828b061e00241668a3a80130a2c0048884861f0a2c004802f13a50a2e004809d05160acc145802f051b0b04505428b84060a2615a88be840700bc43a41719cda076204ecd2901a9025604d873a801300240b880d521f2264a004c0d521f205c446680d50012080c0b8878911a2157c3b786e90ed607341f284cd07ae37a4823834508522c94590828d195e2fdc07087750bbe31fc3568289051639440008735138e26944dd82b506220c4c1c7819d025e0ed2004c17101aa002487c88cc8013080c0b880d521f22344214855f0ede1b34374876d0e9a1bbc3b5870f0e121d9429d8937134a26ec1e5812d0fb6416c04e809507060e04004860d09f1080e06a84cd061e1a2478d8001085232bc2de84210ce61ce466287630cb105c610181710523143c3db4171840614ec0b8866a82f314ec3354171840614ec06a8429052205340bc817103ce033c24e845f004e01fc08b42919c4a1a24802857f0c92102c29484bb0776077c7778aa90f99080e148853b0a9e15743b58da3079e080c06781e9029a13ec85342918a760f3c47e8cc8851b0a44146478981aa1b04664466b91da38c450b428d819e0a343c445df99860a3c63f402591a2266c012893688e717b44c5446b8bda279a205c8ed129e009450842958c5a3cea0a7c54f071900261ab84f9033a19ac25a8de5029e1324067847308d6102c14a85df001113e61ab819d029a13e433c8f428fe71294253883a8f6f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x242a981711d8a181c4e081010a3638c4666817906da0dac64941798a7611ac37b41719a52270455b854f140a0e344ba40ad804a02b40b88179054f438c4554179854e05e401280ad02e20c6e2a98ae9127d0a9e29d8179004a02b40b888ab0c461534282855b0ed61d5449589b101ce3b240a984a10cf208a620f84de82f30094056885902e300242a981711a52181c080851b199a438c785417182e234a445f82c710e905c61dd8ec50c0e05c40bc8ec50a7608a42528cc10bda11cc0ff89d2845314ec4e381ff147505c61dd817102f3361431980e71d920a9c195837882e3002445040ad804a14ec00480ad11761534282855b0eda1bbc1da8b01109902b68718025001202b429d8a950a9a14142ad876d0dde27244b340ad804a14ec0048d2902e214142a6855b0eda1bbc28e80ad058e251a0b8c53b13822adc2a78b050eda1bbc28e8974815b1bbc2ef40258a7600241918025015a05e40b887d9112a1534282855b0ed61d540aa867d1b72228a0b8c3bd001202d40b881819d2e1e8c6e4828503b105c600488b302e2060429d854d0ab61c244d841718a7605c40fa854d04522234130c55b02aa1dac3aa832082f30c8c01280ad0a7600240bc87d9108e15342828ecd0ed61db4377874d113905e60bc83e3038e0024130825901c616f40f9426182f23a9c00482610aa61b1c56780cd21462de42e4829d01ca196c33181f3077a0dec183878309d9098613a817980123db40bc41f587c23f4412c83bd1f4e3d5c06c8003061a1b2c39b41818a76164c2528a9282f314ec49581718a76299c38d89aa815b0ef4004855307ae02b40e280d5117614140b887a320723a5c81d851b16de004c0c08a7703b23a9c137892e82e314ec69488bb0a0a15342ad876b1b460e640b88b37090505c6282854d0ab61dbc36681ff10aa19f41ab85d5228103561eb83bd0012154c05a8ec5208e0764080851b05f631b456c8249199502b600480d502e238dc00480d51a5205c429d88bb0a0a15342ad876f0d9a1ba43b5870f113e05540568acf0cf20d4c18d8179033d02b675380ac82b3428c5b240ad87ae056481d80ac82b30ef42e081591df6176a0bcc243228105c61f588ba81ab43e47b680d50a7614142a6855b098a05e44d28155001205fc3b786e902e20d5c62a84a5138d05c60bf8345033e01c47ae88e481ab43e40048d2904c22702012c3230a76002401280d503ea1534282855b0ede1ba40b88895111205541a588a282e305c47b6893e8453284c0ff899c83eb035445d81f502e302d41e08e971b9205c20faca670a76154c4d587c91c6103564138a94804b0c8c0fa8229004a035471b83eb90c2141429d8e31113d009611488cd1e56131429d854d0a0a156c3b686ef0ed6368c0128fb31c622d0c1bf80cf0bc2024c0e9895c8453002432c41f58646002442483eb03ea14142a9851b045107d629d85050a9a156c3b786e907720f5c82381f5016a0d140ec81290cd606740aa89a49093002419183eb119a00241f584c502f243e401245df94c6348c4bc40258a7614142a6855b0eda1bbc43584a5004905e629d850503fe05e21f5c8bb098a098487c89c0864714ec004855306460b642ef83eb05322f4c0e28b3510921f6442388571d9a3ecc3b6837f0dde416c4514849853209641f580031eae1b1a2efc3230012177c43f88af115614ec424892a915f0f7450e90bb05762a4a43fc5df001221fc54a489d870e228a446c9a903fe286a43fc53b0a0a15342ad876d0ed6259c3a686ef070e2a3a0b9c3bd169a096c1ee82d9038e3f6c10582090ba205cc5b28d2d03e51ce60ff89b08c1b0f7485d449387ba0ef416c81c5074a096c7ed836d2042124c43f857f00d638322efcf1b064714ec004860d0646177c42c854d0a0a156c3b5876d1b461d3439c889d11111ce639c80cf01c62d0c4d8485980122a522efc5df0f8e22ec067854d0a0a156c3b58da3168638dc43043238c1a00241918659104f14ec282854d0ab61db4377888c864718341dc8f6d0ad6099c77183231d9119667b688ba8c1b002432c860d10b2209c1ee8345208d216645083631491183632c860d10b214ec2a685050ab61db437783630ed61d3445748fd82e63a5a42cc34507ba373a306c00910b2183232cc0090cb223f44138a94913b227445148278a0a154c6c9851b104d24fe29d892b936207fc51148fd8012228447e8d29110a0aec45f48fd8a7614142a6855b0ede1ba405a8ec51e0e04a4335819d029a3a5c1c1899291433b1451a82bb156d1966004865910b22284466c53b0a9a14142ad876d0dde224c691884c911b223452748a18cb2141429d854d0ab61dac3b690f90e9a1bbc45088af92a2291c1c3c1c1096e416c3ed812d070d228629d854d0a0a156c3b6874d0dde348c4b0889d8cda405a446cd2312cd216645d90f91529196629d860d0cb21534282855b0ede1ba43b686ef157a07fc3358a0d0256252232cc53b0a9a14142ad876d0dde196442c84a51a5221ae49a8b3d1331216628280248cb314ec7d9837f03fe14ec2a685050ab61db4377894f167a416c507460d90b218342a789ab1a5219644df48598eda1bbc29d8975167a2972424c0b5078240e40ec838b026e0cf45a647f1878e0ffa389c2b112851bde3898a791c6226fa33ac1290cd511f60aa889c870f) (ReplayFast.packedGroup 6 0xb64185434b81be18cc5a743238a263fe2132c63f19b106064618901026223c209fc921027e248c36190f311c60ad46f688ec827f248c484850b1246242409f82bf11d905b6332839f0b4504fe4848f6d05aa20f206ac1c50782099a04ec40f1679023626f802501aa023404e88b115120b5413a8aa6811b137c1eb8553001203542ac8505011a027409f87a31d2e40ec28d8b6f1b92004c53b8f07158e09bc88c8f38827f154c00480d50ab2141404680250612038c3b786e914e611f4458409d8aa6002406a8559011a0094539809d0a0a04fc282852e81ab137c046802500120d2c06a8aa314e605b41f181811d2e1e8c795903b16de372453b8201864609920b6c1550a0a11ac09fc51f08d2367a06ac34b09be023401280090aa60354844850f0a3605b45398155187e05fc5b78dc90f463cac10080d7024604fa1a5c02500120e2c55184210612038c3bb87270ed61c3c1a58a88884300940468a72871743e41848009004a02340b685050f6505b6538850f1c6211920acc4690a3e38c209fc3e3038e0eec78383a504ca0a4c0ac409d82aa054c4cf408d811a108404e84df027e009416788b0811b02340128a88827f3a5c1c587a302da1f3409f80d6842b085443d408d813a10840e287a30776137c16c836d144e023447e90bd027d137e00485530a360094287867319a22a843368a50890715c4241409d804a26d404e802500122a8c8448fb307922a2204ec421013a12861ee836d208d083606390b702f9027621080250012137c04e8aa309420024012842109be2a8c235809d954613b45538d9f02a6147c282854d09f2083404e84ab144a157c764876b0cf21b4227cc537162222a2276c0e30ed6368c4da81ff1686033c5538a290f8e22a226fc025001234a4551846b0943367c3eb87e914a1120e30e8810884300944b580250842120c55382d11511120e24182750941120e1848009004a2a8c071876d0dde120a250c309001200942108aa308d7038c3b58da3136a2f145444421861200940048aa301c61db4250846b12d61d3437784df21f2108226fc31b044219a40948dbb154112861848009004a2a8c235836d076e00944da81ff1b0a28a2235c3090012009455180e30eda1bbc2358483967a2942235c02512d50ed63608625076911a61e6867d15bd119687c89b287d70fac376442193f63ebc458440f82560d8c84043f18086333a1f7c46f08d22fa21f5c7551b71070637681c10de10ed67d3877b07e10e6679983f5072a0cac15241c18e9e07041f7438d88ca1dfa1a9c20517a10c8615f82bd117d038e2a68f4e804b00941f280e321c6154c19083530d8e37b41534353864200941f280e307c6154c35c853b0012438c3ec854d04ea3a041ff83c70ff62bcc6fd904a864300941f280e30aa614ec00490e30fb2141471b83210d8e0adc188851b1ad90c8671b800921c61f64282854d0ab61db43a68275056e28bc2078a1085570b0c4c440e381c6009429d800905561534282855b0ed6368c5e283210586262a190c53b0a0a15342ad876b1b462f141f2855306421b1c6f68c5b13250c861e085050a9a156c3b58da3178a071415b8c4f13250aae01283e50012154c15586c71bda0d4a155c009004a038c155853b0a1e0da419086230fb20f942a983dd10261ae485d8687071a3ea45a4837d0bb23b742d3851b1a8e092467f438d8a762bac318854f13220ac44c342ab8fb23db41558353946a0afc55b42ab8fb202d428783e50a76154c1558321938238c453d42ab8c460f742c888130d721944343808f0e610a9e42f886283030f0405a818081eb0afc1588a0281c70c8401286d70a76002415380e312ea15343f88def129d038e1f28553054e0f8c35c86d70a76038c2a68ecd0eda1ddc377872716022cf4805835313a603d46f68af305561b1c19b87b686a71b5c29d87f081c70f942a982a70fb20d4c51a8ded0c661b1c071876286a70ac450242a78dae14ec15383530a9a14142ad876b1b462f1449b43539266153c65442a786a60f9429d855303160a9c766876d0b9a1bbc1ee8421160242ec574897a86a71b5c29d83c706a61c4c2a683fe86a7062c158898a81c72ec431280e310460cdc0f9434b878a1b7c7594321804a0024190835306950e1e4e38e3714750d4e29d854d0a0a156c3b6874d0dde1dac1f285530d8e37b41a9894f070e28ba1a9c53b078e0afc2dd897886971f6455b89751eda12941d6879d14690c8629d83530a9a14142ad876b0eee368c3938bc5064209d485d893707ba0eb480589a4864314ec2a685050ab61dac6d18bc50eee1c9c1c68e370642253c1a5895a864314ec2a685050ab61db43778b3d06420f1c508438d89f224da1a9c7d912ea0a9c7b68275146a28ac52e434b878e1ed2190c53b0a9a16ea153c9c1031625d2012c025094e00242a982a70a0a0c82153c0f9054d0c8628d8cbc84430ee40b9836d04410c6e1dc817306da3bc2153c0090fb105c6166898a815b01cc8394025804a0a9c01280ad00122a5428281710c1a0c6a0b8c53b1775009601281710642141400485531a52181c28d8ccd21f23c2a191c29b02b10c8600490f9117505c6056802502e2141400485531a52181c19089c708e6146c66643218a0a00242a981530a3630fc78d817e82e302b4012817082f3154c65041718a76)) (q (ReplayFast.packedGroup 6 0x6b44768993044e081c01787091036054c056829b110902b63b786e90159081e10388ec844f089c017881b1c361c242a687310252156c3b5876d1b461d344c98b55142e1cc41388669092509c66dd8a2e844f089c476415982a6143c0ac42278a1e264c2a787311c62156c50b876f0dd2089c2a9855902a6143c056c0ad1109089e0e28a27200a0a4c6ec41a1844e3f5a0bcc07302f206840d6c08d11d9068651188ed034206b44c941a1877e02dc81f81290522264c2a78369145e14e46ac8f9d0ede033c37481a0835b062c4a7417984e206b4017801902f106b614881ad0032188c741817909c633520d6c1ad011a1192138c553054e00bc355416384e209bc24541618a7a3ef4377876d1bf901ce0b0807302c628448348a2282c70584039816321f2288a0f8cf710d4d058e0398a1103e2058c03982748537157c255894d1d9a28ca13ac8ed011a0edc2a982750ab208fc103894f0a7a3b343b6876f0e9a1ba4517874f20ae161c334831b142d09d60178e53040f221451d89d3040e253a0f8c07302c2288a0d6c8e7004a28620b1cd2900e6058413a8a0c80e7438c039816103e2058c01782b9111222ec6d58e97098a221c0a6889102e7140c0b9416380e6058c14d81ad11210a6e0b1807302c234a444442418132025c4ec41f180e6224c039816103e223c469482c111e907c603981f104430b0453141f19a5207c403981610442206c28289511d9a3a5c3b7814d0dd202b2110c8f71b3a137a0f8c073112601cc0b081f111e2235469482b511e907c6110807303e2278c531820712b507c6110816100e60f8c69489d712a2143c7dd854d14923f1452381f108c10886039816102c620c4444823f09bd058e039816102c634a4527420789561612100c95b1f76278a0d6c163056a21920b1c2c105662782039c3e315aa01ca066c7a307c62da414d8d9916c901ce03983e31b9a08040b0807304ea22ac81287d90a06154c1de83e3038e1b1c35c80cd0c5a1e341cf81ad02c60dbc2b98eb0835b0f8c0e383bd0d720334316878d073e2de46f087a30ae63ac418581ad22362d8458f420180e60f8c6e686f680e7438c03941738baa081a039c3e30aa61e0c1db8275040200bc74b903b029a01cc15c88bb107220ec2ea820702e620ca103c67d06aa086c38b86a682e70db40b98221052a0c1428d84810b9e12fa039c073076e081c17b407387c640ec74b8275076e01cc1b68221052a0c1424085cf048101ce40d85051d2e00bc2a991190a3601cc5cb420787c6081c04642f7914a206c071876d0e9a0bdc110831b025219a47d588b885ef206c45280e30ed61d54282854d113e22e425b828d82aa19f426d420184ea1e0c146820110760ad44164201838e1e8c74b80eb05ee08040a68875109a227c28783b306ae3b7c45c42f7876e0b641b68a2705ee42e414d8b69102641aa146c275051908063d180eb07c640ec1db872b0e5e1df41b68200851b0acc14647838dee00bc13a85530d551dfe2848fba8efb0f54823472b9ca6225a230c3b3202a3b7a1c3c4ab070b3f2c7de4161a1c60e1a0adc0e515aa3ec41c8815b02c21f341c284610e551dee528802511ed1d4e072908a8e9f23b40968a2e8e131c2428287fe8e1323a427e88ea84030f8c81d8e971b92303c3d183bf229a080479146d185620afc50543878da2284436888850da21c2413a81e305aa0e1a398c539145d1b46368871b857a224a389c53d12b51c261f286f784ea0a9a378c5030fb11b7e27e8e588daf12ac253890c8da309d419046ab8d8e05e22fec539122d030605c85fd19e60302100c1c70d5608041d246bb9b5a1c5c87f42a596920a92332c3bb11f5004603e81af0021090e73881118b92044211bc237175234741218cf8849f3c042264185801e002c0c242378cca08dc1278bb48ccb34ec11a8bc88cc7304c601819117051966036817c8cab01fc03c80268c63384c6ad461d823a39222efc7831f610ce611383388817102c16882b7146d13560c385de833b133c26a819c8c2f020c0da45fb810604622fad09b0369178631385208b8703647e3430586da0b6418285db15a6170c3d445df8a0e2462244c457168212222d1cbe50ea6168a2ddc0e7215516061b4858087370e6c03e85ba8297374c0a58b7a8b9b020c5b642dd873e0b743be459386de164a1efc25907bd172607080268b8305ac88a45bd81ce43c21cdcad51f620e6c0ad81610db60c3473845bb9f6203940ad8161061a043a2d8c67d06aa055c6e98ddb0435168e1d890dc83ab07547a98be488172a5c15d8a1e84bb09747fd43df8f820f7c205459385b242d214ac3dd1c1a36dc14a86bc8ae31144757859f0fdd04d609a813d004d06ee0a681ba8a5f1fbc403425b84b639c228ec517214d142e1a8882089f312dc27f84ca89db1afc38c8f650c46397423ec43b0ca911de289844888d7052428985290a562e942b44421884223844834421857e23621ccc3d10d8218941cc831c8307024c23b413f827e34a4490813f1f4a248409f842108d611f456e88ca811f1afc1ee81830d7616c434186870c2e195c047829c88fb1afc31188031d06194c1ee85fb0bea23e43f789010f7a240a235c2b711d91086490813f1f4a108209bc3bf169604dc3e681de88cb234c164882e8843242447182b111d9103e2e886bc8717) (ReplayFast.packedGroup 6 0x5e405683cf0942006446d8621019e05340ab851f027625741db8f110afe3f5c2da8ef8853f0b9c042851b02f2006425f829e8a373f7435744bf899a1bc214fc2e7010a0dcc0bc80ad079e128446d8bdb0c42033c426814d027636cc58d84bf087a0a7a250c2e702f201cc05684a109b7262c15889b11d120212250c2e702f2006428184a105ce05e405683cf0a3614f400c808515c618843b6814d02ae1bbc5bf82b10252147c53683dd21760ad454d44a185ce05e40568019099a128426d860d0a39128617381790032133425080ad079e14f4310814d11b6033c28d854d010a147c09480a701262e8228fc3730c2d147615b82bb13e1146e17381790032153426680730a3644fc28e8fbb10c11476173817900e6262a28dc53d05ce05e400c84cd015a02141e7851b05b20dbc28e851f0de22b8c310876d029a1bbc5bf82b1025222ac1db87b08a3f2c747b1451d8a7a13342508bdb10e9146e1e7853d099a13a4378862102ae227a274c53d09c7140c5ed44db89b6281226fca9502ae29b226dc26113cd12fe0df81b509f61e1a0bcc1790109030e1b780c28943140c4fe4493894a3f4a23cc2cb12dd116e09a85aa85bb14244a042819f023b220bccf8d02f1025604a86091305097e7608ea10b8e11420bccb290c9d036639f8ace810b0b9c0128b2905ce00946f6847901b20b9c042802481230b9c0128b2901b20b9c012808d0122206c282802f0aa605e414c851b164d02461f08fd1077a02e40488d1504cd05e617380250aa6097c5744091877a096405c809102f20a0427382dd004d097e06c82e7166e009206cc0d905ce2ca401242238c4e1d8a0e7c3d904460d0a0acc54d0b761f6206cc493011a1e24249808d0bee056406c8dfd11a21dac6d18b551e3623fa06cc08d00122472053c53d1f72073a048c25f01b2116c053809085bb037c16e449385ce00946f682e7004a124c240810089270b9c01286330aa61f9c249851b1d9218cc3638f1b1f2e409c6838e2e89270b9c01285531b421b1a240c6330fcd00d63e7803488d3431c3b64465975e2eaa230cbb7208510c663d8a00884330740ca8ba28493092465f4305876614f40e842758fe61b5c41a41e192f20b344a3417984b20ef4365415985ce37bc012411b8a7a2322012c207003209d4012815900e6128446883cf06da0b641db84cd02021abc310814d1fae15fc7588e65023505660ac80250032081c03981e111a20f3c2fb84cd020205e20f0c02504ea006410380731efa23441e781e084c32d540ab8da30ed63cf46fe851f0aaa11a20f0c4cd02021abc0bcc62102ae23fa0acc0250032081c03988d102b2368c3b58b63122d05665aa8e731065009600c8275040e01cc0468505076e13340bc83cf02a607fc28f8adf0cf205641e880250afe1ea4371806b02fa00740e4873706da0b641db85370d5e386c0f0415982f207fc29c815914e905e669484cd0aa6146c28283b702f20db44e3830506d63daa0f0c1e11e46160c04541798a0a15340bc89bb04c2269213ac073003209d421088d1122e1ef430688fe884300641038073056e0a464d8898d03fd09d600c820700e609d41488c9d12110a46210829118b61abc0ff442185221f4439c42919b3a023213ac019040e01cc1488421079e2b6c6d1876b03fe2d8c4c682b11401009609483cf0a9a13340ff81530a3e36fc56f83450cf236dc4288e0c80330064694820700e6006407a84651d1209d42318025123909d64e08461086217a440d80b9079e09d446d80cf0229119610380f5156e0ad450244319efa1f6213ac553123103d600c8e8901ea09d400c820700120f3c2a784311fc6033c0f58da30ed63da42878916886300247be86af079e0ff646d80cf1fc509d600c820700e609d2178c4571daa1adc21884031db509d61eb802f00120fcc1db845704ea07142a48dd903ba0fb417882930d6d09d600483cf0d5e115c0178fe304ea033c5d284fb11b50e1e40b81bc8707271c430898b070e24da13ac5290a6209d207ac019040e01cc6948382803303d4103801907f91186046890a81ef188c74180f70ca61a042c644198a122802188c50913090c2e29e853912610a6e29c8ab082f314e44dd40f581ea2adc10380f5057e2a5207ac207053605e407a830b057e0c441c2c50915610c6e067814d0a390c462a789790a7a3e742ad80cf00371db4377801b15150c2e6528207079e259c29e862111b605340678fe30a3a002217bc50912dd0a9e29e853912dd0a6e039820718b626c207ac0f5054e0914576808d12360afc48140f5853603d44f682b515250a6e14d851709d10a9e576829b848a0022148cc35158109d622b8fe3085214d483d841884e326044968cd3070905e60bc87d8842b02e42fd4207815a28420d6c3110429030e16c83bf02763e3c0b385f4815b02b47448207035a01cc0618993144628d405682710a6e14f46d9894e84e30f2431081570c1a285a061c0ad00e6264c2a78a230792030c4a788dd06a22f5c50b40c38792153c242813b04e23e3c5768731014602bc3e689d302d201dc1d581b5068a030a138c02f0ff5089e6ce82a6840f142451741ad94760b445114179805e0a9a056ca1100e605e447680ad011a264c7be850f0a9e1cc42ad876d0dde38c44a78a2f142e416c1bf8fb30c421ee451a40ad9a52))) (q (q (ReplayFast.packedGroup 6 0x3f404a801b0a9e001c06783c903d6368c07d80ad029e224a07ec0fd019a025484a40fd812a006c06680ad0592074204ac007012a153c06783c903d6368c38f80e701fa17946d1876b0a9e05e60568f6913b503f61e482b10bca081a04ac01b019a02b404a80fd12fa132c4c240fd819a0ccc26582b1131d025607380068037001c06780ad003603f42a783c903d6368c38f809507560b243f1835d108903f6066801b124a0b2441f401b800e033c056801b0a9e0f240f58da30e3e17944ad40958bca24ea00dc007019a249407382b1124d001e06680ad000e006c04a853d040203f44c0886913d2275c2a784a702f103f606680070036025410080c9015a26c42a788ab012e3edc5e684a701fa2914040820f06a5080684580950a7a006c0668007015a08044c0886913ae27c42a784ab0aba1db437790cb13d5080604a801b000e08042a782711f763f8c3784271815a222426588a28403006c0668007135e215c2558270812b006c0038847127a0254064895f094e026c5ec4095a116033400d892d000e211c4b287d10d9e42ac4a4401b819a001c05682890a7a006c07d8201012a2a2c37787210eda0af4164898312fa25ec2538ce50aba25fc2a690e10fb10806144801b2116033416480fb1105006e144853d000e02b410082dd0586219400d86231fd237f445d42dd800e0a9e16182d110e50806144800704010a2616780071099080606680ad03a3214c265885a829f1bb486588b880ab0d7441b4007800e2a3c2848007151e001c0e8854f0fa2156c3b686ef015a053c02a8966829f422c0a741d1819a02b426d414f829e001c0668a8f0a121f4405684db03a22a344f582b5143507462a7855b0eda1bbc05681d1219629344eb82b5040d074649e851f12c9053e00380cd0b76074428489a912c22a344f5814f150507462dd80070fa2033405684930a9e156c3b686ef03a2258418289ea83a3001c3e880cd0b76124c2a7855b0eda1bbc0568055127a0b1c4b24055860a1552003c523000e015416185590996280202ad08b06120b0c16e80ad051224ea00dc3c91965001e291801b000e015423c81d105a227fc86586ed0dde368c3b68d9516c605348538a0283a3148c003805508f20f2416581d1153e0d7457f41d180aa132c23c405580aa0b444a240558612080414482cb05ed001e291801b054e14c400384cb13fe16ec15f89cc800f006c29182a70a6207440c38007059616ec1588a2c800f14f423183c90a9e03e486584fd0dda1bbc6d187210eda0ac41658d9503d633942ae8055095e1d0c36e86e1000d14c60e880ad0a62276c27e8fe313b914c60e880ad0a623f8c2818a528a6313f41658fe314b511e6056847883a30eb429e83c90a9e2374310855b068a05343b686ef1d1e074223cc2c305a22782153c523054e11e44a084fd1fc6250a23cc52308f21424153c2a704010cce15882068037033405684fb00360c24298857f0666153c2ad876d0dde15ca2bfc53112cd15ce18289eb0aab432c4eb430596020c1454181311489124e4968981134e124c4d7453180360c2427d85230a9e0f242ad87770e4e179427d83090a9e02b429885550ab302b44f145558ab61db43778b0114a114c6056895a8a4703342918531099626ea298c0cd126d148e056899a8037422c00d87d109f6033405684db0a9e156c3b686ef0a4614c48658a8e8a6302b45274523803624f44b285bb0a3f0ad44a444db925a0cce4ca84cb1351006e27d801b0666422c153c3c90a9e0a9c1ae88dc854f0a2429c82a705962502199c01b2116033427d833309b62b8c2658517136d136e3b686ef219626e416589848667033449a80cd0596249200dc4fb0666153c00d80ad058624ea199c0cd015a25f4165908b1331006e29e801a85130f242a783a918e1006e00d855a840302b43244179966615720b0cfe500e503360b090251d2e36ac0a68bfd019a08043ec81791bde153484488b9145e2a8453a84a705ae0f2c26d40cd82c22ff474b814d1b560f8c81281c7015a37bc03980cd0ce608043ec85230a3e0eec69483a5066613f42a68539051214c425385570ed61d5456882b30cfa279a298ca73154e19f4255853085130a2443a452380e605341f181c7015a148c1dd83a5066628a44428a17094e19f4298c66d1af9148e1f1851f8aa61ae433c8ad10eb21dbc5b1451b9ee23dfa100c15b02c3080428d816116162a3a0b0d0e3040222e43ec897102c2280228dcdef0402438c28d886d056221f228dc2c9057a2732100c2011bde01cc265d0cb0dde1db428485230995080610090e31616146c6f78939108d146e8718201161637bc49c851a8403438c056851f0a621f642a684fd16c61db437790cb040114c66f7807321c636ac3ec8b630ede1b344ae84bf8cda12fa28fd0e311762d8c3b686ef015a1ff4426451b90820ac442144db8a060d3433e8557206a0c6225fc34d21fd128616b834d0b450a7e0c28bf91be6032a0bccdef00e5030e49182c711c502b6173817900e602b426d82e702f20064042851b0a0612fc14f82e702f202b41e784a10032021431081570a3e030c53682b113cd147e4a382b112cd12fe14f82e702f2006426680ad0a3e1bc425f451f931a147615e8d0c897f0b9c0bc80ad053e2f6c38288aa853f0b9c0bc80190a060a7c17380850a36) (ReplayFast.packedGroup 6 0x7ac139899483d70adc10341d18106029429e81d10a9e0ccc1e7811903d6045a0ddc53d055e06ec310425d8c461644409825d0ca2176436a4333800e081405280830a7a046414680930162303417686ef0eda37f451a4311810643c40f5811883a3029400383111c32081487c828d001e0bb40e889ba8623438c18880a5099626e44c782bf13510cc61e380aa8623020c188862321c6270428b84291ff240b46c885708623020c05281190126438c0ea89ba83d7033c04981eb1d3a30320b2c165036d07662a783c903b10c1615d899884e7001c173805504e50bde15f8a6284e70adc4d840a5800e044405241d986ba4522052c00703b2020c08c80b90612131405880a5051a0bb4144839b21e2033c139892d1292258c1e7840484e7033c49b82731f390bc61b787d28513096431380e71f520f647cb41d9800e0a241dc81d912f20a2400383b905e207663af80b503b2049c0878133040a1722178c2bb129e001c1448e19166d0bb625d8af085130a240038111816a0f040ec813317fe1d7c10281108513259c4bc8289057e253a146c5fb04060c32136c2d906de16ac13642899eda001a13ac507051909c613a813e84bf150482b425b8aea14ba07ac4cd01e9093e2bd8482846717dc09f4091830e0242012c2e7004900661738018840b029412d408d830e02320bcc39f066101561ef80728037098444f40078036280412f801b1416142402a80070cda153c7b48cb10edd001e00d8007015a0b4c43240078036282c0bc820500aa153c00d8509000e3df433689fb094a146c3544205803615620bcc055003615640bc83b1083208120bcc01b128d03361198d8480ab05e400dc0071a52015455882cd003622e402ac25f015a19cc17680550a2e2fd41444055849e02b43398007019a0eec02a82f111f609c2178c2cd05db02b433980cd0036001c4498e69117e38fc178851705da181c7858d8285db0eec2a481dd02520bb2178c01b015a224c1278007019a1f64121816b880e227a066c0cd0a9e05ac17884cb03c205aa178c0ad0efe256a0b5c0ad0036224c265884c819b006c06680ad13360ebc49b8f3f02d50a261668a6284bf34a400342058a7204c4157416b8a7204c415783828037001c1448ec5000e006c27d80cd015a05ac04190f10232033c04982dd06e2097c73f82050d5e25544cb8a3f0a9e0f34711843085d30e1c0df4205840a2e3411d8c6285bb020c1c390108513006c163838484670e54119416b8a12006e0038d29015a001c00d82e90ce605ac33282f70cda145c1028d1682d7006c00382dd0036033400380ad05d205ac35788250eda0bc414482f7858e2ac2178c6ef12ba432c53a42898cda1c2c07e416b938e26ec14489a506e205ac2e642898cda0a22174cd2900a90b761b88b4507261c1a12fc06704bd0abe2a784690ab50a2607e870d1c5508ce0738f308037001c6948007015a006c119824f0ce619941638270850708146904271956e2ac4336824306c2081454083711a05093e06682c7138d08ce0568055858e298a00dc0ad0d5e033402a83af03a6153c00d897112ea033400380ad00aa074c339824312ba0dc44bc866d015a0d8410285d51a063c546a741d39376132c49b41d1938212844d240558d5e266c2a7895b0766006e2ad876d0dde074c04985fa800f01544f98055000e0b144554007800e0154652400780aa02b43398d9319a2145c2a98055015a364c003867319de1b1c127801b019a074411989b0849f015400d8a8884672a545478503149e020c29d85530cda12dc311824314da0f7435c8679046604a409c8dbb0e961d343aa879709ae1a8420f85d3049e1942119c0830466059c0da832b0bc20abc51142438cda0d3435d42338a06154c0ed81d907220d8430c86b9083e19e4352875b22710806070842d093907462a6854f135503f61d7820501f901560e882c3003602b402a85590a760f242a78419015a3a046384055871e27644fa853900a907461618179819a262a0a7c351148501561e4854f00a902ae2a6850318e1006e0a789f30036001c2a481c5019a02ac11981d1029e006c0bc87d88157001c1008549038a115c3d084b90e02145c21485890d6602ac400420183a2006c3ec8b63029e080454682830f7508065b188a283a3006c0038549038a03340e8820104671e84311901309723bfc178420183a21dac3aa8da3029e006c0038549038a1f642a682010f42422c3118ed5096a033c20f81eb0786400433c828309ad08060a780cd136107460e882010ede1b343b58da3029e033405682cd149a103454687711d9243843368679046629aa100c1d1029e0334056876b1b461dbc3668283059a29342068a8d1d9219b433c83610d49074600d814f115505e64c68dfc829f053c00d80cd03a209c4144854f079208041fd81788403153c1e482010e3e368c121428984e226145b187d906221eec31d898884e31dac6d1898b0a9e0f24121c1eb019e0b548458a0a82f3153c0b7817884030f242f280ad05aa27820e8c14f00360334427886d0a9e0f240e891371ab107460568cb310c9053e164814f00360744734854f1a1a156a0e8c3c9015a1ddc39384e0829f006c066866081fb0d24174401b800e2b0c1ca8f9f0266441c05b8e711002090a003c01b000e02b4527809589962a3a00dc967000f)) (q (ReplayFast.packedGroup 6 0xbc3ec850311560b9c5ed89b107c602546d58273052e29b204ac009012a259a028c30500a2029c004800701e7242447182c91079014600388d1001224240b7854f0e4a1d947b48916801301440b0800900a238dc0048051005e038e1dc8ec90c6603cc33d856b02f2099a004c00901c602b46948a63059a278a071c0ad1125030e6e18000801300246f7805080130024061805101e60232061c0c30fb2038c0b584ab001201440b8898b1c8e1db438590e1134a0bac4dd41718956014428783631c8e1dac3b78da30d9a1f7c0b88ec90cf23d1453a4171a1c20142061c0e302d612ac00485050abe1dbc37480c302e200241b1808d0a924104335416b80120234028816b0359038e00480511a5222fc07187d9138e153c76490e10cf2137454040e39a52074c14d80e283a734a44e381530a0a1dbc3748b988187002469480c3020212ac0b940c38012023402880c3035b12043ec40c380120234028854d19f614142af876b1b461d5449b81531686033c764863308ae19e411484a28013030c00481ad1a5220f41698922835b31dc02840c3800e34a406140099a5206b418481d3001209c43ec854d0aba1db4377883d1192162c48741d3861234a4003881b1bfa1dbc36681d3000e206c02885d50a060d8414041d38612206c6fe876d117e25e4377858b154d06b602880f303a623440e981ad0a9e20f4464881f11c5074e028800701e709641dc8e611d9218cc079867b03f62a142fc86110bfe1f5207ac0ad000e2354159883080a303d40c3802500a2074c0398207011a3df4389899b03fe0f3c28783fd14b9074e07a8051030e00940e9808d1efa061c0a2867312e204bc82a41d3811a3df487c845f03a5014607a808d00a208fc0f880731a52097440d81e11a461bbc3b68b6b09962ac212ec0f5011a014411f8073046733ec0a7897083e3014403980f5011a08fc1a8884c82d7053c45c405180a2081c07a8187004a34a453188930ec2266a028c05101ea34a401787d919f6141404681f102d612ac2af876b0ede368c37481bb19f639cc4a783630cea386a0b5c979147605ac4e341f1805e1f6467d8861110a21340b5c3cf1c360d8c094912080a3014407a8d2902d607c425580f5011a15240e28e470eda1d3411987a1096a2d1c5174233895603d4723876d0e9a1dac6d1808d0a92071473987a1096a2d1c4dd41f181ea02340288549038a21842a787a1096a07c40a088b883e31db43a68b47117105ae51d89c7117e0f3c068850f0536236a028c0f51a5205ac0b984ab0a1e391c3b483830ed601444a7417390c2117c426416b81ea34a4080ca0b12f2271c45f854f0f7d03d60b590f902e605ac03983331a5200bc3ec854d03e2367413882330202155c3b786cd01ea248a0f8c17302d6044c03941ad9a52248a0b9cd2902d601cc00c8dab16161f640b98a3b110a12ac50b85031e7a17541b0867d03e105ce0b58d29003206b415c8e97029a2c2c00c87d91b5605cc44f41ad857222fa0b5c16b11da06b4156816b1a52248c18d88d0835b05ac01282ae82d70ccc6948019005e1f642a6825d1b3a42240b58207035a28bc27e855714761dbc3368cb082d73674694816b0576271c1c48aa682d7006401787d910c209840b5425d80320ccc01787d91a520d2410388851476253c255853d04ba28ba1a4c333003200bc3ec82bb06910d4626588b8869300646948979138e13a445f4333800e0ccc694892311c60b3487c883c8667001c694830506920ccc4764349800e2342199c2ad000e248c18dc83d0bfa1b3a182c007015a0abe08988f6855b3df4052429182f20ab2145cdb113d109ce0e383c120762ffc6248bc684db017c0be425d8a9a1b7c86541eb869220a20edce7f1e2e076a0f3ca6d151e0a2c48441d1830222dc0bbc12b025e25820b0c5bb0149046e08d817702c20244052899b03a2256c7628a4f1de616041d3847483a3054c04885050a7a062c71881ff03ce293c5218207019e0ed20b0c0a502c205de05285bb023605dc76280a5045a07441488a2283a3046c0bb80a5045a1fa40ddc14f137505de08d817719f624dc3f48d2912cd05de3a980a4829f15340a085390cda3b4c80b411b9a52006408d808511ed046e00c890902360ea4052801911a220640ec411b814e3cac0bb801911da242400c811b0661029e11680a580320234004891d011a00644878019010a023447b80a70149044e46484cb122d029600c808d046602942a789230a0612942ab876f0d9a03d6354866d122d029e6948019011a242400c8009011a247400c8085011a23dc00c808d046602941e483a90155029600c90e3011a234202ac9bb16c6270200cc5bd000e074402a8205003238641eb828d1b9a003c0f582ed14b90066052853d00aa053c00c8dfd0eda1bbc0e88207079e140c31088db019e098407a8007077a153c04185530226024c54580a7025206ec363826d09bd06ee12e8a6c829f01540e88207079e029429e8273029e2924523850911b60c6c310414f84e60f3c0a78083014a19c41a281bb0a120afc52b41bb875a0f3c0dd82bf0a2e296a139c3cf029e0294041853d0a0637f446d876d019e1bbc089809315160aec526414f814a001c041825d149e053c33841eb84c2290a02ac1d1040e001c02a81eb098a0f5c6e6830483d70744103800700aa) (ReplayFast.packedGroup 6 0x1f6403d848f015103be00380090fb219cc70984c71482326a076c6930001038e00386730c6102a60548007043902a600388a710e20ac4440407b8036049c00487d9078201ec12c83d3080e106c44c80a902d203bc219407b80363ca400380ef01c619cc70980090fb21a2400d83d704ae049c1e081c500f62f1c00e82ec80f703b403d87ea81df002428b87d881c7006c00487d907ae101c28b873d01c63a12076c42f00f6113a074c0071d35038e1e085290976163c20d401b803603662a380091e821f62056c3211109006e00d80090fb232e4574401b804a025415e8019800e28e2004c01b1bde001c0048fa11fd600247d080190b2602b200cc00700123e841df801b04b203a400c8feb015b02b406c40a5953627cc2f68a88801302947948008814b006c0048fa501c603b400484cd0036029416482d51415038e0048a9b01da006c07182cd13e503b607682a7115503b6004801b01c71334052c1c507820bfc5ff8267002e0292004c00700122982055c00714c100260048ec50156006c00484cd038a2dc400383bb11f6282430387231c2619cc14140ab8036002426680e901c50026003801b001203a454c8ff5117900260128009000e42ca004c007001229fc7af89c48013006c0048ae88037006c05580ed1f422842076c0ed0156006c7d08033044103b60558fa10036224a055c007015603d444040ab803602ac1f180ef1b9a34a430d80ec81df02ac3d18e9701de175c7f640ef800e02ac00d888f0c360acc4ef40ab8156001c07740f5800e3faa077cfeb01b3001c45a40d5800e2952055c0ad01aa006c055840701b103b600389df111e0b3452f40ab838a02ac1df813b05b217141b78f230b06022c7c740d9800e27bc15988a681ab006c056800707ba03540558407149503561e0813b05b20dbc59f40ab800e02aa056c0071fd621743de889a81570af444740a7800e2d6a04ac007153102161c88c048037006c05387e1012a021451182d515ba28ea053c00714720256042801b012a0af474b87a30de61f8415989f2812b006c0038dab1d2e29fc0a683cb05ae0d3433e8319155e1c3c3ca84be810b221401280330642006c01287e11155009600388bc803700940038a390036009601980848037001c012801a810b021400d888501230b5451d40858642006a012c2bd1179006e012801b080e0212012c007004a2a647c18226810b001c79489c514722abc53f80d1029501ce0038a06804b00946948051800e00cc54c4025800e00945478f29155d0096012805100e63ca40038a7f04862712039c3711e52001c1738aa5157212a43398e1306c2350a028c00713422a62017c00701dd0096455801b800e3ca445e4019838a219a004c3c1038a03b4313825907b2383c6ea822505c2163413e4007804a014400380ad010a0ef400c802f00121fdc0394009800e0094594800900a2081c15e8007015a021400c881b0122006c430400980a2081c00380ad0012021400c80948123001c3068024800f0244003805100e642b43bd409180a2001c048807280ab23bc27a400781b20094003811b0032014447b8a5d06d20152003c05113360364053800700a2224c07d80ab0592278a055c02500a21dec0fe895a814f0144103871b000e0144004899511e202ac2a78da30ed60504523400780a2036400380a71335001e06a8007004a00bc62940d980a2002452740d580a2081c003881b01aa0af4028889281ab01440048889131a138c4ca40ab80a200244448e73132902962f780a4814f224c07d895a804b0094004864e814b3b243198290812338dc003402580a2081c04880a50032009417b40a580a2081c190809180a2081c03980090aa6024400c8025132a23c428780a503fe38c452484c71479029602880090a72291a048c051040e01cc00480a5012229344ca876111110296028820700e6002407a80959036263445584e313610236090814680ab02340c380d480a30154028836301b101560288095011a015411690ad014a01443ec814f145e0af445c4055814a0144046805502b2029c0dd89c0814f0ea43f483c9103a0ffa02ac0a500a2023404a8549038a029c1e385e50e421c943a687650f42015425a87e9168e2ab2053ca350fd2264a052c00900a2029405389b1012a17cc04640a780a2061c0048553098e079a052c05100122a540a78a8e812b01440528095014e02ac1ad80d9811a061c17380d58012154c2638377193e18ec36340ab92ea062c87189c0814b01440c380090aa60b9c28780a70fb202941f18e971f8a05d427586b8814b029c3ec881b00a20294046817305aa18ec08040a784660142052c051011a002445589670ed233ec25587d90c762a6a028c051014e02944768f6d00a2029c05288ed04b20f8400489090752154c41e82d5124618947ab8dd51f4e086406781d911a203647fb8679062e23fc19b822e814b01440538009121202ac0528d9d022502ae1d4881b0bfa0cc2053c0ab1c6e02ac30d86af003200bc3ec80a707520cc44a784cb145d02ae05383a9003200bc3ec80d5015605ac6ce81611b3d05ae1d4830b02c33e440ec40ab805e1f641d480ab07920b3c43040d581aa14e428e8a2e81ab0ea405583310792264a053c009014e288c1f08019005e02540e280d507823b2431981791ba9029e004898d0032)))) (q (q (q (ReplayFast.packedGroup 6 0x3aa0a0c0c310420adc0a0410581ca062c0e981b10796055c2a8867d04361c5437e81ed019e43c2068c28900e73db40688ed7043238640398f5b092103460828183010603420c1c25901ce197c15183d906e903461a280750736041411282191c3208a4039821521e2089c0678491214618041178183035a03447b08a62845f212c43c863f0c8a361a114c225020a01d470c807316f20fa435e8227842a43c41468499001e11346268e5b03fe08da112c105044a16742d081ff0fd5089608280750bb61e6475a842b1cba2c44093849100e504161b98f6d043101d604182050232045c05880e105da009a029c393205500460d48010805716845988075190e33f40158b9d19c200c402940758476111c5ce40538be218d4569402b8876111c65a8b9d005608ec643402b80a6091c1288c731932028430a8e9917be305c622802b020a06241a0807500021b4c76b8d070dba0a1c7218bfa84431e6c2b2421d830e07348734007800e25b210cc007081504fe003813e840f001c4674201800e19fa0ffc0071c2507f60038a4083f7001c7f841f7800e14920f9c0070e5107c600388de83cf001c4e741e1800e2ae20efc0070965076600384b083ab001c50a41d3800e29a20e7c00714fd070600389128377001c55741b1800e2a420d6c0071565069e0038ab48317001c4d64183800e270a0bcc007120905d600388f282e7001c5254171800e247a0b7c007118905ae003892082c3001c4f7414f800e255a0a0c007129503ae0038a3081cb001c50f40d1800e29f2061c007138902a606180a8818f108464f40bd9746062460e40bb8112043487240a59446002416088aa80ab151c6d9807a805b1a2402a40158d0a18ba006c5131cc5002605e802d12122a5454790e31362054c0688a89001200344b38e651cde2c240728c3c801b001c0048129005a242454a80bb15322a3c87189b101a22a2429f8153096e13ec00a80f90a8e3d4400680a50c0e102441584c90ea21d0407583bf026e077c063818281d7364c0d38c608013001c0168909152a2a6454790e313620344544801501f203ac4b380091ea2003409d80a50c0e396c5278d93025e30ba075c12d18222be407240d1952a438c4d8802d121202ec54780d102522a5487189b1005a24240a980bb151e13ec0a089670a8203aa0a0c0071532151401681c5016e091424440d182a613ec7cf89670a8204b407540bb81a202ea075c01706fe0dac76f40e5825a150428084b70aa2070c0e083ef0fb503460038a95005a24240a981e31532053c2a38a8f12ce14040968c13187e399473740bba1c626c2016c083151e00b408b4051892a2d241544015800e2a6400a8add1361005600a80bd152a14ac7bb8a23151e01444b383cf0282242409680ba817b001c2358a9881772a3c29b80178aa2054c2808bcb0df61a446df4015800e1c6454c400d800e2a642a3814f000e2a64455854702922a5400689b10a3224240a98015002e01e458c813706d6364c339837d18ad00560038a8f001a26c42a88a99038604ec7cf8a4f1b2619cc544812f18522c0c00a8c22802f001c54c88ab0a8e052428c80bb1552091400b800715323d4401980a50c0e2cba00bc0071532151c1228a89018e2a3c29f83bf0a32002400b877902922a5425b800d136224240a985511ea2070c0e286c90eae02f40328116818f115410040bd896e3d9c13a867914da073c1ee85c505261af205dc007025200344d88a951212054c5478551153222ac0e18547026e39bc6c9867318be31645898119016e2a2400ac53f07190026007800b001222ac3e6807f0231002600689b1002a2a5407c800912121b8c05d8a23036203445f940bb800e2a6400a8a95001a26c454780f9001224243de8a6d07ba1b8c40180bb02a6003c2a381c516ae366c06340bb800e005454a800d13622a6454780f9001224243de8a6d07ba054c37180bb017a200c063ca891536029430384a918b900560038a990a8e15940038513153100360038a991dca151c0b0816b001a039400a81dd07220f0456a80c70c2500560038a9901ca0f6c0b08be1002a007479b869e81cb151c6af8dcb1e2603ac1c887e4801b001c5478161152a2a642a3800d00161e2c6c9867302de357c6e580e5007a066c455416f800e2a642a3800d00161e2c52780af00860024456890882d72ff422b854717d620140f981f71cf601b43c881dc82c3001c54c85470aca1e8c1f18e970ff213ac0acc4970d7900b60038a990232024c07280e71362288c0ac802d0a3214a41748007153226844b38a4f06ea07542e08a9482b3001c54c851905d20dbc53685b108d62a520a7c0070aca2a620a5c59b1d950506003811b153104ee2a38b4a824f0254060c2c30181044e00389768203438c06082cb0182040409381131f4a13e41588a2e824f25e408dc6bf0fe90406531899b14b21ef45628a4281f7134c3e1800081830b440608007156e13b455a40c1800e03ec0808ab912ee282406089c507be0adc51c40c1800e15441e480c1154a150c188410181f60404276811389f22ac2080c4ed12f103ee168800714c213b4531408580121f647e180851f8103be0038a0881b31ab413187ee80f7036403d40ed81da172c34d8d4f0d2e3632076c6690ece1a6c6c0869d1aa102a666880ed19b501ee07783750012) (ReplayFast.packedGroup 6 0x109471e81d883233db4012417b99322e740c78c44824f0f3c09341739722324c0c88c3681f71164045848c815310a423b40818aa2054c6d18755168613640678afa802306cc1198c1b036608cc7b28233035206cc120808301f600440d481b30fb202040008e9701520dbc33e899d05a2268a040c1a91d2e020c0408011046606a40d981af02ba15a40de86ad047e127c2f788d681f7004411981a90366020c21f81bd09e61f6407d90271d6e0dbc6d589bd19a205ec62340118466046c0418011117e0b44112401180220b4c54d4011868a06cc11980110106090c3ec82451cc60f242b2853702e62ee2122c2cf1cc6257c4b284a9197a13fc4b04243846606a40d98241979e159211fcebb19ea0dd2008c23300aa06bc2a381dd0726372c0d980a3037a0042119c0f5010600920d0c0fd01dd06061b681a082af14540ab417782ee0602018c0310be104ce0c3860281bb04cc06e414b8c8e052a114c5c71e05089e2c1825a844b0024455422385860adc0f340fb81f619ba03ec07d138d05be3cd8148813705bc04d421b859e0b4c15c8a20842b0c34570420f8c8618fc6a9419789ee083c0c681971711083e6128c0703222e12080c101151907ae0f586450c7908064d78a9306fe44820fac021154e07d40fdccc10c8a335a0fac641194e32fc0f8c64308da2a9a0f5c265197d0796751811683a744ac2ef8d0882ef061c0bb41c1888a107405b811882f30dac1b3835511f1035606a81d302f1062e1f5905a824f04ac09341758c82337a0b9c2d501322a9a04dc8450136254a0b7c2411115053e0c5813e81ab0d941af8172800f001c0b7817502620702003c00701aa053a0bdc4d1196d006e7a8801a80d719146c5401583ca0ca403581eb02f60054750417b80d63a9c3ae812502f507ae0d48e9921d607966ef8e9908a20ca40d48f4902fe438c86140fd801e009407e86c105a607820d0c2d907a2068207ec0fd03a3003c01240fd898a0802066c0cd14c5001603481350b5d000e001800481ef078407b8d29059e025207bc0f702d6009407e819f801e03bc161809481fb03dc0b58025033e07840f880fd0cf238ca07ec0ab039e003c07781d10e221c2c07e41d183a2073a07ec1ff01f907460f581d0833f07c480e40f781ee075406140f783c234a40cf81e1014e37b400481cf00320ac407781bb0f7a03dc0d3419f833e029a0e8c2230031067e0e781d1001207840fa8019033e0ac4077419f8012073c0fa801902a20d3c1e2819f1b4a0f9c0d3871f1b46188c0f28fad019e187c804419f839e07d40a8834f078a0e041d68113016a06ec28681fb0e2a1bf437581e5033e033c3ba41fb839e07ec18a41f5841e0ea41d580ab03ea03ba107c151069e0f141f3871f17621c3c33c8d110bc107f61f0862b054901de1b18a62802301dc00841f98cda25c201ac3f9006905c62ea83610d4503363368ab0817f14642fd808305ba045a01ac0cd07ea0e640668ec91e8e1a2478d832b224e07e460f8035088e05c426a80be819b3b2435680cd06561482066cec90d5a0332054c673015107e62308f150aed00fe1078e7f007e04620f8c6c303a31b040f0417183e20b1c0b8409781360a2c04b895e82ef07440bb89508223298c095811083db39742b340d5825a03520f4c2b30031026e04c809b128d075687180a682db0ef413f816d04f5074e1ac8174837f37ec15086bc837b14a42b241b5877a0e2a0d8c3dd081d06b66218b9b031230520c5c663031606240cb8c3e83172e5c0c68b868203040455541838a56159a0b0c0c11b250576295856482af3e6c7a0414192ca04044b9412786c64482082c3ad1de504060f0812701f2040408280b1118d041609c8101075a04140a08ef3122905060968922820b160449141018272061c0938105099a04042a885190106159429b850b028205340de836f150105061d683c90f5607a41a286f9162a06fa09cd0e3138d049e07c81cd016204160f08923134225e2058c1e1020a22fc4bc8f510a8e02c40ee81290b020aaa058c3bf14c6271c0588ab08223298c097896e820b438c45f40eb877e3c4c09d87a3102e3a5a072c2d1058e0582071c0e302c20afc0f340e3856a0b2c07240dd902a151c565813901b9037e1d68ede816314041ad812f1b81021e2a28f7880fb11cc4da4075928a0c3c4b4406782a605544d1400b80ea07241cb81c707a6019c39d80df0e6600a41f68043027e01f483f836d0652002a03ecaf7157e0624583406780e6019c02e8abf04762c5a005cb7700fa002c1d0407380520e841d18397010e17ac0394075872e0f4c1f680e706e607240e5880100ea009c033807d96ee434c5724075810e17ac1d18397001600a41d0807390de09f42434053a1f21f84053404f992e2e6c0ca8c14805705ac1b48094800b0ef41d28737000a02c4029400f80ea01f40888127077a04440418073042a081407c90f104060a342fd80e7026a000c00782db05d2152c0da830706063ac4092815d1cb609e47518f5d089a07e45d6804f0c4618d40ec87430f0a00ac00085b70ada183c14785dd1909013e09a83bd088242a402785db181e15f4183404f8162013a03ec0730b9a08140b4807d01620462068c6c703fa038a03ac91100e701cc69480d1022201d4093836f068a0e6c08280eb056e0752075c141056e)) (q (ReplayFast.packedGroup 6 0x774075824303ba028c11f816308a606bc0d181571d9e058c3b940a383ba03ac0b180fd0486028c0b1824100223b3c07440a3848200440b181b903ba03ac05180fd048603b422442438c9a02ba076c4ef01d909060b190eb048216940b180fd037a10dc3268eb509e109060b18ff8847f012c70142338bf6022408b400797ce001a043c087000d017602e8006806700cc00341ff83fe001a054c0a9000d012602480068237046c003422d8482001a115c233000d015602a8006801b003400342299dea001a113cc39000d088672f8006803f007c00342199d8e001a05fc0bf000d07b60f6800682af055c003416f82de001a0c1c183000d06f60de8006842b0884003415d82ba001a09dc13b000d082e60d800684130c8c003420788d6001a102c3f9000d05260a4800683fb38ec00341f599e2001a0f9d0f3000d07a6797800683c33e8400341dd9e82001a0eacf89000d07467b28006839f3cd400341c19ea2001a0dbcdaf000d069e6e5800683431e3c003419f9dca001a0c8ce1d000d05b6700800682c71454003415b8a26001a099c519000d049e35f800682271b14003410f8d86001a07ec569000d03de2b2800681eb158c00340ef8a8e001a075c545000d03960dc8011036d01ae0358b751ae90386731800681bb12f431440d5888610f400385451bfe043473d40d1800e04642238e6281872ce400340b5800e010c40b811d0f2605242a38e26815b122c0fa408d811a14d2042cf59000d01462b38006804b3e140034023992630dc2688c8e8033001c1e08f58801f3ca4003c00701ea009407780350032008c15d81e0800f001c0078187004601441bb80d080a303741eb8dcf000e003c0c38378800f03bc02880dd000e0f5c0568f1b12223e1c05380ad001e061c0ea80f5004a3c6c74380b5010a037401180c302da004c6fa805f021d030e06e8d1503aa008c1eb80ad1e362444007818702fe3a1c1f983bd04160bf417782271fb60a743f7862d092102b607a80251e36008c0f0800f039e02b43228c3c816b0144011821901ba244406e90fb01ea009405a80dd01860f5c0288f5d0172345404280070d5a04540708003073e11fc105820902c609dc17e86670c51030e003802303d6078205ac0f5004a037405c8d1500a20ef4003802303c20b941b682d907a23f6c14a86ad0ba217fc11740ad800e3102042c0dd01ea0814012405181ba03d40c8400f827e014407e80dc800f03d401280070b8e003c793834b1d41003e00385c7001e03d40128035040608aa007c00f0046021405680d50d8e327a056c085000e171c01185db0af20392042c0eb010a008c00385c704523c245a980e4810b0df4007c0f5004a02140078035033d003e00780190046078415a81a0810b03d401280071012433408b4051801e030c6f6400f810a0142003c023000e168407783d72065001e06e80b5015a003c05680dd016a03f478d8006815b037407780fd077202b401181d501ea00941eb90fb1b9e111c1bc843f00fe01e410a80f70976331c27984f11bea3adc2d740f783aa04fc103817f09aa30fa077c0dd01ea00947b680eb8046086205ac02301ea00941e080b51b3a2b6206ec02303c20b1c07740c380461b1a028c02300a102be17c8f08815b008c0f080ad171e08c45c685a10f322e7431f8b94815b008c0f082470476318c2d08799190e18fc63f406180c21e9a055cba7047633da053c47f0b662d82042c0f503a101060208084814716947274091815a0af4048409584d608fa042c047023101ee16f83388093146409f402b823202bc08b81b7159601a40e040238046075431a80f700f6029c02483e5001e1d24015407b814e008c0ea81fd0093069c061863501ee02540f99031006a449c76280ab003204fc0938112804718d480980f68037006c1168053004607a401240238036014c1168049181201ea00dc05301d604cc00d8547010a03746e581dd015e028c36d8022826703ac07a815b004903ae0ea804981d6090c871813f00a619cc1be81330091090e02981e8847f00844fd408f8c72330a02ec2d91eda0ef41ee8d15023204542e28fdb00ba023c10582090362174419e82950c520bf425e8e4a811f0ef408a808f1eda08fc56c82e308fd08fe2a2821b1cc5085e58682171d461132111c4990899070622584510b3e0702019c0331e52151c588800905962812019c033156d07fe2a3813683f307e44ad407580ea251c2f6896a825725c409581bb94b204b44ad416b84d621d2071c5291cae13c2028c0e303c100ae15b8018801f00ac0538095098e03041ee86b90d0e1a0c00780e50c46088c1b782d901ce15bc7d485c300a20e5422d402b805605ac0538f6d01ca06ec0f981fd858603ba0ddc24f063a327c341832b03fa322c118823d222231e2072c0e503c105ae04a8019022605ac1e38dbd0375073e87180c302a2073a003c00703fe05143398c188467151408b811900ca02cc22b81c9220501ae321806a843737fc22181188217042c3218030835316e431f81a883d337bc16782b91445079e06482591ffd07666e28c9b0d2e3342074c0011f921a5c34a8cca805f00bc56e80e91bde086a074cdef01d20b4c15c82c513a103a6879802f9bde076407e81e701d200ba0f3c6351b5603da0eccdef03d237bc15c81e683670b3c1698a8c8353) (ReplayFast.packedGroup 6 0x11e0758043087603da021ced5012a011c04385110085011e070844101c2110c02087c4808739ec0758dff0b2e1132014c1c9005202cc03940418082010c2da806f1c0e3b22021c043008210ec070404380860934020843d01c1010e02087ed0021010673d82a11da900b60158a4f016e0b54531402b801e035c0a288f7006a043c60e400b8176009c0898089018a418c0238ee30472007c17c800b0cf5009e0e783b7077227dc60e805101de035c01a813e8017002c12c83b9063e341200fc14b0445004604380a102d900262d08030800b04cc04181170bf600242288453064a067c11981bd01ae03dc0758ebd1cb60014008802d1676058411b40118266035c07b80eb000a0dd405f4005826617ec0418117001211442298325033e08cc0658e5b1d7a034c00240098266020c11981170bf600240728043002204d403480e1068d004609980090022020c01580d7004d0046099815d037a2e9407e40098266020c11981170bf6035c40b8065011e05940ee800d0146057c00f801102d214dc1868041001219cc05f83450bf6024c03a89bd101e07e203ac0bf068a17ec049811b00fa203c03a8ce280fb04cc08d89bb00fa360c6b084c3185d023e09980fd02ba046c0478e111d7e1652047c133017e03641b781e10bf6020c08b8817023603dc075808f015e061414f85af068e16843ee40d98266020c05f80150bf6035c1ba90d502ce05843f540d78266082a03bc575215d00ce01987d8804701dc11687d90a0203dc07780e102e6061c33b8c371922008c01e89cb043e054c0aa80d717aa00744dd846f11fa29ba03bc22d00ee14047d889bb02a630da03bc0fd0cee05cc06c8001192203e4070850d00ee3f240ec8aab1d7e1d1410740d981fa05cc33b8c3701f60364280815303a626ea07dcc9101f210fc647805903521ab464c40d99922325432280b70a1a2aaa03bc63500023f240ec84450c9a0c046468c9700ee319206bc17308723232066c43f03410306272817c80db04cc0ad80d30182011c03685a9082a033440b8116819b05fc09d81b5018f032c5fc8e088183011c0e381170112019440b80d703fe049423d80cb1cb616ba036c6e30181000e08c81870dc6000c5a880b90425000e0c3817f0dc610d403687030cb207fc737801d024a021c065826f00060c9c0f280f5018d0306115841c816f0744093862308fa07b204fc09f108d025609980e0811f020c6844085825a24a2033c06714f205444df407982520212027c1830db100fe1ea817e806b06ec173812f025500c62458094804f03040044025804a006c22380270ce600c432086431ae500c6018810f02e900c61688d92804f006c223908d0092298c1b184fb0266056c00d8049004e0334339844300f200940188379006a2a9c1e880cd0ce6298c558812f021e37a40a2813d08da308a01ac03507a203ac2458d0b0452158405981f501f614cc16f8312806303e469f8d4300ee11b46818aa71a1600fa013c37d020604040048a63025e04e46e08033043a25ca00dc133004e04fc012815b0232045c0278031028a010c14280ef0066070405b81db0036190c1238c6a803704cc0a2801b0ce6033403e8153048e3142018c04f0266009c09f802502b6023c018813f048e19cc06c80cd189a31d2047c0250c86045c08c8025011e04443208cbe82230a8486a8400809f04cc013813f004a056c027811f0221013e08b81190266009c09f802502b605140218285038a03bc01981c1016e006c0278673019a01f40a98b8a809f190c31c804f1785047e3218b94822300c40888b8281b30444339813d019a042c61140b1822e05140a381210f0203bc0e08216806303e40e6803303d202c400440278266009c08b80310882195c328811305420df48244031804e18d4012813301f20364018811f21b2040c646411f9a520df206ccd2906fa040c648408b9822065464840279a52009a03bc46d01b1009e01380490ce62e7c83c8d92804f04cc1be40258266009c0a280ef00a2009c0998aa9028a05bc08c87cd0242075c08b81c101de2cb40878535004a0ddc1ee811f0bce039c04540258266009c0a2816f0232045c5968aa90f9a048407780250a6a125c024815b00860a146608c9702f618fc03b402582660514012811306fa068a027c4970119009e024816f023206ac0d7816f165a04cc08b804f035a02241bb90a100ca009c193812519ce03d40ac8534835f05bc0ad8133021e43e40f48117035a08ac044817f159a032a0d5c16f02b604cc68486e30359068e0818c9682df04cc2238443035610f433981a3035e18d40b741afa11a03320d5c10d0ce606ac66b8253047a06bc066822f0c8a0a8469941af8ca2195c150811306fa34aa0d5c0f91af236246b08bef0c8a12b20b7c16f0ce6068e6bc8d651b1207dc600416f83f603320b5c37d06860dea0b1c1ab0a6a3a5409281578f26035c136414f9db2202c226413d819a044461440f181ca053a076cd67047a34c2074cb9318fa08d463340d983be3bb459540ab8156091c1188bb2802310a4008409584fe0252008c0a302c606f40ee84f101d63dcc00884451d7a03a4020804701e2066c0b5401182c603b406c90a90022112a06cc163037a13c407e848501460364400844a81db058c09e81bd09e6068c22580e98b3e05ba051c16301fa))) (q (q (ReplayFast.packedGroup 6 0xc3ec4085a0fa011a041c0b7101901fe7f9804680fb066c023407b80062d6203cc003218501de07f804680eb000c88c40739576011a038c0031ca901b604c804680d712a4023406980060322033c0b70c01018e05b860680c302dc558405d816e271a02dc0b712f10166166804680af0b5402340558582011a027c0b7154d013605b8a9a808b01140d3402f805e011e00180b7008e22fc0268875040a0ad4442404d83e6011e0238224809302dc0018090808f02dc00182d1117d0116001820c80870494060403f816e06ca01dc15b20bd00e632e8eb8806b000c06b8054806305140bb86731b263062014c581074e01e2013c12d224500960018097013e22c2011c6f50dfe02642a18ff30582162c3d2833514460bc4527402180420b9c01a867301ae051482a402185a62ac200fcc4b02aa054c4d2401d8b0615d4099812508ae127476a806503ea03042f18b73082e192c114860502d9006e0348084802f000c861826c802b056c85340098aa2054c283812d0a82005c1bf807d1dbe1a440c54005879204146de8aac800702dc00a8009009e03f400184411d7a1192001c0150012013c08c8117000a1eb424c801b004a000a00dc0d3029d0016004804f0232045c1038015000a0be478e80d3003e1a2c35a4005a1c6001400a813f040e006c00480fd09f6013c08c80270042008c00e844100d5008e0018cc1087601ca010c2f300410076004804f00490026103801b000a005409f90e3021e002408c801d015e00a4011803102f20dec02187cb07e215e42ed8799085605ec0018637192d00c600e83dd2066167c2d08009022e039c1718015015e100407481f1015500a61038009022e039c171801d0232043c00d8005002a080c871817f0dc639bc0be80c707ba048c819859d0b423b0c1be824a803b002408b80e705c61f12004c207021e001409f801d001200c41ee837b005100c6004803101ce0b8c06d8655021a00740878005002a00e41bd837d00ba181c0568ebd08fd00e61038005027e080c03d8028801300c40868015088e10fc22280af00ee0884004862880630074103810f000a04fc04986330d621ab4030816b067e00a422380cc8053438c0028179008632443228c94803b081c087801b000a005410190e302fe39bc0be83dd05be00740e48029022a024c01d86330d5a018419d837d16c23b0c75f80a68053081c002820321c605f40e4817f07ba01fc08681bf005203d4223844302c6117424b81b11d3e02b42d38ead0a5900a610390e3000a05fc1ee81bf021a080c0be81c905be01fc0148439087e126474f8083015a09a42964029840e438c002817f07ba06fc08680e7040605f40e482df021e005411086ad06760df402e860700c60bd40148445006100a610390e3000a05fc1ee81bf08fd00965d18cad0216339a011c005028a0094078401b802a080c07781c1033e04dc3038024802b03ac0ea80e101aa080c075821b0166005421a8f79017210ac014801b0806045c24c843b01ce07ac03a8a9a8043019c023401b897a086200ac20300520384075821b0166115c24d80d5002a105407580dd0f4100560758f790a221132001c0a1009200540a680030892006c0c98023031a304465f80570421006e0248cbc8007012465e8caf002a01640a680a10092000c0c984d1004606345ca8c11084602dc22286150e6a328c635872d0462166401c841118fe130469b8cc4802b01b461e8049002a00840768021009200140018bc100fe022c0ab811d184a32bc00a8d3100b616fc21287350e5a006c222803f008a04347ef8d5d07ee01345af903d1ad611c42094045822a01147ef40218092068465780710092000c5ca807f016e028c00084cf0116005463f801b000a043443b8231088a0344635803f194601345af903d0986008454e40a381160cb48138b79042a1122045c0fd000a052407180bc80e3000c03881170232205c5c24071800a01c408e80b5084e1952038c0b7009200546108231047a31ac61385a107ee3ad4614868f185501b661e8c91009232f402480a1000606645ca8c1100fe00140cf8e26809b3c34587844a8093000c5ca844715ea32442238249197e21dc635871d07ee38e2022c0b121a9006e0e581c90caa2b22001c07101160284051804d022e04640248045089a000c06981c703de006c0368b61161d0116038811700ca04640028e99017e011463490d507422d841f48d12817f01c42004049809230f2026c049187a022c0388451009a112a05ec10f06f5013603880150b3e100402680110839028e051823b1a6902c65b08d1a8147012404580a31d32312a051c2551ae9000e069801b02b601b42d680028117001409f8049187a01c408b8119102e022a024c0490142063c648404980e2091c6358efd0162091c63580710092062405140b1848e31ac0a68071000a114430a8197027d028e0028c1105f602c2050c005027d024e08b868d036d023e1d68a9a810713bc755404f81fa332421e804f0886111c66f8be3010632b2044c0bd1895021e06b813e8107191408484ac80fb2ef412f40758da228ea039c6410c8632fa037c65b032101a609781311181011e080814101be3b7c09682008087019c61b403f864e00fc1bd401180860044020c0eb086a03da008c04301d6004421e80f68023011c020801118dd) (ReplayFast.packedGroup 5 0x30b200ac15b000d004e0c38079000600f40078142802300440098f730cb60e7405440138006004403783d11e3219ca008c1fd00050036000800900b9002e01580028013000c1ea91090e8e014c0c3810f03fa001c275805101d602ec010807505ca0cb46f3810f00a6089c031808301362fc2003c20b0005001600389b08007000c00280078002015c02e4005800226c4001c0031bde0262001c003000e001402b805a800b000c00389668007001410380090006002c12c80a48017022c54780010a0e26c40e3800909f2293c01b8a6d06ae420c0aa867d06fe009a004c00300b227cc002c0570007000c01f850d025a0212001c02d0dce1bbc82d80608003078c002800301de071401a80090016054c02b800d01ee0004008821900863914216805f0039000601a860b01de115c5f581530a0e13340e281e30252004c10c808d096a048401c8f8b0d3202046238001085a1b94348819d1875004e7378013085a39ea006c00b099a00d40f1800d002a0064022401580ae054c008c1e9027619cc6c98c46801b002c00784cd006a078c0068e6f1632019403b400d80ae054c61e806b1511002e0778149006500260018035027d000e00280030012081c0f1808b02a6015c0058967030e043c0108cc9189601ac0bf82e512a5002e07581d512cd00260018005010e015c4b3400580060014051803500b50016001805b001e03bc0a48033009a00a4779400380060734005801100d20254006808b0012245c0028a8e8013002404f4011840e022c008800b0186154461981cd0386005402b8025151201ac5ec4015809e150c036807317b22b5c5ee86f508ce149c03040118122018c075816d00821aca005c0d7027e081400540038022008c001820501ae04fc51483cf03fa081c33c808b17962a82001c0d7027e000c005c0490012018402a8a2e8007150c06b813f039a078c1e980150116054c283809d00161ebc6d0836d0006028200ac09307a609641dc80d7085200c400a82a3065e0e92018c2590772025c0018ed909ce019a011c011008e008c052804c80470044023807f1512011c0e6806b004600c45918299040e01ea011c207008e008c3cf8ec90cf201ec1788d9302e2293a03dcec90116011c0e68b7914da428c7af806700f6293a03fc011008e013203dc25900f62df2023c0470093081c0454047808e0f245ae80cf16fa0122023cda30dda01fc02b804e8047008c0234021816e0084023402d816e023a005c02d008d000e001800a814702dc49140a18006079a01fc03f008d027e00180f28137000c04d4099816e217c0234097800608e2049c107008d024605b8c0a8117)) (q (ReplayFast.packedGroup 3 0x243a3910902b63724007822700e10026003815b001600340048003030e05fc0878088801f002403e400b801e000c00681e90042002a007cf1b00050036001810f030e00340a2800f00050036001800f001a0044045800306da061c73281a52212007a008c18700060edc828800d1cca39bc6d08181003e022a006c009030e003430e8208801b0024006804b041100360c38b6700750026000800300120044009800d002a061c00b8019088e006c4de810f0baa363a00dc013002a00240c380170022022c00d80028033004404580030012006400dd007021e007a00cc001000607a400489bb0a1a00440c389bd0036) (ReplayFast.packedGroup 1 0x1802f0001000e001813e8003001c0008004800f021c001c00b000600340f48187000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27393 : (runProg 6 (evenMask 217) (s27393,get4 s27393 0) p27393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h62 h64 h80 h100 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s27393 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4546 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7164,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2781 u126 126)⟩,⟨⟨(R u100 Z182 100),Z4821,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1145 u88 88),(R (R Z5703 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1968,(R (R Z7416 u16 16) u80 80),Z1968,Z1968⟩,(R u127 Z3037 127)⟩,⟨⟨Z360,(R Z5005 u106 106),Z360,Z360⟩,⟨Z1353,Z6210,Z1353,Z1353⟩,⟨Z2246,Z7516,Z2246,Z2246⟩,Z3489⟩,⟨⟨Z562,Z5211,Z562,Z562⟩,⟨(R u29 Z1469 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2514 113),Z7821,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4703 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z962,Z5538,Z962,Z962⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z7219 u104 104),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,Z2820⟩,⟨⟨Z270,Z4850,Z270,Z270⟩,⟨Z1193,(R (R (R Z5800 u62 62) u106 106) u126 126),Z1193,Z1193⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R Z7444 u16 16) u80 80),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R Z5049 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R (R (R Z6317 u16 16) u80 80) u104 104),Z1389,Z1389⟩,⟨(R u45 Z2299 45),Z7558,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3615⟩,⟨⟨(R Z591 u16 16),Z5253,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2552 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4753,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z998 20),Z5593,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u100 Z1858 100),(R (R Z7301 u16 16) u80 80),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u24 Z2853 24)⟩,⟨⟨Z293,Z4904,Z293,Z293⟩,⟨(R u24 Z1211 24),Z5974,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2150,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2150,Z2150⟩,(R u127 Z3299 127)⟩,⟨⟨Z506,(R Z5095 u106 106),Z506,Z506⟩,⟨Z1411,Z6378,Z1411,Z1411⟩,⟨(R u45 Z2336 45),Z7702,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3675⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5301 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),(R Z6856 u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2602 113),(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4782 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z7389,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u103 Z333 103),Z4962,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1293 93),Z6066,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2217,(R (R Z7479 u16 16) u80 80),Z2217,Z2217⟩,Z3422⟩,⟨⟨Z543,(R Z5141 u106 106),Z543,Z543⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6518,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7760,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3733⟩,⟨⟨Z722,Z5439,Z722,Z722⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6944 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2708 113),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4596 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R (R Z5501 u62 62) u126 126),Z926,Z926⟩,⟨Z1712,(R (R Z7188 u16 16) u80 80),Z1712,Z1712⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z221 65),Z4827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1149 24),(R (R Z5723 u62 62) u126 126),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1972 u104 104),(R (R Z7421 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u24 Z369 24),(R (R Z5010 u62 62) u126 126),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1357,(R (R Z6235 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u60 Z2254 60),Z7525,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3536⟩,⟨⟨Z567,Z5218,Z567,Z567⟩,⟨(R u29 Z1473 29),(R Z6771 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2518 113),Z7834,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3821⟩⟩,⟨⟨⟨Z35,(R (R Z4716 u62 62) u126 126),Z35,Z35⟩,⟨(R Z984 u84 84),(R (R Z5557 u62 62) u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 (R u100 Z1796 100) 103),(R Z7269 u104 104),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z281,Z4855,Z281,Z281⟩,⟨(R Z1198 u88 88),(R Z5838 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2046,(R (R Z7448 u16 16) u80 80),Z2046,Z2046⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z459,Z5060,Z459,Z459⟩,⟨Z1394,(R (R Z6323 u16 16) u80 80),Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z7582,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3620⟩,⟨⟨Z599,(R Z5261 u106 106),Z599,Z599⟩,⟨(R u29 Z1501 29),Z6803,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2556 113),Z3980⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z5602,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z7305 u16 16) u80 80),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,Z2868⟩,⟨⟨Z297,(R (R Z4919 u62 62) u126 126),Z297,Z297⟩,⟨(R u24 Z1215 24),(R Z5998 u104 104),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2158,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z2158,Z2158⟩,Z3325⟩,⟨⟨(R Z510 u106 106),Z5104,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u20 Z1415 20),Z6406,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2364 109),Z7715,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3694⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5420,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z6871,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2612 113),(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4802,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1107 24),Z5658,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1928,(R (R Z7402 u16 16) u80 80),Z1928,Z1928⟩,Z2946⟩,⟨⟨Z340,(R Z4972 u106 106),Z340,Z340⟩,⟨Z1329,Z6082,Z1329,Z1329⟩,⟨Z2224,(R (R Z7484 u16 16) u80 80),Z2224,Z2224⟩,Z3434⟩,⟨⟨Z547,Z5161,Z547,Z547⟩,⟨(R u60 Z1432 60),Z6542,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z7798 u104 104),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,Z3756⟩,⟨⟨(R Z747 u16 16),Z5455,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1639,(R Z7009 u104 104),Z1639,Z1639⟩,(R Z2731 u125 125),(R (R Z4364 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4616 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z931 u84 84),(R (R Z5519 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1736 u36 36),(R (R (R Z7194 u16 16) u80 80) u104 104),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2810 u39 39)⟩,⟨⟨Z244,Z4834,Z244,Z244⟩,⟨(R u24 Z1158 24),Z5738,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1976 u104 104),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u60 Z3056 60)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5036 u106 106),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1375,Z6270,Z1375,Z1375⟩,⟨(R Z2264 u36 36),Z7537,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3574⟩,⟨⟨Z574,Z5229,Z574,Z574⟩,⟨(R u93 Z1484 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2525 49),Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4738,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z990 20) 24),Z5572,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u103 Z1808 103),(R Z7291 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2832 103)⟩,⟨⟨Z285,(R (R Z4874 u62 62) u126 126),Z285,Z285⟩,⟨(R u24 Z1203 24),(R (R (R Z5848 u62 62) u106 106) u126 126),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2055 u36 36) u39 39),(R (R Z7454 u16 16) u80 80),(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,(R u127 Z3246 127)⟩,⟨⟨Z478,(R Z5066 u106 106),Z478,Z478⟩,⟨Z1401,(R (R Z6334 u16 16) u80 80),Z1401,Z1401⟩,⟨(R u109 Z2324 109),(R Z7605 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3639⟩,⟨⟨Z607,(R (R Z5266 u62 62) u126 126),Z607,Z607⟩,⟨(R u29 Z1506 29),Z6811,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2576 49),(R (R Z4043 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4770,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R (R Z5623 u62 62) u126 126),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R (R u100 Z1869 100) u104 104),Z7317,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z308,(R (R Z4935 u62 62) u126 126),Z308,Z308⟩,⟨(R u24 (R u20 Z1219 20) 24),(R Z6026 u64 64),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2198,(R (R Z7471 u16 16) u80 80),Z2198,Z2198⟩,Z3341⟩,⟨⟨Z518,Z5116,Z518,Z518⟩,⟨(R u60 Z1420 60),Z6422,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2395 45),Z7721,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3712⟩,⟨⟨(R Z694 u16 16),Z5427,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2617 113),(R (R Z4183 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,Z4808,Z141,Z141⟩,⟨Z1128,Z5674,Z1128,Z1128⟩,⟨Z1940,(R (R Z7406 u16 16) u80 80),Z1940,Z1940⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u103 Z344 103),Z4980,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1336,Z6130,Z1336,Z1336⟩,⟨(R Z2236 u111 111),Z7490,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3454⟩,⟨⟨Z554,(R (R (R Z5176 u62 62) u106 106) u126 126),Z554,Z554⟩,⟨Z1445,Z6562,Z1445,Z1445⟩,⟨(R u113 Z2506 113),(R Z7804 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3761⟩,⟨⟨(R Z771 u80 80),Z5460,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1655 u80 80),(R Z7030 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2757,(R (R Z4415 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4667 u62 62) u106 106) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z5533,Z936,Z936⟩,⟨(R u100 Z1754 100),(R (R Z7199 u16 16) u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u103 Z2816 103)⟩,⟨⟨Z262,(R Z4842 u106 106),Z262,Z262⟩,⟨Z1187,(R (R Z5745 u62 62) u126 126),Z1187,Z1187⟩,⟨(R u103 Z2022 103),(R (R Z7440 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u60 Z3066 60)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5042,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1383,(R (R Z6306 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u100 Z2286 100),(R Z7551 u64 64),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3589⟩,⟨⟨Z581,Z5243,Z581,Z581⟩,⟨(R u93 Z1489 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2532 49),Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4745,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R Z5579 u62 62) u126 126),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R u100 Z1848 100),(R (R Z7297 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u24 Z2844 24)⟩,⟨⟨Z289,(R (R (R Z4887 u62 62) u106 106) u126 126),Z289,Z289⟩,⟨(R u24 (R u20 Z1207 20) 24),(R (R Z5864 u62 62) u126 126),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R u109 Z2121 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z496,Z5088,Z496,Z496⟩,⟨Z1407,Z6350,Z1407,Z1407⟩,⟨(R u45 Z2330 45),(R Z7617 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3647⟩,⟨⟨(R Z614 u80 80),(R Z5294 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1528 93),Z6829,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2587 49),(R Z4095 u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4775,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z7359,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z329,Z4955,Z329,Z329⟩,⟨(R u93 Z1281 93),Z6046,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2211,(R (R Z7475 u16 16) u80 80),Z2211,Z2211⟩,Z3373⟩,⟨⟨Z536,Z5123,Z536,Z536⟩,⟨(R u20 Z1424 20),Z6438,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2457 u16 16),Z7730,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3719⟩,⟨⟨(R Z718 u80 80),Z5434,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u100 Z2666 100),(R (R Z4247 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4815,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1140,Z5694,Z1140,Z1140⟩,⟨Z1956,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1956,Z1956⟩,Z2999⟩,⟨⟨Z353,Z4991,Z353,Z353⟩,⟨Z1346,(R (R Z6175 u16 16) u80 80),Z1346,Z1346⟩,⟨(R Z2241 u111 111),Z7498,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3462⟩,⟨⟨Z558,(R (R Z5188 u62 62) u126 126),Z558,Z558⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6618 u104 104),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u113 Z2510 113),(R Z7809 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5477,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7075 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2772,(R (R Z4464 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4547 u62 62) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5495,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7173 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2782 u126 126)⟩,⟨⟨(R u100 Z185 100),Z4822,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1146,(R Z5718 u106 106),Z1146,Z1146⟩,⟨Z1969,(R (R Z7417 u16 16) u80 80),Z1969,Z1969⟩,(R u127 Z3038 127)⟩,⟨⟨(R u24 Z363 24),Z5006,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1354,Z6223,Z1354,Z1354⟩,⟨(R u60 Z2248 60),Z7519,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3495⟩,⟨⟨Z563,Z5213,Z563,Z563⟩,⟨(R u29 Z1470 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2515 113),Z7824,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4704 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,(R (R Z5540 u62 62) u126 126),Z979,Z979⟩,⟨(R (R Z1787 u36 36) u39 39),Z7254,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨Z275,(R Z4852 u106 106),Z275,Z275⟩,⟨(R Z1195 u88 88),(R (R Z5805 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z5052 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1390,Z1390⟩,⟨(R u45 Z2302 45),Z7578,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3616⟩,⟨⟨Z593,Z5254,Z593,Z593⟩,⟨(R u93 Z1496 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2553 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4754,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z999 20),(R (R Z5596 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u100 Z1859 100),(R (R Z7302 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u24 Z2856 24)⟩,⟨⟨Z294,Z4910,Z294,Z294⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5978,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2151,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2151,Z2151⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z507 u106 106),Z5096,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1412,Z6382,Z1412,Z1412⟩,⟨(R u45 Z2338 45),(R Z7709 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3689⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5303,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R Z6859 u104 104),Z1553,Z1553⟩,(R u113 Z2603 113),Z4124⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,(R (R Z7398 u16 16) u80 80),Z1924,Z1924⟩,(R u113 Z2934 113)⟩,⟨⟨Z334,(R (R Z4964 u62 62) u126 126),Z334,Z334⟩,⟨(R u93 Z1299 93),(R Z6070 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2218,(R (R Z7480 u16 16) u80 80),Z2218,Z2218⟩,Z3427⟩,⟨⟨Z544,Z5142,Z544,Z544⟩,⟨(R u60 Z1429 60),(R Z6530 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2473,(R Z7781 u64 64),Z2473,Z2473⟩,Z3735⟩,⟨⟨Z724,(R (R Z5441 u62 62) u126 126),Z724,Z724⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2714 113),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4600,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,(R (R Z5504 u62 62) u126 126),Z927,Z927⟩,⟨Z1729,(R (R Z7191 u16 16) u80 80),Z1729,Z1729⟩,(R Z2786 u126 126)⟩,⟨⟨(R u65 Z226 65),Z4829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1153 24),(R Z5732 u106 106),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R Z1973 u104 104),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u24 Z372 24),Z5023,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1358,Z6238,Z1358,Z1358⟩,⟨Z2255,Z7532,Z2255,Z2255⟩,Z3564⟩,⟨⟨Z568,(R (R Z5220 u62 62) u126 126),Z568,Z568⟩,⟨(R u29 Z1475 29),Z6776,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2519 113),(R Z7836 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z985 u84 84),(R Z5566 u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 (R u100 Z1797 100) 103),(R Z7270 u104 104),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,(R u103 Z2829 103)⟩,⟨⟨Z282,(R (R Z4857 u62 62) u126 126),Z282,Z282⟩,⟨(R Z1199 u88 88),(R Z5839 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2050,(R (R Z7451 u16 16) u80 80),Z2050,Z2050⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z471,Z5061,Z471,Z471⟩,⟨Z1395,(R (R Z6326 u16 16) u80 80),Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z7583,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3632⟩,⟨⟨Z600,Z5262,Z600,Z600⟩,⟨(R u29 Z1502 29),(R Z6805 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2557 113),Z4016⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4761 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1003 20),Z5603,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z2871⟩,⟨⟨Z298,Z4926,Z298,Z298⟩,⟨(R u24 Z1216 24),Z6002,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2159,(R (R Z7468 u16 16) u80 80),Z2159,Z2159⟩,Z3328⟩,⟨⟨(R Z511 u106 106),Z5110,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1416,Z6410,Z1416,Z1416⟩,⟨(R (R Z2381 u106 106) u126 126),Z7716,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z3707⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5422,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R Z6873 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2614 113),Z4168⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4804,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1108 24),Z5659,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1931,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1931,Z1931⟩,(R u60 Z2949 60)⟩,⟨⟨(R u103 Z341 103),Z4973,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1330,(R (R Z6110 u16 16) u80 80),Z1330,Z1330⟩,⟨Z2225,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2225,Z2225⟩,Z3437⟩,⟨⟨Z548,(R (R Z5163 u62 62) u126 126),Z548,Z548⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6546,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u49 Z2490 49),(R Z7800 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3758⟩,⟨⟨(R Z748 u16 16),(R Z5457 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1645,Z7017,Z1645,Z1645⟩,Z2734,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4651 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z932 u84 84),Z5521,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1737,(R (R Z7195 u16 16) u80 80),Z1737,Z1737⟩,(R (R Z2811 u39 39) u63 63)⟩,⟨⟨Z247,(R (R Z4836 u62 62) u126 126),Z247,Z247⟩,⟨Z1167,Z5739,Z1167,Z1167⟩,⟨(R u103 Z2015 103),(R (R Z7437 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u60 Z3060 60)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5037 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1380,Z6283,Z1380,Z1380⟩,⟨(R u100 Z2273 100),(R Z7538 u64 64),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3575⟩,⟨⟨Z575,(R (R Z5233 u62 62) u126 126),Z575,Z575⟩,⟨(R u93 Z1485 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2528 49),Z3855⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z991 20),Z5573,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u103 Z1809 103),(R (R Z7293 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z286,(R Z4883 u106 106),Z286,Z286⟩,⟨(R u24 Z1204 24),Z5853,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2056 u36 36),(R (R Z7455 u16 16) u80 80),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u127 Z3255 127)⟩,⟨⟨Z486,Z5067,Z486,Z486⟩,⟨Z1402,(R (R Z6342 u16 16) u80 80),Z1402,Z1402⟩,⟨(R u109 Z2326 109),(R Z7607 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3642⟩,⟨⟨Z611,Z5279,Z611,Z611⟩,⟨(R u29 Z1508 29),Z6813,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2578 49),(R (R Z4044 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4771,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R Z5632 u106 106),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨(R (R u100 Z1870 100) u104 104),Z7318,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R Z323 u39 39),Z4952,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 (R u20 Z1220 20) 24),Z6034,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z2199,(R (R Z7472 u16 16) u80 80),Z2199,Z2199⟩,Z3351⟩,⟨⟨Z519,Z5118,Z519,Z519⟩,⟨(R u20 Z1421 20),Z6426,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2435,Z7723,Z2435,Z2435⟩,Z3715⟩,⟨⟨(R Z695 u16 16),(R (R Z5429 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2628,(R (R Z4184 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4809,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1131,(R (R Z5678 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1943,(R (R Z7407 u16 16) u80 80),Z1943,Z1943⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨(R u103 Z345 103),Z4986,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1342,Z6146,Z1342,Z1342⟩,⟨(R Z2237 u111 111),Z7494,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3455⟩,⟨⟨Z555,Z5179,Z555,Z555⟩,⟨Z1451,Z6578,Z1451,Z1451⟩,⟨(R u113 Z2507 113),(R Z7805 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3762⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z5462 u62 62) u126 126),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7053 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2763,(R (R Z4416 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4668 u62 62) u106 106) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z941 20),(R Z5535 u106 106),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1757,(R (R Z7200 u16 16) u80 80),Z1757,Z1757⟩,Z2817⟩,⟨⟨Z263,Z4844,Z263,Z263⟩,⟨Z1190,(R (R Z5748 u62 62) u126 126),Z1190,Z1190⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R Z7441 u16 16) u80 80),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u1 Z408 1),Z5043,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,(R (R Z6310 u16 16) u80 80),Z1384,Z1384⟩,⟨(R (R Z2291 u106 106) u124 124),Z7553,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3599⟩,⟨⟨(R Z586 u16 16),(R (R Z5245 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2549 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4747,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z995 20) 24),(R (R Z5582 u62 62) u126 126),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R u100 Z1852 100),(R (R Z7298 u16 16) u80 80),(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2846⟩,⟨⟨Z290,(R (R Z4892 u62 62) u126 126),Z290,Z290⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5954,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R u109 Z2122 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z497,Z5089,Z497,Z497⟩,⟨Z1408,Z6358,Z1408,Z1408⟩,⟨(R u45 Z2331 45),Z7620,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3649⟩,⟨⟨Z615,(R (R (R Z5296 u62 62) u106 106) u126 126),Z615,Z615⟩,⟨(R u93 Z1529 93),(R Z6831 u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2588 49),Z4108⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4777 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z5639,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R Z7370 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u103 Z330 103),Z4957,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1286 93),Z6050,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,(R (R Z7476 u16 16) u80 80),Z2212,Z2212⟩,Z3375⟩,⟨⟨Z539,(R (R Z5125 u62 62) u126 126),Z539,Z539⟩,⟨Z1425,Z6494,Z1425,Z1425⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7731 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3722⟩,⟨⟨(R Z719 u80 80),(R Z5436 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z6939 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2676 u84 84) u124 124),(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4817,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1142 u88 88),(R (R Z5696 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1957,(R (R Z7412 u16 16) u80 80),Z1957,Z1957⟩,(R u60 Z3003 60)⟩,⟨⟨(R u24 Z356 24),Z4997,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1347,Z6178,Z1347,Z1347⟩,⟨Z2242,(R Z7500 u64 64),Z2242,Z2242⟩,Z3463⟩,⟨⟨Z559,Z5208,Z559,Z559⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6622 u104 104),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u113 Z2511 113),(R (R Z7811 u64 64) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3808⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5479 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7078 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2773,Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4548 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z894 20),(R (R Z5497 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7174,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2783⟩,⟨⟨(R Z188 u84 84),(R (R Z4824 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1147 u88 88),Z5719,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1970,(R (R Z7418 u16 16) u80 80),Z1970,Z1970⟩,(R u127 Z3042 127)⟩,⟨⟨(R u24 Z365 24),Z5007,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1355,Z6226,Z1355,Z1355⟩,⟨Z2249,Z7522,Z2249,Z2249⟩,Z3496⟩,⟨⟨Z564,(R Z5215 u106 106),Z564,Z564⟩,⟨(R u29 Z1471 29),(R Z6756 u104 104),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2516 113),Z7830,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4714 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R Z5552 u106 106),Z980,Z980⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z7265 u104 104),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R u127 Z2822 127)⟩,⟨⟨Z276,Z4853,Z276,Z276⟩,⟨(R Z1196 u88 88),(R (R Z5809 u62 62) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2044,(R (R Z7446 u16 16) u80 80),Z2044,Z2044⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u65 Z447 65),Z5058,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1391,(R (R (R Z6319 u16 16) u80 80) u104 104),Z1391,Z1391⟩,⟨(R u45 Z2306 45),(R Z7580 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3618⟩,⟨⟨Z594,(R (R Z5256 u62 62) u126 126),Z594,Z594⟩,⟨(R (R u93 Z1499 93) u125 125),Z6799,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2554 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4755,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z5599,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u100 Z1860 100),(R (R Z7303 u16 16) u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u24 Z2859 24)⟩,⟨⟨Z295,Z4916,Z295,Z295⟩,⟨(R u24 (R u20 Z1213 20) 24),Z5986,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2156,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2156,Z2156⟩,Z3310⟩,⟨⟨(R Z508 u106 106),Z5098,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1413,Z6386,Z1413,Z1413⟩,⟨(R u109 Z2357 109),(R (R Z7711 u64 64) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3690⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5305 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z6863,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2604 113),Z4134⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1091,Z5654,Z1091,Z1091⟩,⟨Z1925,(R (R Z7400 u16 16) u80 80),Z1925,Z1925⟩,(R u113 Z2939 113)⟩,⟨⟨(R u103 Z335 103),Z4967,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1304,Z6074,Z1304,Z1304⟩,⟨Z2219,(R (R Z7481 u16 16) u80 80),Z2219,Z2219⟩,Z3432⟩,⟨⟨Z545,Z5144,Z545,Z545⟩,⟨(R u20 Z1430 20),Z6534,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z7788,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3737⟩,⟨⟨(R Z745 u16 16),Z5443,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,Z6956,Z1606,Z1606⟩,(R u113 Z2720 113),(R (R Z4362 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4608,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z929,Z5510,Z929,Z929⟩,⟨(R Z1734 u36 36),(R (R Z7192 u16 16) u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2787⟩,⟨⟨(R u65 Z232 65),(R Z4831 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1154 24),(R Z5734 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1974 u104 104),(R (R Z7434 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u60 Z3054 60)⟩,⟨⟨Z380,Z5025,Z380,Z380⟩,⟨Z1359,Z6242,Z1359,Z1359⟩,⟨(R u60 Z2258 60),Z7533,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3570⟩,⟨⟨Z569,Z5224,Z569,Z569⟩,⟨(R u29 Z1476 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2521 113),Z7840,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4736,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z986 u84 84),(R Z5568 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z7275,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z283,(R Z4869 u106 106),Z283,Z283⟩,⟨Z1200,(R (R (R Z5841 u62 62) u106 106) u126 126),Z1200,Z1200⟩,⟨(R (R Z2052 u36 36) u39 39),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,(R u127 Z3242 127)⟩,⟨⟨Z472,Z5062,Z472,Z472⟩,⟨Z1396,(R (R Z6330 u16 16) u80 80),Z1396,Z1396⟩,⟨(R u109 Z2317 109),Z7585,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3633⟩,⟨⟨Z601,Z5263,Z601,Z601⟩,⟨(R u29 Z1503 29),Z6808,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2558 113),Z4036⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4766 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1004 20),Z5604,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R u100 Z1867 100) u104 104),Z7310,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,Z2877⟩,⟨⟨Z299,(R Z4930 u106 106),Z299,Z299⟩,⟨(R u24 Z1217 24),Z6006,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2189,(R (R Z7469 u16 16) u80 80),Z2189,Z2189⟩,Z3333⟩,⟨⟨Z512,Z5111,Z512,Z512⟩,⟨(R u60 Z1417 60),Z6414,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2383 45),(R Z7717 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3708⟩,⟨⟨Z671,(R Z5424 u106 106),Z671,Z671⟩,⟨(R u29 Z1565 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2615 113),Z4176⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4806 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1111 24),(R (R Z5661 u62 62) u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1936,(R (R Z7404 u16 16) u80 80),Z1936,Z1936⟩,(R u60 Z2962 60)⟩,⟨⟨(R u103 Z342 103),(R (R Z4977 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1333,Z6118,Z1333,Z1333⟩,⟨Z2229,(R (R Z7486 u16 16) u80 80),Z2229,Z2229⟩,Z3451⟩,⟨⟨Z550,(R Z5173 u106 106),Z550,Z550⟩,⟨Z1440,Z6550,Z1440,Z1440⟩,⟨(R u49 Z2495 49),(R (R Z7802 u64 64) u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3759⟩,⟨⟨Z750,Z5458,Z750,Z750⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7021 u64 64),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2750,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4660 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z933 u84 84),Z5527,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1750 100),(R (R Z7197 u16 16) u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R Z2812 u39 39) u63 63)⟩,⟨⟨Z256,Z4838,Z256,Z256⟩,⟨Z1174,(R (R Z5741 u62 62) u126 126),Z1174,Z1174⟩,⟨(R u103 Z2016 103),(R (R Z7438 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5038 u106 106),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1381,(R (R Z6294 u16 16) u80 80),Z1381,Z1381⟩,⟨Z2275,Z7546,Z2275,Z2275⟩,Z3578⟩,⟨⟨Z579,Z5236,Z579,Z579⟩,⟨(R u93 Z1486 93),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2529 49),Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4742,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z992 20),(R (R Z5575 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1846 100),(R (R Z7294 u16 16) u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2840⟩,⟨⟨Z287,(R Z4884 u106 106),Z287,Z287⟩,⟨(R u24 Z1205 24),(R (R Z5855 u62 62) u126 126),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2083,(R (R Z7457 u16 16) u80 80),Z2083,Z2083⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z488,Z5069,Z488,Z488⟩,⟨Z1404,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1404,Z1404⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7611 u64 64) u104 104),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3644⟩,⟨⟨(R Z612 u80 80),(R (R Z5283 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1526 u62 62),Z6815,(R Z1526 u62 62),(R Z1526 u62 62)⟩,(R u49 Z2579 49),Z4052⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4772,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R Z5633 u106 106),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1871,(R Z7345 u104 104),Z1871,Z1871⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R Z325 u39 39),Z4953,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1221 24),(R (R Z6042 u16 16) u80 80),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2209,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2209,Z2209⟩,Z3352⟩,⟨⟨Z522,(R Z5120 u106 106),Z522,Z522⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6430,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2446,Z7724,Z2446,Z2446⟩,Z3716⟩,⟨⟨Z696,Z5431,Z696,Z696⟩,⟨(R u93 Z1582 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u60 (R u20 Z2646 20) 60),Z4220⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4811 u62 62) u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1138,(R (R (R Z5691 u62 62) u106 106) u126 126),Z1138,Z1138⟩,⟨Z1946,(R (R Z7408 u16 16) u80 80),Z1946,Z1946⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨(R u103 Z346 103),Z4987,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1344,Z6154,Z1344,Z1344⟩,⟨(R Z2238 u111 111),Z7495,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3458⟩,⟨⟨Z556,(R (R Z5181 u62 62) u126 126),Z556,Z556⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6606 u104 104),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u113 Z2508 113),(R (R Z7807 u64 64) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3763⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5474 u106 106),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7068 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2764,(R (R Z4462 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4687 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z953,Z5536,Z953,Z953⟩,⟨(R Z1763 u106 106),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u127 Z2818 127)⟩,⟨⟨Z265,Z4845,Z265,Z265⟩,⟨Z1191,(R Z5796 u106 106),Z1191,Z1191⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R Z7442 u16 16) u80 80),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5045 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1385,(R (R Z6311 u16 16) u80 80),Z1385,Z1385⟩,⟨(R u45 Z2297 45),Z7554,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3613⟩,⟨⟨(R Z588 u16 16),Z5247,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2550 113),Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4749 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u20 Z996 20) 24),Z5587,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u100 Z1853 100),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u24 Z2847 24)⟩,⟨⟨Z291,(R (R Z4896 u62 62) u126 126),Z291,Z291⟩,⟨(R u24 Z1209 24),Z5962,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2128 109),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z499,Z5091,Z499,Z499⟩,⟨Z1409,Z6362,Z1409,Z1409⟩,⟨(R u45 Z2333 45),(R Z7622 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3651⟩,⟨⟨(R Z616 u80 80),Z5298,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),Z6832,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2589 49),(R (R Z4114 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4779,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7372 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z331,Z4960,Z331,Z331⟩,⟨(R u93 Z1287 93),Z6058,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2213,(R (R Z7477 u16 16) u80 80),Z2213,Z2213⟩,Z3382⟩,⟨⟨Z541,(R (R Z5136 u62 62) u126 126),Z541,Z541⟩,⟨(R u60 Z1426 60),(R Z6502 u104 104),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7741 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3724⟩,⟨⟨(R Z720 u80 80),Z5437,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6941 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2682 49),Z4314⟩⟩,⟨⟨⟨Z178,(R Z4819 u106 106),Z178,Z178⟩,⟨(R Z1143 u88 88),Z5698,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1960,(R (R Z7413 u16 16) u80 80),Z1960,Z1960⟩,(R u60 Z3009 60)⟩,⟨⟨Z357,Z4998,Z357,Z357⟩,⟨Z1348,Z6182,Z1348,Z1348⟩,⟨Z2243,Z7513,Z2243,Z2243⟩,Z3465⟩,⟨⟨Z560,Z5209,Z560,Z560⟩,⟨(R (R Z1465 u84 84) u124 124),Z6658,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u113 Z2512 113),(R Z7815 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3810⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5488 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7080 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2776,Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4595 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,Z5499,Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7180 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2784 u126 126)⟩,⟨⟨(R u1 Z195 1),Z4826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z5721,Z1148,Z1148⟩,⟨(R Z1971 u104 104),(R (R Z7419 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u127 Z3043 127)⟩,⟨⟨Z366,Z5008,Z366,Z366⟩,⟨Z1356,(R (R Z6234 u16 16) u80 80),Z1356,Z1356⟩,⟨(R u60 Z2252 60),Z7524,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3506⟩,⟨⟨Z565,Z5216,Z565,Z565⟩,⟨(R u29 Z1472 29),(R (R Z6764 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2517 113),Z7833,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4715 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z983 u84 84),Z5555,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1789 u36 36),(R Z7266 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u103 Z2823 103)⟩,⟨⟨Z277,Z4854,Z277,Z277⟩,⟨(R Z1197 u88 88),(R (R Z5812 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2045,(R (R Z7447 u16 16) u80 80),Z2045,Z2045⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z455,Z5059,Z455,Z455⟩,⟨Z1392,(R (R Z6322 u16 16) u80 80),Z1392,Z1392⟩,⟨(R u45 Z2312 45),Z7581,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3619⟩,⟨⟨Z595,Z5259,Z595,Z595⟩,⟨Z1500,Z6801,Z1500,Z1500⟩,(R u113 Z2555 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4757,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R Z5601 u106 106),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R u100 Z1864 100),(R (R Z7304 u16 16) u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2867⟩,⟨⟨Z296,Z4917,Z296,Z296⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5990,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2157,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2157,Z2157⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z509 u106 106),(R (R Z5100 u62 62) u126 126),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1414,(R Z6398 u64 64),Z1414,Z1414⟩,⟨(R u109 Z2359 109),Z7712,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3691⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5308 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R Z6868 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2605 113),Z4156⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4801,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5657,Z1095,Z1095⟩,⟨Z1927,(R (R Z7401 u16 16) u80 80),Z1927,Z1927⟩,(R Z2942 u125 125)⟩,⟨⟨(R u103 Z336 103),Z4968,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1307,Z6078,Z1307,Z1307⟩,⟨Z2223,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2223,Z2223⟩,Z3433⟩,⟨⟨Z546,(R (R Z5146 u62 62) u126 126),Z546,Z546⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z6538 u104 104),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z7797 u104 104),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3741⟩,⟨⟨(R Z746 u16 16),(R (R Z5452 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6994,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2726 113),(R (R Z4363 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4615 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z930 u84 84),(R Z5514 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1735 u36 36),(R (R Z7193 u16 16) u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨(R u65 Z233 65),Z4833,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1155 24),(R (R (R Z5736 u62 62) u106 106) u126 126),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1975,(R (R Z7435 u16 16) u80 80),Z1975,Z1975⟩,(R u60 Z3055 60)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5027 u62 62) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1360,Z6254,Z1360,Z1360⟩,⟨(R u60 Z2261 60),Z7536,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3572⟩,⟨⟨Z573,(R Z5228 u106 106),Z573,Z573⟩,⟨(R u29 Z1483 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2522,(R Z7841 u64 64),Z2522,Z2522⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,(R (R (R Z5570 u62 62) u106 106) u126 126),Z988,Z988⟩,⟨(R u100 Z1800 100),Z7284,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z2831 127)⟩,⟨⟨Z284,Z4872,Z284,Z284⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R (R Z5845 u62 62) u106 106) u126 126),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R (R Z2053 u36 36) u39 39),(R (R (R Z7453 u16 16) u80 80) u104 104),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,(R u127 Z3244 127)⟩,⟨⟨Z475,Z5064,Z475,Z475⟩,⟨Z1400,(R (R Z6331 u16 16) u80 80),Z1400,Z1400⟩,⟨(R u109 Z2322 109),(R Z7587 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3635⟩,⟨⟨Z605,Z5264,Z605,Z605⟩,⟨(R u29 Z1505 29),(R Z6810 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2575,(R (R Z4042 u62 62) u126 126)⟩⟩,⟨⟨⟨Z87,Z4769,Z87,Z87⟩,⟨(R u20 Z1005 20),(R (R Z5606 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u100 Z1868 100),Z7313,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R Z2887 u104 104)⟩,⟨⟨Z300,Z4932,Z300,Z300⟩,⟨(R u24 (R u20 Z1218 20) 24),Z6014,(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2197,(R (R Z7470 u16 16) u80 80),Z2197,Z2197⟩,Z3339⟩,⟨⟨Z515,(R (R Z5113 u62 62) u126 126),Z515,Z515⟩,⟨Z1419,(R Z6418 u104 104),Z1419,Z1419⟩,⟨(R u45 Z2386 45),Z7720,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3710⟩,⟨⟨(R Z693 u16 16),Z5426,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z6902 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2616 113),(R (R Z4182 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4807,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,(R Z5673 u106 106),Z1127,Z1127⟩,⟨Z1937,(R (R Z7405 u16 16) u80 80),Z1937,Z1937⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z343,Z4979,Z343,Z343⟩,⟨Z1335,Z6126,Z1335,Z1335⟩,⟨Z2235,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2235,Z2235⟩,Z3452⟩,⟨⟨Z551,(R Z5174 u106 106),Z551,Z551⟩,⟨Z1442,Z6554,Z1442,Z1442⟩,⟨(R u49 Z2505 49),(R Z7803 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3760⟩,⟨⟨Z767,Z5459,Z767,Z767⟩,⟨(R Z1654 u88 88),Z7028,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2755 u62 62),(R (R Z4414 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4666 u62 62) u106 106) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R (R Z5530 u62 62) u126 126),Z934,Z934⟩,⟨(R u100 Z1751 100),(R (R Z7198 u16 16) u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u127 Z2815 127)⟩,⟨⟨Z261,Z4840,Z261,Z261⟩,⟨Z1186,Z5743,Z1186,Z1186⟩,⟨(R u103 Z2019 103),(R (R Z7439 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u60 Z3062 60)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z5040 u62 62) u106 106) u126 126),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1382,(R (R Z6298 u16 16) u80 80),Z1382,Z1382⟩,⟨(R u100 Z2277 100),Z7549,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3579⟩,⟨⟨Z580,(R Z5240 u106 106),Z580,Z580⟩,⟨(R u93 Z1487 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2530 49),Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4744 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z993 20),Z5577,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z1847 100),(R (R Z7296 u16 16) u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2843⟩,⟨⟨Z288,(R Z4885 u106 106),Z288,Z288⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R Z5858 u62 62) u126 126),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u45 Z2084 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z491,(R (R Z5071 u62 62) u126 126),Z491,Z491⟩,⟨Z1406,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1406,Z1406⟩,⟨Z2329,Z7612,Z2329,Z2329⟩,Z3645⟩,⟨⟨(R Z613 u80 80),(R Z5292 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),(R Z6817 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2586 49),Z4088⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4773,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1009 20),(R Z5634 u106 106),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7350,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z328,Z4954,Z328,Z328⟩,⟨(R u29 Z1255 29),(R (R Z6043 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2210,(R (R Z7474 u16 16) u80 80),Z2210,Z2210⟩,Z3353⟩,⟨⟨Z531,Z5122,Z531,Z531⟩,⟨(R u60 Z1423 60),Z6434,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2456 u64 64),Z7727,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3718⟩,⟨⟨Z714,Z5432,Z714,Z714⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6936 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u100 Z2660 100),(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨Z172,Z4814,Z172,Z172⟩,⟨Z1139,Z5693,Z1139,Z1139⟩,⟨Z1949,(R (R Z7409 u16 16) u80 80),Z1949,Z1949⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z347,(R (R Z4989 u62 62) u126 126),Z347,Z347⟩,⟨Z1345,(R (R Z6174 u16 16) u80 80),Z1345,Z1345⟩,⟨(R Z2240 u111 111),Z7496,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3460⟩,⟨⟨Z557,(R (R Z5185 u62 62) u126 126),Z557,Z557⟩,⟨(R Z1462 u124 124),(R Z6610 u104 104),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2509 113),(R Z7808 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3764⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5475,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2770,(R (R Z4463 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4688 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z954,Z5537,Z954,Z954⟩,⟨Z1765,Z7210,Z1765,Z1765⟩,(R u103 Z2819 103)⟩,⟨⟨Z267,(R (R Z4847 u62 62) u126 126),Z267,Z267⟩,⟨Z1192,(R Z5798 u106 106),Z1192,Z1192⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u65 Z440 65),Z5047,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R (R Z6315 u16 16) u80 80),Z1388,Z1388⟩,⟨(R u45 Z2298 45),(R Z7556 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3614⟩,⟨⟨(R Z590 u16 16),Z5249,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2551 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4751,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z997 20),(R Z5591 u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1854 100),(R (R Z7300 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u24 Z2850 24)⟩,⟨⟨Z292,(R (R Z4899 u62 62) u126 126),Z292,Z292⟩,⟨(R u24 Z1210 24),(R (R Z5970 u16 16) u80 80),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2133 u106 106),(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3298 127)⟩,⟨⟨Z502,Z5093,Z502,Z502⟩,⟨Z1410,Z6366,Z1410,Z1410⟩,⟨(R u45 Z2334 45),Z7694,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3672⟩,⟨⟨(R Z617 u80 80),Z5299,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1532 93),(R Z6838 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2591 49),(R (R Z4115 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4780,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z5643,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7374 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z332,Z4961,Z332,Z332⟩,⟨(R u93 Z1292 93),Z6062,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2214,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2214,Z2214⟩,Z3385⟩,⟨⟨Z542,Z5139,Z542,Z542⟩,⟨(R u20 Z1427 20),Z6510,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7749,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3729⟩,⟨⟨(R Z721 u80 80),Z5438,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z6942 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2705,Z4318⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4820,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1144 u88 88),(R (R Z5700 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,(R (R (R Z7415 u16 16) u80 80) u104 104),Z1967,Z1967⟩,(R Z3025 u63 63)⟩,⟨⟨(R u24 Z359 24),(R (R Z5000 u62 62) u126 126),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1349,Z6190,Z1349,Z1349⟩,⟨(R u60 Z2245 60),Z7515,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3467⟩,⟨⟨Z561,Z5210,Z561,Z561⟩,⟨(R u29 Z1468 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2513 113),Z7820,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3811⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5490 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2779,(R (R Z4507 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27393 ok27393)
