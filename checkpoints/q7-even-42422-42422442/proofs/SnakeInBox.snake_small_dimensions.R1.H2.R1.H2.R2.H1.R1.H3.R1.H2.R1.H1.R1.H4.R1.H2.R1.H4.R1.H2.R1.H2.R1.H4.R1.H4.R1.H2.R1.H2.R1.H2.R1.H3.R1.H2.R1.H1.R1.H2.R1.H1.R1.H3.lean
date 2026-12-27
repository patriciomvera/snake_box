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
private def s32070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 10330428896601853558792) (lf 6420178589958019465240) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564827) (lf 1071941932593037320) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 882780300735184904) (lf 14967038111) (lf 14967038111))) (node (node (lf 13355901063) (lf 878288798419763216) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 810733699934355484) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 792718756500865044) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 140748495257636) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750407) (lf 900827139535339566) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060967) (lf 98967589650476) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 792723704772952100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443547829)) (node (node (lf 46731190509573) (lf 702640711807500304) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987412501) (lf 123157382692916) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 1130517868833275972) (lf 65426780905495) (lf 65426780905495)) (lf 3490065))) (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 1269899) (lf 95667712540696) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 85221546852364) (lf 12953559213) (lf 12953559213)) (node (lf 942147) (lf 134149814779916) (lf 942147) (lf 942147))) (node (node (lf 9731907717) (lf 9663963152) (lf 9731907717) (lf 9731907717)) (node (lf 11879637129) (lf 109961632350236) (lf 11879637129) (lf 11879637129)) (node (lf 12027736550504451858498) (lf 738675561106538518) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 59930564993069) (lf 135251742343216) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11745222791) (lf 900825483422752832) (lf 11745222791) (lf 11745222791)) (node (lf 7010555477762724118670) (lf 1008900880974053420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065159878) (lf 137999849816102) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 1112522164304265398)) (node (node (lf 117110136348821) (lf 6641602564839673528336) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098981675319574692) (lf 109964048269376) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839069209) (lf 1062958374113345606) (lf 5839069209) (lf 5839069209)) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3260777) (lf 4630683653) (lf 4630683653)) (node (lf 10551960982613777399822) (lf 109961363914776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516127) (lf 9529679886) (lf 516127) (lf 516127)) (node (lf 7852597349) (lf 7674593210272011567118) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 783715955829489692) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 7822194193255813709854) (lf 15772016811) (lf 15772016811)) (node (lf 5436416071) (lf 1130538756467507222) (lf 5436416071) (lf 5436416071)) (node (lf 16040911023) (lf 13288407110) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389090457605750796) (lf 1335372) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879702673) (lf 7379562416274619760686) (lf 11879702673) (lf 11879702673)) (node (lf 1712273) (lf 1130538757541249062) (lf 1712273) (lf 1712273)) (lf 8657838145)) (node (node (lf 100615582834835) (lf 7084360451406527102992) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 14227767372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 138004682096744) (lf 1827027) (lf 1827027)) (lf 3506477))) (node (node (node (lf 4764803079) (lf 3342711) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 7084324429206577840156) (lf 1351717) (lf 1351717)) (node (lf 11806492703664571351088) (lf 137998239596558) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1099008066820014244) (lf 10066788374) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 95118293049483) (lf 878297596391964716) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 7822320294045380313118) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 110514274869385) (lf 13959913552) (lf 110514274869385) (lf 110514274869385)) (node (lf 140753461969072) (lf 135255903092846) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 936845489248239752) (lf 6420151563962208682000) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691421747) (lf 7379517383576880857140) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 1130538758212337712) (lf 64327135043605) (lf 64327135043605)) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 900799095412162576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 1130493675550572552) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241755165) (lf 91268592222216) (lf 6241755165) (lf 6241755165)) (lf 3359035)))) (node (node (node (node (lf 286727) (lf 3260743) (lf 286727) (lf 286727)) (node (lf 10268885140) (lf 86871619387416) (lf 10268885140) (lf 10268885140)) (node (lf 2056371) (lf 1130538755527983112) (lf 2056371) (lf 2056371)) (node (lf 8657838161) (lf 81373255860236) (lf 8657838161) (lf 8657838161))) (node (node (lf 40133852274697) (lf 783715955024183312) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144912192639614982) (lf 7379517370382741323804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 882790749048438804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 197919140266084) (lf 114360350015526) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 96216999387275) (lf 11678277678) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049810447) (lf 7896026213243641315372) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027415751) (lf 891802896575283236) (lf 14027415751) (lf 14027415751)) (lf 2023543)) (node (node (lf 117108257235091) (lf 85771570872336) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 7896071254737473241142) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 1130533261996294212) (lf 135804116066455) (lf 135804116066455)) (lf 3424537))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 10478164998020038606860) (lf 98966247473176) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12684992669) (lf 1130512367516958732) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 81373390077966) (lf 1990885) (lf 1990885))) (node (node (lf 10268844169) (lf 734173610880778264) (lf 10268844169) (lf 10268844169)) (node (lf 96768164659336) (lf 10469605404) (lf 96768164659336) (lf 96768164659336)) (node (lf 14430052551) (lf 792718756635082774) (lf 14430052551) (lf 14430052551)) (node (lf 1639370194860736556) (lf 15838576696) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 9346855575561) (lf 963875879145463872) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 116559775957036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065127054) (lf 1130512369261789222) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 17181884660)) (node (node (lf 7822230220957885309074) (lf 774698305845559312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098981675319459988) (lf 12885524544) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510157849) (lf 1130537660177088582) (lf 6510157849) (lf 6510157849)) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459926) (lf 116558433779736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 1130493675953225742) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 91269397528596) (lf 7315693637) (lf 7315693637))) (node (node (lf 42332338626571) (lf 10469531676) (lf 42332338626571) (lf 42332338626571)) (node (lf 26941055131685) (lf 8264925058224903012382) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 16845684774) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960209) (lf 13959495760) (lf 16040960209) (lf 16040960209))) (node (node (lf 97316511015053) (lf 963886881576763476) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702673) (lf 8265006131814288850990) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 891809493645049904) (lf 1728595) (lf 1728595)) (lf 17248821441)) (node (node (lf 118208171548823) (lf 7084369458605781860368) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642742935) (lf 123159530176596) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 138005219033192) (lf 1728715) (lf 1728715)) (lf 3211569))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (node (lf 10773348923200854310916) (lf 7895981168451274506268) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151792) (lf 1130534357884059662) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274567) (lf 7305658333195195957270) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 900814494413422636) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 116558836432926) (lf 130304007577741) (lf 130304007577741)) (node (lf 936859236700815496) (lf 2056296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577896691) (lf 891820483057057848) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 7379382255796850196496) (lf 12013707411) (lf 12013707411)) (node (lf 7717969971) (lf 7896071253637961613364) (lf 7717969971) (lf 7717969971)) (node (lf 134705007206549) (lf 138001997414456) (lf 134705007206549) (lf 134705007206549)) (lf 3211529)) (node (node (lf 7896026205551422750854) (lf 963849490866470928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499763) (lf 1130500272620437512) (lf 499763) (lf 499763)) (node (lf 123160135106716) (lf 108860778528776) (lf 123160135106716) (lf 123160135106716)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 1269787) (lf 774702703892070424) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 698140415009931276) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668572) (lf 96766418878476) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9740205143287027277830) (lf 878307490117713936) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282290311) (lf 100066027552796) (lf 12282290311) (lf 12282290311)) (node (lf 125907571875973) (lf 1130517865612050452) (lf 125907571875973) (lf 125907571875973)) (node (lf 197919140249672) (lf 140748629475366) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 96217938927759) (lf 954862082686738484) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 864785691555921964) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027382927) (lf 1071946881670430756) (lf 14027382927) (lf 14027382927)) (lf 7986798647)) (node (node (lf 86321931657349) (lf 6715326490739862650896) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025196665124454420) (lf 954863182198439990) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108003719927611542) (lf 1130537660042870852) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3473693))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 990878240020267148) (lf 7379562404179991855128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 1062934733606715404) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 91268994875406) (lf 1892547) (lf 1892547))) (node (node (lf 7379382255801213173892) (lf 864774695835664408) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 891797948437413910) (lf 15503909063) (lf 15503909063)) (node (lf 130307833233580) (lf 17180917816) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 44531361898505) (lf 12885450816) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622097) (lf 8264952088618760306734) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388905489) (lf 137999850209318) (lf 44535388905489) (lf 44535388905489)) (lf 2056435)) (node (node (lf 1237015) (lf 94567664025616) (lf 1237015) (lf 1237015)) (node (lf 65424767508531) (lf 117660629778496) (lf 65424767508531) (lf 65424767508531)) (node (lf 778267) (lf 1062963871671484496) (lf 778267) (lf 778267)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 6420178592157042720796) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 137998239203342) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 108861583835156) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 864777994370547742) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 98966650126366) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028805) (lf 458779) (lf 7047028805) (lf 7047028805)) (node (lf 16040730801) (lf 135253889826896) (lf 16040730801) (lf 16040730801))) (node (node (lf 114908697043081) (lf 14362894422) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751766673) (lf 963865983540887598) (lf 106114751766673) (lf 106114751766673)) (node (lf 16309199059) (lf 96767425970224) (lf 16309199059) (lf 16309199059)) (lf 3195139)) (node (node (lf 100615985488019) (lf 8264961079325340647440) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107989974220161190) (lf 698136016694919176) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1663131) (lf 1130538762373087342) (lf 1663131) (lf 1663131)) (lf 3424565))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 15369347237) (lf 7379481341585722294300) (lf 15369347237) (lf 15369347237)) (node (lf 581699) (lf 1130538755930636302) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 11006312484) (lf 7449927719) (lf 7449927719))) (node (node (lf 774704907479523466) (lf 11543085091) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707655931444491223180) (lf 7379481350381815316524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 16846274670) (lf 1663051) (lf 1663051)) (lf 16577880243)) (node (node (lf 1220629) (lf 83572547584016) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 7822320306140008218676) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 138004547862584) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195149)) (node (node (lf 1677910037) (lf 117657408552976) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455200006170) (lf 891797947497889800) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 135249057988616) (lf 6510338079) (lf 6510338079)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 221195) (lf 7379481339386699038744) (lf 221195) (lf 221195)) (node (lf 4094074925) (lf 747682759690207244) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 114358605185036) (lf 843877) (lf 843877))) (node (node (lf 10268778631) (lf 954852740864573456) (lf 10268778631) (lf 10268778631)) (node (lf 127005875364007) (lf 8265006121918684200988) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026930679425286276) (lf 1130534358286712852) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 114361021104176) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480971) (lf 864791188510081078) (lf 10671480971) (lf 10671480971)) (node (lf 96218744414351) (lf 105564659515436) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681615) (lf 1130538757407031332) (lf 16040681615) (lf 16040681615)) (lf 16577880247)) (node (node (lf 117108257235077) (lf 7822131135164449013776) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859460773) (lf 117659958689846) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167561) (lf 936857584546742342) (lf 5839167561) (lf 5839167561)) (lf 3408159))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 1302559) (lf 8265006119719660945432) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 698139315632504846) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 9530310670) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 13087473688) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 6715389548831227346974) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 137998776467478) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648378493627318318) (lf 130855037943876) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 44533509398541) (lf 963880284506996808) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751783085) (lf 7822239238048180518958) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712329) (lf 1130534359494672422) (lf 1712329) (lf 1712329)) (lf 1720445434319323198)) (node (node (lf 30238650327059) (lf 7822203192758487072784) (lf 30238650327059) (lf 30238650327059)) (node (lf 30239992635415) (lf 116561655005256) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810643) (lf 1130537660848177232) (lf 1810643) (lf 1810643)) (lf 3195179))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 86871887822876) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288241712) (lf 1130512367651176462) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676901) (lf 134150351650836) (lf 15906676901) (lf 15906676901))) (node (node (lf 80999653353768227677749252) (lf 1008895937332641822) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 864777994974527518) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416009) (lf 16845930564) (lf 5436416009) (lf 5436416009)) (node (lf 17248690353) (lf 16509747304) (lf 17248690353) (lf 17248690353))) (node (node (lf 936828446616682632) (lf 15033983072) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1581233) (lf 8265096203806836424750) (lf 1581233) (lf 1581233)) (node (lf 16309182611) (lf 1071953478740197424) (lf 16309182611) (lf 16309182611)) (lf 3285391)) (node (node (lf 118208171532423) (lf 7822284257551779889168) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 1130485978969063432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 81372987424776) (lf 6510321741) (lf 6510321741)) (lf 3178809))) (node (node (node (lf 10134610055) (lf 3342721) (lf 10134610055) (lf 10134610055)) (node (lf 99517413499013) (lf 8264925057125391384604) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 738675560972320788) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 11006705700) (lf 16577847527) (lf 16577847527))) (node (node (lf 17043571204107) (lf 810743601377476654) (lf 17043571204107) (lf 17043571204107)) (node (lf 1433647) (lf 6715425585324827770924) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 16846340214) (lf 59928820162629) (lf 59928820162629)) (lf 64329148440629)) (node (node (lf 29139004497941) (lf 6641530507245635469328) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 12080218164) (lf 1482805) (lf 1482805)) (node (lf 7986667603) (lf 138005219033144) (lf 7986667603) (lf 7986667603)) (lf 3293455)) (node (node (lf 31337759285257) (lf 7379400274593406222360) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 85221278810120) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 891787497708126216) (lf 15101321431) (lf 15101321431)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 84122774184073) (lf 7084261376612771282968) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056383) (lf 1130534357481406472) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 7674737322161552801800) (lf 1826975) (lf 1826975))) (node (node (lf 13356032135) (lf 774708755769425936) (lf 13356032135) (lf 13356032135)) (node (lf 10846928735012479320070) (lf 7822230220953321111580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115943860034904130) (lf 1130500273425743892) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15503777959) (lf 11140530214) (lf 15503777959) (lf 15503777959))) (node (node (lf 81604190059559036492267526) (lf 95668450983982) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026184060943) (lf 7379517379178834346028) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344237589254090412032012) (lf 90170355810340) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443416757)) (node (node (lf 46732801187861) (lf 7822122127965194256400) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 7379562420672666271798) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 107762542248004) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3522833))) (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 10478020865789331144716) (lf 7379508360984463310872) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559197) (lf 137998104985612) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 135249326424076) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10268778629) (lf 10939924496) (lf 10268778629) (lf 10268778629)) (node (lf 11879620745) (lf 954848888547278876) (lf 11879620745) (lf 11879620745)) (node (lf 12027664485213765386246) (lf 1130493676490096662) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 59930162339885) (lf 13153894456) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 11745353871) (lf 900827140743299136) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651750) (lf 11543347244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 999913480043151502) (lf 882796796832153638) (lf 999913480043151502) (lf 999913480043151502)) (lf 17249001717)) (node (node (lf 117110136283269) (lf 6715389541134645952528) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675319574676) (lf 954868679756578880) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510256201) (lf 1130533262130511942) (lf 6510256201) (lf 6510256201)) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 86441664369572064459407374) (lf 954846689524023320) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 10403037198) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 7305703364793423233038) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 878297595318222876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 94568603549726) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874311) (lf 11007123492) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958063) (lf 129755660517446) (lf 1958063) (lf 1958063))) (node (node (lf 10035389090457605750792) (lf 622659) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1450159) (lf 864786791067549742) (lf 1450159) (lf 1450159)) (node (lf 15101206729) (lf 138000520904752) (lf 15101206729) (lf 15101206729)) (lf 211114890362944)) (node (node (lf 118207768879251) (lf 7379508356586416799760) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 14362001484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 134150821412968) (lf 1827019) (lf 1827019)) (lf 3359023))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 29140078338053) (lf 7379472334386467536924) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115624304816) (lf 1062934733740933134) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892455) (lf 108861718052886) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720901) (lf 810742501865848876) (lf 86321394720901) (lf 86321394720901)) (node (lf 90673421238059478307602444) (lf 109961766567966) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614601) (lf 16846028880) (lf 114912455614601) (lf 114912455614601)) (node (lf 140753327751344) (lf 140753461313646) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1204243) (lf 6641512492847125954576) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 8264961099116549947444) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726246480931749908) (lf 107762541953080) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3547567)) (node (node (lf 7896026205551489900690) (lf 7896107262643771342864) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1405154423445291032) (lf 747682759421771784) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101305045) (lf 96766150443016) (lf 15101305045) (lf 15101305045)) (lf 3391803)))) (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 84122707067016) (lf 6420241640352802766872) (lf 84122707067016) (lf 84122707067016)) (node (lf 1400987) (lf 698136016963354636) (lf 1400987) (lf 1400987)) (node (lf 12987084341976450695248) (lf 82472767504396) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 9739988966106397196292) (lf 878297594512916496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 819740899189112860) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115943859833552900) (lf 891797948303196180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1621353597059760200) (lf 11140923430) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731956875) (lf 11677491246) (lf 9731956875) (lf 9731956875)) (node (lf 34637770711055) (lf 8264961094718503436332) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027415695) (lf 1130512369127571492) (lf 14027415695) (lf 14027415695)) (lf 7986896983)) (node (node (lf 99516339626131) (lf 6346391609265000529936) (lf 99516339626131) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 8265006136212335362102) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951430) (lf 1071964473856475204) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3375389))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 85837127663780156267462668) (lf 819738700165857304) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864795044384964764) (lf 936833944040112140) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876163) (lf 82472901722126) (lf 1876163) (lf 1876163))) (node (node (lf 110511187435657) (lf 711652308504789016) (lf 110511187435657) (lf 110511187435657)) (node (lf 11141415048) (lf 7896161312436369653788) (lf 11141415048) (lf 11141415048)) (node (lf 15503794375) (lf 1130500273559961622) (lf 15503794375) (lf 15503794375)) (node (lf 1639370194458083372) (lf 15972810808) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 26939175854093) (lf 1008911876090257472) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450033) (lf 117659287601196) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 936839992360697894) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2015476)) (node (node (lf 7822230218758660702340) (lf 7822194185559232315408) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 7896161332227578953792) (lf 1499191) (lf 1499191)) (node (lf 1549285556453179416) (lf 1130538759688732742) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 999903581552459918) (lf 117657945423896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 747682759824424974) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 96766955749396) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957888523) (lf 13087506460) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941055131661) (lf 95668115193886) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416069) (lf 11811553307) (lf 5436416069) (lf 5436416069)) (node (lf 16040960177) (lf 129756331606096) (lf 16040960177) (lf 16040960177))) (node (node (lf 114908697059469) (lf 14227767363) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953460909) (lf 105564793733166) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 1130512369932877872) (lf 5839167571) (lf 5839167571)) (lf 17248821441)) (node (node (lf 100615582834823) (lf 7379517363785671557136) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505322663) (lf 123159664394326) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 1071986464089030764) (lf 2056403) (lf 2056403)) (lf 3244337))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (node (lf 10773348927598900822020) (lf 8264916049926136627228) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441922736) (lf 1098963530759962638) (lf 140750441922736) (lf 140750441922736)) (node (lf 7047274535) (lf 1153003976569323542) (lf 7047274535) (lf 7047274535))) (node (node (lf 6346382602072256233604) (lf 900827139401121836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 117658348077086) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514207752328) (lf 15838961772) (lf 110514207752328) (lf 110514207752328)) (node (lf 16443662547) (lf 107759119401016) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 684626313297985552) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 8265006135112823734324) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 114359611818040) (lf 134704470204565) (lf 134704470204565)) (lf 3227913)) (node (node (lf 1253401) (lf 1008885487811264528) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 137997836550152) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 114358336749576) (lf 1826911) (lf 1826911)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 237595) (lf 7822194189957278826520) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 10403020812) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942032) (lf 9395699724) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740205143287027277828) (lf 900809545336029200) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15503646887) (lf 864776895462899740) (lf 15503646887) (lf 15503646887)) (node (lf 125908377182341) (lf 85222084116500) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449976939) (lf 11811618864) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671497359) (lf 12080930868) (lf 10671497359) (lf 10671497359)) (node (lf 91277957943850287122169870) (lf 7822284272944942678060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966988943) (lf 1098968479434702884) (lf 14966988943) (lf 14966988943)) (lf 7986667575)) (node (node (lf 99516339658901) (lf 7084261372214724771856) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 12214435894) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553853078) (lf 1107993270875504708) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3490077))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873428) (lf 864774696439644184) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 1071941932861472780) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 96766553096206) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 954846689523949592) (lf 1138699) (lf 1138699)) (node (lf 3154485291) (lf 123155772080156) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 1130512368188047382) (lf 14430036103) (lf 14430036103)) (node (lf 1957999) (lf 108864805060676) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398543) (lf 13087801408) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 98967723868206) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395921) (lf 1062940781927301158) (lf 53331750395921) (lf 53331750395921)) (lf 2056427)) (node (node (lf 30238650343447) (lf 6715398548333900709904) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 123158187999296) (lf 31339772698647) (lf 31339772698647)) (node (lf 679963) (lf 1130533262801600592) (lf 679963) (lf 679963)) (lf 3260711))) (node (node (node (lf 11074183301) (lf 3260783) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 7379409283991684235292) (lf 319523) (lf 319523)) (node (lf 35738222010417) (lf 882790748645785614) (lf 35738222010417) (lf 35738222010417)) (node (lf 107598678076773038304034852) (lf 114359142055956) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 42334217707533) (lf 107212987531294) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416805) (lf 7379517371482252951582) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899512329) (lf 1269816) (lf 4899512329) (lf 4899512329)) (node (lf 17248919761) (lf 140751448047696) (lf 17248919761) (lf 17248919761))) (node (node (lf 114910844559501) (lf 15033172003) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953460909) (lf 1008901980485681198) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 138000521297968) (lf 14295916691) (lf 14295916691)) (lf 3219847)) (node (node (lf 118208171532435) (lf 100065222246416) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107989974220161174) (lf 1130481580922486792) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956932425629850) (lf 1130538762775740532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 12148056197) (lf 783712102170083356) (lf 12148056197) (lf 12148056197)) (node (lf 614467) (lf 9932333076) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 107763145932836) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907278172292) (lf 11544059948) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 783720898263105580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12175328511995280900106) (lf 16375832692) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16309182643)) (node (node (lf 15944596496403) (lf 5829873768000938803216) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308953267) (lf 7896107282434980642868) (lf 16308953267) (lf 16308953267)) (node (lf 1098995421161226388) (lf 130852286480440) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244301)) (node (node (lf 31337759301641) (lf 123154966773776) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 1130512367248523272) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 140746616209416) (lf 778327) (lf 778327)) (lf 3473729)))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 1138823) (lf 1138823)) (node (lf 1286299) (lf 783709903146827800) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 1130494775330652172) (lf 4094074909) (lf 4094074909)) (node (lf 876645) (lf 9396092940) (lf 876645) (lf 876645))) (node (node (lf 110511187370119) (lf 954870333050617872) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 105563585773596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 1130537656821645332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943787) (lf 11812012080) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 954863182198366262) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971407) (lf 900814488574951468) (lf 131403384971407) (lf 131403384971407)) (node (lf 14966907023) (lf 1153011674963247140) (lf 14966907023) (lf 14966907023)) (lf 16577781975)) (node (node (lf 117110136316053) (lf 7895918111459421437968) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460757) (lf 123157516910646) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167513) (lf 1130517868967493702) (lf 5839167513) (lf 5839167513)) (lf 3440927))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 10551816850382935736334) (lf 105563317338136) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516151) (lf 1130484879860072462) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 134149948997646) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 878288799225069596) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 7084324430306089467934) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 1130533258909286422) (lf 4899528773) (lf 4899528773)) (node (lf 1958123) (lf 135253084520516) (lf 1958123) (lf 1958123))) (node (node (lf 44533509398537) (lf 13422362659) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524526737) (lf 7896026214343152943150) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027399313) (lf 1098969578946330662) (lf 14027399313) (lf 14027399313)) (lf 1720445433782452286)) (node (node (lf 47832447049751) (lf 7895990169053459496976) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258007) (lf 117661166649416) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810635) (lf 129752774836328) (lf 1810635) (lf 1810635)) (lf 3375405))) (node (node (node (lf 1006706695) (lf 3539315) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 6420241642551826022428) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601592) (lf 936833944174329870) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 135249863294996) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 10603749406) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90671650296583557193433100) (lf 7822284265248361283614) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874249) (lf 13288128539) (lf 57729796874249) (lf 57729796874249)) (node (lf 140753462198480) (lf 17180917864) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7674638247921714299016) (lf 5756068777307456864272) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1450129) (lf 116559910174766) (lf 1450129) (lf 1450129)) (node (lf 1744981) (lf 1098975076504469552) (lf 1744981) (lf 1744981)) (lf 3293443)) (node (node (lf 118209782210711) (lf 7896071233846752313360) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558581) (lf 10402988040) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321693) (lf 666607515399782408) (lf 6510321693) (lf 6510321693)) (lf 3211577))) (node (node (node (lf 11208351879) (lf 1335363) (lf 11208351879) (lf 11208351879)) (node (lf 125906229502117) (lf 95667980976156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 1130493676355878932) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 129753378816036) (lf 16040911047) (lf 16040911047))) (node (node (lf 25839664226315) (lf 878301994572759086) (lf 25839664226315) (lf 25839664226315)) (node (lf 26941189349415) (lf 7084360466799689891884) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 17181139072) (lf 44535388872717) (lf 44535388872717)) (lf 16443662549)) (node (node (lf 46731190542357) (lf 6715317483540607893520) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 7896161325630509187124) (lf 31339638579237) (lf 31339638579237)) (node (lf 7986667591) (lf 891820488761327684) (lf 7986667591) (lf 7986667591)) (lf 3375377)) (node (node (lf 1677893641) (lf 702645109854011416) (lf 1677893641) (lf 1677893641)) (node (lf 2056381) (lf 137997836943368) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 74773770469384) (lf 1843423) (lf 1843423)) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 84122707067016) (lf 7379409281792660979736) (lf 84122707067016) (lf 84122707067016)) (node (lf 1466539) (lf 1098963530357309448) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 936823496263729160) (lf 1843297) (lf 1843297))) (node (node (lf 1122313) (lf 774698305241579536) (lf 1122313) (lf 1122313)) (node (lf 10847144912193109418018) (lf 8264952078723155656732) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926090784102505085681668) (lf 85222083723284) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720617126) (lf 107763280150566) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9961448974183116652550) (lf 107214061273134) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 25841409253391) (lf 819749695282135084) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 137999715598372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 134705544077493)) (node (node (lf 86321931657363) (lf 7895909104260166680592) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864357) (lf 864791189114060854) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 138001863475268) (lf 135804116164807) (lf 135804116164807)) (lf 3277079))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 10478164980977407000588) (lf 7822230218754297856024) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 882790748511567884) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 140746884644876) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370117) (lf 9664225296) (lf 110511187370117) (lf 110511187370117)) (node (lf 96768164659336) (lf 963856087936237596) (lf 96768164659336) (lf 96768164659336)) (node (lf 12027736542807803314182) (lf 747682760361295894) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1639370194860933164) (lf 13959299128) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 6420178585566483398790) (lf 105558217089088) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 7896161321232462676012) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074081079438) (lf 1130511269750145062) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 17181884660)) (node (node (lf 6641530511650192507012) (lf 7084324422609508073488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098977826827436180) (lf 963875879145537600) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510256153) (lf 1071965573368102982) (lf 6510256153) (lf 6510256153)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 855771350710796430) (lf 963853888912982040) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 16845488142) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 792711606722494478) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 900827138327379996) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 7084333437505344225310) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028807) (lf 16845668388) (lf 7047028807) (lf 7047028807)) (node (lf 16040943791) (lf 135253218738246) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389090457605734408) (lf 1597516) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751783057) (lf 7822284274044454305838) (lf 106114751783057) (lf 106114751783057)) (node (lf 14027399313) (lf 882802294390292528) (lf 14027399313) (lf 14027399313)) (lf 2105569)) (node (node (lf 87421443301511) (lf 810727102864588816) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418983) (lf 15033172044) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056415) (lf 138005084799080) (lf 2056415) (lf 2056415)) (lf 3457327))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 55528894341157) (lf 774704902915325980) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231151792) (lf 1130533258372415502) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449944167) (lf 114359276273686) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 864785690951942188) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 954849988058906654) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 851995) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986913395) (lf 135256305746036) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 6715299469142098378768) (lf 1543675923) (lf 1543675923)) (node (lf 7717953587) (lf 100067638165556) (lf 7717953587) (lf 7717953587)) (node (lf 134704470319301) (lf 138001863180344) (lf 134704470319301) (lf 134704470319301)) (lf 3490055)) (node (node (lf 7896026202252887867526) (lf 109960827043856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1405158271937331224) (lf 1130494775062216712) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101304989) (lf 9127264264) (lf 15101304989) (lf 15101304989)) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 10268885128) (lf 6641602569237720039448) (lf 10268885128) (lf 10268885128)) (node (lf 2056363) (lf 698139315498287116) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942032) (lf 90169349013516) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740205138888510980100) (lf 819734301515366416) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745419399) (lf 7822239228152575868956) (lf 11745419399) (lf 11745419399)) (node (lf 125908377215173) (lf 1130512368053829652) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621353597059760200) (lf 134151559610406) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87420906365063) (lf 13087653934) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 100067101294636) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966988999) (lf 90170356203556) (lf 14966988999) (lf 14966988999)) (lf 7986896951)) (node (node (lf 117108525670547) (lf 6420178585559972954128) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 105565330604086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999917328870719638) (lf 1130534361507938372) (lf 999917328870719638) (lf 999917328870719638)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103914386137229) (lf 8264961083723387158552) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 85221547245580) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 7674521152677973508110) (lf 1876131) (lf 1876131))) (node (node (lf 13490069641) (lf 774702703288090648) (lf 13490069641) (lf 13490069641)) (node (lf 11812520072) (lf 8265096193911231774748) (lf 11812520072) (lf 11812520072)) (node (lf 13490512007) (lf 137998776074262) (lf 13490512007) (lf 13490512007)) (node (lf 15906726061) (lf 16375513144) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361898509) (lf 12885426211) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416622125) (lf 123156845821996) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 1130517866820010022) (lf 1712209) (lf 1712209)) (lf 2097398)) (node (node (lf 7822230220957683957892) (lf 7895981161854204739600) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772796967) (lf 8265096213702441074752) (lf 31339772796967) (lf 31339772796967)) (node (lf 761931) (lf 114359612014672) (lf 761931) (lf 761931)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 123155503644696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 1130494775464869902) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 9932570644) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932939) (lf 878297595452440606) (lf 42333143932939) (lf 42333143932939)) (node (lf 24741897609229) (lf 7379508364282998194206) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 11812429872) (lf 57729796874309) (lf 57729796874309)) (node (lf 17248936145) (lf 130855843250256) (lf 17248936145) (lf 17248936145))) (node (node (lf 97316511015049) (lf 14228676692) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686289) (lf 900815588086579246) (lf 11879686289) (lf 11879686289)) (node (lf 7718215763) (lf 936845489918836784) (lf 7718215763) (lf 7718215763)) (lf 3162371)) (node (node (lf 118207768879239) (lf 819734302119346192) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968320663) (lf 698134917183275016) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728667) (lf 1130537662727225452) (lf 1728667) (lf 1728667)) (lf 3309873))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 12148121765) (lf 94568469331996) (lf 12148121765) (lf 12148121765)) (node (lf 140750441906352) (lf 1130537656418992142) (lf 140750441906352) (lf 140750441906352)) (node (lf 7986864231) (lf 91270471270436) (lf 7986864231) (lf 7986864231))) (node (node (lf 702640716170477700) (lf 94568939356204) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 6936768500368374268044) (lf 123155906297886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114362699792520) (lf 16846258284) (lf 114362699792520) (lf 114362699792520)) (node (lf 16443662515) (lf 108858631045176) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 7822104113566684741648) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 105565196386356) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 138002668585016) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3293449)) (node (node (lf 13745439023113) (lf 9664299024) (lf 13745439023113) (lf 13745439023113)) (node (lf 516147) (lf 882790748243132424) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 9127657480) (lf 6510338135) (lf 6510338135)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 253979) (lf 7895981166252251250712) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 16845471756) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668560) (lf 107761535320076) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 84122371432583) (lf 79169937760272) (lf 84122371432583) (lf 84122371432583)) (node (lf 15503515783) (lf 7822284264148849655836) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276696404162) (lf 1130533258775068692) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449960523) (lf 107763951239216) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745239183) (lf 12080144436) (lf 11745239183) (lf 11745239183)) (node (lf 97318524477583) (lf 7896071249239915102252) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730767) (lf 1130537657895387172) (lf 16040730767) (lf 16040730767)) (lf 13798700558169410289718)) (node (node (lf 117108525703317) (lf 7379409277394614468624) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322573477) (lf 7896161326730020814902) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 1130538759554515012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 990895282651873420) (lf 7822284261949826400280) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 532543) (lf 1130537656284774412) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 108861181181966) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 963853888912908312) (lf 1006739467) (lf 1006739467)) (node (lf 7181017131) (lf 6420241643651337650206) (lf 7181017131) (lf 7181017131)) (node (lf 8486466154191170060422) (lf 1130517865746268182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960495) (lf 114362363281476) (lf 7449960495) (lf 7449960495))) (node (node (lf 26939175837705) (lf 109964249628744) (lf 26939175837705) (lf 26939175837705)) (node (lf 1369121227842879504) (lf 7084369475098456277038) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750363153) (lf 1130533259983028262) (lf 53331750363153) (lf 53331750363153)) (lf 8658018415)) (node (node (lf 47830836387863) (lf 7379481334988652527632) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 954873077803089992) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765570287955020955674) (lf 1071971070926241872) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 352291) (lf 711654508132024348) (lf 352291) (lf 352291)) (node (lf 70922862534705) (lf 1130511268139532302) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443613413) (lf 9932963860) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957888517) (lf 954849988058832926) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926672416781) (lf 100066161770526) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 2056248) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248919729) (lf 15838576744) (lf 17248919729) (lf 17248919729))) (node (node (lf 114910844559497) (lf 15033720928) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879686289) (lf 11677564974) (lf 11879686289) (lf 11879686289)) (node (lf 16309215443) (lf 1062946279485440048) (lf 16309215443) (lf 16309215443)) (lf 3227907)) (node (node (lf 118209782145171) (lf 7379562399781945344016) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986125593821334) (lf 698139315229851656) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 76974940848136) (lf 1810525) (lf 1810525)) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 15369412773) (lf 7822203199355556839452) (lf 15369412773) (lf 15369412773)) (node (lf 680003) (lf 10403086356) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 108862657576996) (lf 7986798631) (lf 7986798631))) (node (node (lf 774704907479523460) (lf 11543273516) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8707709974640019669132) (lf 8264925065921484406828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 16846323828) (lf 1925323) (lf 1925323)) (lf 9224480056519836713138)) (node (node (lf 29139004465171) (lf 6346382602065745772560) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308920467) (lf 109963242962996) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653250196) (lf 138004682096696) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3162383)) (node (node (lf 1677910025) (lf 6346382606463792283672) (lf 1677910025) (lf 1677910025)) (node (lf 1548467) (lf 936833943771676680) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 7305658325498614562824) (lf 6376054815) (lf 6376054815)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 1302683) (lf 7822203197156533583896) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 792718755963994124) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 129751768203276) (lf 942181) (lf 942181))) (node (node (lf 13490004103) (lf 963849490866397200) (lf 13490004103) (lf 13490004103)) (node (lf 11879637157) (lf 900805692481929244) (lf 11879637157) (lf 11879637157)) (node (lf 1026937276495052932) (lf 1130538756333289492) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224444023324234301610) (lf 129754184122416) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 12215148598) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105872015) (lf 109962706092076) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040648847) (lf 792724804284579878) (lf 16040648847) (lf 16040648847)) (lf 16577781943)) (node (node (lf 99516339626117) (lf 86871082516496) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 900825483691229248) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272585) (lf 108862053875782) (lf 6510272585) (lf 6510272585)) (lf 3473695))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 10551960965571011592206) (lf 900803493458673688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 698140415144149006) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 135249460641806) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 774708756574732316) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 7379472335485979164702) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 1130534358420930582) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 140750642741316) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035244958226898321416) (lf 13422362691) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11879702701) (lf 8264961095818015064110) (lf 11879702701) (lf 11879702701)) (node (lf 1843409) (lf 1130537658029604902) (lf 1843409) (lf 1843409)) (lf 1720439936224313406)) (node (node (lf 84023517546404981246148614) (lf 8264925050528321617936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 123158724870216) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 138004547862632) (lf 2056413) (lf 2056413)) (lf 3391789))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 1400995) (lf 6641602571436743295004) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705601584) (lf 1130517865209397262) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16443547813) (lf 140747421515796) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720907) (lf 13087522846) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421238059478307651620) (lf 105563719991326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028745) (lf 13288824902) (lf 7047028745) (lf 7047028745)) (node (lf 140753462198448) (lf 135255768875116) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 936845489248256140) (lf 5829855753602429288464) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12953460881) (lf 117659421818926) (lf 12953460881) (lf 12953460881)) (node (lf 7852433477) (lf 1130537658700693552) (lf 7852433477) (lf 7852433477)) (lf 3350935)) (node (node (lf 118209782145159) (lf 8265006115321614434320) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813337) (lf 16845438984) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820749) (lf 6124994647185017716744) (lf 6241820749) (lf 6241820749)) (lf 3277113))) (node (node (node (lf 13355835527) (lf 878285499884830736) (lf 13355835527) (lf 13355835527)) (node (lf 125905692565637) (lf 7084360458003596869660) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 747682760227078164) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 134151425392676) (lf 16040911015) (lf 16040911015))) (node (node (lf 25839664226311) (lf 878307492130979886) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026184060971) (lf 810742496027377708) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 17181925504) (lf 59928820162573) (lf 59928820162573)) (lf 16443662517)) (node (node (lf 46732801155093) (lf 7084252365015470014480) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579221) (lf 116560312827956) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839052823) (lf 1130512371275055172) (lf 5839052823) (lf 5839052823)) (lf 3408145)) (node (node (lf 3825410069) (lf 85772107743256) (lf 3825410069) (lf 3825410069)) (node (lf 1564851) (lf 1062934733338279944) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 7305793433487435923464) (lf 15101321375) (lf 15101321375)) (lf 3227973))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 84122707067016) (lf 7822131139562495524888) (lf 84122707067016) (lf 84122707067016)) (node (lf 1466523) (lf 1130537656016338952) (lf 1466523) (lf 1466523)) (node (lf 6510338129) (lf 78074720927756) (lf 6510338129) (lf 6510338129))) (node (node (lf 40133315338247) (lf 878296495001272336) (lf 40133315338247) (lf 40133315338247)) (node (lf 10847144907794593103878) (lf 98966515908636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 137998641856532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621353597059760200) (lf 108862791794726) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87420906365067) (lf 11677319203) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049810471) (lf 7822239236948668891180) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 882795697320525860) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1103514964915290292)) (node (node (lf 99516071190675) (lf 8264843985735028801552) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 7822284278442500816950) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 1062957274601717828) (lf 118211661586583) (lf 118211661586583)) (lf 3326231))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 10478164998020038606868) (lf 8264952076524132401176) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 891797947766325260) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 792710503989641228) (lf 1925349) (lf 1925349))) (node (node (lf 13490004101) (lf 13087408144) (lf 13490004101) (lf 13490004101)) (node (lf 11812520100) (lf 1008892084881031196) (lf 11812520100) (lf 11812520100)) (node (lf 98531217821732469624815622) (lf 1130494776001740822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429720636300764741676) (lf 852024) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1187857) (lf 954868679756505152) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 8265096202707324796972) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159822) (lf 891803996086911014) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 17181884660)) (node (node (lf 7822122132367603810436) (lf 7379472327789397770256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 1008911876090331200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704851481) (lf 1130534361642156102) (lf 5704851481) (lf 5704851481)) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (node (lf 999886538786652302) (lf 10201169944) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 738675560569667598) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 82473304375316) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559947) (lf 107212853313564) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417261) (lf 783713201681711134) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 11141341222) (lf 4899528713) (lf 4899528713)) (node (lf 17248936173) (lf 140750776959046) (lf 17248936173) (lf 17248936173))) (node (node (lf 79724190736521) (lf 963886874261880899) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460911) (lf 7896071250339426730030) (lf 12953460911) (lf 12953460911)) (node (lf 15101206673) (lf 1130511270421233712) (lf 15101206673) (lf 15101206673)) (lf 2105537)) (node (node (lf 100615985504407) (lf 98965710602256) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968418967) (lf 117661971955796) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826971) (lf 135250333057128) (lf 1826971) (lf 1826971)) (lf 3178801))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 10773348927599370608674) (lf 7822194192156302082076) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140750441922748) (lf 1071941932995690510) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986815079) (lf 135249997512726) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293082253) (lf 878307491996762156) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 10603823134) (lf 130304007577765) (lf 130304007577765)) (node (lf 114362699792580) (lf 1269864) (lf 114362699792580) (lf 114362699792580)) (node (lf 13651122103080490516530) (lf 7674728336952530599984) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 10134659219) (lf 7084234350616960499728) (lf 10134659219) (lf 10134659219)) (node (lf 3691405331) (lf 864790089602433076) (lf 3691405331) (lf 3691405331)) (node (lf 134705007206597) (lf 108862053597240) (lf 134705007206597) (lf 134705007206597)) (lf 3178761)) (node (node (lf 7896026205551489900678) (lf 954842291477512208) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516157) (lf 792718755695558664) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 107761266884616) (lf 14832803997) (lf 14832803997)) (lf 3473723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10268868744) (lf 7379472332187444281368) (lf 10268868744) (lf 10268868744)) (node (lf 2056347) (lf 1130484879725854732) (lf 2056347) (lf 2056347)) (node (lf 123709958095056) (lf 91268860657676) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9740205143286557491204) (lf 864770297789153296) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503581351) (lf 8264961085922410414108) (lf 15503581351) (lf 15503581351)) (node (lf 117111478853765) (lf 936833944576983060) (lf 117111478853765) (lf 117111478853765)) (node (lf 197919140266056) (lf 135251071254566) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 9731956871) (lf 864790095440904244) (lf 9731956871) (lf 9731956871)) (node (lf 91276186993368266130636814) (lf 7379562415175108132908) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040730823) (lf 1062939682415673380) (lf 16040730823) (lf 16040730823)) (lf 7986798679)) (node (node (lf 117110136283283) (lf 6641539514444890226704) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 109963377180726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 1098986071620747332) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3440925))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 846763051944411276) (lf 100065759117336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 137998105378828) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 90169483231246) (lf 1925351) (lf 1925351))) (node (node (lf 13490135177) (lf 783709901133471768) (lf 13490135177) (lf 13490135177)) (node (lf 11812503688) (lf 116558702215196) (lf 11812503688) (lf 11812503688)) (node (lf 118210990497927) (lf 1130511268676403222) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676909) (lf 16509747256) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175854089) (lf 12886237248) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189365777) (lf 7379508373079091216430) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395977) (lf 91269867831334) (lf 53331750395977) (lf 53331750395977)) (lf 2097396)) (node (node (lf 7822230220957885309060) (lf 8264916043329066860560) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772796951) (lf 116561118134336) (lf 31339772796951) (lf 31339772796951)) (node (lf 761883) (lf 138002668781648) (lf 761883) (lf 761883)) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 1335331) (lf 6346391615862070296604) (lf 1335331) (lf 1335331)) (node (lf 864796144030826654) (lf 792718756098211854) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852564517) (lf 107762072190996) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957921293) (lf 810737553727979550) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 810734799445983262) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120437257) (lf 16845766704) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248936113) (lf 134154378182736) (lf 17248936113) (lf 17248936113))) (node (node (lf 114908697059465) (lf 14362001475) (lf 114908697059465) (lf 114908697059465)) (node (lf 1450157) (lf 109962840309806) (lf 1450157) (lf 1450157)) (node (lf 14430150867) (lf 1130517867491098672) (lf 14430150867) (lf 14430150867)) (lf 3187075)) (node (node (lf 118209782161559) (lf 7822239221555506102288) (lf 118209782161559) (lf 118209782161559)) (node (lf 855784546461073558) (lf 1130480481410842632) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056395) (lf 1130537662861443182) (lf 2056395) (lf 2056395)) (lf 3391797))) (node (node (node (lf 79187223900077411688054791) (lf 3408255) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11611185285) (lf 7084333436405832597532) (lf 11611185285) (lf 11611185285)) (node (lf 565315) (lf 1107970730014720014) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 96768029491236) (lf 7449927751) (lf 7449927751))) (node (node (lf 774698310208405636) (lf 107213927055404) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 6715398563727063498796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114362699776136) (lf 15973179502) (lf 114362699776136) (lf 114362699776136)) (node (lf 16577880275) (lf 936856481612562500) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 7895891089861657165840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 900818886621462580) (lf 16308936883) (lf 16308936883)) (node (lf 990909030104334484) (lf 16845176888) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326217)) (node (node (lf 31337759301653) (lf 116557896908816) (lf 31337759301653) (lf 31337759301653)) (node (lf 417835) (lf 1130511267736879112) (lf 417835) (lf 417835)) (node (lf 794719) (lf 130851011411976) (lf 794719) (lf 794719)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 221203) (lf 94568200896536) (lf 221203) (lf 221203)) (node (lf 4362575901) (lf 738675560435449868) (lf 4362575901) (lf 4362575901)) (node (lf 140752589652176) (lf 108861046964236) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9731907719) (lf 107212048007184) (lf 9731907719) (lf 9731907719)) (node (lf 100617059360903) (lf 7896071240443822080028) (lf 100617059360903) (lf 100617059360903)) (node (lf 954873085387358340) (lf 1071941933398343700) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040960235) (lf 108863462883376) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911371) (lf 13087703092) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221927) (lf 8265006130714777223212) (lf 131403519221927) (lf 131403519221927)) (node (lf 13624729743) (lf 1107975678689460260) (lf 13624729743) (lf 13624729743)) (lf 16577880279)) (node (node (lf 99516071190661) (lf 711647911062257680) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 116560447045686) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510272597) (lf 1153059506470518852) (lf 6510272597) (lf 6510272597)) (lf 3359007))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 7896071238244798824472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 1130538755796418572) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 114358739402766) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 10201096216) (lf 5033517067) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 6641602572536254922782) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 85222218334230) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 13154189380) (lf 7449927727) (lf 7449927727))) (node (node (lf 44531361882121) (lf 954873085252239432) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879702701) (lf 7379517380278345973806) (lf 11879702701) (lf 11879702701)) (node (lf 15101206729) (lf 1071947981182058534) (lf 15101206729) (lf 15101206729)) (lf 8657952863)) (node (node (lf 47832447000599) (lf 783705505100316688) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508503) (lf 13422395464) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 1130534362313244752) (lf 1827037) (lf 1827037)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 7822131141761518780444) (lf 417827) (lf 417827)) (node (lf 11806208975238779568176) (lf 891797947900542990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 129752305074196) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 963859941058854942) (lf 42334217805837) (lf 42334217805837)) (node (lf 59927477723173) (lf 7379562407478526738462) (lf 59927477723173) (lf 59927477723173)) (node (lf 7047094345) (lf 13154607172) (lf 7047094345) (lf 7047094345)) (node (lf 15906513073) (lf 16375513192) (lf 15906513073) (lf 15906513073))) (node (node (lf 792713258540826760) (lf 15033172035) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460881) (lf 7896161322331974303790) (lf 12953460881) (lf 12953460881)) (node (lf 14430134419) (lf 1130533260654116912) (lf 14430134419) (lf 14430134419)) (lf 3260675)) (node (node (lf 100615985488007) (lf 864770298393133072) (lf 100615985488007) (lf 100615985488007)) (node (lf 1107989974220062870) (lf 1130484879457419272) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321749) (lf 78074452492296) (lf 6510321749) (lf 6510321749)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 15369281669) (lf 7895990175650529263644) (lf 15369281669) (lf 15369281669)) (node (lf 1614019) (lf 16845537300) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 114360215797796) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 13087637548) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 95669054717996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663115) (lf 16509747227) (lf 1663115) (lf 1663115)) (lf 2007157)) (node (node (lf 46731190509587) (lf 6420169578360718196752) (lf 46731190509587) (lf 46731190509587)) (node (lf 8929043885775664726162) (lf 954862082686812212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 138005084799032) (lf 1761367) (lf 1761367)) (lf 3244303)) (node (node (lf 3825410071) (lf 6420169582758764707864) (lf 3825410071) (lf 3825410071)) (node (lf 1548459) (lf 1130517864806744072) (lf 1548459) (lf 1548459)) (node (lf 778271) (lf 882780298319167496) (lf 778271) (lf 778271)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 1269907) (lf 8264925054926368129048) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 76969572261900) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 130851279847436) (lf 843843) (lf 843843))) (node (node (lf 84122371432581) (lf 963877532305375248) (lf 84122371432581) (lf 84122371432581)) (node (lf 11208532105) (lf 7822320292945868685340) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 16845553686) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 130853695766576) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 12214362166) (lf 10671480967) (lf 10671480967)) (node (lf 131403384938639) (lf 954857684640301100) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845455) (lf 1130500274633703462) (lf 16040845455) (lf 16040845455)) (lf 16577650871)) (node (node (lf 117108525670533) (lf 6420241635954756255760) (lf 117108525670533) (lf 117108525670533)) (node (lf 846776247694688404) (lf 7822320312737077985344) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510272537) (lf 138001997692998) (lf 6510272537) (lf 6510272537)) (lf 3490079))) (node (node (node (lf 2483200005) (lf 3228009) (lf 2483200005) (lf 2483200005)) (node (lf 10551960982613777399830) (lf 7822320290746845429784) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516143) (lf 1130485979371716622) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 140747018862606) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 878296495806578716) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 774706002426953758) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 1130537656955863062) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958119) (lf 114362497499206) (lf 1958119) (lf 1958119))) (node (node (lf 10035389073414974177288) (lf 13423370312) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953460911) (lf 100067235512366) (lf 12953460911) (lf 12953460911)) (node (lf 15101206673) (lf 1107976778201088038) (lf 15101206673) (lf 15101206673)) (lf 2105473)) (node (node (lf 87421443301523) (lf 95667175669776) (lf 87421443301523) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 1008922871206674508) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 130852286480488) (lf 1810587) (lf 1810587)) (lf 3457325))) (node (node (node (lf 2617319431) (lf 3277175) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 6715389547731715719196) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705568816) (lf 85221681463310) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15369543845) (lf 90170020102166) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 783720904101576748) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421184014633310388236) (lf 900806791993557022) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614661) (lf 16845946950) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857723101360) (lf 140753327095916) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 936845489248256136) (lf 6346364587667236257808) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1466419) (lf 123156980039726) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 1107982275759226928) (lf 5704818709) (lf 5704818709)) (lf 3482023)) (node (node (lf 6715326495144419672198) (lf 105562780467216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 738675560167014408) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820701) (lf 7305586267904576503816) (lf 6241820701) (lf 6241820701)) (lf 3326265))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 7379508363183486566428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1130494775867523092) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 135250937036836) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 900815593925050414) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189316623) (lf 8264952087519248678956) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 747687708499165220) (lf 59928551661581) (lf 59928551661581)) (lf 16443547861)) (node (node (lf 29139004465157) (lf 7379400270195359711248) (lf 29139004465157) (lf 29139004465157)) (node (lf 29140480991253) (lf 117659824472116) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667543) (lf 936856485035114564) (lf 7986667543) (lf 7986667543)) (lf 3457297)) (node (node (lf 3825410057) (lf 6346391613663047041048) (lf 3825410057) (lf 3825410057)) (node (lf 1564843) (lf 1130533257969762312) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 7674728314962298044424) (lf 1827031) (lf 1827031)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p32070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef480e48458fd6211434445818ce61604253476da0060184421808f07af20943b643d587aa0ff41eb5025808a051c7f44f9d84a23e7280ec2532039408e0f281e3002a044c058502184a60ed41448fb50d1d1ec63d8877790ba1dda80fc0150022077a80ec66b00d20a223c2c8550f090ea613981a3074b0ea41fa83a4a03708542f784410e723c3c11f50198bfe12a42c55017839218042c75015832a179c2b850138a7a40462fd8612a01f2db4806c413082a2c020f3c1ff03f639320f1c1e7003a078a723d00d1c9a07dc723500d83fa07c4730500b82ce0692804c543200f1d1430a47bf90b21efa802c5290a42030409250038cd21a32800c65f04fd3ffe05c80ea9ffb0464016429b8896113414d449d88ee197c13f81a109393fee22483ce90e721cc1894617843a3d8430b4ff98fd621127fbc66b00da3fd63468ff38e9e20ea134c25100760b641344249843a111c78682491fe3059c0d54fef83420e8a7f6c0b902493fae2ff85d29fd302e40774fd9831a3f627f3c25b1fcb1a0414d4fe38b6e16ec29046178c06092230ac6170b6e18527f0c6010b153f7e1e18fdd90e21f5e43187d69fb711dc32d849d0bce15ac2304fd98bce11827aec44d1eb908d610d82349faf02e40764fd58442086c0764fd38aa21bd27e8c25d057600b27d9c0611f653f3e1da82889f9b1d9c3a7c74f100612927e5c01f0c753f2633b84a588e212927e3c5c70a453f161b584109f87096c33e863a9f830a247dfcf1f0ecd3ef604687a58f4a3eee4338768907f20fc3e5c85d0f953ee63458fb7850e3ed678f883a8f8f21943e34fb388e212940468fb1900621943b34faf9aee0e0c64d481790c6205a377c63b0e621bbc2e94fad882e116a243c46f090d3eae23884a09f531e8c7d3c86510053e9612882689f4701cc0584fa192de25940dd895c8dd71cc43754f9f88de190c26684868dd71bac2e94f9d8706191401f826a9f27190c268868c8fb30f8c3d688650fb13e4615c80bf02493e3e7c78139025638da7c7ce07026638627b0c167034d03d60e48601049903c6078801301e93c8e29981409d2f112c79145ad842a10e40d9823e8a0f182c22e8505905a20bc3fa446d843a0922125c5050b5a141a0d7c5bf0b6e092a0d4c1a9002a06ba235c46d07e611aa731c055092d1d4e2ab85110b191d463b4800f0ea61d42715c0bd01dd1e26305873b0acf21ac413431586723cf2043c8630f11002602e805f00c2016c0438137026a159c75f8e351cc63a5c74383151c56198c0044ec38c8a09a2004cec10012000414e8f929c570164760825b0012000414d829d079a39d476286450cce3b0a2b3c13700ba016c2b38e650a2238aa2b3c13700c2016c7c785671c6e3d847664f8f826a04dc043805f00b6016400480010ace3a6471b8e89062a3d6c76483cd053a199473b86450d1a20f43a987a504d20b647658f8d8daa1cb22b3cf8d00be016c7c78f9100b23d6c1e686d90e5915962b285670ba53e6e332868e863302fc18c81249ef3002c0008f789f330dcc2084f978e061caa7cac36b07a11f6e7be87da9037219441d47598eb2206c2d547dd90aa1f727c9ce750c8a3b0e346883d0ea61e9413482d90dae3b0a7c8c5111c613e3e09a813700c2016c1a18f5e9f1b04d409b806100b63d7a7c5c47709393e2623b825900ae00b27c3c55b0b553e167c0868c909f2194427450d8a1214342c385d29f0731a463385d29f033df441e4f7f8cbe015c24c47ff904a1ffa7bec8670f493dee2af8a3e8f57014c1ce81aa8ebb1d743d540c38442030a7bcc6430d1a3d0c2444f7790aa206a7bac26f00593da6288850f064d1d8e3d0860b0ec620c23cbcf690f2d3dce35983269ee3096c14d4f6f82ce077a782c5e51e093db609183269ed710a41194f6990da209a7b3c19f031a00b27b2c189033200b2119c5e704653d8e0c8802c9ec3145428e8ebe9ebf3a6471985111d2d3d76301821d0246092a7adc25b0d060a6a7acc42108cd3d5e3fe877390ba1dca7a7c21b1e9d212e42e884a9eab219c3fd4f538016000432486a7090e212c42e87fc903321b440c4f518f0220a23dec8690f793d3e21182349e9b0cfc2324f4b8ffe20943d44f498fa2218c3c74f478016000432184871e8b1a347a1c7fb10ce20f27a0c33f08c53cfe15c83229e7b10842314f3b84ba097c2084f3985720bca793c42f1e4d1d7e3af877f02811e363f7878190d21e323b0c7f502821d843c04f3784da109417647cf90d21f3a79ac47b08fa174a799c36b1e5d3cc620b8aa09e5f0ae421284109e5b109c795c19308c13ca611a8231084e06aa793c36107853c960cd820e9e4708740e382489e43196c24d4f1f90ca1eb222cc87708b21fde3b187f690671d3c419862290e721cc39d4f1d83960832439c8730f8b21643e247c390da1f0a78dc16700593c6610e824a9e2f153c2b84f1584e60aaa789c7ed1e2321b43cb4f0f90ea1e7e417879e90d721b44354f0d883e118a785c623107621944194f0988ba3c1e435886d0fd93c1621482349e0710c420b8213065a117406787f504523c063b087929dff084c06782291dfb050477dc78d10d21df2119c21b032a08ca230c21b0465117e23083e708bd3be610985db082e089a77bc2150be210cc11f4ef5815e083a779c3df085e117a778c4f50a41) (ReplayFast.packedGroup 6 0x41b286ec44708d1436e381856c9eaf192405a803d05aa036c7ab8486a1b315b40d54f9f89f23e7a242c55f0909435e7bb8808a1ab0fdc11a505d80d24172850d0a120f9434e86886188d1f41f478f868ea1a320ec867cfa71f91433634b8820a197190c14450c9831e05ba863c6410d19410601e9040a18b193424450c390763c7c84550c18c86216285fc44b04991dde3bb8104a17b1b0c29250bb85fe1ec285cc44b048942de05e80eca16b0db40b750b384b600b23bbc7770ea91a4624c84970cb615c2347c83b0c331a4430c868e9e4315ac79050b19a12342c2e943d9880a0f62857c603048d429e7a1906ca1433ed4836509989ee149a83ec06520f941de3358286a0db190c345506785960df43ab504189f63e7a81ac72f0dd21cb2814c0670f6d408e32b8498a043059c4344fb98b8217242914f298a4611ec793c4f700593bfe06e802c9d871d2c235480d8bfa3c623d8c1050f620a1a3dbcfc90cee0bfc40687b7050d21b63a3846a90d307840f2844b0c063c62433c6830969219627090a690c701e4811485f8cd640823b6c4c90ed9127612c849c90bb086c794485b883a3bfa42cc66b1f7121563359098907319bc820483780be41b2417c06d206920b62629076904b016c83e482380be410a410c477205116062388580903f01b4833481d84a23b0a113c213044d08ee10a823a84830854120426784a2099a135c25104d508a610982288457084c11542238426088a112c2130449120e2378482890b11bc242448b88de122a40ac3db1e4d090e10a8242847f085411f423d842a08f2141c2530505129e23884a6850f094c143428584a60a123fcc4d121411e863fc87a08f2b1fe43ca47838ff21e0a3f3c82f0fcd01be417806e8fd720bc41647df8fd61f7a3b7c7eb0edd1f8e41287e28eb720943ad480b904a202a3bcc8250ef1204e42c88148eff21643bf47d190c61f423f2c8690fc91d5e4348756902321a440947e990da1fa23e9c86d0fa5203e42a885e89e7217427942b790ce0ada3b8c8670ee11d36432874c8dcf216c37346539072194a311c8370c4516d641185b48fd320742da47e7904216d23f2c81f0b6913ce40784f28fc7204427943f18fd20fc23dcc7e507e11d963f383f08eaf1f8c1f842b78f720ada037c76500dd003e3ab800e8eab1d54007474d8e9a003a3adc75b001d418e10d9062a0a7019c829504580da4112827c4c7209d0a6e12d829aa00309648004fd38e623f4a134c64b04d13f260368fc881eb087407a4e6388ee398a18ac44506290c6603d83189e0b086c782416f843e05ba37ac7310de90b1612e82c4845f086c1174231843608c211bc21b046d09fe12c827e892f11dc24b469d8e661a7225ac47909690dde12f8376848f0874123424d843a0932122c21d0489126623b8498892b11dc24a48498cfe21227adc0831eb53dfe23b8f7ea15b19ac17b5031880a0ffc1e844a18cd211c481884a0a15706fc01642f789a22182144c66b04a6425c14442f185e20fdc17b50a98b76149a853c04b08f2196c24c50a58d861b7a851c1710411409e2689026a1430104813509f8096139a40dc5b70b76148a3d6c6690f5a206c801509d8cae416a799c4491e651e4e3c983f1105e1fa2401c37903551ede3f587b68f5b094c23887ad10060a2425383ab0aee07927dbc2531f360c047db4fb984a60c047dc509b8cd23fca430c0411f263d0c81347898bde1e223c3c8610f0d426604990979f6a1a3284ac6430cd23fd2849c5c90b2942462ff858ea04f11bc3219026a11f096c155508d8f1a115a83fc47120fd12262378488a117094c144505d84a619ac82e504184a6414c1869040a11319a47e65087825202327f2c07f04b60f347f250858cd21292841c03303f6023a840c11b005941fe2be84a6a05b094c816507d8cd6410a83dc0bd0ba541e632186650d1541de32090029ff31dbc7fc868aa0eb3fe43b750738ff6023a838c16503e206f2837c51b0ba5212623c80810b1212d2294c8671091149629285c30a5141b61da87d901251dd64328774a0af0b5432484ff20ad41ae3e383348fc321b43f083f0a087094c82150698d261a9281ac57d2069128e23884a2a06b11c433b903520cf0ecc8225065808e02c281ec06d207a41122bac71f07a915ce2b985b90ae940e60369038a07b40f43db449b88ee126a81ad035094d201e0828777100d418e2f38230a0c317242e1858a8f8f1f1c3d6505f876e1c5282ec3b30511416e23b8051093140e681c903501254166030903fa07e023a049c2530125415e34986a6a06b40d440550558cde1ae2829c66f094941460e7820ca09f018481c43c5878a0f2c20848618fd6218241ac867106a188a7e7c25300be024e33a8fce812302440008092a09b11bc01b8488a09719dc7d950498f021e627ddc2c108211fee7dd87faa08f00dc2c9504584a619dc1444fc184a607cc1d98fc10121410e17f8286a083202c81a8286a07f1dbc81ec7eb101a3f2281dc04d1ec140e623886730af6129a422c8450f6d40761d983870fb2407281bc66b076640747da9032a06b20943da42e985d203ba819c63f0d1940c6346902f9f4e20ea816c301050d164e237864d0aba12222c8c5910b82164a815c54f0b1d40a6374865b0c75409e2af84889e4311dc790400580ba06f4002808e877b)) (q (ReplayFast.packedGroup 6 0x87c10d8c25184e305c324829f18422f34616803709aa0184334868b107a210c7aa83d70912023c2ad81eb03f2069c6065235986630c431f83f908160bcc60e821f0802088460c8323060223841698c1704b23e240168c2508f2309c03684bd10b1238610f822111c2237c016523385a6305a918c221043e3e24612802f0092014c5e68c0d09aa1a2c42183d7245e07e4610522f811e45840308c0b245b1444613522b81ae08a2914c28b0559489e0cd820a84ef0aa412c802d04ee18ea912c20b00a60aba911c9b90b4626d2910c6570caa15b290fc6010e3e076c2c750bd8a7212a409190bc8fe31f5c3f8521d84ba096c19040c18bce030405c85d307f608d290dc5db230548660e981d90059485e2f782130bb61f9290ac39d23d1484e15f8326a4231a8c3508f0aa41f112c30081db08d948362ed91f8a417112c0e38244a41318040e48246a40f18040e4846ca40b112c0eb8244a407176c8fc92019ea2182a171c5c90b86163a16fc2e307d60b7a8fbc34323ed47fe4358f110882473c12086b301ee14aa849c5ff212614aa8fec54f0bfe12a480c858d23f71c240d8901aa3f310740678228a3ef0a2c19251f5821e12cc29251f3818a03dc0ae4f0b9e161a2a8f8c4b3005947be054835b055d3d8e2db85bb1ec547b61fb91e2a3c3105419691e0a3d702a41ad8160a3d3197413f43298bfe12cc295432586520ffc19251e78bfe070c2c751e5832a418a8e5c4272395478e08a86c306920c9a8f0c2b305c1477e14583d4a3bb06542b751dba0620c8a8ecc5e51e59475e2ab816ea3ab0d6443651d3888a3d028e8c44508461d2423351cf888217dc39d51cd89ee030a8e5c193045d470622291c082d31bc40b44f7381ee3dca8e4c7471cd1471e0b8820ea38b108c23351c386b211aa8e0c3451e1946fe2f2860ea37b15040af51bb87de0b241c64f638a8246ea084c0a9041a055c107816700f204247b151bb8d86045429351b98152083a8d5c4f7235546de35786ad0c7546d621a87388c2b1d1429e8614a367110c23151b18362428a8d6c0e5235946be136839ea35b037c01651ab8216030a8d4c36b0745469e38481b107a93f761e18fdd0e7114fe3a2853ea34b066c2b851a38bca3c14230804d01c2061401651a18fae1e6a8cfc65b0931183e2fd853d0c1d46662149198a33b1b0c191519b8aa605ba8ccc5e522d9404e2f29012a32f064c1d1517d84da0e8219cc421067245f28cac54f0b19464e258863aa3230d4c436453f8a7e18528c7c19b0745463603d802ca317026415751878bca461a8c4c74908d1461e3a59012a30b110439c8f0f0481460e0bc8226a3031014177517f834211823f3c7e710e945f62228468a2f71c4c39c51798e9245ba8bbc3610fc145d62fc8610a2e710642ee80d722e3060c115516f8bc618421abc35708d545b60738234a2d70154811516983621c241e9516785160c828b2c5e51e9d3c8e2f282349cd3110c2334df581a603fc19782411e46377e3bf879c9bbb39a46ef806d00d637726efce691bea01a46ef4e6980ba017c0308e689f63017c2638677011e3ec425351638ca24492898d131070a1f6a8b0c05b025e022a891c1f922461e94048515f808644c47a585929e3701e478d515da24a04d47de416982d20dda87bc07b21ed1d9632280350ed21d9c7be8f1f103a09ac83b841905661d928adc08f001202423b2c66b00be41dc8458361086e0c4c3e28764a18b19ac839c6450d15409e83985928ff700cc84187fb204d15862b090c4a2b300dc3b651578cd61a32185c66b1f250c1632280350cd6016c3b487671efa3c7c40e826b104a41dc845836108320c1418587e10f760b828aac03309a6443a24dc65f0935200e3288802a2a7180478c5151809e056a376c6ed06ed453e3ee83e2a29b014424b514b8c8a44928a4c65f00ae3e2a8a3c08d22270f5c88951458cd2132401a91438c8a44e28a0c0311f651a6e34d82c4a27f00dc047513d8c8a19947c29124a10f00c402d90868937015c24d513b8062199409b91399ff2023289bc30d20ed44d624e80eaa267137c82d41ed83da023a7fac6651fe93c8602a8f20a0df145c837502d8ce240b2411c671104544c61c29130a25719c40188129225544c6327826aa25f0dac1e947db8fb60f8a896c67100be04c4895c30d011a3efc143512989861a2a893cf45090d449601d82d11f49448e020838304d5448603483b3211542ee05a812b2175447e036866b0c8612f47fa5115808612f488a826aa23b441441e511b86d611241e9483f866a20fc30c51198b6e163a88bc1c302dd44567be883d2005444e42186189fd7153c7f550918a9e4242888c0430ca2443c1c188010eba09aa887c55f091144364f18969036a26523acd07f0afa1d64404510b8cd644267ce91078c8a3e12882cf7d04d5440e1d990caa203010c322868b107a3df47d290ff858e409287ec66b20d9200e021848904d6156c40150a18cd6428287dc7d5078543e602f9082890b010424250f7863e19f633e8f70a1eb00b40e88124a14f429c82050f388960f4a86bd0d71f5541fe035907e81771a6405d50f188861192877c7bf0ec9201e03390530606201a876c36b073d43ae160863aa1d317042e48526a1cf199417b50e59e861862871c3030d7143862b58f8a817702ec16250dfa1a2) (ReplayFast.packedGroup 6 0xc9c245874f0d261dc45e6813920ae2fd44238f69109e41545f847718092330a3a7cc0100923442245c649005e086c1698fa50f461e9c3d4884f10961ffc3b88c33180213fc0238a650e9e122a3b8c64908fe1a4c35c90570d4e19bc916924281b700bc06d8771179a012c0248c25117e305c32483351f4a1ede7be87c88ee30b5419a87c90a523df482b82690ed71dac02b804b17bd1dae5f680491a0d036e6198c0105aa012c6c584ff014226a2003c40b080209dc19382f9007600bc00388bf0f6e192c7d287a30f4e213c3e583350816100417c813b026a30ac6198f690d261ae43378c26800f102c2008277064e0be401d821f04423e24003813b026a30ac61987711ed21a4c613866f00c21ae4252880b10ad001e0298221043e3e2417c802f000e036c3b5877105aa0cd43e487cd0a520f5c82b808b191207e46b14771984a12fc3b8476b8442087c7c4876b0119036e17c8c331b160b546df84d5107d001e110821f1f12001c06d80910ed71da43b58f550f960cd416a8c25181a19248aa40db8442087c7c480db03fe1a4c6108d6305aa13fc7a940db992e07e46b9400780c2001c3b880db1b1636942678bfd8a2236d23b8cc25184e133c2888c2a81b70b5419a87c90a521dc482b80db1af6144492147b7805e17442e385bf0b9a22fc60b8d11026a0cd43e487cd0a521dc41eb90571a0e015463c86a50116001c03080db216213f42888e768d4b07e4681427784ee330c3db827719de1a4c45f864b04d21e9c42586a48f6f1edc01d827719de22fc5e68c170c9600bc7d28f7d107a30b433284dd0d151ede3db8c1291df088410e923a8f6f00ec02583f908160bcc13b8cef0d2622fc110821d0f6e192c13487a710961f2c82b86a7248623b491d8c5291db0c0c09583348f6f012c110821d1a0e13fc579830301420494623474f8146325c0bd8a1084ef33bc01d83f908160bcc02980490442087c7c4802f04e609dc3a78bed1912088410f8f891ac6360c0fc866509ba40cc83a915a8e9f0b5410d84ff0c92415c5328afd109a1ffc243848b03062f5426a8c9284ef0124110821f1f1200bc6128bcd0c9230b426a8665246240cc615883d1eaa3e7a01dc3f908160bcc10f822104ee00ec12c82611f121d3c01687b711da0b5491b9235185923b623c840b043610046188dcb1b0e368447683231a660c0448280d7118523b6337803d053e2ff46dd8135097e0184463c08d20ea41b23dbcceb07f2102c1798221043e00ec4768259005a1d3c1308277080248dc19188ef118d00ee13b83f908160bcc10f840104421edc45f803b0646096c47b802c807722fc476821f0442087447088c711de372c6878301060600ec6998c6304b604940168127247d23be47088ed0ba2087c2e3822109fa48cc4778db50a420c0423c90b31a5548ce2e8821f0b8e088445e825b005a36c623c852a91df088410e85410249231e470821f044208746188c3306020c0c60c8c0b04b6049401684770a82490a45fc8bf246630c245fc2d105aa343a45ec8bd06060bfc69b48bd8ba2171c2df85cd18960c047c147b787f2102c1798d550f6e307213bc3f908160bcc13b8d55183a1d3c3dbcd0105b2087c11088ed09fa13fc6a68d4508ee00b412d862d09321394154474f983a35541fc840b05e6087c10d822104b23e240168d4508f213fc324803d1a9223bc46380cf112e1d3c49a8487015a20045f3876f24791d3e25e8d5084ef0fe420582f3043e100411088bf1b6209dc190874f04b23e240168479117a30646058c25184e01943db84bd185922f616a924b11c11d3e20083f908160bcc45f8277064236c410f8221117a0b543a788e1005a11dc925c8ed09fe491669182ff18a522f660c8c0b182e0bfc16988e08e9f0fe420582f31b620b543a7821b05aa22f447680d10a82220a3a7c3f908160bcc6d88277117e18b42e885c70a4623b4922924284ef36c41fc840b05e622fc28e8515043e088413b82d511da490c27e84771f1234ac6cc802d1cee19dc036862d04d212643d184b70e9d09de28a821f044208749258c1705a623b49218477005a18e431686330c6e12643618277015a0492925c51d184e1454615821f0442087412c8f89005a309492184b9126a1b0c09280ad09d149267df808ca48f10cc22d48ed843e088447688ef0059490e92184fd09f23092921cc2b09fe35fa6d8c3f908160bcc45f821f044234cc921802d04b218b46d88d87248a368433b8c3104b2343c168821b117a00ec31688ed0932034425b88831f6602b45fe5245893213841544db187f2102c1798d3304b2343c61882d122c61e8c4768f1f09f636c4922850f1b41491633b806d2489490e1fc840b05e622fc9215245a086145463152439b7634cc23c8da100da19dc23b8d87097a190c156924310161292921c06d0cee088410e87b5108641f4143912918c60be46d8923b829e049245fc21f0442096c016847708f248ec6188d871b4200f445f8d0f053e2ff46dd813509aa49063348fb2917f11dc6c3803d04360b4447788bf01a248fe6dd888708f2368423b8d87097a207447587a9015a0f5c5fe923d80c2023291dd23b246d3e167c2881ca4770b4c47b52399efa20f4344523788f211dc10d923705aa23bc45f84ff09fa03446bf8d071af6221c14f8bed1b0613242a288eaa46f))) (q (q (ReplayFast.packedGroup 6 0x1ffe3bc88e90ffd30c62e885c70b7e173461382d1216122263bc88e9199a1ffc663830119dd1ffe28e8cdc8ef30fe4205889705da338441f8ccd11121de446f82d117c6452c3d487ff186241049224c3191e6305a5f1cc5f05fe34ba46fccff05fe311a3bccce1199a222409c840108160c841fc889705da086c5f188df11820b440658cff188e019408287790f6a300667f907d1a192f8e6708ccd111204e4200840b064223a41fc889705da20fc10f8221182e2f8c600802d133e0b4468384cd1a19267e050899e982f087c1108477009600b25f1cce1199a222409c840b11d20fe444b82ed107e087c10d82211802324c016488991d2338441f8ccd043e08846138c19181611e4444802d009630945f190a118592226670840108160c846668c19181604cc17f815d11112f8e61284cd185923a62e885c7093e148c618849f07f2102c44b82ed19c220fc6668c1717c6320447484c30972360a474c139043623a4649c0a7014232164f0897f01ae269a474c21f044223a40164c81843e0884025802d098223a64748221043a02b4361812491d323a4619c2d11985305e60c8c17185a130c86890c48c6f18dc3584c3199c211dc6188c25183212e433b90df185930c6619840b19c220fc200919d1861318e1688d06986311dc110821d024a335c27d84b9186130ce2e8849f1f8d225e6708221043e096441f8049005a30046668c130442087c12c8049005a3e2466b813909f612e444b8c31815a24d2600c47919b92fd6205840104420874092851d06452fc638f83d297db07fc6424bdf811a3efc816483f907e339a5e6c0350062305a44fc0532429226e44f8597113520fe0038bcd0d92001c5e68697107e102c10f83f904422f4432b8f8905da1ac25e6c83f043e08845f88bcd1f122f465e884d509b635fa5e8cbf5099a2fb25e6cbf1107e3334110821d09ba2f346008bdf17ea0b448a581390f4e1f2c476833517a20be40b0812497e320fc26e8bf0981b17442e385bf0b9a42c46068da497e32fc46668bcd18022f7c606c6650c8a48e48a54bf1907e3334205821f080208847c484dd179a30045f684bd17e214445e8832702560c0c110821f04b211e4016821b0a8225dc4db826f01ae267a602cd7b1a0e2fe6030914497cf02340308cdc97c717442e38520917f01b442c4857816a04ac403483f999a087c110883f10ae2f345f68f89117e2f7a42bc85719ad2f562878d7a90af333410f821b04423e245ea8c170c8a00d430c883d10863df41eb826b10ae0de40f581f503f63044606805520152f5645f8221043e3e24889803122b607fc6814857a45e215a45fd14b110b3df442548578122456c09d8c2a907f20fc666484780c2129a41fccd30c86087c10d88470d1a0bdc41e88431eaa3df41eb883f179a2f5401e91630912164c5ef855b180a014c1ce81ac908f211c425c83d0c31211e3358669043e08847aa8f7d0ff2186442183d7107e2f345f88be317aa458c12d8bdf00a611e4016483f806e07fc048915b027648bc61547cd8d2e3f0a3b9c25904b60a9a3b8c53b02c11dae23b847909d51d3e32186451a8a015c68046a78cce1a322afc06101b707fc047403b8c5e1ac2003c03b000e355460e80db1a8a0154640804b17ce015c680802f03f6157c26384d91a9235342888c4f00b604a413487a50115157e0258be700aa32040fd80571a0200bc3a7826881b7001c60e8d55007600bc32480db05b23404024805317ce320426981fb22aa20043b7915a81b7001c60e8d5509fe0fe420582f31645036609c84fb1351001e675803b07f2102c179800701b21a9c05385cd0b7e012c023856f01b60b543b584ff16362c7c2af87730996322c2878c8e8ed7012c66b46a78076001c06c80db0d4e143c5f8877109fe1dac32582691efa20f45fc87c98cd21314345477389762c6a3b8c03b000e03641fc840b05e6036c35382d50a2a2f44095815713511a9e16a83f908160bcc5fa84fd02721a9a13bccdd097a339a0b9c0a1135204e467040db805e2f340258049184a22fc60b8c2d0c9220743d48f7d0ffe20f47cf8c2b0a1e309c25e900281b3304c003803b005e0fe420582f3026a09dc3b880d901b6145462f40db80c218fc2648669227103660308471026a0b5401780b50f92036c6c1805700aa3434649825104d21e8c3d387a90e9a1dcc1eb80d902e6022a06dc135097e036a3e4c63f099219a47fc90868ee300bc287813505aa36743b887690f920154645851518ae45840fc8d668f9335ec27f84d51352151458d47718c7e174410f85c70b7e17341108f551efa09a48588f891af6122e27f84d5090d09de09a82d5010a001c01d802f07f2102c179848b0ee213f49218dad1b32015c73b825122961e8c3d483d70a3a056c62d805b04ee45823b8c13505aa02141fc840b05e61a9a3a7c7a907ae456a245c13505aa021401d83f908160bcc24586a782c226a2245c061026a13f49218dad00ae451473b4277805e086c4d48975110a13f492180cd00aa1d340b98c8e81b713fc7ab4007881609dc17c803b005e0fe4179800701b6122c3b582d30c963e943d187a7109e212c3538c010096362a353c76b0c960b4c17c840b08021a4c35c86a70cde1d3c02592431ed235ea3a7c40b08022f345f881391ed22fd2245c3f908160bcc17c80db0802) (ReplayFast.packedGroup 6 0x86c11089050b0300bc3ff4105820633ac10d8221020a19ac2c08d490d923ecc3ffc0351a021dd617580f28b03160408246c9805e3eca2c0ccef0cd6017c7db4105820633ac10d82211a4e2fe467f82eb009e03ca081cceb000e036402c8103020a01ec03c85810d921dd43ff8c191a4e32940188669011a240e3b388579f4e41fa3ffc007020a01ec2c08ceb02061b243ba807900b2036433587ff006230447e08c208fff19ac003805901b202343b38f1f20ee1ffc1808fb31a911ffe33580d91f6636923bac00700b203646a88c2d1a5e36fc0188bde8d931ffc36484c71b391b2626489028b0316040188c128b03036400380590206041403d8ceb0d9216045f884c7209634ba2c0cd9d184e366401884db228d0416081800700b2036467585d10b8e160442b8d9d1a92315c61380b51206421c3b38775020a0c0c5e68da4920712dc26a8f7f1af5215e003805901b2215c2648669228219a42648c0b1f9a240a5f8c669099203647d94bd18c86121a42bcceb1aa2317c61684c710ae36fc08185d10b8e2f3636485228b03040c003805901b233ac5e687ff011a1da47be85811b3a3524618881d1a11160606c8bcd19d6040c3ff9241000e0214154829500fe036402c8bcd19d6040c3ff808d0ece3e9c3b48f7d003e35446868c2d18be32dc8b1915d10ae16046c1864f1b7e371c8668dc28fff1ffc2638d9d184e136c6cc86c9181924163ff8d491aa235643328fb28207001c042808302060aa2411c4df2045040e003807d01060164081850f1246208c6ac8d451a3a313c6a88c1d09aa44aa411c9051046319c62f8c4b2182314a411c9030ece0f5c78f8843133e20944118dbe933f34bc69b90791a45248e26f8f7e920b12dc7bf84dd1203134c6c14103800e0364480810309ba13646d6410380fa02040418059120a30b465b8c5f1a5e2f8c081490580fa17442e38527003e33ac34b8659004219ec31d807d0102020c02c8905189630f4605866b006202343b383d71e3e210c1de868b18de19043748c6a920b020c48187671e3e41f46634903a10e304a480c00700fa020c040801f19d634746278d51183a32a46a6866b0062136c89690871ab21da43b383d70d2e19ec7aa8f1f108641041de8d451abe20848638d5a91df34ac17f8c5a91db195c23b84dd04b6174410f85c70b7e17341108055118600b4858807f0cd232840fa857d20fe20247bb8f871f1523a60e78208828f051c0a68006820700c484380b502061d9a473c0511fa9238620583f90436088407680f1009e0bba463c4bf0949230e10f822104b6020c01648c18ca2010c7de8fa4912f19c43d8c4cd214d1d3618686710f61040e12987751e3e0a1c14181030c3e06e43a6489189b619ac8a148838bee090243fcbd1118e35fa41fcf1308b51ffe6a884c91a911f1e3f784568f6f136c322913a8ef31efc3f9475da2961edc19a4677860241ac816417383ea15f47d840d9800e3334609812b026a310c0388bda800f001c666883f01b212e40b984b709c619dc3ae829f1826335c6738cdd198e04ac32188bf18861454677475d8cee03640b984b7199a304c3ae812b0a2a310a33bc83f02e602b40538ccd0816087c1fc82210cee00b412c82ed133e220a33bc0d9107e05cc2718007097202bc05684b7199a102c1fc821b10fa21fc6098cd719ce3374321877905da19dc06b88868ef30fe4200829f198e118c669806d11220f7c14446779986335c021865118c6458a0b9c007107e03640b98049199a1b2433b875d99ce304c661913d19dd19de06c80070d920fe441f81730092102c17684b9199a100413b85111ed2304c6618cef18860b44095830311d105ce6098221043e1d740168479000e20fc06c84b9199a0fe420081730d921b4c33b829f08ca1de444b8c3105a234346818d1b097a115449147798ffe239a33bc40b0436100419188ef117a230c47080d7120905ce6098221043e1d740168479000e20fc06c84b9199a174420583f90b8e100416382ed053e19dc3bc8d7b1a4619a403681730972348c28a90bb18a519de23c8d2f1b3a19dc03687c70a2a42ec62f47c788f2174420585c7080205ca3bcc47908161004364832311de22f448084bd1a4e315c6d2907d0f8e23b23aec007107e036425c8ccd08160fe410d840104b2096c17686c9064623bc45e88e111fe2304481889701ae134461644b98cae012c272849884ef09dc66b4173864623bc29540d981b236b441f877904b6305c06c8d7f0c8630ac666840b043e0fe4110829f05da2fc473b91251efa20f40b9802d08f23664203c4bd0cd241b20b9ce771ad60fe410d8407008e0284647839f02e60e0c52e80d11341036641f877904b6305c666840b043e0fe410d84070442304c09c829f05da12e423c802d008e028405380a3073e321406c84cd112e32244ba895f02f2268206ccd831a1a0b4406c44b98eba360c6868d9d09f600f416886511f4a12e4631cf4b090d1d762e885c70b7e17346318c932082429c40086690eba452c8584c939af6341c3348c81a20e452a631c4c3099a35ea619c02d08f2148a0d6c0470359309623c852097e330ac1688e76912f318c6124889839e2fc23ffccfb08aa334a3bcc83f199a102c1fc84010442087444b82ed0ef222243ff8323024a049c474899f9866304a474c99f11c1)) (q (ReplayFast.packedGroup 6 0x411a252cf551efa200a200c05521c10a1e0218651091109de039816704060792082c21f044204120a8c06d1fe9051e84b828681b30ecc144409d80f207a2001c00317b6027406c8071028d0366675809d01b2025c25b8677000e054484e8ce10996335a06cc09d0cee174410f85c70442025c0038151015a30cc6668c430802096c90e88ff05fe331a04ec677013a3f54003409d813a33ac20585c708021734352800701b201dc03a807100e60c842c686c9094a35446a48ca904ee15f44f144a58d4a001c06c840100ea102c03883210d9201dc2e385cd00e61634675821d17c609dc25280992219129665282ff187909de13b84b909ae1292364c0770b8e1734039858d136a26ec04c85a112c1084632882108d4b19dc7ea468f809e0aba33bc011008a001a108c043042116fe0368838894b23bc6a6415182a23f5218fc0430ca23e92182c221043a0c7c03d8124855300847e54211890e3d2c7d2414b83f63dea081c10312c605ec4bc4103830605f44ad400380061374001810319d612dc84e8900820b0964027802c8007339c042800308f2041401788c305590416082800302060aa40a585bf08f2127c461805117aa35fa0a5c10300060aa423c814b11860144026804f0d91052e0818003020a0aa41088ceb043e08840a58f89094a39dc6da8d4d1a561914347414b9a46052c02f8d4518a604bc182808c894b195c89943059a8a22f4352421199d60314108821b0442004402c808300fa03cc7ea84a505d6049c4118d07011a348c1828c5285530414001810319d6086c110847f0cee0aa4008805900fa12942878fd501e6049c16382eb011a230468088df0d4912966a684a51a550aa633b810500060aa42dfc50f1a56017c2df850f0a3a129662d812f24922092154c6770c8611fc082800308f2040c04284a51a3a017c3a7804f05511d3e10f821b04423f5401680f3024e096416388c11a0112960a588bd094a016c35286e9825e0232352c76707ae3c7c4219077133d129662584a50d1f017c42c414b810a03dc5fa84a5024e052c3328d2b00be21fa33bc105000611e408188c3009a19dc666812f0d1e323c2888c388d1f1a3c09784a50cca2182347c51d0a1e35340978c5a8cef040c00184791186013c0268643020a1a9433b8c8f20f2143c64b46778b021da47aa87f88b7f143c6a6458183f60242252c5d10b8e16fc2e68bfd1f0504160018103020a1294028804d009e19dc2c0868f0a3a1b2432186190d4b20f44218f551efa0f5c244809117da1ba435246c99a0e32243228d8b0cca1a2c41e8f7d1f3a358a347c0510b02013c026847919d61b246838c8918a6191402d808d0ed20f5c7be884304d61a2c1c486670cca363c6c9868f1b151b260288581009e01342968479010a33ac10d874f02be03c4163876f0ed20f5c7be8843103a41e48368c790cce1584364476f811a016c621474f843a20047aa876f107a0234048906d00b601740f58667187a31bc1e6901e8dd305f413546c99a22345c689868f8d2e1ba432a8fc28b03086c093813b02623514627851d1ab21994836883d1efa16040784677894a00440018677024e04ec0988bf5189d19de08184a5009a041433b808d0122017c0fd8c7c8cef040c252804f009a014400b810500060f5c42186770d1e017c448468f87ae210c3b48f5508f233ac691899f18fa1a5c33d856120da34ec33386551a7e1ba431d46779a0e43f467f44a5800611e44618103010a33ac10d822101e60bac1544105800611e40818ceb04360884000802f006a1294461813b01e60b1c1758cff0cee2414347851d0ffd000e081808519d6000c08286c9005e00dc01a8033179a1dd4296821b044203cc175874f1a0d1dd6675821b04421dd407982eb1a0e31e432b8f8b0ad623b46898c011f6a20b2364c21b04421b243d2812701d91e9640386c9248233ac10d82211b323f540a580f318ae0b1c175805b1a1202343d2881c900f1b2409d88070ed22f9a403c13b19d6174410d85c70b7e17341108f7d01e60b1c175881d248242c23a7c4ed21391b26364804f00220b1c072874f1efa2074661474f8e9e20148428cdc8e9f088410e806100be016c6938c57063e0492364c04f009a014410d80f1024e1b243b4808d00c235ec6458d090c86448c6b346c9980a3d5492087f919150416675821b044235240308105094a02343b483d71efa210c2c080f30e9e400a2c0cceb058e0bac40e8d00894b086c1108580820b018410d8221024e041401780ec820b049c10d822101da049c25240038206041400144a58cd2086c0278d0101e20b1c2524105824e086c08280610cd21b247ea80f1005e013c1638d11094b20747d484a48d9319a410d86c91faa03c40178051009e0b1c68386451f091b2633480611fe641e2082c21b1b4a3f5447380f1005e013c6bd82c71a1241e47c0881c8007040c10d810504b61b2400192411b4a199440390790c8620f44218f5507ae122404680910ab601740f58cb11ace07e481d8c8a900f33ac10f82211af611dc028802d179a01648a14775843608843ff80ed01e6052c1758e768007096c675821f043608840178003006e00d44828bcd100e1ffc03d802d08ee1dd46024bcd8ba2086c2e385bf0b9a08843ba90b0920b086c11087751a211ffe10d82210eea311a364c10319d6) (q (ReplayFast.packedGroup 6 0x9841cf83a506be1c0c3f08bc90f162f523e0c2130f761f043f08f0106be2f541d1870317913d2e06782130fda1fbc3f087810f7a0d7c5938f4b05b53f1e1458f889f1f19e43904cdd9f1e0ae4212895912aa049c19e826d1f120abc79b82ef051e028c7ea86ad0d5e46dc37e8cdc9f1f1094559841712b2255421a8b5f1f1e0dac7df8fc715da2efc3cc8781217246ba875c7090d661cf27c7d0eb1f1e1cb2875cb5f06622acc20b84350e7e11743f7878121c31ffc5e250df81a62f12866c1bf1f51432e34f8df487730ee46e3cdc70f39431638082750749430659682b3019e0cc420b845d1e061fbc2ef87810f7a2f2459382db21771c0c7fd50b982e2066c11385df179142ce37e872aa1570e7c208826105620b6a853c2c11b05359e6b3858ca1431de48f050959b621ffa840c273073d41de13083a0964f05c40cd82270446177c0678b269dfb034477e50759aa22e6c5598b5f165a2bb420b82b3077303fc1dc4a6b88ae2f7c20b8a6aa0d7105c3ff505780e201e41034d239a4621da82ac4a90a4906be0c981af2097028c10741af884e11348e58f2b1fd206ba823c1cd095e1642125c5310902092a821cbed20773c3c11f501d97da45a411f50018f020ccc7fa4ffd83360db47d84ffb84c20e927fac7ef08b93fce12f8d7e9ee7473c7b98882937707244dd4fef87fa0e7a7e6c44b104a071c140830f01ee09127e5c5d51e593f1e10e844b038e0f4c67d8fc18e660af42084fbf884a09ec38083a08773085478887c307721f825dfc5f7177d3ef60e290aa9f6f09ec38083a48ebf1d7c3ce4fb1837e466a7d4c11f1ff93e3e1a7826d1f12462c7f34f89869e09b41534f878a9e40527c1c43d04813dee380863a9eaf04848404f2f843e0db47974d8f823a363a7a9c279032e0e927a5c261073d347607f843d1a3937d68f08dcb8f7e1e426e3c79f0f8a1fb43d24dc39fda00447f44dbf9f6a41726ddc4250d5e09ec17a4db5831606740164db18f1a11726d6c1c713753696789845c9a4f0d0c6934da1884e3fba6cecf1304812b2621884331591366620283f70816357a6c9c40507ee0e826c7c1170059362e23d8db09b0f0dbc37a4d8389ea1a726bfc36d00590ee618783b9047535ee07b813c9ae719943d84d6b851a04741924d678b9214826b1c05109dd356e2308d5b0469357e79d90eb08212bd6198833315e935462188d509ab701340774d59884e08d4230804d1fd135567c78e111d3204b47194d51885e2cf26a6c1371c2135261b784109a8b11dc23c84e6977f03fc1204705891a1c143304aad955a1ffc5df4cff99fe0e9a69fc4111e760af431d4c2588f6309269dc83f0b5934de78984569a67008c0f24d2f83620802695c1a1046d2fe62f38bf89a4f0a2c05782ac9a471fdc22d4d1d8bea090268dc7810ffd345e22584109a2706c41044c19884e3062688c1bb0bea08fa687c19b0ae5343613a82ae9a130d3c4034d0799160c8a681c34319161b72680c63b19f60a641e84cff880a0bd267dc7190e3a18ea66ec33d18660ff44804cd78a5a334e0428144999b0c4c3e187ec99871aec35f863a996f0dac8794ca5869e3292658c42708c132a629c86e0994b02bc650c26d055d325e2ff85269927109419e827b05720bba647c4a90b21322e35e86c10c75322621e8df498fb136c89d4c7980ae44d23a7c4bd0e9d171e26e85c682a3130c0a8414b89a6052a3a6c0650e9931be33590328183086c06040db80be036a2afc4c70abd31ae20c91ba8ff713443fd46518ca24452633c6692251318e26690a098bf13448654c5b897a425224ec05509392fc63818bf098af196c24a499f8bce267a477c33d11dd314e32086a6918f01844634c4f8aae479a625c54f23b9311e2fb91849887109c8cb4c3d8836460a61cc03122b530ce212917c9863137487c4c2d80be44da020c041221d0ba602882e89857019482142b784aa0ada279c47309e51f8e23987e2984f07bc80e4c05883a30125f6c5f717d92f8e21d8be29843134c82345618082158260ec42922d930662f3917e901b111c4064c17884608ca4ddc60313751dbe32c876e8803196c20048678106219a608c0572001302e2208f1110d6302a606c447240d302e2fb8bed047e1c240d8858e980b17849154c018bc2423491546118bfa18425fec5e108b61e349154bf988c208d405c8f6697eb067c11b4bf186d63fba5f6c4410e712f9e1458ffa97c717cc8bd4bdf882a0ccc22b4bd58bbe47e25e6c5f71e2221ac11f83b70e711ffe2f087fe93771134091824c933f0684381857092c310a48d14905857210a417680e901c200b414682a6920323bc31d873106de3cba47fc0e7239523be14786c11e7d02861aa80a091db076c85c48e78482377c0a148df884e08ca461c5f5036a08fa460c11302b122f607b82409123180c43fc1131e31159e2b3873890c311248b348398b6e170438191a48a0b14143054825838e112c1e7482386460c9c05c918c900f1094136918122f9200603d8fe68fff034411440a181ce10a41368f37055e101404b80a1073e062c7e8477587de10bc3ba84568f4b10bc19682b308ae0fc43bac3ad061d1dbe02782eb04fd1d3e01b86430eda19a43219003006e20f441d8f551f4e12242cd88468d930a6c23646a5806a19143b6467780be41da2e3c6431e8a) (ReplayFast.packedGroup 6 0x1c0437e8cc2a1c34384899c447226543865af843f22722acc57680ff11063c4487051438c063a5a556c41d17aa2ab28a0cf0110e9438620e878b21c11d463a8808ea277372c16d51398c362cb289bc53909d944d659680cf156544ce20f84678e8e119a896c78d08b544ae15c833705dd3f5e7f680111fad44a60e290aea24b177c20b817b044d448e1548f70a22b109413c8c4099cb109413c8ce4a21f111c23350438e1206c4821510d81a20892883c5c321f3038406150f38d860c92866cfa9215d432e25585249b0f155438b86fd1b0d43068db8d830c7542ee39f846aa07711042fb903b239d42e6105839d0e551dd62208774a1570dac1e7507588da01e478c4fd5884a0674074822e9f9b21ac5f14f6d9f5209127a5c5b70b7614aa793cf270a553cae7c88fed05e53c3e25485ff0a4116ce2d981de9e1b01140584d678bfe359a785c86f17c5371e00981249af717d42208be3037640ea6afc393082109363018fa9049a149c0e28f269a57180c23690cd1e31339602282ec99af1c2439e477585720c8479f80f70d661dd4441461b8c362ecc3a38cd699bb11141a58f0c99af186c5d9834b08d5324e1a58905888e3c32480c2af054e01d47f3467d80ea19f23bacf0f239d186e30d821b084a1dd415c833d12aa2564621826d05de1ab448083fd120a062c1cf4c73867a0ae42a84c438d5e324a2a8c44d0aa1310607482ec94d71c7c0ed83d2903306cc1e141438a62050a402c5e71a551f062fb85ac8d571c343888f0a8d533ee42c6461b8c360cac354877b0d551cde1b58fbf1e661cc439b477b84da0a2c15346a98c360cac21280f50eea0ae4526895512b22acc5cd8bc5082e10bc13687ff05de1e2c34f86af0d5a3c440018901089a1aa23bac61b0d570cc45af46a995da17dc0d9823e8c5f2efc576461b884a186c1b5895512b23efc136834f18663e2414986fd236e18ec15e82ee8c3703d45268b9b07be0d3c74945d1808e0e7a0f2c1e50b670db40b3839e874f10141d345b18e12311a2a8c6c31ed90ee61fe836d075f3ea478c41afa11a088a07dc6ab0c361aa207ac43512aa256407a821b084e064c2e88b2d082a0ccc86f81af06d6310c1cf87010dfa098407d8b5f08923404399862f1abd03ee15980fb0f760b6a0d7c12701ea17445968333084e064c86f841512b2255421a8b9b218a1f0439f83b9068606bc57685f70aa22f7c1d7877b0f7629aa1d7c5f7042a0d0c7888883047e03dc0d883af0d861f8419282b104160c9c2c1c29f1fdd15463f687f31e221dfc11f81b10d861b842968cd304150ee65cd8b2d0666105421a8b5f056615445768215177e03fc1dc4551965a2d7c1598b9b084e064c86f8333082a472c7958c190b6e16ec5e485b10aa22f2c2c1877b0f760b6c130839f07fa3c6407b902502820aac2968f5b21ee14822c1c81910d62cb41598415086a17cc389854b0e7a1acc2d980f7048e14ac0d8849f0b0516ce3e187750fc23104812820e8b630acc1998415086a07ac3f687ef0fe620643de877f23c20b6c3258261073e0d7c1fe8757240e3c6423685b10b6633946398bcb01ee06c401f8713027a1db42c147c1886a11743f687f31e2221ac3bf8be31796154457685f711062fb48e7823f01ee1c2435981b10bfe0b8c1058cd70a4d1cde1b58f3308921ccc68045d181ea25644aa8193084e09b41a7839f055e462c202836d014600b40708f368aa30724104423b8362477a07ac55106d603d411d828b17ce0d0c10182ac85bf17fc433423b81ea1544224836b19ba2cb41998ab3082e10d4870878b0f223c443df82df07ee0a2c5f38343104a0c840d88aed01ee08ea16fc44906d6033c4ac89550f820e8c1cf82b10e021bf41308c8b1a020b7c399869f2156174434e455181ea33745598b2d019e0ccc20b895912aa10d46e38805068643141f983f70aa21e443c0877f0fde117439f872f0dfa0e6464582af064e02146bd4551a18a0d0c4ac895523f22f542ea8bc90e0615c47cb854f0aa21cda6e3cab3165a033c199841712b2255485c87910f021dfc3f7845d0e7e0d0c39787010dfa0e7464582af19ae1b82402cb2d019e0ccc20b895912aa1f041588343218a20143c887810efe1efc3f7845d0e7e29ae53586fd1916340c370869f0a5a0b7c0a28261164f02141574a6b874a0e8c130836f05be1a7c6814805a18a0d0c4ac895523f22f542ea8bc90e060e8c2b8872b07fa0dbc2a787378e42322c147832281eb2acc66e8b2d019e0ccc20b843516be0acc07a836b01f61e2c3dd8b2717aa0b6c85d8bc881f73c443e18bbf1f9a2bb207ac435156633745af8b2d0666105c1098b9b01f603d45769075177e03fc6e340fb965a0acc55980cf0666105c21a87c101f6432c85c40f5886a2acc860873f07e63d2c07a8bc9075b1c0c0cd83a481eb2cb41598ab3019e0ccc20b821312ae254c21a8bd50f161e443c08f010f8620643f087bf0fde1e941b491e105b629ac07b864b075a0ebc1d880f506222f2c39b86b70d6a152c41a8583100a16648294f4b87321cba1b3cbd5179103ee21a8ab321821cfc59682b3019e0ccc20b821312ae254c7a58a6b0f8242e43c587911e021f0c3f0877f0f7e1e941b38369075a478416d80fb01fa0c4432586b30d6e1ad431186db0eb614b401a81448f83033c10987c105b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c410650ef84264874877822a97eb179c21480e917e9438621d90e0a4ff03fc4734bbf887e2efa8d2c4492349460e1b09182871f104c1c74cd3818a334a93ec16b0dd949ee3f68366a4f317fc6054aff8826105457f52779eba2bb293acb3107b62cf2924d249170149ce38392718e2e15542c5526f8dee1c92936c7170e3646da935c5e71fd549a65e68f0ca2533ea4894802c8ddf19fc37748198a620512188c73d0e120c423cdc79b0fae2062933c2b308321d5a86ec42321b920661b083dd103149961ee838ea087004c01181aa97cf112414584410bee2f9c82183d0a4c7108c88747f186c210bc8ce87f1078149861ed8d36902b0f6c40a525f84e20a9a8c1c41b230646821f7c025003e0492189c3ef06be0c4c187525d87b6115a1e1c3dd078545de21b9176a31b106c0bc918d1879496e02681a48de71bcc2ab8376a4b31cfc19c517b888245ea92bc37307a1495619b828b08921dd21c6c361071942a62db90a8a4a70cdc14584491e7d456e21a915a8ab3156437a4fdf8876438438981b71fbd171e33285c6a4a31cc41ba8410a49f008c00a80ec9ee73c444358f72a49b0f741c550e18be6438284ac4172129492e37185150db949261ed8b9a9dcf1204773524587c244b461e524384de490605182aea47f1c7c396431187de0d7c18851838306460a79ec34b088e3cf291ec1b723cd48ee8dd87eca46f060c7045215854e48541564f499e92088a91ac52d24631a7c36d50ef87060df487782daa43b106490e51db86fe0b6a19fc4410bee0cfc222828b2462476c3cf873f10ea11941fa83f707a243ac191523386b242ea8edc44905160cfc918879f10ea2fb48e787090d66476a918c33f088217dc170823f01ee06c4916d22d10c148be35986dca45b10145f3522b8d8647da34dc37117cd0c6e18d869aa43b1e2c3c887e10f7e0dea90ac04923d10c461e8828106210dee1f7837b05b5479e21d87131fbe2f8a8f0c2c907e1477614b83209fa70dcc37d8fd2a3773c4417051a59e2221ac80e84051ee542460e79090902b20543f88456a3471bfc39751a18836177c0c18226a33b10bc22d4f7388823dca8cbc0470349344621c8d10a327153c80b518d8f1e1f441c5518b837617d41e191a1047d46163e8879aa3073d241c751818dfe18ea8bfc04f009a0e7a8bec7c1209230128b6c1311bc50b7620a82dca1e70d0c226855121e60a3c6cc4d078746014c1d04bcd8036004407748838bee110411f461b88822f32170c441110503d61708f5d05c203d4224836b22fa2ecc30d8b2d066625644aa828b07a21c7438c8343199e0a9c13a8d991a0d03d68be8bb301ea293457684330c362cb4199841517360f7c8b68456a2fb0b847a0c445083e3d027d1d01f1f4545ee22d916d9e261f028b4c42f08ad459e0778236a2c712a4354c5ff0d51457632a86b0a1e7048c879515b9a461cea8a3c2bf2399450612e825b064541de7ab9076a26b0a3c19250e18e261cf2840d1410e7534061b587010dfa34027ddc7331f753ffe7b08ffe856321ac15886b3239d0ac621c82151e2221ac44183bb01ee1f84158832683af075c0e8802ca0ef0c94909829700590eee21d85f717da0eec11f4d498e6235227b0c04d009e0e9270fc5bb09ee356a34dc0bf0d3520ce2ab85d28d57109c0ce90808c5f3c1c1b343af8c063cd41d74367882a1172189c281079d0b86317831306ce109c30d8b5f165a387c159843f0e8e2ecc07a8a4d18322f245e2861b165a255c4a98f61082a1cfc22e87ef0f7a034c17086a105b6192c1ef8cd11d2620cc36c87231d4a3a9c75785310d553686293852509ea464a535c44b14d52b263818da083431c0c2f381a08c5f0c4c39f861b20ee1e8c8708ac9165a105422e87ed1e2218bc5af50e1a0ee2eca80ec5f70882407270fce1f16594076788886b203941de3a383129ff71c242ca431386261cba1dcc6030771345e8e6802c86272d7c1b38c190c36470c1898b2d228e29345e48bb312b2255421f8bc501a644e468b86db0d3e47843de87ef17be0f7c7b0cb9b0b36483c5e54d178a72169c5de4af586d6345a189c31315d920ce3de88330ead0c4e30d91c316be10fc59680ff177e437c15987a30f321e743de877f0f8a0504189852d0d663d8436d47a395ea1e8c5a44f618d3e47845d941a183423c5a70fc32f16bd372e15382af00ea3dc23d2cddf02791e8e198832f162d0da66e582e086cf2acc1b3861b226a387c57a8b5f08a210c420b861b165a0acc3d18f1104260de45df87e115da0d7c30187a507e63c6407b8369180a2f1270fd0e117651eee03c81de8f4710743c587bb04461e8c16d47a5883a0e841d1826102e21e92556c18f074524ae15982da90670d7c83b82da8f4b44ec11147a382e23fea1b3cab321c2186c5968b5f155a033c20e821306f20da4381836686d310fc159832f0f161e443c08f010f861f843bf87bf0fde0c4c1878257027a0b8416d86b70d6a017c325803504d61e8c78f908b06d21e944958832955b03dc870914716be03fc57686031e320fcc1fe90af0e062ab412c80171ec20e7a556c70301ee049c30d8b2d16be03fc57686031e3210b420190af043a0cbc067841d155a387c3c087ef08ba2eca70fc70301e217a479a91391c3e0c3439a8e0f1fca388a8a3c0f5176545162238f18a273) (ReplayFast.packedGroup 6 0x4b3c5379223083a089c21f878b0f023c443f7823d06ce2b7244cc603184a423c986463187961d1c0d380f70e7e181444c852d0a26144428592ad092a18c47da80f10bd24c6c7af898d19ce0abc0908007041e4b341ce85c71e6918c60918119023e3a5c67382ad055e09cc7b892f90c624c2297ccce7055a3ef43188f709f6b064c1074d739eb60ab244cc3cb0dbe18dc106820f055a0abc13a839d0d621cac31a92cd1fc9224e44985a3113119de7658ec91d123b346f5863f0cca13743438fb50ced2b5e2ff930a92db27942d485a312d90f2e3a381a701ee1cfc9568495211e0f2c29686d90a26144428582ad055e09cc6b98f5f26364be450185a915ad4c6e2f8860b23fe209a6b9c07b092a046409185130a5a03dc7af8d73256e282c725c95f0b52269a6b9c933146e00b490c87528797069c24a874701ee1cfc6b9832b0daa0d0c98d8dc3261e392c91192cf26324c1421e83cb05c14c6e301931b092a4c76970930ea63703c47f484271c3e1aac78a852106d63d6a98cca3b0b52275298bc5a5176935ce0d384950e8e1cfc67382ad055e1b7c13982750d3e00ec7f486b1000635343998699262e35cc98c8ec91d4a37ac75a84d503fe25a298cc0f7259e4c1462387090e560e641ca841113be0c7495b53178c064c1c7784f5f9bc63a5474d874f1ebd3d867b08fe8a62b259c2d289d8a5f34acc97c930492df16744b745c799e233a45ee8cd90b8e33d2989cfe3046d4b8697292e0a6230ab436f803b1ee14c3e7668deb1c323ad47648ecb006213fc26a866520da3d0c5e85309a156081288bc557222d4b3e4d4852f134d29be4c0852f12fd29865378a610662296a537c333065e29ba74cc5350a662d349678b9c990b03c46a68e111d2a3a646f184cf190912567bf84951cc6196c1d252d1824a02fc34e50b3936e275a725c5330a6a2ed42d28a3c8297392c6f1814b1d293dee9688496834f14e40d384ec958b175c5d7451b882a2b0a1e5cf1306cd069e98483430daa14e425484ab00fa146c23c84ef034e083c106819707963d6c67782ab023209647de43cb841a3a5c56283ef06323f946c1872b0dfa3dea0d3c07d0a36145c23c81a71eb6452415541a786d62b1412d829d034e1cac37e87010c761a741fb80bf07fe0c641cf83d300aa075a0d3c36b0e463f941e583a1074a11b42138055251a069a562cf150556096413a8ac51b0618ec67d90b2958b0ffc05f8ac4a61b42ac1074a37946e28d42cf8baa946f16942cb8a36a6174c2c524859f178d4c2e2d2859714954c2615792b98a724ae2983c51b08f201ec0918fa90d9207447ad4cff80ae33fa982c95d0b4a2662968c427033a01441174d4da5a235321d1c4271fe60e8c1d082591b694c0e1ad815ea6033f942c5508f84b2423a97fc19b1de94aee20e92ba932f265c4c552fd8d023f943644ce784b2339a4cbc973180a265a97dc0d1149d4be6959833325ef27fc2d48abc94170ccc1988a0a9d3f03c474d8e111d32378c26d8137190935ce74d8e111d323a7c6b98e94a5eb45fc07950c986da432231bc62d0c6d445e1b691168077189401d52ed9efe4bb2979ce33025e04cc6f552f18bb6176455452ef8bb227b2976c56f073a15b2975d2210d614ba6277848d0d614b9e009801102494b96297853513d94b8e2998b9ca5c327942998bb69a7f109469f52df83860822677c20f041a061c0f44ceb8bb6175c5574ce784b60a92670c7811809331e2779149055d31f62978ae297b733ac6778ce119ce331c5ed8c7d18254b7632b8494a5b704bc0958dd4a5b3105c20a8a6ca2db45b496b8e19025237aa96bc12d026237523cbc797047d45b671b8e07026e375a719ce3322da3a6296ac0d3019e2952969c4331b393e860f18e611d4a379470981371f4143d603480d8a157065c0c38fa899ff1094028805519fd31f631f805f18f92b1612c829d21ea42aa4c6c98d15894b469688e19026a37aa968c139027637526a6ce991a9a378a967ca9d1e062c6a966c187032e3d5a965c1c90b194b2603c807b21554b1e27386570d6126de4db832d13514b162ec8ae6a587153c7f585090b194b062ec8ba8a57f14d45db4f3b884e086c6bfcf3b1afe104295ec7eb0c152b1655d8ac5065e264a715c427055e0ab41398f5b0a5616ec7158236a5772c742d48a16a573452427752b7865a0ccc91152b58a662c8a4c6c98d156a0cc44c5498d865a0ccc4c652b38be210cc958c60b0f2e0902578c79f04810f0621783c094172bc42d48a0aa55f10c41b38ac2969b14d42998b4ca55b17642eb8bc0a55715040738160a553172429552a7882a26c2699c01b1a654a962f38c1ca303044c90442438bea06ec12146fb8df64602951cc050f1a0d9a950c44b11214a7e7b2820e90ff180c223887ea53b0d84933529b832a08da94cc29305594a5e28c86eb05511e6e21c879a9897179c62552958bce08d2154c3ef055218ea6e3c0711b8e02c2949c28b2062218204ed28d01391eee94687ba988309bc620529181d20f1e0c8822e82d70f1c0b54815885e2052947ce111bc604a4719528d8046007409242a98552009c09246f18a3a1454273416b82d60dde3788376a5170d848c5c43923154a260908324a2e3106c2ef9170a50f16e480c52858caa1c1a941c1c10d35116622c8be2a5031c0c8c7521d839a)) (q (ReplayFast.packedGroup 6 0x3e5c384873f096e12a425680f122da0ee4064849d0dbe423c01680b3239a364c14e869d1d9a3a2418686768d3b1a7430c884307ae1b246f0874d1bdd1b26048908703fe384a34ece1b09fa3b5224ed2e90c6e1a6468b43958012127429c86d90da625b41ca80f10b8f4a3c96d8dd7026a381a1cac4271c3e0e5456b852a872b109c70f84790c52361c19484b1072a423c1578d0d04e618ec2e380ee872b18a42588479084e08bc8478d0d072a36d2314c86705591276004849d0c5225b4078916c8c53002429284a9261512760048525084e127434e84b1261512768548427046a32c40268525219613bc254849d1f161004314872b07420dac390469da15208d42928e1f179a325c25a416382c625a42cf89e28c6338cc9798dd7027638da2e3c2c30d39145e6fb84bd1bf112ae77584bf1dd9052e0a5834f1942052a13dc70104f50e6667f849684f709ec33042bd8c760af4860431b882e141a14ac07f0559052e14a814b0c06002438184ab0d9a3e5c18d881b1f720e6218dc603063512ae0a58703052a180c0048f97063614ac2e485bb07334bb428b43958c760b0c8e642958296180c00485390e0613bc276848d095212b414a82c50a4e1b1c36783a504b20e4e25582ac858b17242dd8570852b066c0c78869215d052e004814b052a1b1c30186d30a4e13d429286b10e02196439585131092091214ac6c70c061b4c29384f50d62195c277414b8012052c36786d9058a12541c98f5d0c06149c27b85bb0a4a0a54078931c8727180c292872b0637212412342c58c06149c27a8d8b219613bc8a482c50dfa1c0431d80171f150b163018516852b109c18d82ab1e2a0e748b3414b872633ac15782731a1a0ab467387470c06002439f84ab09361b2429686cd1b163d7418d852b0b92173c27a84f7058a171c37e8723073a0e541cc863b0b1618c414a802d02de06fc0a58a37256e282c30b89ad0e26268a2e3c6030b8d185e30b85ef0ed74af443a45678ace182a3a8d2d90e0b17bc28346c999ce0ab468684ab0c06002436f90a50636148c23d91390b8f1b2439544ab8a7213b43b586df214a44e435d8fc309563d6a2a8c6df214a1afc35d912287270abc95c8427055a180c00483930d9a1b0c18d8e1f0a450e4e1578d0d2572180c0048d8b0b8e1bf41ce83930aa210348794393884e0abc13982ad0c060e4c2258e2a8b8f180c6c582af04e60ab439585c70d933f9412346178bde46d22e3cd6b089a484c1d145b189ee148a28bcf190a270ff41f983a08727091403f86031b16087418d852b0b9e13d427b82c51afd0c6e7ad88ed10cd0c16011801501dd0aa627f8e18801300243678ca100121b3c35f851d0d861b3407b82a9060a1d1c60c873f09da3a7c7cb85b113190c16482811f023230640788d4d0a3e14742768ce7055a0abc13990f70d923dfc0eb8c851266222c19688868553002436786bb0d7e1b0c1c9851f0c0a0c6c2f482ad1a1a0c1487b9297055212ae38c872a8637370c18d821b084e356411785bd055a0abc87b839d078a1caa1c9c11f02321d1c004851f0d9e1afc36186cd072603c46a684ab092a32148598ce7055a0abc13990f705361b249078e970c2e075c3a8887c89571474276439380120c6c36784271ab216f43188319a1ee0ab213cc57b0941069e21a8788801300240d386d51941069e0d387031a1200220b1c5a912dd002600481a70e7e058c29685390db2144c288850b0e8e1c0c7b0880525e24c6c13c8121000e0ab41578319063a3dfc2b985c707260e5c208427981ee26341578f7f1ebd058e0b18343034e00240b1870318323ffc6a680f70e7e3c948528f970c6e1c241dc85ff0a9e3094157827304ea3d5c35890c90b123bc20b1c1a70e8e002439f82790daa306438180f725e23c947cb81630e121eec40082ab04ea12ac1dc8d870e36359c154851700fa4b42255cfff10022f6c3dd844f25e21c1427684a909560e5c4fd8e470a663e847648ecf1cca3a246138e528e0b3a647bf930e895713b4255807d0e42049405f8d4882c70eac3818c191ffe03dc7928f970e121c7438c871f0772058c1fb8d83055209d43828e991d4a37ac7678e191cee00c40ff913082c70dac1d0827505521ccc27a869d07fe058a13cc1a700121c0c60c8fff1a9a03dc39f8f251f2e1c241dc871f04f10ee6623895d0b3e266a13cc2ad00f64c420b1c36b2592049411080bf0821048e2ed89888013069c30187030012048c61286d90da6201a091c42502460e841d2825f03460ee2091c425023e046412c82791f523fcc5564009834e047c091860300121b6415692fd1f2d00263018c25034e1c0c004908f07523ea40c783a51efe15ca004c603184a069c3818c191ffe1d1c091873f096e13b427784a909563c942478af50656423c7d4930702c6063c00480c90ea2259c4ad895f086a4a8a3a8c59f03ce26b44c280d71ba903264b5859f13d100264fd85331bd6386474481e7001200c406980c904a622b43a849fba5e22ff451d8a1b14223c0c4fd4bfd8b3e2f0a57ac6df0c6e4c1c1564a6f8a6614d454e4805884e201244cc553219118c610e8af48c0f10745fe41a7834e0d3c65081a6879736d4230423d882e08a20d3c1a70e8e0f2c31886d50db2226439f84951f6a03c4987820f041a05c40d892ad065603dc30383431d32) (ReplayFast.packedGroup 6 0x35d483f851d1ad101b639885c50b9632b461f83d11982120c659858d00da1c8481686791979120e39985cf081e17142de825908f219fc377855d0cb219746578cbb197e120c2888cb487a30ed481c828519660c0428e8cbc813b0a7c30c883d1eaa0274331866b07a228c204ec29f0546191c51b8f1f0e6202742b0907d21160eac4318aad166b19fc57ac5890e412ab67d38f1f205a422c1d58731155a1c8433c8fc91b4d2ab62bb84a719bd218e3238f1f205a218c6288d750a3a433c6b448638c8e3c7c8168fa7012631c46e8851d1f9236aa2b0c29f19910f4614f847900921ccc39885bd0b9609642ae863b1a4a197413a8d3d0ac231fc101816721b1027614f82a30c8e28dc30c883d1eaa3c7c39985cf0e62103c2e285bd04b2000404e83d108f219fc2c488490dde1574390865d0756218c69285931a79218e83e82850602218c62a859318d9218e3788cf087a30a7c1e8409d853e02741e8ccdf00da332204ec29f013a332466a83b519f1027623c840908060a7c1e882a30c8e28dc78f8733081a1cc412c809d0642218c556907d060231a433d855d0c76315432c850f1e8e319427c8c5c955b11e4399873104b231341818d390cf6157431d8d250cb2143c7a38d3509f234b2431c285166e313427180ad1a5a04cc4d9409d853e191c78f809d050a332204ec29f19920a7c1518647146e0c04204840307a2172c04e84e12032147413b8d8d05ee326204ec29f05f2102420183d108f20124399873104b21cac32e863b08f212c443180a91a56027251bcf1f1a3e350c335905d1956186441e8f55146e35841da8093208a352c0248aad1a8e197c56bc4e109312ab6000804905ee3de42c98c830ab635741ce82031fe128de78f8d430c3220f47aa905d19563e9c39985cf081e17142de82591f92352c23c867f10921bbc2ae84e30cb219746a38d4f1aae120c6ae464790761864674455d8e661cc412c84770cbe18ea241c6470aba13e42414a3585fe14746304a318cd219ac6944a0b9b4612e46cd49fb9b3e361425f8bfa93d30b4c7d249e380ca0bfc0a349db8e8246d24d6c423045d266e2bd86730e29051e3358146930b02a4981496f886617c428349698bfa111c23647d98fb241124a4c035011924e66d88ef8926f17242dd856c8acf17bc2b349058bca08da46bc0130022029494f48cd86c248f2461d23b08bd22b61b5918e9153106c113489b8bc244322afc0350abd1b2620b86c8848710e4121489383123ec2445c42717e11b1620d921a8ab3046c8a3437586ea1562205c6c5214d0fe620580030d3e0fe417947ad80da1eb2411d1411045221e2fb91fe90fb107460048698146489240dc59715c91a3e46b859f115119de33b8b9f0b4a28c233bc5a90b4628d22f5c43b16690f2620b85ea81e7087c92840bb8226057a004c00901760d5465040bb81761b3c0048541211e0ab468682af04e60f24087810b0a3a147c87b80f3084e19dc5f8847d08ee13a434740f38012042c367854101e60582347c6290e3e162a33bc36b0d7644e467d8cc30ab200b231bc43f11990f2633b80bb80120d6c004854102be042c087811502c221a423c868f084e038c1d18ff30e023f6c36f84ef017600ec31b881b0d6212d401687330aae05bc156931107923cea347c0090a82057c085868f02c121a6004854102c21494085810f10d23f8c31b868f196236d431586350d611a3e34780f290d300242a086de903718dc6da92f4900f0e843cbcf21073d1d462ed88ca8e9b107411446778d9e19da364c41d16311a7634e8bbb0b2e2ee234ec59d0b462f1a33bd1bd001118a631489390b2e24da314c59d0b4625222f5d12d0451061e0c391168b83196c7c545718866230a2a8c4331f590e4e4338524852b03fc7c1400980120d3c6508008829717142e78526816717fc2c640098e8e02cc10781930aa203c479285390d9a1b642968187032e08340a580090e7e18142e388930bd215c414a85ff039a362c7934295841e064c07885c7041a0a54792889b1126083c0c98187032e33bc016836b072603c467584f7239a451c29583ff244617ac218860b0ea2209c80e898c8ae311e40408629005a001c8e6840d0a1915463a385510d9e1b0c35980b3041e064c0c38197041a3c94004873f0c6215c467588930b8219dc2ff81cd1e5119de1c9922308623a7c95b92cf0f11170623c884922721caa2b8c0b30aa21b3c7928cc68aa3002429284790166083c0c9820d1e4a1544424872b0dfa1c041ce85710bfe3684078916d112515c643382aa8aa30834292808108f2083c0c98187032e3c9427791491f1603c4200862d1b26345a24ec5c125510ee63cb860a872b1a0c31d439393b2165c4ed432996b6165c5ae41a3975e165c5d8418f95d6058e2cb8ae8819317c43c587811e2220a412081330c1502ce00480b30d8e1b343678631031e3e5c06481631b0e1c7c686855105590326277848d0191063e3188cc712d903268478392816700241ca870318323e5c05985390db203c42e381630a9e1c7c0648f4b25da0aba064c5c702c6153c23c850910920ca4864908f055a3f9c8a383a9005902ce1ca87030012149485490e9016615c40c781a30ada11e460c92ed01e212646c9916d0c5a47348f8816281670e54381800921d242a42b8818f0346149423c814b1832))) (q (q (ReplayFast.packedGroup 6 0xb9e26a8643006e34a48ab884307ae05ca0f6cd41193a017c0fc80d882a31ccc2e7840f0b8a16f46ca8d7d08f21bba02bccd500da0ab40f683b5077a015c264815105ce00c488980da877b015c2b5914885cf01b415682e70aba18fc3208c351b9a0b9401d42e799aa01b415681ed076a015c0a884c91fed0546264855d03fe05440188c1b05ca304444f8d3d105a20ec4218fa707ae413c0488d41024e19e469c90531ec231320a8c1ff09161db41738641113e34f202bc4c900c2015c63f91132105015e0ff84c900c2127c2ae806d00ae13b481f84c900660ef4648909d2072325464e863f0cf2054464c405783fe13242ae805707c600cc1de815305ca40e47f48c9d187619e42df8c98891734d40ff863f0ed90f8e2649058877b00c40198c0e876b07b40368be5098a434a0f6c65f08ee01b41568cd50e66173c20785c50b7a09640f68be517e61bbc60483b5077a1cac2ae866300da0d3c36a8c11113e2ffc1bc8bd7146e07f48a78840877b171432f825908ee16f439985cf081e1bbc39641ed8aba01b415681ed077a368c173803a877b07b466a806d055a197c23b87330b9e103c2e285bd04b21bbc7c68d350c8e3b720f6ccd500da0ab41de855d0cf6171432f825908ee16f439985cf081e1bbc31f866307c607b466443e38c7e15743318d411ba2017c26e81ff2066051c421830d07ae31c46188c39012232741f18c36877b18fc66a806d055a15743318d2903da36ac33c8da7077a20ec4218f1f07ae30b462c84dd03fe30c461c8091191a30a41f1c12705ca02e463c43bd8aba198c51b41ed908a3f3a0b9c4dd01b500160368671000a2fac6908d6f195a017c33581ed1af20ef40b98d6520da210c1eb81f501b105ce0368beb1ade0ef402f87330b9e103c2e285bd04b211dc32f86ef1ad2426c2e2825908ee16f439985cf081e197c3778d6900da2fac6b783bd0cd620b46bb817305ce40cc6b841738b8a096423b85bd0e66173c207865f0dde35a444f8c87006605ca1dec4d5099235946b4867f0ab907b6036800517d6348402f8cad1ade0ef43da8f1f07ae20ec1f184dd18a635dc44f8c87006607b21f1c671000a35bc6908cad077a3c7c41d866b05ce28dc6b8408b806218fc245402f89fe121a002c67100da1ccc3988259000a1c2401783e31a6232e402f8fcf03e61ebc3da83d70e6a36142378037011e022c4fd84cf08f236bc41b83790f6619d413887270c7519d633a825323d209fc6e2863d0cb21b946de88350d26143c6e047b3809e30bc094851118c11cd66988fcf0f6a0f5c0f987090aba1c9c6088379106d1c9e698805f05ca30bc018808b025204dc6308daf0a22145434243e38ce20014393802f069e0f8c30c84db09aa13243d987350fba360436c8d968fbb30441bc81ff106d1ece6968d25124634a21f1c83b1082210c78f87dd07ae3f3c653805d076e07cc1f180d906f230446924727800a199c338802f0e120d3c3238ca71a7201740f986d10d9e1b2c6968d3509b618fc34587271086227c1eb8c7f0066023a323c05f09ba217a017c06d17f62f945ec83bd1e3e20ec3d9880f076a19ac344861d0afe1c52002c67100da00140178bfb17ca2f64604866b20ba19fc78f855d10763e4c5f7402f88f21ccc2e7840f0b8a16f412c802f1a62329c6a0805d03e619fc377855d0cba349469e864701b100be02f802f0cc619fc6e48cc120ba07cc3da8f1f07ae20ec26e886281b3135489f402f80be11e4399873104b2157431d863d0cba00bc40f866b00be03643468caf197e0ece1d9883c903f00bc65c8d851b8a07cc01b90268c8f1da41d9cf55184100be26e84d31b0900162048403079e01b4017855d0c8e37741d9800517f62f948818bee800b0ecc002890287671cc465c8cc1196632bc51887210aee129c8178406800b0ecc0f98005103e41746cf40058e621ecc3da878507ae00140478577006e1c846ca49039a62329c6948d2503e6190c8ac402f80da37743388663005e34c45f28ca71a52132448181f3099230e40478c1b00660b9463f889f1a7a215e8638857107500be331806d1bba19c401786791b9230246608dab099241740f987b51e3e0f5c41d88639872023c8638c370066374c172889f193900be0368ddd0ce200bc1d98bd9197232cc264909b10c500be331908b1e3e20ec0178a34946f18fc3444a3580da367c6d38f9b09ba2fca017c66321163c7c41d87b507ae1ecc3ee862500da218c1a7802f146a13145fd4a3580da07cc26483e313f60de4608402f80da18645fd81f307c6023c1bc802f04fd218e5ec8cb9197a13247cd467180da0ab2323c64717de131c6be46478976134c5f94561898a35a2241c4d109ae36021e8c4d719c501b61e8806d19d2134466c43d180da12dc024865f09310bfe38d858a850b13142688d7c813b12e46e6406d80da0a1404e8d9e850b01b4323829f219e34c204ec06d0c8e3c7c6b7829f1a620a8c6a9809d19721cc41428c6105fe019461582830126198c1d58af51b910a1614f82a300da354c23c86471e3e35bc69887330b9e103c2e285bd04b214746e085110ce20c0414283d1076a1bbc6e443d18cb21b7a04ec069103e0ecc8168d9f050628d46e0406d8c8e3e9c78f82a3053e100c2048a370c3220f47aa809d079e1584335907d00da01a4890902d18a2) (ReplayFast.packedGroup 6 0x321a47dc0051a320e0c64e48f7800a0aba46ec07306b602c2463c05f129123163228288828f0c34032814682e713740b946918b7a172c34848bb800a3312324c64900860b4c7c248b98af62eea453c65b07291d76095875c91030014153485f808e01cc10180b0819310cc20b85db04521e040648ff4844b05ec11242f380320bcc17780b91ee9088600c844905720dac7998f2f04420fe48bf802d25924772420c4b121251dae20283f7073d1d76168875c8cf300640718efe820b03740d240078032041400346378a7613ba23ec33306cd11e629692bc803319e400c402186d6407200cc019004218545ec89588043008423c801910bd11e645c863708f211f42cf891712a2104c1f085ef086a116c3f6886b0cea276c46e87091fc11d4629685208ce3104c33846759e2221ac77b890313b519c61f0845a8c6f00644994635882e19c2315c443225d18a62238f588033464400c44bb81ce0bb223dc5450dc111de2f788c6805717bc305401980560062154c7470e59092608a8324836b108c8d94019803218d431586b10e8e1b6a015c5391081009e2068b3680330064010c61512b10066518801917b224d42f7876a80331b0c33a85ef00561cfc00c846b114e0d4c9318020803319d400c88a6804324344a288f71912237200cc675004e0064076893515ea008423b81b5024a355436582a8836b00ac39f84471eb219d4013801901da24d457a84bb17e2231470c402b805619d449a86b3036a1d4444086031d2e09243c441b58056305c0da8c0d15ea11e423b84e70c5106d65188636805719d400c8027036a111c0158be501dd092621f843b11f500ae01581b5003226b47a785e724c6180c3678248805700ac33a893515ea006401380ed1da61b1c5eb41b5805624d42f786b3117500ae47e8675126a2bd423c802b004211ec01388a7117223743618125121a148c07f85ff036923f6223873f0cea24d457a8f590032009c07786350c561ac45eb46758cea2f6c5ec48bb946222ec30546758d6624d45188af50f12110433a476b91fa182a31bc9350bde1acc3b591cf0c6e1cea0d3c741034d24d65f8893f097624d249fcbf10a5e24fa5f8caf51a892f963a38f5897b71cfc1ab45719a6e15c247ec6b3104e21ac47e4af58da21b3457a846b12652bd62288bdb0a5a1acc5188af497b72f6436886cd08d50846169821097b31d0449948fd8e7610d421f86c311f92f5e23b82a9855225125e7c43108b90aa675a82a91d952cde00282ee966b108c8e94af5834e24ca45dc82710d622ea469c75f048122ee8e788dc91031d442f787890c160f9c2208829110222ec68d88d2955b108c23141e18ae23c4c92341b583c225440da8e2c946b176c20b896e8cf319e44204813902620aa518c5d9128927ee21e927e88cb3fbc23249e98896071c897499f8e06343a28bc4811c9d12ae28b84ab1bf5253620f91a88a2f145c26484d51dd112fe25f8dec91d71804965478d8f1a089a33ac67511b92316462893501ae23aa481c1b10e121642465c0ab1f69231e299860a90c706c477b485f897624fc499885f129a169433c88b890bf11e423b847d0e06436c4cf85730b6e232c0b8819b1df222e43c5859f10d625442c58709109317bc4ed48458e0e1cba420c4bb127d1f761ae886c897712ec23c87dd09a23b0225dc4770976131475b482d8b6e118240fc665146d1f7623c84771d651d6626387588f670d0408a92928edb12ec6f3475989a63aca1dcc5f108720ee239ac4cb0976380a393c36b084a46ba377c25504ae1d5a33cc47908ee13ae05784ea8ceb11e423d86030226148a234c41f08d119c621a845a899b01146b141f3a08213347a2408d80b604c426d808c80bb017401a81f3011d00be324802e8c97192c4f444c189823b242628ebe8983135c2608ec08c8f010c244455da0fe32b2245c05f028d0ed62c98f431f2500f60339084805f00f401743b383ee1d620fcc83b1f4e054633488c680db018401981f9011d0016036800502a2122c341855d076613442698bfa87672fbc26e8d8482a3122c0a883b5000a09641ca865d076516fe02e81f301b10ece67483b319e9133e2878dce87c7444c048415199b20544002825907c5127e0ff80908917054466f43e38cbe337c1cac7330e6211e41ca43b3876618620a8c06d17ba0544674439d873a1dba1dec7310d020f3439043b580da2f720b9c4d717ed022e30c84b71efd015e2878d8c800b33a466a800500da0ab402b808b17ca2fbc88f8bf302e601945e9866b00da0ed42888bf6876b01b43d88bcf03db013c17281491fd105ce036911f17e619ac398830b10763c7c049908b18120eac59a408b8116054626486190992018484d408b80ae01b41568cd5000a09640458d2500be19ac0a88fcf1e3e20ec42f84db1b0228dc36b8d8882a335f43988d9502a2162433f88490c7a1c8425b83ab0511022e26a90e519aa022c26a864302e60f5c421915703d90b9e0ff80d882e700dc66a808b02e607b66108d3c8117135432180370e661cc432e81ed0cce1a3441e883b10863d5478f83d7209a3f3c2ad870704e609b41ce86b118fe34d40fc808b011e024460d805b024e3fa462641ed8cba135432187330b9e1cc420785c50b7a096417384790c761bbc331868d107a210c7aa83d7209a07b42ad839d0e0d)) (q (ReplayFast.packedGroup 6 0x21541448e5f1cfe0eac039816704ee1eb42c48e74809b02e4026801891033c64427c3f30469211e032902c8d631a5c35846e980b61ba2411c6eb0aca1c1a098ced11c7a04c46f8413d827a3bec11446f98e8a1b82326c64d08de0c7c13586f92421006600c8f1a9043006446b43cb80320f2a1d1c01907451f3600c8d3e857b006415e4797803242aa3b2c019253d1cde00c8d7e8df7006479d46c7803236d2353c0190df5075e00c81d68d230064894468380323ef2340c01924d9198e00c90cc8ca3006483b464980323402126c0190499191e00c8da08c77006466145c580323db22bec0191a55158600c8f568abf00647d4455d8032363a267c0191b31129e00c8736890700645fc44658032208a204c0190f99028600c80a087c700644b043d1803246da1e6c01919150ef600c8d02872b006467d4389803248621c3c0191ec90a1600c8f6684f300648d6410980320422134c0191fa1099e00c863a805b0064016414b8cd6017c32280350296422c133808f07ba44748ab42678c8a3fe20a5c66b0c8a425a082c41f08c9020e02f8765118d01fe0258ad680b304ec1f1405781060f4412d8059072a196c002840907f60e8402b8b7504b60e5432d83891175016600c808300ae0f4412d8ce9000a1ccc2e787310b8a16f42e5807f216219a4082814b06f2099c340863b104218f41c3900300aa20ec7d3907f108e129c6518be100b2019c7f283cd02ce080c6248d8f1edd099e2e585cf000a17142de90b1020a3414398872b0cb63c843838c7b0ab607f486b85aa82970f4403f85cb0b9e00142e285bd21620414041805707f610240a587090b162dcc3cb872a829700641e8807f0b96173c00285c50b7a42c40828ce900ae096c39987311a321a0431d863d0941041600285770af615f468c83bd194501fe00c8ce907a2020c02b825b000a1ccc39883fb0b8a10242e5864500fe196c790863b073e198c340868d0b1620f47be810516e609ac149803f16c21c4c64e4105803233a432283d100ae1cc4399825b010601fc32d863b1e421a0408282791ad20e0c646410591f635e203fc01907a2020c12d87330e6201fc32b863b0d021caa03fcce90c8a0f4402b807f1ae2368c6e6866920060e1441e883b1efa3e9c395826b20fe000465d84a70aee0ef203fc00508120fec1d08ce90c8a0f4404180570296240c1c386692006015441e883b10863df47d383d704d241fc66a801904b60e142af8c35197e301c03f8167040600b408280b08297001420483fb0742015c5ba408380ae0f446748cfd010622ec66c814b1ad219a4322874f20060bdc5f5883d1076321c04e8fa70ab9052e322915f02960a143a78da904ce010c32287311eaa3df4323831f04d6156c1bc87070caa368c1698f9f1a961b646cd42858b8a172c5f98c070e46162c45c8c088297052c66f4267907a1a9c3918daa829744448af86450e6219a4328900306f220f441d8f551f4e191c83f855b0296326c391870705421954142414b993e02760b38203008e1292041c8bb07a2015c6748cfd013a096c1ca82670c3220f44218f551efa0f5c7ce82a10106219c34186d90d9e052c1a1835b1ee2120c5f781ff00ba29040e78cae8907100c20485cb243e2224973928d100631da133c63d1aca010c36a86d90d9e35c46b68d7509f21994893409d80ae33a467e809d11ee350c6b284831aea099c89e8c228907350c6b28005081a0fec36686c71ada35c417782d309f22c6a133cd7504ce199436986491ae1099e6ba814b0cca440204ec005055e33a41e8825b072a18f402b8cd900860274442826a813b33a402b83d104b60e5404e8cd910ce1a0c67e837919ea444432a80190e6617142e587230df6163c1338285008e3fc2142cc9519063274333864884cf172c2e2858f040631da04ed15f19b1015e1e8825b19d233f400280570dee02742418285072a1b4c330409d99fa33a404e83d082e719947c08a36813b015c37b80050c82137426284d7013a342c4868bf31b3612e46d186cd1b4e199451b883d1efa099c16982a11a95027626b84dd00ae1bdc4338173013a36dc395871f0d863d6a04ec08310ce1a0c0028409081a100c287809d180505ce12d83950cae020c433868309ba0014204840d080605cc5ff8917013b012c1508f690a8202720b9c66509ba1a4c26781730a222f4c51b883b109e438c36c8be8899f1acc12d83950cae0a8445386de813b22046e5405784b6015c2b08d7709a20e5432d8d6480af1374348825b098a135c268805711ba0274267839514160a12267c65b0caa362204ecdb9013a364202bc4d109ae131412d893f072a015c32d84cf1b71015e02b8482927f00643998731050a36a46d3865b1f85237626280050cca23741428da91a163c846468a371f023e7246ec4d709ba1a4412d8395114e36e432d8482914f0a8434986650a2228dc41d884f199e438c6224881911202c2348c25b180e13142688bf3114e2fba1e8c005055633f444086d519d20f4446e893f0d22251249fc04b1289237646e893e87a31b641e84945999231dc8568cd8927f327c6648cd5206e33b249ac7f712670f6c8ce48dd808e080c46e491789ae36ca486c4c512050e261c48cd4920736a41c28d6891fb0f7c8bd4389870a33d21c3c0050712341468a838718f50e267d783850712) (q (ReplayFast.packedGroup 6 0x524028866b0c8a1a2c41e883b1efa3c7c8678ec509c202c47578f9d22422f5a02fc0831c462bd4750814901720ba476e866b0c8a33dc02f803509b631bc245883d1076210c7be8f1f07ae2074135908b011e0b5c1678361086e1ee43eb81f50785020e07b8af519ee05346f8805f09b604dc3db8082829b19ac3228af51d4201c40a68bd91d8a130c5f480af1d5e20bc8848e671cb6059c3d64be9809602c4757866b105e44245eb4be18406396a5ecc04b15ea3a840a680710cd6191427080b11d5e135c88490f517af396c1018e6697a714747704b738a1e3b8259bd0d118cd2bd6195826105020a9a423c2a3053e0bac7508e8f204a211c71e4a378c860a8c1508eaf1cfe3a3c87a91110616399c505ce5b013a20f249cc33d1e71213e12382450b6e213a489c165076e07bc0de490f843e09e41fc49038e8228ea47cc52d22c5238e38f909091b347f44b448cf8e061cba466c4170fda1fbc78887811dee07c411347f188261fc2328c4490ca108962ef8224918b107c88748a787ba233242ac5f119110f3e2f183ce8127178c049440d8c02240a011c015004500f6261803c87db0ffc206402787f6009a1d7c41d21dd0c4e1f68312868308741d74109868204223f8c3db0fe119468a086508c93112432446478bfe191a1ccd2dd07310f2e21383ca857b18ec15e4815882620521bdc3e906f5133e60c8f7a881b103426748258a9e231a3ecc43308f91f1e1f98890897710a425d47af85c20c0c8e747058866498468846fb8dee1d621c7c3db06c20e3a347c417086617c451a845d025a3672327c417127118ce21a86328c73106c3ff46338e821c12317c4a9114d18b677e906a8bf338542688e1a8a2712a433a44b589521272252c4170bc2089a16ac4350ee61ce4195862e85a30b4470e82d51c1a0b4c70843ef865a115a1e7c5f90c190e6e2f7873a870b21ac3f082fd0e750e0e3c9917285131d241ab42838e7e404a13bcd131105097e389918a84bb1c4c1e140eb839e15d2049c5fb0a6e1832014c7570f8d009620d9244803f162c2c6870903623f7200bc12704b6005c00f825f04b200941d58a0b00521bdc847809304ba0f3c13b83a3074a03ac1018e0d1c1e02c425b864f1c361864144883d0002441213bc09312250976049908f010a00a437b8a0b04b2110c22584490a26243c4678a3711f2238c19987a5177d024e0148a0b024e005c12c802501de38341c28e128053096c12c82ab00520eac505882504ba049c1f986330c5a096c00b801f0c7200940588093041215d479084b5118a09dc07581930e0d09de7078e131c2e382c70d8e1509a220ba049c029024e005c00f80b103d60eac505825d089611241f9863304be096410181cf073e12d404982771c26382470b8e0d07061f6213bc017004a03ba049c12707de096c12c8e831cda38c41cd8e488053049c12e84490756112c3b9908f015e12dc1f7825b04b200a47418e6d1d1638c43ed86191c9220ec13b8fa709c200f47434029824e097422483ab0896423c25b83ef00521384049903d1d81024e335861910763c7c822908b00ca38d2014c3ab141609742258449024e402484780af096e0fbc00b8025005219ac30c883b1e3e422c03280ef1c0d00a600b802904b20eac7538e791c723adc59b8065094a1ebc04982831db203fc38f868f11b109de25b8af500ca215427386d70df609da57ac25b002e00a412c8e6d1d163a14252884a90ab0964335908b1e3e20ec345907310a9231612d8017003e00940588233040603ac7058e0f1c2a01a462f8e1a8df70194462427784b609647388e6d1cf238bc73d806504ed0e6e1c18a3684bb2094505812704b6005c12e825f004a0eac1e786fb01d63054609839b08212b5e1998e108737384c12c8e0d002e423c70d87db1c120e6c101900a8fb70e0c7ce81fd0fb51bee12d825f079e282c093862d002e097400f8639004a0eac10d908f15ae1bec20887070bce2bd45b0c0ef04612cde7538e791d6e444472a4af58ab6096c00b801f045a080c2b58e0f1c3602c470a866b096e3de462f4ad7804a16f41fd8d5a904b009400b801f024e282c71080eb074633d412d8e8d04b239f47568cf304ba097c1d58af515ae112c412908f1dae1044058866b045a12dc8848e5895eb096473e8cf519e6097412f8449082208b472c838312252b5e12d8e8d04b239f41f78e3b00ca3b5c322866b21861a2251bc8cf01fe23e2518c0af0555282e50588f285a30b5473d82d11d390b5616c82d51cdd282e069894087870d841e1476d87b64a2a3acc3db23050a96051826f05490c86193840906411cd63ac87350eda37f24edc0050e661cc41538773051e099a4cfc32722821572076c01b002203b241fc83f047d25a64cf8f7f075925862f080d107912566218832d2545254621983311b4a0a524a4c5d90a6625ba4a2c113215d24fe354852503621acc81d47df8a5a40421f2c7df07c9203621185e51e46203423049178c06243678c90750905240e2ab81d30b1d008e011801d074520364b4804d101923ee2f8829491ef033c1b4920c91bb105c06790010e99235e3a08670918f12a405948bb8572038408d91cc8f1b105c3c686348a03120428048b99e223bda04dc0a5013600b2453cfb92031221638f81cf0b21215631e864300fe39ca13bc63f206e) (ReplayFast.packedGroup 6 0x278c41e883b1c7a3d548678ec509c63b447cf800110b22f4a019c0371d4200bc76c80311d7600cc3348ec509c63b4401f8edd09f20844036403f9db200cc3328ee100623aec34b8619107a3d547be829f1cfe010c18f8593058e4574772403380623aec76c803f0c861a2c02e8ed10f62388c41e8f551efa00bc1da80411dca396c0198e7f015e0c7c1638045100602b4182405d80623aec76c8643107a3d54244855b10763e9c01784e31d8a0ed4020907f1dca396c7338203013a059c3d58e7e807f00c475d804300d900de76c8031146e3aea017c02f1be23b640188ebb007e00dc02cc74f1d8900fe8898ed8806f00fc7688eaf00623aec0178df1006e3b64321808d0b7e38f4733851d1dc2199434681f3107a388c7aa915501b6396c747825b009900fe75780311d7600bc6f88ed9007e210c0fc8ec507ae144471e805b05cd00fe0188ebb1db2190c801803d8d1a3b1476c866516e500be76c803d1d8a19a40178e8f00623aec14f8e7f1d5e00fc2039109141500fe733806b1db200c462d8eba807b00c475d802f1d1e0a7c73f8eaf2222396c76c803d1d420b7c433803f013a212a01fc0311d760a7c73f8eaf22be3b9476c80430c8640ac2c78555007e20f47be864b04d63b741bc9284807f186476c403d805e00fa01ac37123ad00be01a8e7f05463a840178ec5007a40a471e403d9db200c475d8643006a39fc1518ea1005e3b1445f8ee1007a1454768403d9db200c475d8643166d00be01a8e7f05463a8401e802f1c7900f60188ebb1db2190c63180651da221645b9402f80ee00d473f802f1dba0a8c75080491db219ac0188ebb0c861474770885920f201a441e883b1cce3d5478f88471c461ec4768814f00822f84058402f806a39fc12c8ed90cd600c475d86430d1620f441d8f551e3e00bc71182a31d423abc83e905d1c7a399c02687f91cb500d676c803d107a00d201eced900623aec0218f7d103a190c1358f55050e2f4457a8ea10cd6094c042846f007a3b747cf921109fe1934768854d06ca1b9c0aa8783028a279201ecaf51d423b6433580311d76190c36586d71dc23b4444b81471c46440471e4035806243f475d403380623aec243804109f213ec72d8edd073a388a018ced900b239fc0188df100c2139476884b7006a3b14334803300ba20ec7d3907f007a399c71e805f1d1e096c150804d1d423204711405d80b239fc3228061096e00d48018ec480b300cc03f8061096e00d4762866900b2215c7334059806237c402c829f1d1d01660188df100c200cc0b3820300b23b943208073096e00d43d68ec480b315ac3d54035806237c4270806080633b640188e8f006a3b1402c8e7f01161a9202cc03100b23a3a018c061096e00cc757808302963a8473f825900ba00c471182e51822227c772864121ea399c026808f02a6452460c80f0811f12dc0428131093d01763358061096e01740194031806212dc06d408381060cac04282ac810701641958b2680b3016475080351d8a19a412d8061096e3abc0418e23006204d47d940839d8a19a403084b70106399c1d9855b2291020e019804d1c7a04bc762866900c212dc01981ff012201761eb84011086431c7724059806a3b1475781ff0d4a0a7473f403584b6018425b803309be3b440418ee10cca0164750829d1cfe00d4839884307ae023471e8eaf03fe017461c8e67009a388a02cc06109be3b4425b8059011707fc75740839d5e018426f8ed1096e00cc0ff80591d420a7418b8e7f1eb600d41d5913100ff1004772406d853e39fa030c0331e421caa01fc2a11d1d00ce75780611d8a3b6401f8df109ba00cc7508e5b00da39fc0a591090fb63a3c33283ab1dc20c5c7ad406d9db200fc6f884dd00663a8472d829d1d1e444c61840619cb600fc6f88ed909ba0184757908900d900fe01f8e7f00fe00cc7508ed91cb60a84747910b1d5d01fe76c8e5b098a135c7628ed10972143c76e8ee11d5e05cc7ce403f80660a8c7504033807e01fc76280331cfe3b64262861910760a7c8678e8e80ff00fc432872a807f37c476c80331cfe00fc1eb8843011500fe76c80331cfe396c01f8ed112463dfc76284b700c2420a01fc4db02761602019c0331c7a396c01f807f04c20cac157407f9db2020c7be883d00fe023c0fd8ec4811f3b7476c851d011d01fe322865709723b44633807f1d89020e8a5881d21fe388a019ced9006639fc3228083026637c427084e51d8a3b4401e902f18cd04ce04184b7006639fc76c8e5b007e1ba40a4876907ae3b747be88430cae207416386b11dc219948394083806639fc57a8e8f1db2396c01f808305f20c0c77081331dba05340a48df0829b19f41d5814c83f719143e4414d9d5e3b643ed8e5a82933b640198e7f1cb600fc32587a907ae1374374413380660cac32b849900960aba041c75d1c4642740418edd1d8a192c16987a71efa1f2c41e833502663b44287808f903e3b82041c6690c8a427476e92390c9500ce76c8e5b0cbe020c01c80331c4637c414f8e8f20fa1ed4405808f1d8a00f476884e520b5020e0418df1053e020c6f88ed91d1e41f43da880b011e3b1401e8ed109ca3dfa047c65f00fd020e76c8e5b03f63dfc25b80831d8a137c02c8ed081073dfc25b91610ece3e9c02d908480bf020c711805f1be2135c0388af51d42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12660e481930411062e2ab81d3031642d2249c33d2149081624580a90409122e0e081cb04b11226427810d821a041c0164487888e053216ac44d026609120e8c4830896179c1228f1903a2170c12c82d5080d120e086920488ab17644a1440b88021d04498440781b2418a135c423088e09aa200c61512ad0f8e3018113217d0f5e3a0845a87a311c475f43cd86ca0f2e2bf8bec8787398c8a68904877b06140f943b588ea11cc2f987e717c50ece20b83e1211a30f21d4c1b710290e761b58a6a872b12a40598d670d5215542ab86f102a212440a343898e963d621c3c5fd0bca184a1b2c21508ea11cc2da87a1047d0d0625490611e1d0cd61989094864710cc310861f10de1e643f78bed047e417c92343218156082a18fc4a9127d0c763009194862f03d44f94029886a0acc20a802886170ae41fa837105de24e4027802c860b11241458323080a2f9a17bd2bf17890bce788886b0f5d0bae15e82e99ea218e2173c34f04da2402172cd870e06048468442d980b6179c10d84a905b10b7e02d85ff0bce086c2a7858b20320b6625980571fd613d427b801685af1fdc7794223882605e4896822285ab096486a80c285a70cdc43042cf8dfa023a160c3310a0d0af62ec8476853b1054319428d8bc2216a0d2c02d034a06ac0709294850f10a411a405980b20a1c4fc8183147d0a1e0bc817d153d016653f8a2302f62dc200bc01700b100f600b803c850b005c48b4279802e243a026c0170099026e00b809a84d7005c4864267802e2032110c0170441096e00b82f284b3005c33c4253802e2082127c0170795093600b82bc8423005c3cb4203802e1d920fdc0170d8d07e600b86a683af005c0eb41f3802e1a420b9c0170d0505ae00b868082d3005c3314167802e19220aac0170499054e00b864682a3005c31d414f802e17120a6c0170af9052e00b83408293005c2b04147802e157a099c0170ab904c600b84a6825f005c2414121802e0f4208ec0170799046e00b83bc822f005c1ca4109802e0e2206dc017070d036600b8284816b005c13c409d802e0422048c01707c5023e00b8266805b005c016408d845e08c41f9808b8b6e11b2041c4130c6501fe21f887280db104c47e4017802e1dca035c5ad1e263bca034c4130e09005e1ad801680bb035c6fa8c04802f0d6430a88a3125e255400b873f00d5005e451892f0c2a255443d825b049e0964034805d1d223a0476985ef0dae1b4476d8edf1dc619ac32286890d260d3c41e883511e6005c16a870d123901a603488a280d71b6436a86cf0656096c12c843500d23a247658e771d9a0d0c1a7890911e60c3416c876106cd01a6299894080cb06c47fd4061819e389202fcf1110d6220c8d38bec80bb1d0449740598d4e016202dc54f0bfe12c417f40438bc6183a018c28d25110066361834300320c94146877300861c7c38d8f5d0062429420586dd0a721a9c39f805700b6153c2ff821b0bce405478b8f6f2585016e1a186c300621b743a3873f0ee6010c38d840b0d4e1c5c13390a50a8214e400c8325051a016c32f8493055e02c402e8559242603c41f9912a80bb0e1c96f802c80b70a0438f87090a9e15b433085d51e96098414f827504e2162410680f10b8e016c02e89c112fa27241b083dd231901764e983df0fe23a8c7098ea909fe271202dc96712ca1fc44b140318d860d0c00c83250bfe1dcc021871b0e2e153c34f83d10006016c2a086d30e5e468c35389db07da0c8429c84f50ba61594222852b0bce15a42c480f11c8e08240188ee31db639748738ebc806329042fc80311d4e38e474d84550256259a018c4dd09a2393c6f38eb90cca00c202dc54f21524884323401986861dcc021871b0e2e1b0c2a785ff0032492c39791a30dc21a7c1e886a70e06276c288850b000648542e99195063a179c0b58fbb08d610aa00cc12102360d0c3b980430e361c5c39180590032142c27a8937214a195c13340598bce0a1478b401980861c8c090811b06861dcc38f871b0e2e3d742ff8059214a102c29c851104ce465400c901f01461d9200cc121023604543b985610032070c2b980b10cbe0aba02cc0430e461d1c39f8121023604541a187730e3e1c6c38b86c30bfe1a7c1e886d300063c3c29080570b12016c133805d0856016418e82a7006e09fa02ec3a91132158202dc7730cae19642b982af070e419202cc2c11f7601641d4873680b30ddc0b48015204615ca021c3430d86153c2ff902b00861ccc20586ad09ea0b0434f80030ba6179c396872b1f2e1d1c36992150856149c145831d24fa1042021c04306861dca021c54f0bfe162c25886a70e55010637086970dc500fe3a29174807b047408b802d03ae1a6a01bc343055a0124153403185ee00c414f8e730c8a48e47ce40319d460bdc726402f80c602d43bb40019db200c475d84d1005e00c400084ef000237c40188ebb1db2190c01b876707ae3e9c4218151007900de0008df1005e3b640188ebb006e144425484ad1c7a016c3fd80d91cb607ac0fa90211ccd00de0188ebb000237c402c8ed8806720b423640019db200c475d80331d1e0c2c01780011da2138c762803321a23a3a000c0011dba00dc75080331d1e2bd473f8ed90cd600c475d87b118c6388c71e82eb2049000676c80331d1e19ac01b8ea1005e00c475d86430d16) (ReplayFast.packedGroup 6 0x2c017458180161d52007c00b001d15f600586228ae7002c41a456b80161d6a2b4c2bb03ad050e044814284ef108413b45658bfa1d24462916f035239740bc817b16f5158637e870102a1157e04488188abb0b846ef813e899b1d7c17044ad867a1be2204c4cd01de3fa484c42cf8a4a149c86584ad09ea07e406c82c4851f0a3c5e5428588520a12147c28f23aa102416789f08a2b13dc87c42cf97620b3c5254475866210c41598ccd17bd0b3e1678b5d08ea31cc5e18b2b0bb213fe199829c859f10d43a08331059e2cac272c3670fea1fac1e342cf8e820cc421a85ef043a10a45e185330bb20af428388271062104c43587f716fe46d477987091732112c1b58fbf1f2a30cc7e08293059d0a3e8ea840917622ac44f885db149608743a0843511ba00945958b7f084a13945ae844d05720cf46218d49023a3cfc147826d024244aa272c741066a2f0a270cf5d16b911d62998bc2828b0514181813e881310245e5440b87be34ea204caeb23aa27c42048bb10e82292c23a8b2b0816137e47e84b9a4aa2e6223acbb10e8210cc5258415066623f41b38b9908e71fb4788886b05c2473c07b86b323ed11962f382868817105c2098ab116fe30649854409879a27c209cc0c90d1e04ae095813925650f365758bb116ba1d0447d8f11079910063c58f110f820f9e19f8b98879b209c1e3c2bd17850eee8d2882686170484185408b9faa3cb48e581930b7203840b9808b07fa05bc0f943b58f3616b21d2c7450c210c9e08e832686cb110410a8f1110d60eec3f0434186d62f9a013c2b908923ccc3ba8d49004e0a640904323885209b489582b9222a3cdc0c983a5073e0ff41b6836f0caa1dd4204846484ef0d4c8d941db84b20f1a006c26d23dd002e1b2847308ea10042ed85ef0816003490b88290c1614b4437800b12960f9c2cb85a3129e030449e400d83b6002e27f879506ca10042ed822702e2002c13b88da8017003400583650802176c2058213181a08244a781c7076a247a13bc4ff0f2a0d9420085db044e05c4006847508e6485c3cc827683b700341b2841b083a245447a826d0759003645b840106ca176c2d284ff0f2a30f40058323088210ec1a088d5001a244448d81db09c90d061b284010bb613fc3ca83e7044e05c400583410a2a24521a0c43b123d0c8e20085a9127a10042cf894f06ca10042ed840b08ea11cc90b88290bde182c2968340801710042f7840b06ca176c23a8473242e20a4305852d10de0c8c00583cd1162137c2cf85a9125224842a7921f123210ec06043cd8802102c1b2847508e6485c27f87950fde105c21a845b1df207f445b400b864613fc3ca847508e610041b292170fde102c2ae8417086a116c77c81fd001622aa191c4b909c21572005c40108ea11cc1b2921710de21242ed840b0bde105c1e6800b0f0e0c8a2aec4010bde102c1b285db08ea11cc90b88290c1614b43cc886f11a2473c1e682e111062fb4359892901ee06c42a6c70908e11386200836508ea11cc90b879909c206c477b88da89c310041b284ff0f2a428c77c44b989c24a8420085ef08160d942ed847508e6485c414860b097210042f7840b06ca176c23a8473242e20a430584ff0f2a1fbc20b8435047a117409c88a489c3153420085ef08160d942ed847508e6485c414860b0a5a084c27f87950fde21bc2ae8417086a212411e845d0e761c2419581390d6622341da889d0392405c206886909c1157620085ef08160d942ed847508e6485c414860b0a5a084c4378919111e10ec1da853512520304490454d880217bc20583650bb611d423992171052182c29684ff0f2a21bc301894502262244216873b0d66149c27b8173013e230406280e5047a1d3447245158e062532205c40108161cfc1b2847508e6485c27f87990f2a1f74452920d11ea18a419c88db11f6242a27fc3650802176c109847508e617bc2da44fb8e361c5c04742bf857e075a27cc54f24f105560a8815489cb1c7c315433588620cd2271c55700590d9630a836512ad0c7621480e7046d08b6116819f09860134097807d063913860a390e887a314bc305436591920d941e8400d89c2169400644e19166167c4a3447185c6325a1e8c94b0bae16942d18597116e24f44a785390bde11d423884730952221448f843b07a203044378cdb0fc90f4630483d089bf249c2d288b088ab12cc059436586ca236c22a88b70b52167c49e894f08e247f425486090a723afa22ad1e508aa24f42ce894f18963e1c32d905a88ab0d9446d8c1712621d042f791fd129e11541e6436589be253c2cf88b70466305c498874123ca03141f985ef112222941b2894289bf02f449e85a9116e08cc1f9920688df0b7c16c91fb01650d9623784730bb214cc28188130c1500362cb88b480170034005847508e6085421987e906ca1fb40de83b708b5136e3e38232879b11d423982150fce11041e644c58172081c82b8045005902560c98187239609640e68095040d0c8e23a8473042a1f94191434190de030639c873b0e121acc1a0401f86c2007a05ec6011832153c2f3821b01823c5c230856f04621bfc1f983fb091e208c23680bd02110306300854f031a067c26180c1021200b4257831c898718042a785e70436091c78c88810212100c83d44b9911e14cc49244a78e120b7a24fcfd5028d)) (q (ReplayFast.packedGroup 6 0x12d45e08b790b46104c5db84a9110a19d45c987ed126512d62148233255a114c2f8853308ee4acc41380f71e2219d477b81b10a6e083403b82690a2a00b2240cb7d0b4612a45ba42ed8be203fc4a892b3082614cc5bc4169826610a4119816905c203dc956844117522ebc29984770b4617fc3c4882717421acc25a8c0a82d33c4441382bd175104ce0b4856b02660bb460c8a0915ce10d42ec847710621fdc3388ad085db282457382ed0b6a15f45748477104e21ac21a85ef04362b442668131099e2b8c56a848107be3a8a2bec5b508ee209c4358533086a17bc5688ae91596133419884cf15c6120475e8eb50db23a52176c4350ce21fd43f585a50af905a62b58add0267170c26f8429026603a47ea822f00a6174c214849f05720cdc17641338b8604cc2e284df02d2174e51485a516f9171626f849fa55a127c25c8bc0893f127c2d28a468973104c21a853308ee18cc41883310fee19c450e449f882610d429984770c6620c419887f70ce228820b4c6010316127c0b484b907fe41d413441338c02113478c846d03a604ca2e1c5ef09be483c2df882710d628ec5d78b8d0876169c2668ba08b7f0af45d185a5146516d62eb85d915c915f615e8ae48ad713841e6856b15ba2b9c29985d908ee20c43fb8ad1086a1e24359841307ae0f6c9298ad48ad72b7457385330bb22b2c198863308262b422b2c4b30b21150e0e1802c8a6f070c0c2820889c33f54270450384d21042272d005039a359a270c193030e472c070802d039a082226fc4290bce0a1c1168460899b14e406044b98a2a042224fc18b093d0fc63a089de879b114c1db43c788a648240e48591081a405c03e85b9005a02e414343b7a40e0ff490481c9023207cc1de91d6872b481c1fe81c9112605a21b1c53907290ce62f8876311f5004600e801103550c8e47d80ff0f490b4e29884cc835f0f840bc81ae842f085c1b18028854b0a4c12642658f7a104c21882b323b6499a131c0e9005906f61318265067103260de800f8f0a003a035c9f1076e01ac0648b2b065e0f9c5ae40c980d627c41db831506560f1c7618bca80d70edc19589f117620cc45ae810513e20edc5d8833316560cc45ae82b9065601ac5e5874101922e6494182d305164954152813315d503265e58bb10e820edc4f8833116ba0ccc595832b00d63d7457583231562176c06443238e822f0c19182bd16fe20c4209893482570cac43640c982560322019c44d057210a4229803305aa04cc0b991071e3100ce0df818500650ede30a83b700d627c45e583cd09720f9c5958ab1241a1e2c7888f01083a084c5ae82b3087e23ec1f88aeb22862e641b0913316fd12e61e6842323a60f345e583b7165627c45ae842115d621545e14421888e1d1c8e243cd97960edc59589f117621d0421a84e4876f18541db842123a60f32256c41b04510f361db8353179627c41e3cb5d1e7a2bac47d8f11104e42ec1e343b7979627c45d883cd05720cf46398aeb0e820f1c3a085f1104e20c4788886b1ee61fdc77b91b50892117c1db8b98879b2f2c4f88bb1079a2f0c5e589f10bb214cc25c84ad156112e65e589f100d614cc2ec86330826022c5bf44ad882e18ca010c449004107a603981e888e70664104445388524a42200c447029a0644825416f81c216e40f9817302dd0f9e1a3886c87131f8c2be43398ad615f2133c34f24bd0896824920c8287064407489ac80ff1d14371406b851e27c403f8bb100d60cac1988b5d020b1b0c29e86f880d701fc5d889f1051e2f0c525806b15d610cc0828b5d0bee17ec36180430a7a40245e38bbb0bba12040448531095a239c59580f701a6149c2af84f10efa2044281410580d62bac52589f117860a3c07f8bbf0f3a1dfc8048143177501ae52589f100fe2ec4035873f17860a3c11281051562105c83580d10bc21e443c0877f0fde157c5dd84350766115c5bf83df0a861cbc5cc816706860102112c28f0bfa087452589f100fe2ec4035873f17862d7421881051562105c83580d10bc21e443c083b30efe1fbc5bf855f08ae2eec1ef85371732112c1b5860d0e5e1cb481a85bd0e021c743e6808f16561aec918805c820b01ac39f9013051d024e136810480ff01fc19590bb00d501fe035873f1786292c14789f100fe2bac0498b5d044a2ac42f09259165610048fc4225888a01ac39f84231e99024e07f8bbf0f321e743c0877f0bf6024c2f291650c26031429684cc80ff2f0c1478267156227c4068806b00fe03c40f1c3591c2101fe223873f1eb101ae525828f13e208945d8833915d601ac199833116562d7492a84df1732078c22981b30e8a39aa035c22517620ce45758433149627c4147807f0bee01ac5cc8389165611cc1b34389949617dc03584b880ff2bac5ae80ff0bee25441f584150a7a01fc595834f07110ce64f8828f178608945d884e1066a46fc558422597860a3c4f8856515d6089419585b5088a16fc55885e10e960ce4595841d23f21e2c15883e68b7f11141958423231116d61958aeb16ba2efc3cf88750a7a473c1c4c6b30df108965e1856514960a3c4f88225088a474455880d1071108965758b5d177e1d2c3cc879d0f021dfc8c3809395620344112855f178e024c5dd456594960a3c133856515610e263a5838901e238922c9c6c3060900be3988f988017) (ReplayFast.packedGroup 6 0x4e45638adf066214d431942ed95a20bb4599450d8a1a2a1a257c0190bfe12a429c84af24e216ae273848d02a1143600c92f10a1a0bb453d450d94aa2944529852f0662020a13ec27d0a1a47f44ce450da5e210d44f285fb0b6200944b8427d8032153c2ff84350a1a14cc29a827d23fa2b9a286c4350bde4bc43058827105220c460587810fee2824286802520d62b3a1b1c129091e153c90f805b003217fc00f85050392405c8ca87171eb60d8a282c54f243e16ac98c92f1086a17bc4f285b1082e17ec012896512d60f6c297850507ad17ee2d489628b6316a44ad45ab8a52163e5d085a91475123e254853902da123c2734529886a4bc42f7827d0a6a182c41488310f021fdc286906b082e18cc291c33116a914364fe88d7150d09f69788f3104fa14cc5a68a9d147a2dbc19883b284fb17bc305863310520cc43c08a1914e230f459741ad95c604e45504129803e09f400084b9034a04a45d085a3175d04a667585ef025214b4305882710521e040d684810cea2964267d06b15cd12062d1848117820bac55741ad976e2a8431c8b74825333ac0d68535025213020d6c2f7086a17bc6758f3108b6128c3058129104e221433a8ad307b62b32094c5ef0bfe182c413886b10921c2462781ad0b0e04a225cc5ff095214e489b84e7014a06ac19e86cf095d0d8e133824c84fb00040e4836300ae007c30285e9034a12e436c86d30d9a18ac2ee8363043a17fc938859101660934391849d0bc609f4178914d0cc112e600f800103920d8c2ee8c7319d617bc25c85c31696182c21f88270f1221ac35987390e12405c2aa8121097b0d3c36f44b9839231cc67584a3034e1acc25c8d668947181425144b98bde33ac305882909021e04041833116aa18e453d42f78bde33ac30287f50fd6182c23b82f6894714cc17b405980b24b9475f8ec9092612f424b8eb489273afc76484bd09923ad40258dea80b306a44f28059093e170c72940018bfe007c00084a90a7244dc273804b02da077e1a781aba2923e2c35790a505e23f5c291416d8a7212a42ff8363021204642d840ed95c216945024001803e25b42518ceb0cee0004384816b02da17bc2fd91b48003007c000896d094606a467585ff058e19dc2678059086a03b42ee858f0aaa04841268e570c7a39543338687107a14a40b6852d20d21e220b6c493097103b64b684cf00b200040d485ff0aee03b40d5858b1ca205b433981df1f560eac404880b101e210c4cd861d0d0e39520d5c1a900b231d430285e900ae14342c381aa899f168c2d484cf140d06ae0d480590356394c2998ade897319dc0d48ceb0972016479885ef1ca614cc5a6895115bd12e62d185a9144a12e452144a398e6127c33b406789463f247d580671d2219bc71f90f71dc507fe2a790190e3e231c25484b700b6156c2bb88eb03a607647ae8ec71ee23a447e488091eee16ac75881fd03fe39748cb8df289ab17c430583b9104e22e44e444bf8c76135425e84be89ab3b0426a8de88c773acc75b84c91bcd18ae2889208843f087c41941ad841a06b4104412999d604a42d185ef0c16209c414878118162b9456d906b14ad04a62f7860b104e302c5298acd05d62b7a076c0ed00f201cc0944523a16e148a081c10313dd04a67148dd902523822311ce5300b2168c2d48a488c4310a4230461f8be24ac2272cfb90b2912be29c84a909c903a60ee81d50059007e00f80e9095e06940b4899c8a2710d441388310c361fdc1eb44af89be007c07481a593de168c4f240bd932a168c4cc401f803e03a405e81a513be10d44ce89c7082612bc22d83db094e274a257c5ef0a261fb223cc7090e3e212443b87f7138e15ac4e941a5803e03a40d284790bde4bbc384884910ea1fac305852d133a311c07b831e834b007c07492ef0349129e2548884834b03a44c981a50e1211e68239287094d06962f78c4717da03dc43a8479063d02f61e6801f8c3e06845fa85e701d210a405e8fd908c2069425782df0bde06842a7871f0bfe05a44c98991131e10d41ed801e817b02f430fc0e90c2725c42d289ee8c1f183c62544a78852064c0c384a68c2316e488c460fa33e3e1a306c43511ad0e6662b83988c1300146af45fb88f221d22fcc4350bd710fc2f545e3828e155c83780b28bbb12c438d85908ba71abc0b5858f0aaa1c1c39245cb8aaa163a17ac00505e917162e5858a8b8714d497145bb8b76030a19bc2b9066e170a24fc49f0ba5170e2148c408b7f1274059457d839e446a275c4a909d50b0620982c08ad7104c49945438a9e0b6405944e3839a150a253c23704c70384131446f8d86494a13dcd8702661c6c35f88408267048413d824c81d304cc07481698a9e11ba074c13302d2129c0748fd5255a138c2b585a5178115ae29984772566209c07f8f110f8216945ad8341172d138e9568a470bfe17c429984772566209c07f8a210cea302c45d84b309c503a607481ab8bfe11042678c0b0fda209c46b82bd0b4a2dda074c4290b72155c143846101d206aa267c4cf0a66291a267d2ad0be2182c4138a490cea12a42d18a40894f04cc26792c10ad61e7c43a84a717d915ae17080f70ad614b429a8533063e2e722b5c5f109c3182c27c8826899f05a409984b58b7e209c788888311f62d2c51d81b324aa2e320b4c13302d210a411984e10be2))) (q (q (ReplayFast.packedGroup 6 0x162058d0af03b217fc78c8079002e149435f829b00b1029e25b913680f312cc2548f5b002e0162033c2df00f1016615382ad009202c200bc0670db21b3c36a85ff002e361c00482a3054201c402c8ef10a421284802808f0b9213dc862858d008e042202ccd87095212c40588047218a1dac6c1808e802f019c36c86cf0bfe1cfc00b81290a42172427b858d0f760424053850500b104a600b832b0e7e12a409480798a0a09f200bc0670db21b3c36a85ff0aee0b6477885210b9213dc2c687bb00f2042400b80a70616128c4b640a7814e44da00bc05b002d0c2e7648ecb1d7e124c18542d986561cfc25482d902530b9c4b684a30cee4ab41b9406780ce0fcc1fe86cf0db2149425990550252002415185d1016104a603382e7089e0fcc2ff86cf0db2149c27b90a920aa1cfc6ad850512da14a433b40678d9e1b6429284b1096617fc29384f520aa019c6c38009011e02c402390c480cf0b9c2ff86cf0db2149c27b852509663d6c85490550e7e1b54033842b1e3204a49708ec91d123b2c7668ea51cca36fc40f4129a03e3dbc5b0406785ce454c6ad827d12da019c0944373a01a18ca003c2b9000d000e001837307f1140e2ff8f5b0a4602ca173c2e70e8e00021bbc3770a05148e7ad930089431c6c342430b8c7e1282003c2970616001c20843738d3e2382185c37305320c2a28ac09b040500d60ea803485ff153c37084df0cf60bfa26fc6e3008205ac0fc872489bb012c39744cf8b7216dc17f404b89ce012c27643a78e5a0e9c397404b8096170203dc07b00e20ab20f3c1e71bb207f46f244af9eb63f9c2c844958bb2291a248c5a50b522ee2240c5ff0a7212a437086e324e21afc09043cda06a21121d3c65d09f50d2e7f680790ac90b9e173846b00010b9e1a58000818700b413180c284f717645aa42358576145200fd2730e55000600f83f10001069620d8a9a803f000439f82e70bfe007c13d800117521cfc5b681a515ba2a6c31c878b1e22220c47d81b116960cf436180190ba61b720d2c27b046a0e9c00f8235034a2eba11ac27b003e000456e8429175214cc48185a5175e179c00c8fd9046a2d2c062826301fe15742598085011244dc5d043a797ea12bc307436386c205e4932427b8002007c5d485330e7e0b9c000801f04f60d8c2a7921f16da31cc2f785eb17522a6c5a58b8d0c720344109841b06c21e2c3c887e110d61dfc1d390170e121cf418482fd02810e9e54d8b6d0a9e240c0bc85a9174214e425488c709da394c023900a86c72ebc2d28363147509ee00f800109be0f34481821f8b4a2eba0efc4dd09a237fa0d5c39904f504e635f8151026612441cc401f8e820006291821f0272000400f819b1f6e361c23b401f800204e400f81ab0902125209cc001074e007c00081390bfe002429c84a9099e139c02581de827304e433b45b189ce012c27641398272148e1738000827304e410fc001003e310c6c3811d067a0ae430285ff0032002412685e919ca1c6c25885c520c214ac10f814885cf14346c382e70e591436380872e89730d3c37144b5832e412a09cc0011b0e04e4397872d0e020b9e38d824c8273000409c801f05ce120626784af099e12e2173c001027225a424a81ab9b0e10942ff81330bba1afc25882ff03920734802849d0da61b647954139800206ac09c84b50e360b9209cc1390c2506ae0d5871f05ce00020d5c0010356153c80c8d870bfe002423b902b10be43120d5c481003e04e44b685ff095214e4830862f09ce148497386cf03551206000813909021c6c1728612890304e424090190a9e184a267c4a9001212de29c909f02d912060008139090112d638187248903483c300896d0a9e162c7ad8f8888f3272c29789cc88ef016c1264139827200041d3c05b05c904e61d384790bb604e423b88290f02133a23bc5db027211dc57343a798e610d40008479082e0e9c41488310f021fdc835852308b90e9e2ed83a710de00ac25a84a2874f176c2128781047a3be40628171005614b425184a9226e139c8a4804b1f161c041d38dba88f3120423c882710d610d425ac5ef0999120600f8aaf0b462a8223cc01f19d6007c23b8aa887a30cc45e741ff8d6642020d6c54f243d05ee2ed8138825306a431140018002016c00c854f0252007c13e81ff0a0a405c38b91a30499019e6758535035a2e82000c12900021cb423c89de800305ec0008baf00ce06962d18ba1095214e405784ec80cf12d456e4001825215dc00081a5096e12a429c84e71d8e221476d914900ce19a4740880b108641ca0d2c01f02f606942d18bb716ea0bac55041a58bde33ac5dc85350c16209c57484810ce905ee00f8129034a0f445d7817b06c707241b184e18b462e820bdcbaf035228ec72e817b02fa29f20d2c129003e127c0e483630349127e0d481031cb90f466398129003e127c0e483630bde33ac251860b104e21ac42487090e590d8e2548539118e458c89b8557014a051a094c01f02520d8c13ed2f104fa17bc270899313ae47f427c89d5104e0f42270c5ef25e2153c2ff84e1104e302c56e44e18c1611dc2e191fd15b10bb6299833884fb4bc413e84af05da17bc28684e1133a13e43c587ed1df218d40b883db11d2274a270c9c5138613844c7450d930225cc4bf84e18a5e1382176d2f10032143420b82ed05d6) (ReplayFast.packedGroup 6 0x30a1cbc7410c2d0e0e21a83d683b700540ed422387c2088a146c33305190dce0c883bc86c7176c466430d8d5e12f2185c21b24d50c0620d836285ef0e5c30442e5869e490a082c34302090b663a2872e836f10ec0db41a58826069216bc2e700d5097632d8822848f10cc41f41b7836e0972110c44d133d04e620e88f681df1094110405b848e1d04000852f048e0b5c077843505b204e45a7805b0a5e14b463e827b02d213e43c08f3106161fb4338924703fa3be453182e514fd04e600082d705b214bc17b40ef85ae0004299852f048e0b644f284350a5e14b408982f702720c040778b4f0617256455043018a5e2c7209cc11311da17bc1aa92a502723cc4359873b22b621bc1ef81fd0f023be454442f78b4a2ee216cc52f14810b5e0008533048e14b4053843505ae12a489b8067015a4c1216bc5f1099a0c7c43a80f715e10b4643a80c0854f0b9c4d4427d882e2aa213dc86f0f322fb48e7888305c21c2435981b101ee11c2123cba90002091c2978ba0848f28ec033821e814f12a405340cd888203320c5c5ff09c9033625485ff1e2221ac120823f01ee06c482a8fb90d66335c2ca400180021d0451d85a90b4a2ebc5d080678a9e17fc2548539203249c4273848d09f60544778400180ce15dc000818b04f603345108acb0be210cc30588310fee19c459981a10b4a2d6a066c27b019a2b2c2f884330c16209c41488311e221e043fb823f035629ea066c0cd140107be2ed85d914e5033621985f1143622bc4fb85d90c2e182c9598827105220c478887810fee08fc77c823d0c6a0594031891300720334007418b96960006033800100f74b1497881692559000603d84310316019c2f7860b104e20c478887f702da0004179823f03ee117a000c5ef0c1620c43fb867115a207bc56180a1000107be2f7860b10621fdc4148ac314b210943c08635224a3be41ef817115aa46a43818ae88357105c77c81ef248d01ee033807b0bb617645628ad902d22a4a03dc5ef0c16209c788843f0f12159c359870900f6187c19c888301ee06c44ef854108e1062e033818b092a10c450485f125660ce430580f7104e20c478887f7047e05b40d88971142e069c17986b3010628d40388a2913fa06840d5418b80ce17bc5198a030bfe176421f87890c16187c19c86b3104e03dc4b3854121d2302a05fd2c10be2182c4138f11147616b45c6407b80ce2b72038c53b20a9019e033874100ce2ea403883f105ce28ec03d8b1880e3019c3a08b4b00e2150408988ed14762c645c6843f0566062c4a280bf033b074c0ec825883172c645d48a9b043e084c3648c050f161f841b08b6d0b52361c5d084a90b564152038c0670e7e0d54240858e80cf09f403882e700ce09ec4df84ff15ed019e13e807105ce019c97792a7031626c2038c27d022623b4038827b086a2cfc51083df0bde182c41887f70c6a067403c8a7a80e301c413e811311da15041238079201a03bc95682a6848f4bc496c82a680e3091c13e81130a820d54038848f02721acc0d340718a82091c08988ed00e2069c15386b30826105c8548c1d150d04e602d854f192e42a427a81f90ada0b148b586de80e315040898d8700e2149482a84b105a101c66c386bf027204cc038849684fb2d2c96082d705ce17bc21f860b104e20ac435877f099a28ec5d489df163209f45d042d7a582044c47685411122251471b842d03b2007c3c4830d1d110b461cc813280cf483c03342a7834e18cc3598301060614947ad8e4081630acc058427d865e034c2af4247a5e24a94956419d8ce22cca0b6c43102d9062e196863282db0cb41b341298a8a1b8a092c10908d903be2f386010986038c44040bf8c023c64123803b07e60424117804706b6055a03cc601031601e407180dd021a042412340798c02062c03c84890212043401d40b1883a084c1b0838280f3109c0ce822e80e312a42a085b102d9019e0338071147601e403dc5ff1696215456e85a90b4a2e845d784a90a72209493884e70b62074c246814702a2415203cc067175101c61738b1880cf1d04173806706660cc457b406785ce019c2ec82bd053a20c450b82d71619019e173806725e24b6431940679646291c5c98b55053a0f7c2d792ad005206841b08b7880773c641ff85bb1101007e7ad8f710d7e149200bc017003e00ec254853909ce019c41285dd2292372a033c4a9014e14e46c387bb00ce415413a81508077007c2ff803b00e200247d18dc700f100ee00f80170e7e0b9c03880b10232047c0048059204a3dc414f803b00b6133c12782d112da19dc96c82f707a22bda03cc58d1f721b3424e4071802e3d6c2598058803f005c1738079003e44dc29c80a709ce304403387bb00e212bc1534067920218ba00fc73f00ae01e400b85ff05ce019c00f8dc3251a4b9c3dd844f0b1a16e42e6854f0de621742158411017e01ec092401f80ce03bc285821d0e7e015c00f926b0a09007e00b807900ce047c2ff805910023dc4312801e81df019c08f801701de43dc02c40ef80f217fc29085c9002e04a2033c079002e17fc39f82e70162019c29686cd0a56127427b858d03623e8c80f80ef0b8e4bbc26a898d06e6264a033c0790162005c2ff873f1f7216340d88fa30c6225b403384c10e12406c4ca40b180f2005c85781d901621b3424e81298a06)) (q (ReplayFast.packedGroup 6 0x17bc1f084130c1a456c3f686b30b4a3c444358849081e2f1c5dd85e703e22e642d68aeb0226180c44080dd059d07c638483e125422bac11f81f503e20d6c39580ad1bb6227c157440fa54a2f1a205c5d916fe10d40128ab0857f17bc2ec860b10621fdc3068b7e807b0d0c1458037007a218415f922c86f70dec93343e7934a30144be428588960a121a3c7471c4903be077834687b30004035434780020ce62cf806a81df00043ee859f176100ae6028b2a800300ac0008a46802f103c0774001868e00ac000833907b242f400b43d9803200021dec43511b90d1e3a0802b04d62ea21a2c415082e299219cc02b15ce00ac24b41618a5a09ea094c3430db900ae0008f5d0055040e1a4812880e315140b0402b80e200ac5044071820600ac481807102050b4650b8c0513f908ee19984151291040e015826b02060b9c2ec823b0be2182c51d88310fee25c43ec8a16820709ac015800105a214bc08142d180020d242f885d90c16209c8d282d11476285c51784150a250b462ec85f10c160b4441887f7147628bc2b580a114510b4651d8a2f13fa105c289426b87ce000211dc53312e1040e23b8a4081db33844fe402b820600ac000874101d9087e3a08b1882670d0c3609134820700ac038c071000102fe08181a91c1101c639f834708d500ae03885d9017e00ac05f813300e20b9c00088310fee267459a8ac303fb2b740fbc43508f902fe03885d90be202fc247860a817f17c4099807105ce000441388311e221fdc2d68b3503ee14cc0fe80bf086a11f458641fd8e3e08ec44141f79e2211044ef92a708ba0cac8d28338835711247e2413380e2176409981ab005700ac299899c835704cc03882e701e220a41de878115ba265c3a38492826701c42ec80010be204cc2d2860b0a6606ac0fe81f70032260a0fec00100324c520d5cf410e8e006424f4133800201c41f3882710621fdc41487810be23c442d682e70882220c07692d90356117419591a513a60ccc52f40ed8032087a038c071026609ac3a080ed000104a636186e081db1cfc2d485a5175e179c5d0854f0692151423d80ed0d82137a076c545025201049754071800201c40fe85d9005614bc361801905a203b20fec1fd068a01c4099800110621fdc21a8671081620c43fb83d888170cec205826d15a1102e15c84ba87b32b541ef851b233907f603881fc87af0a2c1ec8860868b000438f87b280e309ac0008071068a17642f883d7104e3c442f885ad1052204400c886b239e1acc2f884331e22090407b83490bb215040668c9709e2429434f8b8f172e14bc28043458be2176438f834507af169430585a90a5a006408a831f1771001e0028006868b209c788823b1ded04ce1a2826b02660d8e3a08adc82671d0454d8001026617c458c8363180904ce3a08001153604cc5b685f10d8a0d8e1b1878a82670d2439f8c4302650ef62ec8827105221ac3c088490e1229648928c0509023e5c56043998f02301458c4071822a1b0c00c80710ced0d8e78885ad05be2e320fec26b15b907de20b81fd06c6491c3c581f711710d16000826b068a16942d481150d8600640388ae0868b0b7c2d285a9068a10d41cc81150d8600640388a9e873317c420b840b00322e5a1a2c019175d07f677c841706c607f492342df822a48aa135c001166a09aa168c11500e109ae00082d104d6006416f426b84d60b4600082d10b4a006457442d180020b443a3834507ae2a440d985a920760ef455042d18be21d1c7a083450bb211141fb82b923660e6430585a90a5a12341684399905233841cc4445888a478a240cc3d180a2ada23bc1150d8601c21ebc345088a47b48d94399904e20a478887810b5a30f41eb8af882c302b40b04369884647221aecc0501ae0da2099cd870a8211dc099435184261e4c8fc4339933a1f044e942ff8a5e14cc4d342a98a5e14cc4f2407b8e120aa2000c001246601ea16fc73f06ba1504246849085a32a8458e917d171d09ae39f857705ae0d442a0848104d61242099c4811b0e0e6437086bf026509ae2ff82fe82d310fc94e407b85be2d5400081690bfe4bc403d826b255905a616f8a47094217fc24e82df000216a42d289ed02d20b441358bc085a32b940338ade82d310fc2f78339177e05a4296879f05a22ed2250c001093a0b9c16f89ed16462aa43a382e700c303c4030449d800221fc16f8ae705be291c24bc5a90b4a2f048fe8bb6877b1acc23d42df877a0b7c247c5330a5e27940338612891b12a40948041258d0b7e0008747077a0b9c16f89bf0bde0af44138f1115ee480c5108a7b08460d6487890dd167e16b456542df8bb20ef400082df06720b9c2f7843f057a209c414882b10d61e043bf84cd091e108c246844708cd123624692f6891f12742ec848f092d127695d87fe892f298c2d489f48927117c71242df85ce17642f7843f0c16159c41388290e1221ac3c084cd12da0b7c2388e4a891f47e419780d313fa157c550448d865e034c504855f15c5122629c8e1888e330144c4445f81a64bea1fcc76f0dbd0f5e22190f107ea40721dec7dd000109a635986e080cb025c0af405b90d63c442ff888711062fb42e480648097105459140178b524c5a000c05b04d20ef4000852d0952019c89b804b0e56137438f80ad002d0ef62d48bb684d3016c52340c384d2) (q (ReplayFast.packedGroup 6 0x1e4950808089630a3c2588a150b2e284a251c4a3096f0a3c4fe44b1886212c40b644a389460a3c50b44b18fda21ac1cd44a392b212761478a46873b33ac5518a670a6613fa162c5db0e820ef2082c2b30271022e082808b16660b14173826d194a0eb434e42c58e8226fc57b8333086a0d9c3fa87eb057a2d52045c105073a0b5c04582c5138d0e5e38c8fd2858b1d0424e9143104e3f345b2408b811604141ce82d70b3a32944f2408b8e8204141ce808b05ae0b9c21292f10946066c3818839250222b4162872b06de1c243908f8f072e19fc3a844a38b2e2abc20b83d10fda21ac4248be30e1227a45cb439d873a271c1ce845107e2041425181930932109c658806b046616dc74b92a7086212c41968597135512c622e87ed0b2e21ac257cbe3139d128e251832d1361128e4d88431254e11743f78781024626244ac82ce873b0e743a08451201e0f443fa87eb093b0af45bc439d820a0e74035849d084e08cc79692ad0b6e3a5c2508b0d0e264ad41cb44a18e8205b427f87ed0a66165c24fc86b17c62e4224ec7410bde0cc421892d925e20f4428387ed0a6621ac5f188490e1227a45c9439d8e8217bc19884310c02072424c92d907a21fb43f787f510d61e043f58849057a1c248158ceb0a0e14d42668bb514de2f5458d4105851e1d044b88a29144210c4082839d2616306438189fd054a176c46e8a16820b25c45238001092a14cc0828396892f10cc2b842cd85920b34713449386c210dc93390fa820715040814491841e227c397448d8a8a13b21f7c0f70625077e24581df07dd122e26584d709b23802240c5f70199111621984450ce111662f0802482b715040ad440fa532023a203c0ab0ee105ce90481870219035604f817281931074159816d0fda0d942ef841d0fda1fbc788878105c2220c11e822700c6035406580c887af15044c243cf8a8a057a124c3490d8609221e1c35b0dc50dc61b8818923350e662778c11055d0e3e3e09185071d0e1e2208f1110d60b8444180f7036247dc8758386848b044c122422ba38e08aa1c5c16910dd05662968158859702a4106407f80fe023a0c0c2cb0fc105de1cf816c82cb05940c0800a819305dc0644271842610540bc827085bb0acc0b6877905b90e1e22483d682b7043c0ad4353869202a491440bb8a8202ea132c32d082e084c3c0826504550aee13091ee855b0d6c14ac0a905590a2621a845882af122c10640b5816a055a138c5e101ae1d343c787d11e020f6c1b0838b23c221f212bc271055d090e8f281950409078e4b480ab1e4904963cc824281db0aec8d540bf84aa095c3f0403f8bca00fa038c35b00e1024e300812480cb043c0324043949a010c05f8315148e03b4504874b06a60a248c385f7012504165178713149503b63a58628812725c44fe8a21052a1e643c08639113628a40b88092817f010c5268105148e0a248c380f1073203b40f180bf1441078e4fa89ff0bfa44cc8bc81a9080d02fe05f832f03c502fe4ae85fd226645e405f40ed944217dc50b8971052a03b43cc4043949a0414021407f88920a2c08b9256804f109401340438086291a02ec6af0dc5010e51d8a4d00ba01fc510804312e20cc4504853d086a0d3c3a2838709721be402086af069e27f4248841720d628bc246878114521fbc92e404394420d3c4b88331177e1e643c0906b13fa10a429e8043201229241e18481148101fe526807f00b90c360a886e080ff46641aa8547079e0d542a3807f0d5a1abc37c8745233227f450484910bfa1234804916f145229041868a490352103a1e7c07f0d5a1abc37c874513fa1244517848d14520f6c16c8a4b02d60f3c39286fb149112463a2848f822e1cb2246cf890cfa3282179c4350f161e041798ff480bb2934082805c89071a7c09444818a623b9a186d2dd0dc50b661b0825e80bb29342408a47144228ec50b91bf08620acc1968971090627f429e805d075e1a7c514830d05b1120e39f909513f9120629f8a4c88ef1c4c3b6446b81ae44ec602444585e61fb21d7c5e101ae0ebc43e4029865a0f6c1b08028881f060c28b440b9a4646d2203ca0d246e284a110c5e1047903ce079822087df3bbc2698e04873f0d943f643998732034c06889f48733256c06b895e86af28245258d7b145d0ce60b68b54861b158436d42f7939a033c58242cf964647e44f6428f8b3e00040158bc283a30f842098456825f105421883ee805700ac3a0828e820f07ec11b4081822615044a290a90a4a34cc658808103f5038e24181d1020e04bc20380d907ea038c12c81d723350afe3618650854b109410e844b06d646a468383a11f823efc17b8117057d0a3e000802b0e7e18142cf828f06ae2ec20fac399153507c66028af681df165c594402b805600040fa402b8b3e0a940f880ef000227c4015830d165610541678382805707c407780010056222c985402b80560b7c5ae402b86721fbc3c0802b15610ce60b68b2a857f15a465b42a583e203bc000859f13e20a9415f830d8fda21ac42487091f2e4c2a15fc0a1057e0b3e1ef8b98857f18d455842a58bb20afc1b58425086a17bc43788290e76182c359852d04da0c341d08f890dfa0a9215fc0a10f020dac212826d073e05c477c8ab083e300040f881f5824e0ce20f8c0ef0002167c4f88b7f057e14bc296840b086a) (ReplayFast.packedGroup 6 0x84675837905a210747a08177175e27bc167869d177211c45cb85130c1614bc5e04177804233ac17c837905a2165c2d1817703fa10cc1678bbb127611c45c780390f1630145db42cf86f20b440558009020507f67a0837905a22ec40f88ba082ef3d041bc82d105f2277c45089f1086611c44e980390f1605dc1674161822a14ec18f402183fa049c1bc82d10042058453385970b4629a453181870952119c89b416182f63d0458c402183fa00847a0812702c201ac2cb8aae82c333ac54d841506662524066c7d90fda17c427f852d0a6a033454e402183fa3d0467591f90f161e042f8920302f6049c010816100d500867888d110b2e00845c341fd88d63d046758f5d14b247e43c087ef03f9123621a836688e31c7c2be446b9eba2b0a234c52d0771119e04d80f10ab1117e22f92d5157d06ee0dd824687cf2b4c5818b830fb2272a193c343064d0d5e5f18b8486770f9c4eb42d181760b44147833b19ba240a19dc2d106f202ec18c833b0ef611a218cc31905a20de405d8fc7051e0b44173835685a30b4418cc28f06f202ec7a0890285a3119c234888b06320a3c504836b06f202ec224901d0f160b445234469851e00041abc31906ad119e000930a873f1d045d74205851e282204ac28f0002081404a436f9af62a321b6c74117410d763a08a9a868b167c1a241679f76059a1a2c5970b3a28fa024c04922a10ca620e85db044d0c661bc8f5d0177475405d42db883a0d72152c5db13f907966bd8b96817707943a081e5051e012c0f682a505b61c0c6bd8a2f111627f420b82f31df205c48d4842501750b6e2bb930a854b0a3c13ec073141108166bd8a2a83d302a47da404ba3aa012a0bbc78b08e1012e0f6804b00d62ec40bb81e9040a003496c8b2b05660cb455882bb08d508160f481f591be232c34e41e98056292a0bbc04b178503264ac8ab0812b0a3c522404b83da01cc06487410192012c0fa8177012a000496c820503d20a9413e8b290b460ab40548b1d1eb6123213ec2b302da25641cf8a90840b1764176827c812b17641768001012a081413ec9b10be217640b6832d053a1fb429680cd055107d60fa817782ee0b9a0fac00103ea29644ac8ac283eb0254173898d255e04e63fa87eb057a2672064c04b0002361c2f780c90e7e0d8c2868139012a05dc54d8139087a087c602878b0a82054478888bd02a504e617383f110aa087a064c04b0bb22b7417680c913be04e40bbc00d000104e62ec82ed13be15040fa827a819317641768001012a277a025cba90e822ea40008ae7009604e40f482a50a82003413e8215086200040f5817704f61bbc59180c9178105de5328a8b056605da152c70312d2066c055854506421cac2c484ec8273012c00088d90549012e2f88431000202540d08205255a012c4a889e7136e168c319845d02722782153c0cd0fd90a962f8800103d60b9c1a289511302279c15388950191081647f82d683ff0c6437041f1895214ec05584ec83db2ccc082d1d50209023e20f808f2501078e0cd8ef512d1065e0c98205239505567cb82ad01523f94913410582aa041400684b082cb176c21985f1104e20a478887811dee09040b28ef8820b05542588073020a237c054922703622b2c5a58a7b1dee1e643c081f0820b2d2c3a080730962065c565815516964b6453d8b5b020a078c19481e98e3e073c05490b923dd078e2198907024e2cfc2d18039169e1fb4055845d091a0cac6b9416582ca08f20cbc155096202541944155896201cc0aa842505ce065c0cd8703250246a41b6820903d23c920cbc15505ce0ca20aac073159626fc5a58af7082a0ccc3a0894916a900e62f88f110c363bdc12083c90f1a06e401c41398fda14b406641058bb6175c53a408f87fa119a03dc741169500e601c800a80e701cc03d808f16660a945a5408f896201ee039807b23aa2db203dc07b094601ec152807b00e607b409c815507e2023c03586c9043e0acc90680cf065e1e443df82db04c20eb40f1408f8e7e061c0e48d870bba1b2410f850d011e0acc90680cf065e05443c881050f7e1a7c16d8d8304c20ffc3b58197029d04e6039807b03da04e40aac2e700d6078c212819b1ffa1c0c9408fb71ea625a41fe836f0a72055209cc07313be04e40048b19015e11a209ccb19087e17bc90681ff027111a62f785c3240504e61599203065e48d409c41ed83da0a9625a848683db2a6c24c806b084e08cc0f1c597175d01ee039807b03c607961478a3a83c70a3c4fe826b088e2ab420f8603228a11b483a811903f626b40f690ed03c90716147890280f701ec039828f10fe28ea03dc07b051e25c414780010e7e176c21f8903148e111c20f8c9308d2285c195841d05660d44235835f04c20e84381930a80f701cc147800100d625c421f85ef038a28ec906878b10d601ec39c41db8e060a920e2c59f1476324c50b408b8226180c448894507e606fc0e2825903b600ec0f940738116128c03940d591220ffc4a288c123560352039c07302e70a3c514407380e6022c0b984b103c60ca20f8c1f116a912c61478a2082e705cc00040bb948e256450b4081882a0cb449540738102022c1aa80bb02264a844a2854100e6007c7c440818e82022c251808082e705cc0cb81730392027c10344a382260f5a040c08b094601e460c84b10d66))))) (q (q (q (ReplayFast.packedGroup 6 0xcc40b04181a55a12845d741558182022c4f740c18116165c03580b1002b48240e483b7002a0644262808c8117022c05840bd8fba2ec205bc281052902c605b80bd02aa30347ae8073016217bc175818116262d149069203087e1e2c296853510d603045cf4181858a2c7a058c0bd1eba01cc20d8155181a084c05b80b1137226ac4ec843f02da0acc01487ef0eae273c1af844b1111055605e80b701623d74039815500d6450c1758b29241a127c3c541559eba01cc05e8213016e02c44dc89f102aa26aa05ec0b70162260c05e8c0d073a2a5205ec0b70162260c533800915062aac05e8a951eba29d41979143151a2f8c437816906b2332a05ec0b701620e744c140b78162175c05e80b70bde00848d0878b0f0221ac41485970c16168c2968f5d00d630340e48181095203042c8871f0bf106066068ba0816f02f410985d70162105c7ae80732342060c3c5878f0f0221ac3e887ef0ad6165c03581c90bde10d4424864f07361c2433685a3202e15243f486950302112c1e9835f0fc202dc17e86b910a2214c15b880f05921c543728390830310d42f7841703020b141e88aee830313344e540c9886a105c1098827105220c443587810fee2124114863506ce0ec40c040bd817a03246068a9a819302c408240bd8c063a5c2f78f5d00e610d42098451016202f4530845d0fda21ac2cb806b0bae141c2d1852d01822a8205ec4350b2e01ac4bd85ef0ad61fb42d1886b099a25fa058d2a101923d74058887f230202f204fd20707fa072490485db0f1a05c48eb809f040d02f61098073017a2e545928b5700522eaa05ec213017a04345838b3912b22e42086cbe31e0e15aa064cf5d00e602c49508a8d0192460455540c997c621dc3fb856b030d02c67ae8073019246843c5878110d61fbc058859700e604340778196821b072490485ef236a1c24206820d013f027c08641978ad62cec0b68b08819321fc7ae91810b2e2a5c53b8a6901922a9205ecf5d25422d145c380bd1e15061e43f8a9482c70cb40b0c3db051102c643f80090b2e05847ae889123024a842168ba5162a2d1c0588b8882c301cc4dd8b6882ab450c4e7838b095d04162cb806a81df071c16540bd962605a45c3408f904e21ac5f18a2e80433d740394009811e00241bc802100e64b12047c08f00120de41688021009601cc0aa8162811f4754047800906f20b44010804b00e604142cb80bd15d20eb44028261018a07a456e40bd86f20084039800923aa023c025810505a216742cb80bd03363bd457140bd95b626647818a56811f00241bc802100e62b0a004c37905a200247e580bd011e0de416880090042012c2bb810502c207d40774161875a222c4028261018a07a40c340ef8b2e15dc4f78d1d1e221fb40b681a2817b00241bc802100960b4405e88df032e095205ec3790042012c2cb8009020a2ca44d8888b05da35ec582408f86f20b4400481930042012c60b820f03ca064c21381b5054643b2004c0bd011e03bc1bc80210096041421e85ed001205b43f68f1110d608fc2bf884880130de4010804b0b3a0b442bb81a317421c0c05580090e5d03be04780bd06f2008408282d1009603bc0cd820923f63e5a077c597087a27bc68e81e3065e3c4493d8a94811f02f41bc82d10042012c082841f011e0dac94085970fba2abc20f837905a20dac94081e313dd023e05e83790042012c08282d10b2e023c3ee836f03c635ec4e740bd86f2008408282d1009617b42ce8597017a4b644a88b290336055411240bd86f20084025859d03ee03bc1688577017a0582077c36b06f20b44010804b083e4a0407742259dea269a0fbc3790042119c02541e982da1de404041e3844a3472010c37905a2078c01040bda5fe2c3a010c37905a200840f480bc82672b545f18aea817b3d7409980bd02c601aa05ec37905a23d74010813303ee0b3c0c985b5084e0c7c13980bc863f13fc29a853304e62b7a167cf5d02662b0a0fbcf5d02663d0456e41678d5600b2099c37905a200840998f631e5904ce010837905a2059c09981e500d5061e6bd8b8c82674ab40108187059e0de41688d8702ce0c7c78887ed03ee04cc4e9431f86f20b4421985f10326109c77b83250481061e01091d5030d09ce36185ff0a7212a42049312830f0de41688193218a0d0c1398f8b1f96059c27581331706168c5c3413386f20b441a18273030e0524099427384e64902099cd8706f20b440c990c5023a109c0998153041606c423442cf80420de416882cf00d6059c23342cf86f20b440108167161a0b3c6c3837905a2061c8ea831f064e03dc95992b513610c9e1bc82d10042064c1a182cf084e04cc10582af036245241dc852d091613bc58e432581ee06c410581338686431409983ed023a0c9c2c18324863f2c4c2d18b0f0a7212a42d88149063d07962cb81e482cf064c213821b06d611240b391a888cf35ec58642cf8bae2ca212ac5971af62c1a0b0cb130b2e2c5201cc5db02f610cc01c825506c900867ae816100422b0a0bbc0ab02ed05964138513234a297a010c161004233ac53689b11652470458c88f1136217c417c8165022a182c2cb85a30a5a2cac18f8b1c82c305840108f5d06f20b444ce8ae90b2e168c57581fd83e22b8a0bbc4a909d905860bb802113122abc2cb85a31562058455041778be2) (ReplayFast.packedGroup 6 0x3545ae8159031103561a4869d022a035209fcd7b0b2e04cc0c08b5a826703340b641018b2e2f02066c0cb0fd902f60658826816f00840c740b1848610545758ad102662b54438836107b6058438987d7065602dc1e040a38156065a01cc0af0731002e00580f70072028c05e802115ba176c080833b019a02c2080d1bb0f1503368fc833a817b002c07b80390146045408080bd0be20024066814a8203008401c8adc819b1e2c5a58f111f0503262ec82ec81472a6c01cc0a3007204042f8800b01ee10cc1208f110fda1e643c08ef902e205ec0648009134215ac4d188e9019a0892051c101019200e42f8800b01ee10cc1208f110fda1e643c08ef902e2083c0bd800902da271c0cc856b0146274c4df803d0291040601080c90072002c07b800901e2040455f8ab713160cd406886390a662ad470c87910f0214443bf87ef1c2e04fc2b584c71572349c55e4101804200e406480f10bb605543c087ef020226342464155a3f2265a080c343133a033c56b40cd8b3a01aa064c0390bb6002c07b80c90be210cc95982410f323c443f68115019a0024591852f015247bc58e8c110c6d03363c08c050671032608080210072002c08a8acb12b22b9a01ec1c106e100e600580f7001200f406485f108660904788879f0fda21d4066897514ba104c2b5845d14be0cac01c8a60819b10cc20a87d902da0d9c923897912ee0cac1ed803912f500f600580c90be203dc21982411e221fb408a8a6d02da29ea01cd1cf0d660c12007c35b007a47aa005c02100120f5c005800f0bb600e455d89a516222bec2f8853302a900e601083d70016003c0788add0be2277c06792031c0e170c05792d6801f2a6c005c02100120334005817b001e2afc1758ab6801f176c1de400b819a176c1eb81650be2002c0d389a90c1614bc296800f1df205c4112400b87ae05942f880cd0bb6069c305852d0012271c2ed800b065600e4007823d180a0bdc2c989b6801f1e2c3c08f1110d609ec77b88490afe27c2005c4330be2105c2ed82130c9e1174007800a82cb00841eb899c819b0f5c01081b501e206ec00480cd14ba299420985d905da252415e8a5b06560592066c4150666252497880cc83772954527845f0a660ccc7128e110db23862066c7d90fda3c4477b886b109203342bf806a836b0f5c4c441a7904e20a478887811dee46c477c419b804226720ccc78b234227ba05ecb19175230143c58f1110d613e44418bed0afe02f20cbc637182247ba0c4d2b312de0c0c0d341878396082a005c7ed0fde05fc0ba8f110f023bdc120823d0dde002a080c0211585032e788886b0796220a007c039082e176c21985f1042a05b419682f30fda193c1148f1110d602fc0bf817501963bdc12087390afe0404007907080730854014803883030d4c5cb4039882e15ac01c87ec82c70f6c0dd415985760cb40f484fd05b9052e0a58b1323422bea0a5cc0506522e8c0c18b668223002458040d581560f3a064c02114b1022e010800915a100f61fc91ee8043022c01e802100d6153c0e484552412046406d820701460e52052c36107b6479a022c1950bce40542b786ff20b500f601e808b0042004e8f28bcd04660fd444983fb07e6179c0a58013008a080a01ec08b001200f406a81110a6614d45328afd1636180c06480b1088e121c83a8013014a080a064c10d01922c12088c02113520bfc8ea808b001200844d089a5021a03244d140d5807a008407880d50426107408880cf241a14cc162878b068e1f0c4358357038e112c6d6920b168603dc21f82b3065e0c4c3f04111a3aa0354010808b022230143c5886b17c6274c0e3844b24160dc408c811f029e036c051820a822300840458009138a275c08689cd038e112c1b8814f0332082c2ce80a513c1035601e8021011603540ac811114dd05664c0852f12fe0446129848681ab00f4045800901aa14cc5378a811526043454580c9838e482c1b88119023e145201ed1d5022203242ed802100122c0420d89b101620bac0868633160a0cc401e8af282ab0ba4305411194da03268ea85ed0222480c2ed8213004200240aa860b105220c43c087f706760ca4064874c82ab480c2ed89c51382035c90082208223475406a92f109fe2a6a06ac0211311030606089de8193106421a829d20ce0e0a060c10d13a502c60048b1105d62bea04fc2d503120822010c02101de0304010809f01aa17bc05880c881ab03bc8c08b088193055404fc0ef00422c34010809f0bda03bc05880c18fba2e32058c5db01de10d47ae8073167e0cb40b6831b0fde14b413280c501a9027e04584db01de2a42010c0b101920304088802107b6027c59541118116136c8c08a68819302c42f780210876022c0b1821301923d74088816910de1ce43849193017904468c08b5c8193176c109843b0bde0f6c04f80290792181c06480c516a2182c08880a902b1058e05881558116136c8c08ab08163022c26d80b105f201cc5f188770fee05542b5887f163105565f1886f0116136c05882f900e60d8421b841924ce058c10987dd153502c67ae8af71eba07bc53d8be310ee1fdc010856b08323d74437878110fe2d0c05880d7015608aa060cb2b181a2c62058c59d1681022e058840102aa022c05880c1002a01aa060c0c11eba2d6c0398009228606045898b07201a)) (q (ReplayFast.packedGroup 6 0xaa080c105000201ac080859716b50406009800100d60324080410593de00040824141802603e40f68a1b05d627da073c41307a102b6185806a814b004c4e3817b150d028e009801b00150006009800105ce002a03dca910c722e4a025c0650027004c0af853324660292009d2330026028c39f80e70632233c1cf804b00f601ac16b85a306da02b4213819304e502b6919873f0026039c051815f119e0e7c2d1836d00f6029416b821f01a603c4244404ba466004c073804b00f748cc00980e70e7e02b200dc07b030a0dcc01d801b04c501ee229814d07fa10a4117816f08c100ee3018191030a0dcc0a3803a802748cc0e2807b00260de439f8161068602bc39781410799058603d9233073e168c1b641418cba0aba052c741175101ee051801300f648cc009873f0b3a0db41a1804080f7006403540418d8632a2009d23300f605843a080a300260b9c91980411ed6068a020d2330146004c16b815f0e7e0d740d28213175214cc31c80d10f161e44788877f11f616741b1836d0b2e0e7c29c816302820cac37080410d7e02920b1c86b01ee482c5c6917706124382009d233002601ea099c3db0265004e919821f0026058691981c480271d040b0923302be028c5d4885506c6004c00a81a282c348cc0e29233043e48cc1ae82b302be0cbc20c843f0e8248cc2ed91f906a21e2c1b08f110f8623ec1b18b8d0896071c1f7920a82bf028c91983f082b7179c94d402b93da00ac4b8414b867a3cfa099c41322d1028e5ed80a281531c7c39f872c8147028c0548000813b03dc04e40a98e7e028c91f85410e7e0d6c05481328147028c3a08bb081472f6c051413383fe2612073c74116d9028e05181c481b31b0c12481150725028e39f80a3015b233c2cb839e81471cfc05183550b2e0e7c2ce836d0a8a02ac23d84ed008219ec052c1f90e5d028e2ce80a306d901c602291e480cb1f740328349001a000408a82490d861504292815f015a219a032c00d01f228ec00680f9148e003400080f91496003407c80ed1452003407c813f014a11040a5813301da104c0c4852d0a5e032c3f6845d0656019450780ad07310196296800d00e203641a280ad00c9036606f80e70bce0c7406c809702b5052e00684b080e3003407c8a3b001a03e4523800d01da03e4514800d01f20294510814b034a0624179852f02c208a406280711481058600684b6814b003407c8a0910fe05847ae800d01f209f407c8001128a4a840d880a482c3003410241599eba2822052ca2f147602945254065869a095c15784ef04de3e2a007c37d001d00360058355001a02a4955400f887e0e12006c00b0c0a150406f83550152003415682e504ae01944c2800f04f200b4101851f02a243dc28c85e90e321bac1ba41558866115a0a5c0f9054904fe24a8042827307b45984111858e002a05dc379017503b61bc82d080970de402540df81be03b207cc1eb051d037610e85e2819b0cb410b404da3d601344c240b781363c74016408b94b20bac573400ba3aa002a031caaf0b2e2ac201ccb651af62dfa005c0391632002c04585d9007200840048add16da24b44ef85f1083214cc305882710521f3c05b8b8d08720ee430f8063037203e42b383650c361c44384870d056a06f439586f7071902de2f885d913be14cc305882705da2d2c058c343070d002e01c800b016202dc5d780b1007207c427040b1801600e4058855b0072068a058cbaf032a46e2045cba90073033405885f1011600248068b230bb2044401c806b02720374305853305fe129c4d140dd811602c40668009201a2c8c088803900d604e421985f101b904e62ec84330be20f6c2b582470fda1fd40d88f110fd6090430580f70a5a458c17f4039811602c40668009201a2c8c2ec84330be204e4305852d05fe032c3f6845d065600e209cc009201a02c42f8808b019a2c8c08881630866037641388311e221fdc77b824108ba06c407b832b161a17644d882ed245a2bda066c0cd015600240cb40cd819a02c40458b1d0bb217c4297814a819b022c59140b18042022c561409d8d661532045c0cd011610cc2f8809d0bb202c406e87ed0fea3c443f58ef70482182c0d880f711f20aa206ec08b08660d9c19580dd0ad605b404e80cd001208ec01081390a5a14bc01c89b50b260f9a09cc5f10bb2182c4df83bb13a50376045809d019a002411d89c68117027406680b10042022c09c816d0ad62b540e7871f23be2b2a04ec0cd0162002c00480dd027e17c420a80a9059614dc82881b1039a3bdc12382591e220f6c04e87ed02da2cfa09fc5d90be204fc0a5c60b104e3c4443182ca827f14b4297817716e9037616580210162002c0e181cd04b2479457485a303f9033600580b101ba03340108ae713da1f643f68f111dee06c42a140dda55a033401080b115ce17c44f684ff0fb214b415392e0819b02c400580b701622f040f885a3176d02de0ca8c4b20c6014406e860f09c60c82058c0b10042049c03580b7019a1f6205bc43508fa1fd43f582bd15cd02c6058806b033602dc09989bf0b3a035669389e4816f002406089c6816302dc005823307e6105400482430162085406a8b7f173215ac01487ed16ba0d2415840d58162002c121823307ee0fcc6bd813323c62cfa058c00b0042002405840b7816e04fc5e192ad082a) (q (ReplayFast.packedGroup 6 0x418b400f80022e02006c00101e90016002800d00022d7c002800d0002003c002801300362cb45e280d322862e6c1ed8713002e00ec60f808d0362124a00bc00122862e6c1ed8017204a02e47f48373009e014477a82ab177a3d6c2554017866242bc0d88814802700042108bb2801f0014004800d8bca0e92004c00113e500168df800116be46fc00080050862104c4f98aed066208542fa89511a3a01a439f87991e222e6c3f68457001a2cb486f8008801b003435686af091d0036000834f01fe12e436e924b0a5a14e42878e4513f62ef42648e42801717d41418950800b0004002800b230e2d7a005c005230e000421189f315da03fc10a9191165a1d1c7348b9b02d20492004c7bd06f5001600091bf1765000e5d9800180023d74009800b001203b40008cdd001a003c00185db067a001400b8add008a267200bc013001600243bd8000800b002c076800f00260034004800119ba35ec0028b8d02f6274a002c33d002e0082001c00514b2004c00580ed001e35ec0048001067a0034002800300422a42005c01300ca00ac0b980010026002c18a8013001600ac002800116da02946398ad08057012c017802b002603e452382eb12e100be01780130016000418a80130016000401982eb175205ec6398ae68067003c2ce800100260354060402f805e003c002800100262aa44c482bd104e20a443580cb0f022f8c52c802700f500be009800b05ce0014031402b800a12da013c1c708e6027a003c6bd00fd001607c800501da28a40158007000a009c0938013145e04341ec402b800a28ec59a8000800f001c0158435000a009c0098a1708fa1fd43f582bd148d00ae0028a3b0002056419f8000800b009c017802b0002004c0058033001e4b140028045808a14cc5734045886a004c2b3871315a9001602280010026002c01982b908522b4410d8004808b00ac00780010026002c019810d000e2b52002c19321da00140d5402b8002004c005803300562b72017c00f0026009c01785d91af62e4c000801324aa002a017c00f0bda004c022802f001e004c6bd85331725011605e860a805f004c0058007800210a410d88bb0d860cf415c8449005e052c14c800702420bba015c013062a002a013c04b12e20004009800b0066267400780131af6000410d800b062a009c4e3813113a5009e0098001001600cc4ce800f0026002c00092550181008619e8026801f004c005800d05ad0006015800f000201cc009802105d62d52010c021001e29ea015c01300ca00aa010c0f9004100ae00789be8043003c00080a31441003e07c802b008a00040078447004201cc009805f05d61d1c0938be500c2284202fc02b004227f2022c00f000221fc4b8802b801e004c8c8800a801f004c0008073001e011407387f50fd60af40158a46808b28ec015c00f0042049c009800b05ae044421f85ef000201cc02284130662039c3f687ef0fea1fdc43587810fd61cec39c82bd0b3a1adc35a870b25e200ac2bf857b0af22aa4109864f095a485c05f817f02ea031c09681370fc613cc2c08389109a210c3fe806f01f6121418387570c320e041bf8652808b004c000807315360bac5d4400f8042003c009806512e1003e009800d00160b5c09185ef000201cc02289df0182262490581c7007a003c08f81190c16036c970809b0415003e1098413087e209c41488310f021fdc454845d001e116a022c013001a002c16b859713dd0086010800100be028c093804500d6004c52382bd06d2023a02fc0210002028c039813f0bde28ec523853300550116606826a80430004009860300960084223914508da41d408c8971037e00b40a1800a804300040258013008a0b5c0108970808b0004039801300ca03048a189708057004c21882c08003004c03280011596011405d802b0002004c4ce808b15a10116009802b000226740228a5915ce0bac19a8ad115ba1d1c4674045800200ac009800b05ae2674022882710d62f8c52c8ae715aa0cd413b8adc808b004c15e881a80570004102802b0002004c00582d7087e011460b92c515ce2b7429983310ace020c3898ad111162b52022c01300160b9c0c7402b933a000600080450056050402280130056032424e402b80560116000801300160b5c022805f002635ec53d8b3f02f609dc5a5405f808a004c00582d7000203246bd80130016004c5c98aa904ee05ec5d44045937e0004091801300160b5c6bd898913a609dc4ef841705e6167411389e502e23bd2000c101000212c4009800b05ae01146bd85e70026002c2148195046e2d5459f82bd007a209c131829100bd0116009800b0852179c0ca823701c20b5c6bd89b3007a098c0c3809b0b3a26d2000c001008a025400980c90016127204ac04500260412022c1010026011460b8277029a032404a414d808a09dc0808c17002603e46bd8964808b040400980f9008a25c40648a46808b004c07c8429087a17c40ad80c5008a23ec06480ff0f3a311c6bd87c50b3a0534198895111860c8c1f58413106e0c3a0a6c42902b603840ca8b85029a2e72022c42902b6065400992ef1af6277c0af80450aa6098c0b1841302c1058e0098d7b031211e404c818682c3274c44589c682bf004c6bd842902b606544e9803d015e061c131414d807a098c04d81868003000403541058016) (ReplayFast.packedGroup 6 0xc004801307be003c3e087991e221e043f68bdf007202e483580b70852018c0b8817d08c2179c04540638bee0ed4384926f071d017e3a3805f01221cfc001801300da003a02fc7470e7e013c04888fd082e104c20a80b7001e01660508038800f000c0058071001a003c1f0844905160d0c74983330072494c4778267000d01562268429066e03cc090405380a6028c06b805e80a7034c0678062802b0f7c1f080988023004403e85e7002a000405380370b4e022a023c435087e0142008c01100fa011c1188015014e01d409392690022079c00040478022188403e4011808e113422580551eb6005403a812700de023400880a720ca0aac02c805309360d3c13f8627074e1b640ef803680ab005403a806f011a029c093801120ca398c25f8036808f029c01b809300aa011c25f8093008e01540ef86010a223c62049c01500de02348218092811b01f4300819f031a051c2f3822d110101f604680b880b701f4198805a811f03440698a6c811b01bc0078015000201d4093808d016e084c20d87ff01a21e2c04780f1241e0244001803906c20f74064843b06b20b343f0408f811a3cf4001408d802a000403a8f5d241e030405b80d101aa01e6198804c80eb01bc00a8009022621fc1ad88ed014a01e40488071001e00842a08361082601d405b821302f202e402185e104e211643c5878f1eba0ecc01c873f0fa61f843e8804d00ba0bec18085550e2e0efc37b86f503620ff41224079801221fc21a80a480eb044c4a2819d02b901be00980b500dd007e7c48ca100ea007a037c0130a82044c1ad815d00260d6c03780790226013422691e30d86484c20283f725e901be009807910fe049c052811311da10d400a8067816e0244038803907be0cb402bc87d017100560e48601241208341048119008e07cc3a99007241207241068209008e04640f9855701661474108811f002a46042ee92070536483c4dd8c0d00ce019402f805700c2026c19883db082604cc6688e831d561fb4183917680cf0724903840324120834104804701ba175404280f7241e46044dd8c0d00ce02f404a809d082e0cc409e80cf018e01ba033d209039208241088119023e036c1068047240e100c06e85d502e2483c4dd8c0d00ce014409c808d01861e343ac873f0089019e8c08009241207241068209008e481c20180dd0baa021407b8067082e0cc409e80cf01a2031c0344067a41204640e482090422047c06d9207085a303403b808f06c20384063806681c3106c10982b3019e1f843c59170818f07242ee9209023e481c14d83ff07e618040638267069e096c1268717189d017602e830c814b013c05240b581be044c1a68891128a0ffc0e981d90212339405a40d5882e06ba065c435081503260bc8f4906c205e492640c782d6172c0904043894a02e2000c0010085030e0009274818300046a840bf8002254a05ec00113a102ee0008a1e817300045e240b780022aca052c00113b9028e00089ea813f00043a1409d80022cf204dc001151d02660008b62812b00045c5409180022e6a047c001175902360008b58811700045e4408380022f2a03fc001147101f60008ba680f70004513407780022daa039c001145901c60008a4c80df0004585406980022c82033c001162d01960008a9880c70004553406180022a1202fc001130d016e0008b5280af000453c405180022d22027c0010a7e2eca026c00116bd011637b872e807f00045c0802105b22e6a01dc2b3075d00be2a091b9009a0b2a016c017000a01ac01f8002802f005c002803f00d5005e002806b002a001403580170a9e019c0384017802e0014035802d000200e4199873f086a00bc02580a90042115c3f687ef1e22204444182e117922f140d880f700762efc5af403b8002034c36185bf0952013c5de402d802e0014035821b086a17fc025804500761fb43f9852d0a723c443bf80570072016c1708c0b066614242c2802b0b7200b436c8edb0e4a097401b84d11d79013e241824a80970004576402d80b617fc60585850aae161c25988690e5647a401682af19a61562022c00108fa2cb201dc5ff0fda3c44435805b17da473c1708c0b0b0e027201cc0011659006e00d803380021e8a017c00115fd0076850812e803700044ee89af065a26f200bd191002e114c45d800500d6138c29b820d029200b403b86c30b7d005e00d800500d6005c38f844f02d6114c214821b003a48749468f9100710076229800500d608d427180170e3e082410680990039005e002806b0852086c1e38017251a0d2c01782871f2216f430881cf089e00ca00bc00500d6114c214823509c61644171861108c212cc00b40399fda0bd41bb403780022ef2019c4110dda1caa017c1cd00fa1642015c00101fe2d7a010c00124910076214821b0322061400b85cf06ed005e0c881850185001600291d9002500168df80011702005c59a8004802f0004002800300162e6c23b927680170d0c941828b006e0afa002c01723b200145998017230e005c2f283a50056005c8ec80050aee002c00e8ad116da008439f8038801700ac00b91d9000a2b445b6900f001500768ec80911e0a114c070801d018a02dc5688b6d16f22dd407f833105a500ae00b91d9000a271a010c0171e0a031419884310bca17d407f87df11a5005e002800f0027)))) (q (q (ReplayFast.packedGroup 6 0x84068834f00b6378a00ac5410a7a002429c86c3002a0d0c018801900f6494c00b40198a8214f40048001007e02dc29c90651e1a019c7044015966a150429e80090002004c008803b002a0064015806b012a0b6403b403b8a7a15040038008806f15040048093001a0262014c0bb00560142013c06913f5007e182804a800b475401380031eba001400ec039065a0132002cf5d008e00140008003004e007c0d680bf0072013404180b9082a17cc01b845d254600a43f680b70e1e1c2c43580e318321cec004800f0d6a034c1f0801d0d4615cc41e881f1d4d00de00f81ad010617cc01380391eba01341598003082a02e402380050002112c39f803b01c630640048037001e2f7c06980cd0fda1fbc3f9801d10d61ef43bf869f0d42020401e808f0e7a11d410c870f0e1603f4039403d8d661b6c296853900d2051201dc0390566105405c80b7042630141d782db0f16003c34f8013011e0d6c9174037801e0f840384027800a007c1cb81db004e00241ad80e3000200dc35681210d5e000c08b80b7001e0f840bc8043081e0a4c3c7808507aa021c6974037804e00242a0802700120d6c01b80e505e2044c0244037804e002401b80df03ad00de01383e30011009e001801f035a049c03581db000a0004093801f0896180c6398285008e02dc01f805908da010c1f081b10f1e1e0404387ef006e08040e88539026a04ec04d4005800a007c0e3803d08960b940a74005803e03bc00981ad000a02dc0048093004e011c00780390006013401d80b8804f009c00f40298be610d478491b4803f029409391d50023007c038808b00ca00442cd806a803f005c009808b001e025c0238013001200b405b8029012646843c087ef0006117439f923f00d601142a591a10f1e205c0c185df0ac6007c04440979b5a0196009800900ca012c045800f016e46843c58f11177e005c003804c80cb000c004802d00960024015807080c3104c001403f812e02da01ac413092d008e1ad842706d6361c03080350742341c01180a7053e00fc2598065074500d62a08d870e0215848fa8153021602bc0fd8034815f361c2a087010ac2054c085836b015e12cc0b340af8e3e02bc0ee810f031502be1b5816680c31c7c2ff853b0952323c0ee81d50c5e162c12c810b0b720182032c25904ea103c16191aa807f109c445836b007e15041d08d070046029c14f8064814f1c7c2ba903103ba03a412c91aa81471504224811504921b0c90982972152093a012c0a7004a02dc01c804b068201344ac80b8804b009405180a7a542004a052d2a10011028e05b800f086a02e422c8001005e36b400483350099028600780710bee0f840504025804a11bc0264025809610d405b84170172178419a82f30012010c017817100e20094393800e81434b4c2a8409f80960784041409782f2016203fc1cf0595005600a809700fd027600b809f07560f9443c409b9ca6017c70c40998012008407880530db23892029c05300110036006802c812f005404a83dd00ed024e095800b802e000c198800a800b0014035407b824e03c40108d4d0b8e37542888e1700f6386a047c86b0f860c443f0408d8f16301405c400b8016013201bc5a1006d02262cc803680f7132401b407989ae00da03ac54101b100b6093802c80e709440de406f8bee02c2033c0d10171005600a806680db169c01b4069811200da033c07307b601ea032c4e90e6a00da030c427020d017e927925a80ab0a8c24840378c2a00da015c02b08a2049c02a402b80f2016421981d10fda3c4401582e080b300340074055800e01b201fc49b100d00a60148077082e0182014c41308360192010c127007d007e29c80af08fe13ba00bc01f00e201548ea800d001e02440938003002e02dc010804d066204cc3f7878120d602e2010c00d024e000c00b80b700420244217802918e600e41998056805300340078091024e012c10a843923aa000c00b8021016e00a402683431d2611dc19980830072016439f896101710166397872d206a1bdc0b5875902361bfc0454029866200a4749834f00710156004801f005e01c2029c0f11c2200fe047805300d1007e02f803f0122000c025801f0012004c007805906c20f7c38988a7036e3f7c1d4873f0faa1acc195833106661e040268039089a04a447782b900aa02e483580b6803f024402f800307be00fc025806f00ea020c046835b003e003c1b08fdf0b421acc23d8036803f024421781eb0206013408980670a82007a046c35b01220234007854101060d8400183df04d23f7a046c083183201f62cd808a80eb00fc008804a80df017c01f804b0e7e024400183df0022020c2f98713247a0fa40654063a056022a02fc03f23861cfc048804b10fe004c00788a700b30044041403f80be470c02f806d007e024402783df085e1f0478887ed00c6115c20b805880c7013c04887c10f321e041ef832b00c600e4196804d00de01d4041859b04be022c1af8ac880eb361c0d0808b0e5e1c0408e847b0b4e00da037c0b7224a233c04540638656013c04881b307be08e40f5842504da328404b85b31cc1016620a8059016d00fe036805f009e003c209809106c20f7c21782150f8200fc3cc8f1101061f3c3ab87ed02aa018c0b8817902fa02dc04585e71e2e0c7437b8c6b007101b602f80910872) (ReplayFast.packedGroup 4 0x2e1ad804100e9001e0008071001e0014025843500120d6c05091f30445000e002804b00de0232000d1d50006000439f805900c2005c1d580130bee001c4a8804c800300140008071009600ac0014001802e049c008872f0e0600b4000872d2346002c08b87330d5a1a64078842b00a600846098e1b002a1b5c1e28a3100f23862000c127002240d48d1800502a2000436d4015869e0152002c005002d004e025800501210006000804a801b003403f8012801b0034221846307ea2222006c00d20a1004e4718010801b0a8407540018002003443640018a7a15040048001012614b4009802d016e005c0038014801b003419e85410a7a00241ac8001012614b4009802d016e0056001804d017203fc316400d8a8214f40048359000207ac296800d006e02dc01080f10686384c04e8039009a02e407f828c8003475400a85410a7a002400082390a72004400c8dc7006200a407f80271c0e006c02d80d108ca02da013c541001214e429685f7004d00c600a85390a8214f4004800100d214b40628033005300a400440198a8214f400a8009000214e4034852d003200c40628029006703fc2ae40318a7a150400885e70012000429c806917ba00542968287005200cc07f80271bae17d428580ac8033004c0008009016e00fc6ec805f1baa)) (q (ReplayFast.packedGroup 3 0x456c02686b3003d004e054800a80231c7c2ff8005009617dc0e887ed1e22120411f81b100da018a005c0010006003c004804f07c21504030800500960d6c041809f006a166c39f808b00160e5c02e801c800f000400485410006013c21a80b70022001c39f8001001e02dc038817907c200242a0835b05be39340d4839700ba00e400e80568007000400880710012013c00b80030e7e00540124003800200242a08011002e0d6c00c805d0072004c00180a3016d006638c86fd0e51004e000804d001201c40278039003a0acc00980b7002b008c445807d0105004e00080090a820f0c34f82db01710046000802f0011) (q (ReplayFast.packedGroup 1 0x40048007000600340418243011602241ad80ab02ae101a001c07100160004001800f0012013c1f080050096150403085f7086a0d6c0088013088a) (ReplayFast.packedGroup 0 0x30a91d5002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32070 : (runProg 6 (evenMask 217) (s32070,get4 s32070 0) p32070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h44 h62 h63 h80 h84 h92 h102 h103 h108 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z586 u16 16),Z4923,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1491 93),Z6014,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R Z6842 u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,(R Z5118 u102 102),Z936,Z936⟩,⟨Z1723,Z6186,Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z317,Z4384,Z317,Z317⟩,⟨Z1155,(R (R Z5441 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1945,Z6354,Z1945,Z1945⟩,(R u124 Z2987 124)⟩,⟨⟨Z477,(R Z4759 u102 102),Z477,Z477⟩,⟨Z1317,(R (R Z5645 u62 62) u126 126),Z1317,Z1317⟩,⟨Z2209,Z6540,Z2209,Z2209⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4977 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R Z6058 u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2502 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4041 u62 62) u126 126),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1021 84),(R (R Z5155 u62 62) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1786 u39 39),Z6238,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2744,(R (R Z7432 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u103 Z345 103),Z4515,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1195,(R Z5476 u102 102),Z1195,Z1195⟩,⟨(R u103 Z2024 103),(R Z6408 u92 92),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z3051 u127 127)⟩,⟨⟨Z504,Z4800,Z504,Z504⟩,⟨(R Z1355 u92 92),(R (R Z5715 u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2251 44),Z6582,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z748 u16 16),(R (R Z5019 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6109 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2524 49),Z7099,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4134,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z5215,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1823 44),Z6288,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 Z2820 120),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4614 u62 62) u102 102) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u84 Z1233 84),Z5532,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6444,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R u63 Z3274 63)⟩,⟨⟨Z541,Z4827,Z541,Z541⟩,⟨Z1382,(R (R (R Z5800 u62 62) u102 102) u126 126),Z1382,Z1382⟩,⟨(R u109 Z2318 109),(R Z6660 u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3857,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,Z5091,Z883,Z883⟩,⟨(R Z1632 u16 16),(R Z6148 u116 116),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2574 u116 116),(R (R (R Z7296 u16 16) u80 80) u92 92),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z281,Z4316,Z281,Z281⟩,⟨Z1119,Z5270,Z1119,Z1119⟩,⟨Z1848,(R (R Z6318 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u120 (R Z2891 u116 116) 120),(R (R Z7484 u16 16) u80 80),(R u120 (R Z2891 u116 116) 120),(R u120 (R Z2891 u116 116) 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4737,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1255 29),Z5588,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z6488,Z2156,Z2156⟩,Z3337⟩,⟨⟨Z560,(R Z4859 u102 102),Z560,Z560⟩,⟨Z1425,Z5976,Z1425,Z1425⟩,⟨(R u45 Z2338 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3647,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z4935 u62 62) u126 126),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1495 93),Z6024,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 Z2452 44),(R (R Z6902 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z159,Z3994,Z159,Z159⟩,⟨(R Z960 u20 20),Z5128,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1736,Z6194,Z1736,Z1736⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7415 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z329,(R (R Z4414 u62 62) u126 126),Z329,Z329⟩,⟨Z1164,Z5448,Z1164,Z1164⟩,⟨(R u103 Z2004 103),Z6366,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2999⟩,⟨⟨Z489,(R (R Z4766 u62 62) u126 126),Z489,Z489⟩,⟨Z1327,Z5657,Z1327,Z1327⟩,⟨Z2235,Z6552,Z2235,Z2235⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z695 u16 16),(R (R Z4989 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1534 93),Z6068,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z184 84),Z4054,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R (R Z5163 u62 62) u102 102) u126 126),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u103 Z1796 103),Z6246,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R (R Z7439 u16 16) u80 80) u92 92),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z354,Z4531,Z354,Z354⟩,⟨Z1199,(R (R Z5492 u62 62) u126 126),Z1199,Z1199⟩,⟨(R u103 Z2028 103),Z6416,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨Z508,(R Z4804 u102 102),Z508,Z508⟩,⟨(R Z1359 u92 92),(R (R (R Z5723 u62 62) u102 102) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2260 44),Z6592,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z773 u80 80),(R (R Z5040 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),Z6116,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z251,(R (R Z4183 u62 62) u126 126),Z251,Z251⟩,⟨Z1096,Z5230,Z1096,Z1096⟩,⟨Z1828,(R (R Z6300 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u120 Z2869 120),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z382,Z4652,Z382,Z382⟩,⟨(R u120 Z1237 120),Z5537,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2083,Z6458,Z2083,Z2083⟩,(R u124 Z3309 124)⟩,⟨⟨Z545,Z4838,Z545,Z545⟩,⟨Z1403,(R (R Z5845 u62 62) u126 126),Z1403,Z1403⟩,⟨(R u109 Z2322 109),(R Z6668 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z906 u20 20),Z5096,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1656 u80 80),Z6156,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2578 49),Z7323,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z4330,Z290,Z290⟩,⟨Z1137,(R (R Z5296 u62 62) u126 126),Z1137,Z1137⟩,⟨(R Z1867 u116 116),(R (R (R Z6328 u16 16) u80 80) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2921 113),(R Z7688 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4741,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1267 29),Z5602,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2181,(R Z6500 u92 92),Z2181,Z2181⟩,Z3352⟩,⟨⟨Z564,(R Z4870 u102 102),Z564,Z564⟩,⟨(R u29 Z1469 29),Z5984,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6784 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z618,(R Z4957 u102 102),Z618,Z618⟩,⟨(R u93 Z1499 93),Z6038,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6934 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z166 u20 20),Z4008,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z970 84),(R (R Z5136 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1754,Z6204,Z1754,Z1754⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7422 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z334,Z4443,Z334,Z334⟩,⟨Z1170,(R Z5455 u102 102),Z1170,Z1170⟩,⟨(R u103 Z2010 103),Z6386,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u63 Z3017 63)⟩,⟨⟨Z496,Z4772,Z496,Z496⟩,⟨Z1332,(R Z5673 u102 102),Z1332,Z1332⟩,⟨(R Z2239 u108 108),Z6560,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z719 u80 80),Z5002,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),Z6082,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z189,Z4079,Z189,Z189⟩,⟨Z1042,(R (R Z5181 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u103 Z1808 103),Z6258,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7443 u16 16) u80 80) u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z360,(R (R Z4547 u62 62) u126 126),Z360,Z360⟩,⟨Z1209,Z5516,Z1209,Z1209⟩,⟨Z2043,(R Z6428 u116 116),Z2043,Z2043⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z512,(R (R Z4811 u62 62) u126 126),Z512,Z512⟩,⟨Z1364,(R (R Z5741 u62 62) u126 126),Z1364,Z1364⟩,⟨(R u45 Z2305 45),Z6610,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5059,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R Z6128 u92 92),Z1606,Z1606⟩,⟨(R u49 Z2532 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z262,Z4211,Z262,Z262⟩,⟨Z1107,(R (R Z5245 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u44 Z1832 44),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2876 120),(R (R Z7466 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z392,(R (R Z4688 u62 62) u126 126),Z392,Z392⟩,⟨Z1241,(R Z5553 u102 102),Z1241,Z1241⟩,⟨(R u109 Z2115 109),(R Z6470 u116 116),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3319⟩,⟨⟨Z550,Z4844,Z550,Z550⟩,⟨(R Z1408 u92 92),Z5958,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2326 109),Z6696,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z922 84),Z5105,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6164,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4361 u62 62) u126 126),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1144,Z5421,Z1144,Z1144⟩,⟨Z1871,(R (R Z6336 u16 16) u80 80),Z1871,Z1871⟩,(R u113 Z2934 113)⟩,⟨⟨Z459,(R (R Z4749 u62 62) u126 126),Z459,Z459⟩,⟨(R u93 Z1292 93),Z5610,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2185 u108 108),(R Z6516 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3373⟩,⟨⟨(R u44 Z569 44),(R (R Z4892 u62 62) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5994,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4969,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),Z6050,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z175 84),Z4022,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z980,Z5143,Z980,Z980⟩,⟨(R Z1761 u102 102),Z6220,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2714 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4471,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1186,(R (R Z5462 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2019 103),Z6396,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u124 Z3029 124)⟩,⟨⟨Z500,Z4777,Z500,Z500⟩,⟨Z1351,(R (R Z5696 u62 62) u126 126),Z1351,Z1351⟩,⟨(R u44 Z2244 44),Z6570,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z724,Z5007,Z724,Z724⟩,⟨(R u29 Z1565 29),Z6102,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4116 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z5210,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,(R Z6272 u116 116),Z1819,Z1819⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7449 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z369,Z4568,Z369,Z369⟩,⟨Z1229,Z5525,Z1229,Z1229⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6436,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z524,Z4819,Z524,Z524⟩,⟨Z1374,(R (R Z5772 u62 62) u126 126),Z1374,Z1374⟩,⟨(R u109 Z2314 109),Z6620,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3519⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5071 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1628,Z6136,Z1628,Z1628⟩,⟨(R u113 Z2555 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z268,Z4234,Z268,Z268⟩,⟨Z1114,(R Z5259 u102 102),Z1114,Z1114⟩,⟨(R u44 Z1836 44),(R (R Z6312 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2886 120),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4704 u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5567,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u109 Z2128 109),Z6478,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3324⟩,⟨⟨Z556,Z4852,Z556,Z556⟩,⟨Z1412,Z5968,Z1412,Z1412⟩,⟨(R u45 Z2331 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3892,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z926,Z5110,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6178,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z302,Z4370,Z302,Z302⟩,⟨Z1148,Z5431,Z1148,Z1148⟩,⟨Z1936,(R (R Z6344 u16 16) u80 80),Z1936,Z1936⟩,Z2956⟩,⟨⟨Z471,Z4755,Z471,Z471⟩,⟨Z1307,(R (R (R Z5623 u62 62) u102 102) u126 126),Z1307,Z1307⟩,⟨(R u44 Z2192 44),(R Z6528 u92 92),(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z3388⟩,⟨⟨Z579,Z4911,Z579,Z579⟩,⟨(R u93 Z1487 93),(R Z6006 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R Z6830 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z593,Z4926,Z593,Z593⟩,⟨(R u93 Z1492 93),Z6016,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6848,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3990,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z957 u20 20),Z5120,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1733,Z6188,Z1733,Z1733⟩,⟨(R u113 Z2617 113),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z321,(R Z4386 u102 102),Z321,Z321⟩,⟨Z1158,Z5444,Z1158,Z1158⟩,⟨Z1946,(R Z6358 u92 92),Z1946,Z1946⟩,(R u124 Z2988 124)⟩,⟨⟨Z478,Z4761,Z478,Z478⟩,⟨Z1321,Z5653,Z1321,Z1321⟩,⟨Z2215,(R Z6546 u116 116),Z2215,Z2215⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z692 u16 16),Z4981,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1529 93),(R Z6060 u92 92),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4042 u62 62) u126 126),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1027 84),(R Z5158 u102 102),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1787 u39 39),Z6240,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2753,(R (R (R Z7434 u16 16) u80 80) u92 92),Z2753,Z2753⟩⟩,⟨⟨(R u103 Z346 103),Z4516,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1196,(R (R (R Z5479 u62 62) u102 102) u126 126),Z1196,Z1196⟩,⟨(R u103 Z2025 103),Z6410,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u124 Z3079 124)⟩,⟨⟨Z505,Z4801,Z505,Z505⟩,⟨(R Z1356 u92 92),(R Z5718 u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2253 44),Z6584,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z750,(R Z5022 u102 102),Z750,Z750⟩,⟨(R u93 Z1580 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),Z7109,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z4136,Z244,Z244⟩,⟨(R u93 Z1088 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1824,(R (R Z6294 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7456 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4615 u62 62) u102 102) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R Z5533 u102 102),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R u120 Z2073 120),(R Z6452 u92 92),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R (R Z3290 u56 56) u60 60) u62 62)⟩,⟨⟨Z542,Z4828,Z542,Z542⟩,⟨Z1383,(R (R (R Z5805 u62 62) u102 102) u126 126),Z1383,Z1383⟩,⟨(R u109 Z2319 109),(R Z6662 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z900,Z5092,Z900,Z900⟩,⟨(R (R Z1653 u80 80) u92 92),Z6150,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2575,(R (R Z7298 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z284,Z4318,Z284,Z284⟩,⟨Z1121,(R (R Z5275 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1851,(R (R Z6320 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u120 (R Z2892 u116 116) 120),(R (R Z7485 u16 16) u80 80),(R u120 (R Z2892 u116 116) 120),(R u120 (R Z2892 u116 116) 120)⟩⟩,⟨⟨Z406,Z4738,Z406,Z406⟩,⟨(R u29 Z1260 29),Z5593,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2161,(R Z6494 u92 92),Z2161,Z2161⟩,Z3339⟩,⟨⟨Z561,Z4862,Z561,Z561⟩,⟨(R (R Z1437 u20 20) u60 60),Z5978,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2356 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z615 u92 92) u108 108),Z4952,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1496 93),Z6030,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2459 u16 16),(R (R Z6917 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R Z162 u20 20),Z3996,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z967 84),(R Z5129 u102 102),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1737,Z6198,Z1737,Z1737⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R (R Z7417 u16 16) u80 80) u116 116),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4415 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1165,Z5449,Z1165,Z1165⟩,⟨(R u103 Z2007 103),Z6368,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u63 Z3011 63)⟩,⟨⟨Z491,Z4769,Z491,Z491⟩,⟨Z1328,Z5658,Z1328,Z1328⟩,⟨(R Z2236 u108 108),Z6554,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z696,(R Z4993 u102 102),Z696,Z696⟩,⟨(R Z1552 u126 126),Z6070,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2509 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z185,Z4055,Z185,Z185⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z5172,(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R u103 Z1797 103),Z6248,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R (R Z7440 u16 16) u80 80) u92 92),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z356,Z4535,Z356,Z356⟩,⟨Z1201,(R (R Z5497 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u103 Z2029 103),Z6418,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124)⟩,⟨⟨Z509,Z4806,Z509,Z509⟩,⟨Z1360,Z5732,Z1360,Z1360⟩,⟨(R (R u44 Z2266 44) u60 60),Z6596,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z774 u80 80),(R (R Z5045 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),Z6118,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R (R Z7190 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z255,(R (R Z4184 u62 62) u126 126),Z255,Z255⟩,⟨Z1098,(R (R Z5233 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u44 Z1829 44),(R (R Z6301 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u120 Z2870 120),(R (R Z7463 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z383,(R (R Z4667 u62 62) u126 126),Z383,Z383⟩,⟨(R u84 Z1238 84),(R (R Z5540 u62 62) u126 126),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u45 Z2084 45),Z6460,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u120 Z3310 120)⟩,⟨⟨Z546,Z4839,Z546,Z546⟩,⟨Z1404,(R (R Z5855 u62 62) u126 126),Z1404,Z1404⟩,⟨(R u109 Z2323 109),Z6674,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z907 u20 20),Z5097,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6158,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2579 49),(R Z7352 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z294,Z4332,Z294,Z294⟩,⟨Z1140,(R (R Z5301 u62 62) u126 126),Z1140,Z1140⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6330 u16 16) u80 80),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2927 113),(R (R Z7691 u92 92) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4742 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),Z5603,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R Z6502 u92 92),Z2182,Z2182⟩,Z3353⟩,⟨⟨Z565,(R Z4871 u102 102),Z565,Z565⟩,⟨(R u29 Z1470 29),(R Z5988 u92 92),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,(R (R Z6785 u16 16) u80 80),Z2382,Z2382⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4959,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2485 u80 80),(R (R (R Z6935 u16 16) u80 80) u92 92),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z167 u20 20),Z4010,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z971 84),(R Z5139 u102 102),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1758,(R Z6210 u116 116),Z1758,Z1758⟩,⟨(R u49 Z2682 49),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4462 u62 62) u126 126),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1172,Z5457,Z1172,Z1172⟩,⟨(R u103 Z2012 103),Z6390,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u63 Z3018 63)⟩,⟨⟨Z497,Z4773,Z497,Z497⟩,⟨Z1341,(R (R (R Z5678 u62 62) u102 102) u126 126),Z1341,Z1341⟩,⟨(R Z2240 u108 108),Z6562,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z720 u80 80),(R Z5003 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),Z6086,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z4095,Z194,Z194⟩,⟨(R u29 Z1044 29),(R (R Z5185 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),Z6260,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2787,(R (R Z7444 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z363,(R (R Z4548 u62 62) u126 126),Z363,Z363⟩,⟨Z1215,(R (R Z5519 u62 62) u126 126),Z1215,Z1215⟩,⟨Z2045,Z6430,Z2045,Z2045⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z518,Z4814,Z518,Z518⟩,⟨Z1368,(R (R Z5745 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u45 Z2308 45),Z6612,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3822,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5063,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1617,Z6130,Z1617,Z1617⟩,⟨Z2548,(R (R Z7194 u16 16) u80 80),Z2548,Z2548⟩⟩,⟨⟨Z263,(R Z4220 u102 102),Z263,Z263⟩,⟨Z1108,Z5248,Z1108,Z1108⟩,⟨(R u44 Z1833 44),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2880 120),(R (R Z7467 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z395,(R (R Z4701 u62 62) u126 126),Z395,Z395⟩,⟨(R u120 Z1242 120),(R Z5554 u102 102),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z2116 109),(R Z6472 u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3320⟩,⟨⟨Z551,(R (R Z4847 u62 62) u126 126),Z551,Z551⟩,⟨(R Z1409 u92 92),Z5960,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2328 109),Z6704,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z923 84),(R Z5106 u102 102),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6173 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4362 u62 62) u126 126),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1145,(R Z5422 u102 102),Z1145,Z1145⟩,⟨(R Z1894 u39 39),(R (R Z6338 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u113 Z2939 113)⟩,⟨⟨Z460,Z4751,Z460,Z460⟩,⟨(R u93 Z1293 93),Z5611,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2186 u108 108),(R Z6518 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3375⟩,⟨⟨Z573,(R (R Z4896 u62 62) u126 126),Z573,Z573⟩,⟨(R u93 Z1484 93),Z5996,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6792 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4970 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z6052,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2491 49),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z176,Z4024,Z176,Z176⟩,⟨Z988,(R (R Z5146 u62 62) u126 126),Z988,Z988⟩,⟨Z1762,Z6224,Z1762,Z1762⟩,⟨(R u113 Z2720 113),(R (R (R Z7428 u16 16) u80 80) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4487,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1190,(R Z5464 u102 102),Z1190,Z1190⟩,⟨(R u103 Z2021 103),Z6398,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 Z3033 124)⟩,⟨⟨Z501,Z4778,Z501,Z501⟩,⟨Z1352,(R (R Z5700 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u44 Z2246 44),Z6572,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z745 u16 16),(R (R Z5010 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6104,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2521 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4124,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z5211,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1820 44),Z6276,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z7451 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z372,(R (R Z4581 u62 62) u126 126),Z372,Z372⟩,⟨Z1230,Z5526,Z1230,Z1230⟩,⟨(R u103 Z2063 103),Z6438,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z531,Z4820,Z531,Z531⟩,⟨Z1376,(R (R Z5777 u62 62) u126 126),Z1376,Z1376⟩,⟨(R u109 Z2315 109),(R Z6654 u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3841,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5088,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1629 u16 16),Z6138,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2556 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,(R (R Z4247 u62 62) u126 126),Z270,Z270⟩,⟨Z1116,Z5261,Z1116,Z1116⟩,⟨Z1837,(R (R Z6313 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u120 (R Z2887 u116 116) 120),(R (R (R Z7478 u16 16) u80 80) u116 116),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z402,Z4733,Z402,Z402⟩,⟨(R u120 (R u84 Z1246 84) 120),(R (R Z5570 u62 62) u126 126),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z2136,Z6482,Z2136,Z2136⟩,Z3325⟩,⟨⟨Z557,Z4853,Z557,Z557⟩,⟨Z1414,(R (R Z5970 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u45 Z2333 45),(R Z6753 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3967 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z927,(R (R Z5113 u62 62) u126 126),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6180,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z303,Z4376,Z303,Z303⟩,⟨Z1149,Z5432,Z1149,Z1149⟩,⟨Z1937,(R (R Z6346 u16 16) u80 80),Z1937,Z1937⟩,(R u124 Z2975 124)⟩,⟨⟨Z472,Z4756,Z472,Z472⟩,⟨Z1309,Z5632,Z1309,Z1309⟩,⟨(R u44 Z2197 44),Z6534,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3392⟩,⟨⟨(R u44 Z580 44),(R Z4912 u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1488 93),(R Z6008 u116 116),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6833 u92 92) u116 116),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z612 u80 80) u92 92),Z4927,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1493 93),Z6018,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R Z6857 u116 116),Z2435,Z2435⟩⟩,⟨⟨Z141,Z3991,Z141,Z141⟩,⟨(R Z958 u20 20),Z5122,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1734,(R Z6190 u92 92),Z1734,Z1734⟩,⟨(R Z2626 u116 116),(R (R Z7413 u16 16) u80 80),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4388 u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1160,(R Z5445 u102 102),Z1160,Z1160⟩,⟨Z1947,(R Z6360 u92 92),Z1947,Z1947⟩,Z2992⟩,⟨⟨Z486,Z4762,Z486,Z486⟩,⟨Z1322,(R Z5654 u102 102),Z1322,Z1322⟩,⟨Z2229,(R Z6548 u116 116),Z2229,Z2229⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z693 u16 16),Z4984,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),Z6062,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z182,(R (R Z4043 u62 62) u126 126),Z182,Z182⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z5159 u102 102),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1788 u39 39),Z6242,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R (R Z7436 u16 16) u80 80) u92 92),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z347,(R Z4519 u102 102),Z347,Z347⟩,⟨Z1197,Z5488,Z1197,Z1197⟩,⟨(R u103 Z2026 103),Z6412,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u124 (R (R Z3099 u108 108) u116 116) 124)⟩,⟨⟨Z506,Z4802,Z506,Z506⟩,⟨(R Z1357 u92 92),(R Z5719 u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2255 44),Z6586,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z771 u80 80),(R Z5023 u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),(R Z7112 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z4152,Z247,Z247⟩,⟨Z1091,Z5224,Z1091,Z1091⟩,⟨(R u44 Z1826 44),(R (R Z6296 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u103 Z2829 103),(R (R Z7459 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4616 u62 62) u102 102) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1235,Z5535,Z1235,Z1235⟩,⟨(R u120 Z2075 120),Z6454,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z543,(R Z4829 u102 102),Z543,Z543⟩,⟨Z1401,(R (R (R Z5809 u62 62) u102 102) u126 126),Z1401,Z1401⟩,⟨(R u109 Z2320 109),(R Z6664 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z901,(R Z5093 u102 102),Z901,Z901⟩,⟨(R Z1654 u92 92),Z6152,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2576 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z4327,Z285,Z285⟩,⟨Z1133,(R Z5278 u102 102),Z1133,Z1133⟩,⟨Z1857,(R (R (R Z6325 u16 16) u80 80) u116 116),Z1857,Z1857⟩,⟨(R u49 Z2895 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4739,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1261 29),(R (R Z5596 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2170,(R Z6496 u92 92),Z2170,Z2170⟩,Z3347⟩,⟨⟨Z562,(R (R Z4866 u62 62) u126 126),Z562,Z562⟩,⟨(R (R Z1438 u20 20) u60 60),Z5980,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2359 109),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4953,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1497 93),Z6034,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2482 u108 108),(R (R Z6932 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z164 u20 20),Z4003,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z968 84),Z5131,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1752,Z6200,Z1752,Z1752⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7420 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z331,(R (R Z4416 u62 62) u126 126),Z331,Z331⟩,⟨Z1167,(R (R Z5452 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u103 Z2008 103),(R Z6378 u116 116),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u63 Z3012 63)⟩,⟨⟨Z492,Z4770,Z492,Z492⟩,⟨Z1329,(R (R Z5661 u62 62) u126 126),Z1329,Z1329⟩,⟨(R Z2237 u108 108),Z6556,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z714,Z4997,Z714,Z714⟩,⟨Z1553,(R Z6078 u116 116),Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z7060,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4063,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z5173,(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R u103 Z1798 103),(R Z6252 u92 92),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u120 Z2764 120),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z357,(R (R Z4545 u62 62) u126 126),Z357,Z357⟩,⟨Z1203,(R (R Z5501 u62 62) u126 126),Z1203,Z1203⟩,⟨Z2030,Z6420,Z2030,Z2030⟩,(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124)⟩,⟨⟨Z510,Z4807,Z510,Z510⟩,⟨Z1362,Z5733,Z1362,Z1362⟩,⟨(R u45 Z2299 45),(R Z6606 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z776,(R (R Z5049 u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1593 93),Z6120,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z256,Z4200,Z256,Z256⟩,⟨Z1101,Z5237,Z1101,Z1101⟩,⟨Z1830,(R (R Z6302 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u120 Z2874 120),(R (R Z7464 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z385,(R (R Z4668 u62 62) u126 126),Z385,Z385⟩,⟨(R u84 Z1239 84),(R Z5542 u102 102),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u45 Z2089 45),Z6462,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3317⟩,⟨⟨Z547,(R Z4840 u102 102),Z547,Z547⟩,⟨Z1406,Z5954,Z1406,Z1406⟩,⟨(R u109 Z2324 109),Z6680,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z920 84),(R (R Z5100 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6160,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2586 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4334 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1142,(R (R Z5305 u62 62) u126 126),Z1142,Z1142⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z6332 u16 16) u80 80),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u113 Z2928 113),(R (R Z7699 u92 92) u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4744,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2183 u108 108),(R Z6504 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3357⟩,⟨⟨Z567,(R (R (R Z4874 u62 62) u102 102) u126 126),Z567,Z567⟩,⟨(R u29 Z1473 29),Z5990,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4960,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6936 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z172,(R Z4013 u102 102),Z172,Z172⟩,⟨(R u84 Z972 84),Z5141,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1759 u102 102),Z6216,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2693 49),(R (R Z7424 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4463 u62 62) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1180,Z5458,Z1180,Z1180⟩,⟨(R u103 Z2013 103),Z6392,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z3023 u60 60)⟩,⟨⟨Z498,Z4774,Z498,Z498⟩,⟨Z1342,Z5687,Z1342,Z1342⟩,⟨Z2241,Z6564,Z2241,Z2241⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z721 u80 80),Z5005,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6092,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2516 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4099,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1051 29),Z5208,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1815,Z6264,Z1815,Z1815⟩,⟨(R u63 Z2802 63),(R (R Z7445 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z365,(R Z4556 u102 102),Z365,Z365⟩,⟨(R (R Z1224 u20 20) u56 56),Z5521,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2048,Z6432,Z2048,Z2048⟩,(R u63 Z3216 63)⟩,⟨⟨Z519,Z4816,Z519,Z519⟩,⟨Z1369,(R Z5754 u102 102),Z1369,Z1369⟩,⟨(R (R u45 Z2312 45) u61 61),Z6614,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5064 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1624,Z6132,Z1624,Z1624⟩,⟨(R u113 Z2553 113),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z264,Z4227,Z264,Z264⟩,⟨Z1111,(R (R Z5256 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1834,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1834,Z1834⟩,⟨(R u120 Z2881 120),(R (R (R Z7474 u16 16) u80 80) u116 116),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z398,(R (R Z4702 u62 62) u126 126),Z398,Z398⟩,⟨(R u120 Z1243 120),(R (R (R Z5557 u62 62) u102 102) u126 126),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u109 Z2121 109),Z6474,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3321⟩,⟨⟨Z554,Z4849,Z554,Z554⟩,⟨(R Z1410 u92 92),Z5962,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2329,(R (R Z6716 u16 16) u80 80),Z2329,Z2329⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z924 84),Z5108,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6174 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4363 u62 62) u126 126),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1146,Z5426,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6340 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2942⟩,⟨⟨Z465,Z4753,Z465,Z465⟩,⟨(R u93 Z1299 93),(R (R Z5615 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2188 u108 108),(R Z6520 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3382⟩,⟨⟨(R u44 Z574 44),Z4906,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1485 93),Z5998,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z6809,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4972,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z6054,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4027,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1016 84),(R Z5148 u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1763 u102 102),Z6228,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2731,(R (R Z7429 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z343,(R (R Z4506 u62 62) u126 126),Z343,Z343⟩,⟨Z1191,(R (R Z5471 u62 62) u126 126),Z1191,Z1191⟩,⟨(R u103 Z2022 103),Z6402,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3034 124)⟩,⟨⟨Z502,(R (R Z4782 u62 62) u126 126),Z502,Z502⟩,⟨Z1353,(R Z5708 u102 102),Z1353,Z1353⟩,⟨(R u44 Z2247 44),(R Z6578 u116 116),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z746 u16 16),(R Z5012 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),Z6106,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,(R (R Z7080 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z4130,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),Z5212,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z6280,Z1821,Z1821⟩,⟨(R u120 Z2817 120),(R (R Z7452 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4583 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u120 Z1231 120),Z5527,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6440,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z536,Z4821,Z536,Z536⟩,⟨Z1380,(R (R Z5781 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z6656 u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5089,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1630 u16 16),Z6140,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2557 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z275,(R (R Z4248 u62 62) u126 126),Z275,Z275⟩,⟨Z1117,(R (R Z5266 u62 62) u126 126),Z1117,Z1117⟩,⟨(R u44 Z1838 44),(R (R Z6314 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 (R Z2888 u116 116) 120),(R (R Z7481 u16 16) u80 80),(R u120 (R Z2888 u116 116) 120),(R u120 (R Z2888 u116 116) 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4734,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u120 Z1247 120),(R (R Z5575 u62 62) u126 126),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u44 Z2150 44),Z6484,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3328⟩,⟨⟨Z558,Z4854,Z558,Z558⟩,⟨Z1416,(R (R Z5972 u16 16) u80 80),Z1416,Z1416⟩,⟨(R u45 Z2334 45),Z6766,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z928,Z5116,Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6182,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z306,Z4380,Z306,Z306⟩,⟨Z1152,(R Z5434 u102 102),Z1152,Z1152⟩,⟨Z1940,(R (R Z6348 u16 16) u80 80),Z1940,Z1940⟩,(R u124 Z2976 124)⟩,⟨⟨Z475,Z4757,Z475,Z475⟩,⟨Z1310,(R (R Z5636 u62 62) u126 126),Z1310,Z1310⟩,⟨(R u44 Z2198 44),Z6536,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3393⟩,⟨⟨(R u44 Z581 44),(R (R Z4919 u62 62) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1489 93),Z6010,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z6839,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4930,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),Z6020,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2440 44),(R (R Z6886 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z148,Z3992,Z148,Z148⟩,⟨(R Z959 u20 20),(R (R Z5125 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1735,(R Z6192 u92 92),Z1735,Z1735⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7414 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z328,(R (R Z4413 u62 62) u126 126),Z328,Z328⟩,⟨Z1161,Z5447,Z1161,Z1161⟩,⟨Z1950,Z6362,Z1950,Z1950⟩,(R Z2997 u126 126)⟩,⟨⟨Z488,Z4763,Z488,Z488⟩,⟨Z1323,Z5656,Z1323,Z1323⟩,⟨Z2230,Z6550,Z2230,Z2230⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z694 u16 16),Z4986,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),Z6066,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),(R Z6971 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4044 u62 62) u126 126),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R Z5160 u102 102),(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨Z1789,Z6244,Z1789,Z1789⟩,⟨(R Z2757 u56 56),(R (R (R (R Z7438 u16 16) u80 80) u92 92) u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z353,Z4527,Z353,Z353⟩,⟨Z1198,Z5489,Z1198,Z1198⟩,⟨(R u103 Z2027 103),Z6414,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩,⟨⟨Z507,Z4803,Z507,Z507⟩,⟨Z1358,(R Z5720 u102 102),Z1358,Z1358⟩,⟨(R u44 Z2257 44),Z6588,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z772 u80 80),(R (R (R Z5027 u62 62) u102 102) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),Z6114,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z249,(R Z4156 u102 102),Z249,Z249⟩,⟨Z1095,(R Z5226 u102 102),Z1095,Z1095⟩,⟨(R u44 Z1827 44),(R (R Z6298 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 Z2868 120),(R (R Z7460 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z380,Z4651,Z380,Z380⟩,⟨(R u120 Z1236 120),Z5536,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u120 Z2076 120),Z6456,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z544,(R (R Z4836 u62 62) u126 126),Z544,Z544⟩,⟨Z1402,(R (R Z5841 u62 62) u126 126),Z1402,Z1402⟩,⟨(R u109 Z2321 109),(R Z6666 u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z905 u20 20),Z5095,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6154,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2577 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z287,Z4328,Z287,Z287⟩,⟨Z1134,(R (R (R Z5283 u62 62) u102 102) u126 126),Z1134,Z1134⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R (R Z6326 u16 16) u80 80) u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2916 u61 61),Z7644,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u65 Z434 65),Z4740,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1266 29),(R Z5599 u102 102),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2179,(R Z6498 u92 92),Z2179,Z2179⟩,Z3351⟩,⟨⟨Z563,(R Z4869 u102 102),Z563,Z563⟩,⟨(R u29 Z1468 29),Z5982,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2362 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4956,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1498 93),Z6036,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6933 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z165 u20 20),Z4007,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z969 84),Z5133,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1753,Z6202,Z1753,Z1753⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7421 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z333 103),Z4426,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1169,Z5454,Z1169,Z1169⟩,⟨(R u103 Z2009 103),Z6382,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u63 Z3016 63)⟩,⟨⟨Z495,Z4771,Z495,Z495⟩,⟨Z1330,(R (R Z5670 u62 62) u126 126),Z1330,Z1330⟩,⟨(R Z2238 u108 108),Z6558,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3454⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R Z718 u80 80),(R (R Z5000 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),(R Z6080 u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4065,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R Z5176 u62 62) u126 126),(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨Z1800,Z6256,Z1800,Z1800⟩,⟨(R u120 Z2773 120),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z359,(R (R Z4546 u62 62) u126 126),Z359,Z359⟩,⟨Z1204,Z5511,Z1204,Z1204⟩,⟨Z2041,(R Z6426 u116 116),Z2041,Z2041⟩,(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124)⟩,⟨⟨Z511,Z4808,Z511,Z511⟩,⟨Z1363,(R (R Z5736 u62 62) u126 126),Z1363,Z1363⟩,⟨(R u45 Z2301 45),(R Z6608 u116 116),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z830,Z5058,Z830,Z830⟩,⟨(R Z1604 u127 127),Z6122,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2531 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z261,Z4202,Z261,Z261⟩,⟨Z1102,(R Z5238 u102 102),Z1102,Z1102⟩,⟨Z1831,(R (R Z6304 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u120 Z2875 120),(R (R Z7465 u16 16) u80 80),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z386,(R (R Z4687 u62 62) u126 126),Z386,Z386⟩,⟨(R u120 (R u84 Z1240 84) 120),(R (R Z5549 u62 62) u126 126),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u109 Z2110 109),Z6464,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3318⟩,⟨⟨Z548,Z4842,Z548,Z548⟩,⟨(R Z1407 u92 92),Z5956,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2325 109),Z6692,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3564⟩⟩,⟨⟨⟨Z113,Z3882,Z113,Z113⟩,⟨(R u84 Z921 84),Z5104,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6162,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4336 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1143,Z5419,Z1143,Z1143⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z6334 u16 16) u80 80),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u113 Z2933 113),(R Z7742 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z455,Z4745,Z455,Z455⟩,⟨(R u93 Z1287 93),(R Z5608 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2184 u108 108),(R (R Z6512 u92 92) u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3359⟩,⟨⟨Z568,(R (R Z4887 u62 62) u126 126),Z568,Z568⟩,⟨(R u29 Z1477 29),Z5992,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6789 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4964 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1503 29),Z6046,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6937 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4016 u102 102),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z979,Z5142,Z979,Z979⟩,⟨(R Z1760 u102 102),Z6218,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2708 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z340,(R (R Z4464 u62 62) u126 126),Z340,Z340⟩,⟨Z1181,Z5459,Z1181,Z1181⟩,⟨(R u103 Z2016 103),Z6394,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 Z3028 124)⟩,⟨⟨Z499,(R Z4775 u102 102),Z499,Z499⟩,⟨Z1350,(R (R Z5691 u62 62) u126 126),Z1350,Z1350⟩,⟨(R u44 Z2243 44),Z6568,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z722,Z5006,Z722,Z722⟩,⟨(R u29 Z1564 29),Z6096,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4115 u62 62) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1065,Z5209,Z1065,Z1065⟩,⟨Z1818,(R Z6270 u116 116),Z1818,Z1818⟩,⟨(R u63 Z2805 63),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z366,Z4564,Z366,Z366⟩,⟨(R u84 Z1228 84),Z5522,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2061 103),Z6434,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u63 Z3219 63)⟩,⟨⟨Z522,(R Z4817 u102 102),Z522,Z522⟩,⟨Z1370,(R (R (R Z5759 u62 62) u102 102) u126 126),Z1370,Z1370⟩,⟨(R u109 Z2313 109),Z6616,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5066,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1627 u16 16),Z6134,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2554 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,Z4230,Z267,Z267⟩,⟨Z1113,Z5258,Z1113,Z1113⟩,⟨(R u44 Z1835 44),(R (R Z6310 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2882 120),(R (R (R Z7476 u16 16) u80 80) u116 116),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4703 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1244 84),Z5566,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 Z2122 109),Z6476,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3323⟩,⟨⟨Z555,(R Z4850 u102 102),Z555,Z555⟩,⟨(R Z1411 u92 92),Z5964,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2330 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z925 84),Z5109,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6176 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,(R (R Z4364 u62 62) u126 126),Z300,Z300⟩,⟨Z1147,(R (R Z5429 u62 62) u126 126),Z1147,Z1147⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6341 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2946⟩,⟨⟨Z466,Z4754,Z466,Z466⟩,⟨Z1304,(R Z5618 u102 102),Z1304,Z1304⟩,⟨Z2189,(R Z6524 u92 92),Z2189,Z2189⟩,Z3385⟩,⟨⟨(R u44 Z575 44),Z4907,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1486 93),Z6000,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6829 u92 92),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4974,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),(R Z6057 u92 92),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z178,Z4028,Z178,Z178⟩,⟨(R u84 Z1018 84),Z5150,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1765,(R (R Z6236 u16 16) u80 80),Z1765,Z1765⟩,⟨Z2734,(R (R Z7430 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4507 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1193,(R Z5474 u102 102),Z1193,Z1193⟩,⟨(R u103 Z2023 103),Z6404,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u124 Z3035 124)⟩,⟨⟨Z503,Z4799,Z503,Z503⟩,⟨(R Z1354 u92 92),Z5710,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2249 44),(R Z6580 u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z747 u16 16),Z5014,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6108,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2523 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4132,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R Z5213 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,Z6284,Z1822,Z1822⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z7453 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4584 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u84 Z1232 84),(R (R Z5530 u62 62) u126 126),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2065 103),Z6442,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3264⟩,⟨⟨Z539,(R (R Z4824 u62 62) u126 126),Z539,Z539⟩,⟨Z1381,(R Z5797 u102 102),Z1381,Z1381⟩,⟨(R u109 Z2317 109),(R Z6658 u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3855,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5090,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1631 u16 16),(R Z6146 u116 116),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2558 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z4314,Z276,Z276⟩,⟨Z1118,(R Z5268 u102 102),Z1118,Z1118⟩,⟨Z1845,(R (R Z6316 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u120 (R Z2889 u116 116) 120),(R (R Z7482 u16 16) u80 80),(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4736,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1254,(R (R Z5579 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u44 Z2151 44),Z6486,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3335⟩,⟨⟨Z559,(R (R Z4857 u62 62) u126 126),Z559,Z559⟩,⟨Z1419,Z5974,Z1419,Z1419⟩,⟨(R u45 Z2336 45),Z6770,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,Z5117,Z934,Z934⟩,⟨Z1712,Z6184,Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,Z4382,Z308,Z308⟩,⟨Z1154,Z5438,Z1154,Z1154⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,(R u124 Z2986 124)⟩,⟨⟨Z476,Z4758,Z476,Z476⟩,⟨Z1315,(R (R Z5641 u62 62) u126 126),Z1315,Z1315⟩,⟨(R u44 Z2199 44),Z6538,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3395⟩,⟨⟨(R u44 Z585 44),Z4922,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1490 93),Z6012,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6840,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32070 ok32070)
