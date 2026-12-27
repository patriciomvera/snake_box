import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 7046766631) (lf 9298122870339612098590) (lf 7046766631) (lf 7046766631)) (node (lf 59928820162573) (lf 123158993305676) (lf 59928820162573) (lf 59928820162573)) (lf 139104127590573)) (node (node (lf 11342585993) (lf 1008911880586788928) (lf 11342585993) (lf 11342585993)) (node (lf 8781505959233624260750) (lf 9150368781461153497132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 134149814779916) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 1225023080250851340) (lf 6641611572038928285712) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1564861) (lf 105564793733166) (lf 1564861) (lf 1564861)) (node (lf 1024093) (lf 130853024677926) (lf 1024093) (lf 1024093)) (lf 17114603713)) (node (node (lf 1302559) (lf 92369580261406) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 8265060179407863906358) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477) (lf 3391803))) (node (node (node (lf 2483101701) (lf 918841536031588368) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 8264916056523206393896) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 139652204838996) (lf 130306960629957) (lf 130306960629957)) (lf 140203773452463)) (node (node (lf 1140957195) (lf 1008923970718318627) (lf 1140957195) (lf 1140957195)) (node (lf 7852171285) (lf 8264961094718503436332) (lf 7852171285) (lf 7852171285)) (node (lf 134704470204565) (lf 9002947934765865107470) (lf 134704470204565) (lf 134704470204565)) (lf 136905775308983)) (node (node (lf 14161436819) (lf 9297969740255699828752) (lf 14161436819) (lf 14161436819)) (node (lf 1024061) (lf 136351119769646) (lf 1024061) (lf 1024061)) (node (lf 1040479) (lf 127556503011396) (lf 1040479) (lf 1040479)) (lf 3293443)) (node (node (lf 123158188507280) (lf 6715398556030482104350) (lf 123158188507280) (lf 123158188507280)) (node (lf 98531217821732469624815622) (lf 136351656640566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986798631) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 1144021518340046878) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532865973856010252) (lf 9150395800859894513704) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7449665551) (lf 139654889193596) (lf 7449665551) (lf 7449665551)) (lf 1108019665060905138)) (node (node (lf 112711552835717) (lf 6198817656675055681552) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691307031) (lf 112161729380396) (lf 3691307031) (lf 3691307031)) (node (lf 135804116164759) (lf 134150351650836) (lf 135804116164759) (lf 135804116164759)) (lf 8121147497)) (node (node (lf 954862087049461892) (lf 9150449830861283524624) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228243487) (lf 105565196386356) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 130857722298476) (lf 15101321425) (lf 15101321425)) (lf 3162391)) (node (node (lf 99517145063557) (lf 7084369466302363254814) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874309) (lf 8265096213702441074752) (lf 57729796874309) (lf 57729796874309)) (lf 108807751456828358694338600) (lf 3359067))) (node (node (node (lf 13355835527) (lf 11677491246) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 9371900844932887904296) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 123709085556937) (lf 78074720927756) (lf 123709085556937) (lf 123709085556937)) (lf 139104933028069)) (node (node (lf 96216999387275) (lf 7527028265980833103888) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653868811560468630) (lf 9298276000423524368428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1343524) (lf 1810643) (lf 1810643)) (lf 1139544861982818492)) (node (node (lf 14429905047) (lf 9150593946049359642640) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 9150593965840568942644) (lf 1581247) (lf 1581247)) (lf 1892515) (lf 3309861)) (node (node (lf 127005338443943) (lf 109961766567966) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560226109437932765320) (lf 9298276011418640646208) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040960235) (lf 3211625)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 9298167906335885885470) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 136353133035596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1135037413930598572)) (node (node (lf 1138699) (lf 12885450816) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 7379508371979579588652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158341) (lf 9076473702282449567758) (lf 64327135158341) (lf 64327135158341)) (lf 69826975260759)) (node (node (lf 14026940559) (lf 7895990169053459496976) (lf 14026940559) (lf 14026940559)) (node (lf 1564843) (lf 8265060175009817395246) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 134153707094086) (lf 14832804045) (lf 14832804045)) (lf 16711950529)) (node (node (lf 1288081174635470862) (lf 6641602572536254922782) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 117111478853765) (lf 8265096208204882935862) (lf 117111478853765) (lf 117111478853765)) (lf 15906676901) (lf 3375425))) (node (node (node (lf 4630683653) (lf 9664225296) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 6641611585233067819048) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 9298167937122211463254) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139654017630382)) (node (node (lf 3020038157) (lf 15033720928) (lf 3020038157) (lf 3020038157)) (node (lf 134702322573461) (lf 9371765739143089799212) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098995421161226388) (lf 130851414065166) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204310323415)) (node (node (lf 5704425491) (lf 7527091316375616405520) (lf 5704425491) (lf 5704425491)) (node (lf 12685058221) (lf 9372062977818008420398) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 114362497499206) (lf 17114603743) (lf 17114603743)) (lf 3514795)) (node (node (lf 417827) (lf 9150368773764572102686) (lf 417827) (lf 417827)) (node (lf 1035945575462789314) (lf 9372080996614564446262) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15638257863) (lf 3457357))) (node (node (node (lf 2617319431) (lf 1144021519011135528) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 105564391079976) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 90169080578056) (lf 1712209) (lf 1712209)) (lf 68727597867093)) (node (node (lf 918828891648401540) (lf 6715326490739862650896) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424633258007) (lf 9371900847131911159852) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 114359276273686) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16712130793)) (node (node (lf 47832446984211) (lf 109960827043856) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953575599) (lf 9150485879449511854132) (lf 12953575599) (lf 12953575599)) (lf 1843421) (lf 3375389)) (node (node (lf 125906229502117) (lf 100066161770526) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 9371900858127027437632) (lf 114912455614661) (lf 114912455614661)) (lf 136904835899593) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 1008913530995081268) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 9371954888128416448552) (lf 96218744414351) (lf 96218744414351)) (node (lf 1008921229187940496) (lf 7674593209172499939340) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 136905641205941)) (node (node (lf 6420178585566483398790) (lf 9150341744470226436112) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120705079) (lf 98967723868206) (lf 8120705079) (lf 8120705079)) (node (lf 1728715) (lf 127554355527716) (lf 1728715) (lf 1728715)) (lf 1720444884026638398)) (node (node (lf 100615985488007) (lf 139647641436176) (lf 100615985488007) (lf 100615985488007)) (node (lf 680003) (lf 139650057355316) (lf 680003) (lf 680003)) (lf 8929278100447367282850) (lf 3309867)) (node (node (lf 127005875364007) (lf 7896125284738862252062) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 9371864833728054919240) (lf 1663051) (lf 1663051)) (lf 16040943787) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 139648580960286) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871749) (lf 9372081008709192351820) (lf 130305886871749) (lf 130305886871749)) (lf 1957999)) (node (node (lf 9597722763) (lf 1135017070347386952) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 98967589650476) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 9076545759876487626766) (lf 64327135043605) (lf 64327135043605)) (lf 140204444672243)) (node (node (lf 14026940553) (lf 6715425569931664982032) (lf 14026940553) (lf 14026940553)) (node (lf 4362575917) (lf 8265105211006091182126) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 135253889826896) (lf 1826911) (lf 1826911)) (lf 139654889996480)) (node (node (lf 1302673) (lf 7527046288075924013086) (lf 1302673) (lf 1302673)) (node (lf 7822338331541218279556) (lf 9371900852629469298742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9003074085041038983332) (lf 3522881))) (node (node (node (lf 11074084997) (lf 1134986279256612880) (lf 11074084997) (lf 11074084997)) (node (lf 15771984011) (lf 7822203205952626606120) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898083468) (lf 139652339056726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986896947)) (node (node (lf 5167489029) (lf 1135030264486920288) (lf 5167489029) (lf 5167489029)) (node (lf 846776247694688404) (lf 8265006130714777223212) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 47834326425623) (lf 91269397528596) (lf 47834326425623) (lf 47834326425623)) (lf 9372063017957968363734)) (node (node (lf 10182981059645083369476) (lf 9150404794865009737744) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564735) (lf 7527091336166825705524) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 127557308317776) (lf 17114587295) (lf 17114587295)) (lf 3358987)) (node (node (lf 1466531) (lf 7527082316872943042590) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 9150485886046581620800) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911015) (lf 3244369))) (node (node (node (lf 4764917767) (lf 1008900885470511148) (lf 4764917767) (lf 4764917767)) (node (lf 1062944631225090188) (lf 9298059825442386935848) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223433) (lf 127552476479496) (lf 6510223433) (lf 6510223433)) (lf 68727329169461)) (node (node (lf 25840603766799) (lf 86871082516496) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418967) (lf 9371909854331165917228) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553853078) (lf 108861718052886) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1711436585663037500)) (node (node (lf 10671546515) (lf 9298077826646756917264) (lf 10671546515) (lf 10671546515)) (node (lf 12819292319) (lf 9298077846437966217268) (lf 12819292319) (lf 12819292319)) (lf 1892581) (lf 3522845)) (node (node (lf 8412526040113556504708) (lf 7527136360068471586846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 9371909865326282195008) (lf 114912455614601) (lf 114912455614601)) (lf 1117020816129425608) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 1135014320561684532) (lf 40134926016521) (lf 40134926016521)) (node (lf 131404458746023) (lf 9298275998224501112872) (lf 131404458746023) (lf 131404458746023)) (node (lf 1008921229187940496) (lf 127552744914956) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 139104664330421)) (node (node (lf 783713206245908614) (lf 6715389541134645952528) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8120606761) (lf 7896026214343152943150) (lf 8120606761) (lf 8120606761)) (node (lf 6510321741) (lf 127554489745446) (lf 6510321741) (lf 6510321741)) (lf 17114718431)) (node (node (lf 1237141) (lf 6420223629252828135454) (lf 1237141) (lf 1237141)) (node (lf 1728707) (lf 7527136373262611120182) (lf 1728707) (lf 1728707)) (lf 7852630117) (lf 3457325)) (node (node (lf 8486285992611741450374) (lf 9298077834343338311710) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 8265096220299510841420) (lf 13758980235) (lf 13758980235)) (lf 68726792429613) (lf 3195253)))) (node (node (node (node (lf 1597575) (lf 878288798419763216) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 6715389554328785485864) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724033677) (lf 9298167936022699835476) (lf 114912724033677) (lf 114912724033677)) (lf 8523735143)) (node (node (lf 13624270987) (lf 1144026468625399884) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 7379517379178834346028) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 135249460641806) (lf 134704470319301) (lf 134704470319301)) (lf 140204444672215)) (node (node (lf 12013707411) (lf 7822230214356251344912) (lf 12013707411) (lf 12013707411)) (node (lf 499765) (lf 123156980039726) (lf 499765) (lf 499765)) (node (lf 6510338079) (lf 1998964) (lf 6510338079) (lf 6510338079)) (lf 3187075)) (node (node (lf 1581201) (lf 94568603549726) (lf 1581201) (lf 1581201)) (node (lf 1630279) (lf 123157516910646) (lf 1630279) (lf 1630279)) (lf 7986864231) (lf 3227973))) (node (node (node (lf 13221601413) (lf 1008913529518686238) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 9297942731852075089960) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747471) (lf 9372063005305799114848) (lf 7449747471) (lf 7449747471)) (lf 16443662515)) (node (node (lf 112711552835723) (lf 17046683715) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 9371810775139363586092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617996332616565440534) (lf 114359142055956) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 9372063017957162926262)) (node (node (lf 12147925125) (lf 7527136352371890192400) (lf 12147925125) (lf 12147925125)) (node (lf 8523358271) (lf 7379562419573154644020) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818524) (lf 135253889826896) (lf 193520556818524) (lf 193520556818524)) (lf 3522833)) (node (node (lf 88255274414894044026257412) (lf 98966650126366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 112163071557696) (lf 40136939708425) (lf 40136939708425)) (lf 9076870068535266164902) (lf 3424597))) (node (node (node (lf 11208302727) (lf 1144021519279570988) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 9371864816135868874792) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 114358336749576) (lf 44535388905489) (lf 44535388905489)) (lf 136905641320629)) (node (node (lf 2080497675) (lf 6420223621556246741008) (lf 2080497675) (lf 2080497675)) (node (lf 1107989974220161190) (lf 9371954890327439704108) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 130851950936086) (lf 761931) (lf 761931)) (lf 16980549869)) (node (node (lf 12282224791) (lf 9298113855443775946768) (lf 12282224791) (lf 12282224791)) (node (lf 17114325151) (lf 117659824472116) (lf 17114325151) (lf 17114325151)) (lf 1876131) (lf 3473695)) (node (node (lf 88859811120682653817520134) (lf 9150449838557864919070) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 9371954901322555981888) (lf 128106595131529) (lf 128106595131529)) (lf 1117020815994978472) (lf 3228003))) (node (node (node (lf 9731907717) (lf 1135014320695902262) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664260774) (lf 7822203208151649861676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 9002947933666353479692) (lf 14430150867) (lf 14430150867)) (lf 9298276040563618382004)) (node (node (lf 44531361898505) (lf 94567664025616) (lf 44531361898505) (lf 44531361898505)) (node (lf 516157) (lf 9297978763947629002798) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 108862791794726) (lf 8389369941) (lf 8389369941)) (lf 17114833121)) (node (node (lf 156134677839884) (lf 7379454321087469649950) (lf 156134677839884) (lf 156134677839884)) (node (lf 46734412128261) (lf 9150449851752004452406) (lf 46734412128261) (lf 46734412128261)) (lf 7852564517) (lf 3277107)) (node (node (lf 2751782949) (lf 9150539910550412492830) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 9371900864724097204300) (lf 42336231399437) (lf 42336231399437)) (lf 139104127639757) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 9371909846634584522782) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 9150593979034708475980) (lf 59928551661581) (lf 59928551661581)) (lf 130307497500845)) (node (node (lf 13490069641) (lf 1008911876090257472) (lf 13490069641) (lf 13490069641)) (node (lf 1466419) (lf 9297942734051098345516) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 81373390077966) (lf 16309182611) (lf 16309182611)) (lf 69827109511255)) (node (node (lf 1225023080250851336) (lf 6715398548333900709904) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1548467) (lf 9150449847353957941294) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 1605700) (lf 15101305045) (lf 15101305045)) (lf 16980582625)) (node (node (lf 1288063580368977934) (lf 9150341752166807830558) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 125907840344261) (lf 112162400469046) (lf 125907840344261) (lf 125907840344261)) (lf 15638241445) (lf 3473723))) (node (node (node (lf 1409392645) (lf 954870333050617872) (lf 1409392645) (lf 1409392645)) (node (lf 3154485291) (lf 9150359772062875484200) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 9372081013107238862932) (lf 121509793800333) (lf 121509793800333)) (lf 139654017663206)) (node (node (lf 3020005387) (lf 14362894422) (lf 3020005387) (lf 3020005387)) (node (lf 64324987297813) (lf 100067101294636) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 9076734911060837531662) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310421719)) (node (node (lf 945853788350218387) (lf 9371756716550672252944) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953559221) (lf 138550143057966) (lf 12953559221) (lf 12953559221)) (node (lf 778271) (lf 129755526299716) (lf 778271) (lf 778271)) (lf 3416479)) (node (node (lf 303139) (lf 7822203200455068467230) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 138550679928886) (lf 127008023060679) (lf 127008023060679)) (lf 6912794663) (lf 3342663))) (node (node (node (lf 1105927) (lf 11275624488) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 8264961092519480180776) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322848423588385046542) (lf 76974940848136) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 2007157)) (node (node (lf 774698310208405636) (lf 6346391609265000529936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7986405415) (lf 9371864818334892130348) (lf 7986405415) (lf 7986405415)) (node (lf 135804653068487) (lf 90170020102166) (lf 135804653068487) (lf 135804653068487)) (lf 8121131113)) (node (node (lf 1237015) (lf 9298023783451228373008) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 9150449850652492824628) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 135256305746036) (lf 15101321425) (lf 15101321425)) (lf 3211543)) (node (node (lf 125906229469349) (lf 7527091324072197799966) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120437257) (lf 116561118134336) (lf 44535120437257) (lf 44535120437257)) (lf 136904835915977) (lf 3391835))) (node (node (node (lf 11208417415) (lf 13087653934) (lf 11208417415) (lf 11208417415)) (node (lf 11142328842320922066958) (lf 8265105207707556298792) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724066449) (lf 7674512144379207122956) (lf 114912724066449) (lf 114912724066449)) (lf 139104933028053)) (node (node (lf 96216999387271) (lf 7822176171160722800656) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362526773) (lf 9372062976718496792620) (lf 4362526773) (lf 4362526773)) (node (lf 1810635) (lf 127554355527716) (lf 1810635) (lf 1810635)) (lf 2089087)) (node (node (lf 100615985488019) (lf 9298167898639304491024) (lf 100615985488019) (lf 100615985488019)) (node (lf 565315) (lf 9371954894725486215220) (lf 565315) (lf 565315)) (lf 1990891) (lf 3162407)) (node (node (lf 100616656707719) (lf 9150485867354883948574) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044945627757707400) (lf 9372062987713613070400) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906726091) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 7046766601) (lf 9371954882630858309662) (lf 7046766601) (lf 7046766601)) (node (lf 114912724082885) (lf 138552156323916) (lf 114912724082885) (lf 114912724082885)) (lf 1067481769849749676)) (node (node (lf 1006739467) (lf 13087801408) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 7527082324569524437036) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 91268994875406) (lf 46734814781461) (lf 46734814781461)) (lf 69826975162455)) (node (node (lf 9731940489) (lf 95667175669776) (lf 9731940489) (lf 9731940489)) (node (lf 1466539) (lf 112161863598126) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 1704016) (lf 16980353237) (lf 16980353237)) (lf 139654890193120)) (node (node (lf 10671546511) (lf 6715389548831227346974) (lf 10671546511) (lf 10671546511)) (node (lf 125908377247941) (lf 116560447045686) (lf 125908377247941) (lf 125908377247941)) (lf 16443547845) (lf 3408193))) (node (node (node (lf 4630814725) (lf 13087408144) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 6715398561528040243240) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 9371954913417183887446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1990771)) (node (node (lf 5167521805) (lf 15033172035) (lf 5167521805) (lf 5167521805)) (node (lf 103915996881045) (lf 7527136367765052981292) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 134149948997646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310323383)) (node (node (lf 3556941829) (lf 7822239221555506102288) (lf 3556941829) (lf 3556941829)) (node (lf 16980091061) (lf 9372080992216517935150) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 127556637229126) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 1351843) (lf 9371729702649489375262) (lf 1351843) (lf 1351843)) (node (lf 963880284776317062) (lf 7527172407557188288576) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638257831) (lf 3539277))) (node (node (node (lf 4764803079) (lf 810742494416699427) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 9150449844055423057960) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 91268592222216) (lf 5436448841) (lf 5436448841)) (lf 68727597867061)) (node (node (lf 1171471) (lf 7084261372214724771856) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 8265105209906579554348) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 1228822) (lf 999917328870719638) (lf 999917328870719638)) (lf 16712114409)) (node (node (lf 30238650327047) (lf 7822338300747308433424) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953575583) (lf 8265060178308352278580) (lf 12953575583) (lf 12953575583)) (lf 1843409) (lf 3391773)) (node (node (lf 8412526040113757855906) (lf 9150404802561591132190) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595147973) (lf 8265105220901695832128) (lf 128106595147973) (lf 128106595147973)) (lf 136904835899561) (lf 3408225))) (node (node (node (lf 1122313) (lf 12080021539) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 136350717116456) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912656949392) (lf 91268860657676) (lf 114912656949392) (lf 114912656949392)) (lf 136905641074869)) (node (node (lf 711647915559436422) (lf 9297915697060171284496) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8120623145) (lf 7084369475098456277038) (lf 8120623145) (lf 8120623145)) (node (lf 122060556353738) (lf 129753378816036) (lf 122060556353738) (lf 122060556353738)) (lf 17114783983)) (node (node (lf 118209782210711) (lf 9298275985030361579536) (lf 118209782210711) (lf 118209782210711)) (node (lf 1614019) (lf 9298276004821570879540) (lf 1614019) (lf 1614019)) (lf 7315726437) (lf 3326251)) (node (node (lf 127005338427527) (lf 8265060166213724373022) (lf 127005338427527) (lf 127005338427527)) (node (lf 630859) (lf 9298167929425630068808) (lf 630859) (lf 630859)) (lf 1071986469458493610) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 9298275992726942973982) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 8265105231896812109908) (lf 112713566560397) (lf 112713566560397)) (lf 8523735147)) (node (node (lf 11476770955) (lf 954875284275494988) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 9297969755648862617644) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509879364) (lf 114358739402766) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 136905775538391)) (node (node (lf 936828446616682632) (lf 7084360451406527102992) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 532541) (lf 117659421818926) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 1900648) (lf 6510338135) (lf 6510338135)) (lf 139654621561024)) (node (node (lf 1581215) (lf 7822194193255813709854) (lf 1581215) (lf 1581215)) (node (lf 8412634141899923931268) (lf 8265105215404137693238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449944167) (lf 3547567))) (node (node (node (lf 13221568645) (lf 878297595452440606) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 8264925063722461151272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747531) (lf 136354475212896) (lf 7449747531) (lf 7449747531)) (lf 13651122103080490516530)) (node (node (lf 5167751181) (lf 16643981379) (lf 5167751181) (lf 5167751181)) (node (lf 1098981675319574692) (lf 105564659515436) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426781003799) (lf 1212436) (lf 65426781003799) (lf 65426781003799)) (lf 9372063017957968363702)) (node (node (lf 12147925139) (lf 9297978747454954586128) (lf 12147925139) (lf 12147925139)) (node (lf 4362592311) (lf 8264961099116549947444) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 129756331606096) (lf 1843297) (lf 1843297)) (lf 3375377)) (node (node (lf 1351717) (lf 7822230222052832739358) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9298059838636526469184) (lf 1646665) (lf 1646665)) (lf 16577781959) (lf 3277139))) (node (node (node (lf 4765048839) (lf 1008913530458210348) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763674252) (lf 9371846801737359360040) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436416017) (lf 130851011411976) (lf 5436416017) (lf 5436416017)) (lf 112434676557187077582389300)) (node (node (lf 2080514063) (lf 9150296708473952649232) (lf 2080514063) (lf 2080514063)) (node (lf 135802505322663) (lf 123156845821996) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 114359276273686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1711436585662906428)) (node (node (lf 12282159251) (lf 9371864802941729341456) (lf 12282159251) (lf 12282159251)) (node (lf 17114325175) (lf 9371864822732938641460) (lf 17114325175) (lf 17114325175)) (lf 1925349) (lf 3359007)) (node (node (lf 1368103) (lf 7822284265248361283614) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 123158187999296) (lf 128106595147913) (lf 128106595147913)) (lf 1117020816129425576) (lf 3539297))) (node (node (node (lf 9740205152082650513412) (lf 1144021519816441908) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403384938639) (lf 9372062974519473537064) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 134149814779916) (lf 1728595) (lf 1728595)) (lf 134705544077493)) (node (node (lf 1187857) (lf 7084324422609508073488) (lf 1187857) (lf 1187857)) (node (lf 8120705065) (lf 8264961095818015064110) (lf 8120705065) (lf 8120705065)) (node (lf 8389402717) (lf 134151559610406) (lf 8389402717) (lf 8389402717)) (lf 17114718399)) (node (node (lf 1237129) (lf 6641584558137745408030) (lf 1237129) (lf 1237129)) (node (lf 1613893) (lf 7822284278442500816950) (lf 1613893) (lf 1613893)) (lf 7315693637) (lf 3359023)) (node (node (lf 8486322021408760414342) (lf 9371864810638310735902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 116561923440716) (lf 15772246155) (lf 15772246155)) (lf 68726792233005) (lf 3162487)))) (node (node (node (node (lf 1204363) (lf 774698303698001936) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 7084324435803647606824) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960662733) (lf 9371954912317672259668) (lf 130306960662733) (lf 130306960662733)) (lf 69826438291503)) (node (node (lf 13624500363) (lf 1008922877850550356) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 7527091331768779194412) (lf 64324987412501) (lf 64324987412501)) (node (lf 117112149942421) (lf 107761669537806) (lf 117112149942421) (lf 117112149942421)) (lf 140204444672183)) (node (node (lf 14161191059) (lf 8264952072126085890064) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 9150593962542034059310) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 2015350) (lf 778327) (lf 778327)) (lf 3195139)) (node (node (lf 1843345) (lf 9150359766565317345310) (lf 1843345) (lf 1843345)) (node (lf 5839069255) (lf 9150593966940080570422) (lf 5839069255) (lf 5839069255)) (lf 7449927751) (lf 3260741))) (node (node (node (lf 11074183301) (lf 10603487262) (lf 11074183301) (lf 11074183301)) (node (lf 11068316684945203691532) (lf 9371729708147047514152) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7449698375) (lf 9372081019704308629600) (lf 7449698375) (lf 7449698375)) (lf 16577880275)) (node (node (lf 95117487743109) (lf 1135043458626453624) (lf 95117487743109) (lf 95117487743109)) (node (lf 1098981675319459988) (lf 9298059827641410191404) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12618104422856248672278) (lf 127553281785876) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9372058511608756486326)) (node (node (lf 14295408773) (lf 7822284257551779889168) (lf 14295408773) (lf 14295408773)) (node (lf 4228309039) (lf 7527136372163099492404) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 130857453863016) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178773)) (node (node (lf 99517413531813) (lf 9150395795362336374814) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874311) (lf 9150503900445091135552) (lf 57729796874311) (lf 57729796874311)) (lf 66527500509225) (lf 3539285))) (node (node (node (lf 13355786375) (lf 819750793317302307) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810447) (lf 8265096200508301541416) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395921) (lf 127552476479496) (lf 53331750395921) (lf 53331750395921)) (lf 139104664576213)) (node (node (lf 25840603750407) (lf 6641584550441164013584) (lf 25840603750407) (lf 25840603750407)) (node (lf 1107989974220161174) (lf 136350985551916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778323) (lf 134150485868566) (lf 778323) (lf 778323)) (lf 16980549853)) (node (node (lf 14429708439) (lf 9371900831738748370960) (lf 14429708439) (lf 14429708439)) (node (lf 9371810785588483047582) (lf 9298122882434240004148) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1925351) (lf 3490079)) (node (node (lf 88859811120685952352403462) (lf 9298023791147809767454) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035209) (lf 136352327729216) (lf 128107132035209) (lf 128107132035209)) (lf 7449976939) (lf 3260771))) (node (node (node (lf 11342520453) (lf 1144021519950659638) (lf 11342520453) (lf 11342520453)) (node (lf 1071952929991475342) (lf 7895990184446622285868) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 9076734909961325903884) (lf 16309199059) (lf 16309199059)) (lf 9150688575524852891828)) (node (node (lf 44531361882121) (lf 9150359758868735950864) (lf 44531361882121) (lf 44531361882121)) (node (lf 499755) (lf 9371765740242601426990) (lf 499755) (lf 499755)) (node (lf 761941) (lf 114360350015526) (lf 761941) (lf 761941)) (lf 17114833089)) (node (node (lf 156136825323532) (lf 7527028273677414498334) (lf 156136825323532) (lf 156136825323532)) (node (lf 97926681079912863791333380) (lf 9371810780636921724982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6778560549) (lf 3178809)) (node (node (lf 22542605918217) (lf 9298113863140357341214) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 8265105227498765598796) (lf 59928551710733) (lf 59928551710733)) (lf 139104127639725) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 2751766537) (lf 123155906297886) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114947140) (lf 9298167931624653324364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127393965)) (node (node (lf 13490266249) (lf 1008913531800387648) (lf 13490266249) (lf 13490266249)) (node (lf 3691405331) (lf 9371729710346070769708) (lf 3691405331) (lf 3691405331)) (node (lf 8929188018558074372242) (lf 6124994650483552600078) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 69827109511223)) (node (node (lf 1225023080250834952) (lf 7084333429808762830864) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1548459) (lf 9371810776238875213870) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 114362497499206) (lf 15101305037) (lf 15101305037)) (lf 16980582593)) (node (node (lf 1288081172555022350) (lf 9297915704756752678942) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 112713432342661) (lf 9150503894947532996662) (lf 112713432342661) (lf 112713432342661)) (lf 16443613413) (lf 3522875))) (node (node (node (lf 2483134469) (lf 1008913528579162128) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 9297933724652820332584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 123159664394326) (lf 130305886822541) (lf 130305886822541)) (lf 131407344877742)) (node (node (lf 5167489035) (lf 1144031966183538774) (lf 5167489035) (lf 5167489035)) (node (lf 99517816152213) (lf 9150404810258172526636) (lf 99517816152213) (lf 99517816152213)) (node (lf 990909030104334484) (lf 127552879132686) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204310421687)) (node (node (lf 1220629) (lf 7084369458605781860368) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 139649654702126) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 130855037943876) (lf 8523603999) (lf 8523603999)) (lf 3449251)) (node (node (lf 319523) (lf 8264925058224903012382) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 139650191573046) (lf 118210990497927) (lf 118210990497927)) (lf 16040927463) (lf 3375437))) (node (node (node (lf 1006706695) (lf 11274838056) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 100066832859176) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879407054862) (lf 7674476113383164837896) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 68727329415253)) (node (node (lf 918813498284261508) (lf 6420178585559972954128) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7986405399) (lf 8265096202707324796972) (lf 7986405399) (lf 7986405399)) (node (lf 122609976533143) (lf 91269531746326) (lf 122609976533143) (lf 122609976533143)) (lf 16712130805)) (node (node (lf 30238650327059) (lf 9371810759746200797200) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523341855) (lf 9298023803242437673012) (lf 8523341855) (lf 8523341855)) (lf 1843423) (lf 3277079)) (node (node (lf 125905424130181) (lf 7822239229252087496734) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259970569) (lf 9150539929242110165056) (lf 57729259970569) (lf 57729259970569)) (lf 136904835915945) (lf 3539291))) (node (node (node (lf 13355901063) (lf 1144021519413788718) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 123156577386536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709085524113) (lf 81373255860236) (lf 123709085524113) (lf 123709085524113)) (lf 139104933028021)) (node (node (lf 96217938911371) (lf 8264898028930557345808) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120623157) (lf 9372080991117006307372) (lf 8120623157) (lf 8120623157)) (node (lf 1827027) (lf 108862657576996) (lf 1827027) (lf 1827027)) (lf 1720444884563640382)) (node (node (lf 118208171532435) (lf 136349106503696) (lf 118208171532435) (lf 118208171532435)) (node (lf 581699) (lf 136351522422836) (lf 581699) (lf 581699)) (lf 1925315) (lf 3260711)) (node (node (lf 127005875314855) (lf 9298059819944828796958) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044949476249747592) (lf 9372081002112122585152) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15906726059) (lf 3178861)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 136350046027806) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323595) (lf 139651667968076) (lf 130306155323595) (lf 130306155323595)) (lf 1135037413930401964)) (node (node (lf 2885787659) (lf 1135012667535679552) (lf 2885787659) (lf 2885787659)) (node (lf 12148170899) (lf 7896017206044386557996) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158293) (lf 7674593210272011567118) (lf 64327135158293) (lf 64327135158293)) (lf 69826975031351)) (node (node (lf 114908697043081) (lf 9150368766067990708240) (lf 114908697043081) (lf 114908697043081)) (node (lf 104466222563498) (lf 9150503890549486485550) (lf 104466222563498) (lf 104466222563498)) (node (lf 16980353229) (lf 127557308317776) (lf 16980353229) (lf 16980353229)) (lf 139654890193088)) (node (node (lf 12819095695) (lf 7084324430306089467934) (lf 12819095695) (lf 12819095695)) (node (lf 117111747289221) (lf 9150539923744552026166) (lf 117111747289221) (lf 117111747289221)) (lf 16443547813) (lf 3473729))) (node (node (node (lf 9463472261) (lf 1116999919636250640) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 7084333443002902364200) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 136353804124246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986913395)) (node (node (lf 42334217707533) (lf 15033983072) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859460773) (lf 7822284272944942678060) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653250196) (lf 135249460641806) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140204310192311)) (node (node (lf 5704425477) (lf 8264961079325340647440) (lf 5704425477) (lf 5704425477)) (node (lf 16980091053) (lf 7084369478396991160372) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 130855172161606) (lf 17114587351) (lf 17114587351)) (lf 3383707)) (node (node (lf 1368227) (lf 6715425577628246376478) (lf 1368227) (lf 1368227)) (node (lf 1035937878814244998) (lf 8265042170506912530496) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577847527) (lf 3359055))) (node (node (node (lf 1543626759) (lf 878300894926897196) (lf 1543626759) (lf 1543626759)) (node (lf 846771849111306380) (lf 9371810772940340330536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223437) (lf 114358336749576) (lf 6510223437) (lf 6510223437)) (lf 66528305913909)) (node (node (lf 17043571204107) (lf 7526983229984559317008) (lf 17043571204107) (lf 17043571204107)) (node (lf 100617327796375) (lf 117659287601196) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 135249997512726) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905708437736)) (node (node (lf 47832447049751) (lf 112159850332176) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114341567) (lf 112162266251316) (lf 17114341567) (lf 17114341567)) (lf 843811) (lf 3473693)) (node (node (lf 8412490009117514285188) (lf 9297978755151535980574) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 110514274869385) (lf 117660629778496) (lf 110514274869385) (lf 110514274869385)) (lf 128108474212521) (lf 3473761))) (node (node (node (lf 22541129293831) (lf 12080144436) (lf 22541129293831) (lf 22541129293831)) (node (lf 131403384971407) (lf 138549740404776) (lf 131403384971407) (lf 131403384971407)) (node (lf 123159329734800) (lf 114358605185036) (lf 123159329734800) (lf 123159329734800)) (lf 139104664461525)) (node (node (lf 783705509597364358) (lf 9371702673355143708688) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362510377) (lf 7527091332868290822190) (lf 4362510377) (lf 4362510377)) (node (lf 1810525) (lf 114360350015526) (lf 1810525) (lf 1810525)) (lf 17114783967)) (node (node (lf 118209782145159) (lf 9372062961325334003728) (lf 118209782145159) (lf 118209782145159)) (node (lf 1630403) (lf 9372080995515052818484) (lf 1630403) (lf 1630403)) (lf 7047258181) (lf 3375405)) (node (node (lf 6715398561535624495238) (lf 112160789856286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 876619) (lf 9371954905720602493000) (lf 876619) (lf 876619)) (lf 1941613) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 92919873962120) (lf 9372080983420424912926) (lf 92919873962120) (lf 92919873962120)) (node (lf 130305886871693) (lf 123159530176596) (lf 130305886871693) (lf 130305886871693)) (lf 69826438324271)) (node (node (lf 13624254603) (lf 13691805772) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 9371756731943835041836) (lf 16308920467) (lf 16308920467)) (node (lf 12544200348022960848916) (lf 1163278) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 136905775538359)) (node (node (lf 1543675923) (lf 7379508356586416799760) (lf 1543675923) (lf 1543675923)) (node (lf 8389140541) (lf 9150548926545760272430) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 1933420) (lf 794719) (lf 794719)) (lf 138555109933248)) (node (node (lf 1843359) (lf 7895981169550786134046) (lf 1843359) (lf 1843359)) (node (lf 8412670170696942895236) (lf 117659958689846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047274567) (lf 3178821))) (node (node (node (lf 10000375941) (lf 900827138461597726) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 95668786282536) (lf 1417261) (lf 1417261)) (node (lf 7449747527) (lf 138553498501216) (lf 7449747527) (lf 7449747527)) (lf 16577896691)) (node (node (lf 95117487743115) (lf 16644595832) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098981675319574676) (lf 9150449846254446313516) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426780905495) (lf 134150351650836) (lf 65426780905495) (lf 65426780905495)) (lf 9372063017957968232630)) (node (node (lf 14295408787) (lf 9371765723749927010320) (lf 14295408787) (lf 14295408787)) (node (lf 4362592303) (lf 100067638165556) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 130855843250256) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408145)) (node (node (lf 88255274378863047984037892) (lf 7896017198347805163550) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 9371846814931498893376) (lf 44535120453701) (lf 44535120453701)) (lf 16577781927) (lf 3375445))) (node (node (node (lf 9597689991) (lf 13087637548) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 8265060171711282511912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223377) (lf 107761266884616) (lf 6510223377) (lf 6510223377)) (lf 139104933028083)) (node (node (lf 3154255887) (lf 9297870661063897497616) (lf 3154255887) (lf 3154255887)) (node (lf 135801968320663) (lf 9150593961442522431532) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 127553416003606) (lf 778333) (lf 778333)) (lf 1711436585126035516)) (node (node (lf 14429642899) (lf 116557896908816) (lf 14429642899) (lf 14429642899)) (node (lf 12819226783) (lf 116560312827956) (lf 12819226783) (lf 12819226783)) (lf 1990885) (lf 3408159)) (node (node (lf 30239724216359) (lf 8265006123018195828766) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 9150593972437638709312) (lf 128107132035269) (lf 128107132035269)) (lf 1049465172316979368) (lf 3162467))) (node (node (node (lf 11342520455) (lf 12215148598) (lf 11342520455) (lf 11342520455)) (node (lf 131404458745999) (lf 6715398563727063498796) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 107761535320076) (lf 5839167571) (lf 5839167571)) (lf 9298276040563618513108)) (node (node (lf 9346855575561) (lf 7379472327789397770256) (lf 9346855575561) (lf 9346855575561)) (node (lf 1405189058061565992) (lf 100067235512366) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 794717) (lf 135251071254566) (lf 794717) (lf 794717)) (lf 1148553160883421374)) (node (node (lf 1220745) (lf 6715371534432717832222) (lf 1220745) (lf 1220745)) (node (lf 46734412161093) (lf 8265006136212335362102) (lf 46734412161093) (lf 46734412161093)) (lf 7315693605) (lf 3457327)) (node (node (lf 8486322024707295297670) (lf 8265096195010743402526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 9150539935839179931724) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 13429788191944845590604) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 878297594512916496) (lf 1597579) (lf 1597579)) (node (lf 127554691580040) (lf 7379472340983537303592) (lf 127554691580040) (lf 127554691580040)) (node (lf 121510062301325) (lf 136353669906516) (lf 121510062301325) (lf 121510062301325)) (lf 8523735087)) (node (node (lf 909820592747806859) (lf 14228676692) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3557072917) (lf 7822239236948668891180) (lf 3557072917) (lf 3557072917)) (node (lf 134705007206597) (lf 108861181181966) (lf 134705007206597) (lf 134705007206597)) (lf 136905775440087)) (node (node (lf 12013723795) (lf 98965710602256) (lf 12013723795) (lf 12013723795)) (node (lf 499757) (lf 9298167915131978907694) (lf 499757) (lf 499757)) (node (lf 8523604055) (lf 108864805060676) (lf 8523604055) (lf 8523604055)) (lf 3219847)) (node (node (lf 1843393) (lf 9297933719155262193694) (lf 1843393) (lf 1843393)) (node (lf 6912925767) (lf 9298167919530025418806) (lf 6912925767) (lf 6912925767)) (lf 7449927719) (lf 3211591))) (node (node (node (lf 13221666949) (lf 10603749406) (lf 13221666949) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 6715425583125804515368) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5033746447) (lf 138555109113976) (lf 5033746447) (lf 5033746447)) (lf 16577880243)) (node (node (lf 112709673787525) (lf 1144050657881211000) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 129752305074196) (lf 135804116164807) (lf 135804116164807)) (lf 2039929)) (node (node (lf 14295670933) (lf 8265006115321614434320) (lf 14295670933) (lf 14295670933)) (node (lf 4228309023) (lf 7896071253637961613364) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818512) (lf 134155988795496) (lf 193520556818512) (lf 193520556818512)) (lf 3195157)) (node (node (lf 95119098552453) (lf 9297969747952281223198) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453641) (lf 9298077853035035983936) (lf 44535120453641) (lf 44535120453641)) (lf 13282196222757368004680) (lf 3359063))) (node (node (node (lf 10134610055) (lf 1008913530592428078) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 116559507521576) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 130851011411976) (lf 53331750363153) (lf 53331750363153)) (lf 139104664576181)) (node (node (lf 2080497671) (lf 6715371526736136437776) (lf 2080497671) (lf 2080497671)) (node (lf 1107986125593821334) (lf 138550008840236) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154291384394) (lf 91270471270436) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 16980549821)) (node (node (lf 12282159239) (lf 117657408552976) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 9371909858729212428340) (lf 1581121) (lf 1581121)) (lf 1990887) (lf 3178789)) (node (node (lf 100617059377319) (lf 9371810767442782191646) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044949476249747652) (lf 138551351017536) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7315742795) (lf 3309923))) (node (node (node (lf 13490004101) (lf 900827140743299136) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664260750) (lf 8264925065921484406828) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 127552744914956) (lf 14295916691) (lf 14295916691)) (lf 9298262528114529304756)) (node (node (lf 1224988445433233416) (lf 9297933711458680799248) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516139) (lf 7527136368864564609070) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 127554489745446) (lf 8389369933) (lf 8389369933)) (lf 17114800353)) (node (node (lf 156136825651220) (lf 7822176178857304195102) (lf 156136825651220) (lf 156136825651220)) (node (lf 97926681115941660810297348) (lf 9150485880549023481910) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906709733) (lf 3211577)) (node (node (lf 57727112241189) (lf 8265105202209998159902) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 117661435084876) (lf 59928820162629) (lf 59928820162629)) (lf 130307900154029) (lf 3219847))))) (node (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 9150593953745941037086) (lf 7046766629) (lf 7046766629)) (node (lf 100344237589254090412032012) (lf 9371954907919625748556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135037413930598604)) (node (node (lf 7379454313395251101828) (lf 12885426211) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7717969971) (lf 7084360466799689891884) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 82472901722126) (lf 1744981) (lf 1744981)) (lf 66528440148023)) (node (node (lf 9731956877) (lf 7527055287578597376016) (lf 9731956877) (lf 9731956877)) (node (lf 1564851) (lf 8265042160611307880494) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 1622086) (lf 16980386013) (lf 16980386013)) (lf 16980385985)) (node (node (lf 1288081174635470870) (lf 9371702681051725103134) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 125908377215173) (lf 9371864823832450269238) (lf 125908377215173) (lf 125908377215173)) (lf 15906676933) (lf 3350935))) (node (node (node (lf 2483200005) (lf 9663963152) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 9371720700947792756776) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 9150593984532266614870) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139654017663150)) (node (node (lf 1140957189) (lf 15033172003) (lf 1140957189) (lf 1140957189)) (node (lf 134702322573477) (lf 9297978762848117375020) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364884) (lf 129751902421006) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 135805995245751)) (node (node (lf 3556941843) (lf 7379517363785671557136) (lf 3556941843) (lf 3556941843)) (node (lf 16980123837) (lf 9298276001523035996206) (lf 16980123837) (lf 16980123837)) (node (lf 15101321431) (lf 135253084520516) (lf 15101321431) (lf 15101321431)) (lf 3482023)) (node (node (lf 352291) (lf 95668115193886) (lf 352291) (lf 352291)) (node (lf 127008023044231) (lf 9298276005921082507318) (lf 127008023044231) (lf 127008023044231)) (lf 16577798375) (lf 3391821))) (node (node (node (lf 1543577607) (lf 1135014319756378152) (lf 1543577607) (lf 1543577607)) (node (lf 103915460010125) (lf 8265006128515753967656) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879407022094) (lf 78074452492296) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 68727329415221)) (node (node (lf 918828891648401546) (lf 6641539514444890226704) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 30239992635415) (lf 116559775957036) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 91269531746326) (lf 135804116066455) (lf 135804116066455)) (lf 136905775554793)) (node (node (lf 47830836371475) (lf 8265042144118633463824) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953575607) (lf 9371810779537410097204) (lf 12953575607) (lf 12953575607)) (lf 15101305041) (lf 3326231)) (node (node (lf 99517413499013) (lf 8264961087021922041886) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 9298113881832055013440) (lf 57729796874249) (lf 57729796874249)) (lf 128108608430249) (lf 3318163))) (node (node (node (lf 13356032135) (lf 918841538447507508) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 9150593959243499175976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123159329734856) (lf 91268860657676) (lf 123159329734856) (lf 123159329734856)) (lf 136905641205973)) (node (node (lf 96217938911367) (lf 92368640737296) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362526761) (lf 8264952088618760306734) (lf 4362526761) (lf 4362526761)) (node (lf 1827019) (lf 114360215797796) (lf 1827019) (lf 1827019)) (lf 1720444884563509310)) (node (node (lf 118209782145171) (lf 138548129792016) (lf 118209782145171) (lf 118209782145171)) (node (lf 614467) (lf 138550545711156) (lf 614467) (lf 614467)) (lf 1990851) (lf 3326247)) (node (node (lf 100617059360903) (lf 7822338308443889827870) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044949476249731208) (lf 112163608428616) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16040943819) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 138549069316126) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082829) (lf 9372062994310682837068) (lf 114912724082829) (lf 114912724082829)) (lf 1135037413527748780)) (node (node (lf 9814001136676590682123) (lf 13423370312) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 16308936883) (lf 8264952087519248678956) (lf 16308936883) (lf 16308936883)) (node (lf 64327672045637) (lf 91268994875406) (lf 64327672045637) (lf 64327672045637)) (lf 113038991888536552793096246)) (node (node (lf 14026940557) (lf 9371729694952907980816) (lf 14026940557) (lf 14026940557)) (node (lf 4362575925) (lf 116559910174766) (lf 4362575925) (lf 4362575925)) (node (lf 1135030266232471756) (lf 134154378182736) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1144052860462039232)) (node (node (lf 999903581552427150) (lf 7379472335485979164702) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8412670172896167502018) (lf 9298113876334496874550) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15369543845) (lf 3506497))) (node (node (node (lf 10000343173) (lf 1134986279256350736) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 7527055300772736909352) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 138552827412566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986896979)) (node (node (lf 3020005381) (lf 1135030262339436640) (lf 3020005381) (lf 3020005381)) (node (lf 134702322458773) (lf 7896071249239915102252) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 90169885884436) (lf 1761367) (lf 1761367)) (lf 135805189939383)) (node (node (lf 5704687637) (lf 100065222246416) (lf 5704687637) (lf 5704687637)) (node (lf 1135012671898681516) (lf 7379517383576880857140) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 14967038111) (lf 134153707094086) (lf 14967038111) (lf 14967038111)) (lf 3211529)) (node (node (lf 1400995) (lf 7084360459103108497438) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 109964048269376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911047) (lf 3457359))) (node (node (node (lf 2617434119) (lf 963864884028997667) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763674276) (lf 7527172394363048755240) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436448785) (lf 1114120) (lf 5436448785) (lf 5436448785)) (lf 68727329300533)) (node (node (lf 17043571204103) (lf 7822131135164449013776) (lf 17043571204103) (lf 17043571204103)) (node (lf 135801968418983) (lf 9298122878036193493036) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108003719927611542) (lf 107762206408726) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2072701)) (node (node (lf 10256777044238822162438) (lf 9150503874056812068880) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819292335) (lf 9150503893848021368884) (lf 12819292335) (lf 12819292335)) (lf 106994141370981130044981282) (lf 3490077)) (node (node (lf 8412526037914533249156) (lf 9371765731446508404766) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035271) (lf 9150548936441364922432) (lf 128107132035271) (lf 128107132035271)) (lf 136904835670185) (lf 3490145))) (node (node (node (lf 40133315338247) (lf 13087703092) (lf 40133315338247) (lf 40133315338247)) (node (lf 105015105872015) (lf 139649252048936) (lf 105015105872015) (lf 105015105872015)) (node (lf 123159329702032) (lf 1146892) (lf 123159329702032) (lf 123159329702032)) (lf 139104664461493)) (node (node (lf 783713206245908618) (lf 6641602564839673528336) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120705077) (lf 7822239238048180518958) (lf 8120705077) (lf 8120705077)) (node (lf 6510321749) (lf 1359910) (lf 6510321749) (lf 6510321749)) (lf 17114783935)) (node (node (lf 7896026205551422750854) (lf 9372080975723843518480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1663171) (lf 7379562420672666271798) (lf 1663171) (lf 1663171)) (lf 7047258149) (lf 3391789)) (node (node (lf 8486322024707362447522) (lf 9150503881753393463326) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 138551887888456) (lf 15772262603) (lf 15772262603)) (lf 68726792478765) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 127554691580068) (lf 6420241649148895789096) (lf 127554691580068) (lf 127554691580068)) (node (lf 130306155323589) (lf 9150593983432754987092) (lf 130306155323589) (lf 130306155323589)) (lf 7449960495)) (node (node (lf 11476787339) (lf 1117004870861127756) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 7084369473998944649260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879316) (lf 127552879132686) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140204444672231)) (node (node (lf 3422740499) (lf 7527082309176361648144) (lf 3422740499) (lf 3422740499)) (node (lf 4094074925) (lf 9371909855430677545006) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1949806) (lf 8523620447) (lf 8523620447)) (lf 3162371)) (node (node (lf 12953313425) (lf 8264916051025648255006) (lf 12953313425) (lf 12953313425)) (node (lf 8412670172895966150788) (lf 9371909859828724056118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274535) (lf 3195205))) (node (node (node (lf 11074117765) (lf 918841536971112478) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 9150368779262130241576) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436399631) (lf 139653010145376) (lf 5436399631) (lf 5436399631)) (lf 16443662547)) (node (node (lf 112709673787531) (lf 16913031292) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098977826827436180) (lf 9298023798844391161900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12618104422856248672326) (lf 108861583835156) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 9150697582724241866934)) (node (node (lf 117110136283283) (lf 7379562399781945344016) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592287) (lf 9297978767246163886132) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 134154378182736) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457297)) (node (node (lf 88255274414891845003001860) (lf 8264952079822667284510) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259987013) (lf 7822338327135587500096) (lf 57729259987013) (lf 57729259987013)) (lf 15503777959) (lf 3391829))) (node (node (node (lf 10134560903) (lf 1116999921515298860) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 112161460944936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395977) (lf 108860778528776) (lf 53331750395977) (lf 53331750395977)) (lf 136905641320661)) (node (node (lf 25840603750411) (lf 9371657637358869921808) (lf 25840603750411) (lf 25840603750411)) (node (lf 855784546461073558) (lf 9298167914032467279916) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761939) (lf 129752439291926) (lf 761939) (lf 761939)) (lf 14020088509751603462204)) (node (node (lf 10671546503) (lf 9150539902853831098384) (lf 10671546503) (lf 10671546503)) (node (lf 17114325167) (lf 8265105214304626065460) (lf 17114325167) (lf 17114325167)) (lf 1876163) (lf 3440927)) (node (node (lf 30239724199943) (lf 105563719991326) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912455598217) (lf 9298167925027583557696) (lf 114912455598217) (lf 114912455598217)) (lf 1117020816129196200) (lf 3195235))) (node (node (node (lf 13490004103) (lf 12214362166) (lf 13490004103) (lf 13490004103)) (node (lf 855780147877691534) (lf 7527055302971760164908) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 114358605185036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9298276040563618513076)) (node (node (lf 44531361898509) (lf 7822194185559232315408) (lf 44531361898509) (lf 44531361898509)) (node (lf 1405189058732654632) (lf 9150404811357684154414) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6241820749) (lf 107763280150566) (lf 6241820749) (lf 6241820749)) (lf 17114833145)) (node (node (lf 10067542152) (lf 7084306415907579953182) (lf 10067542152) (lf 10067542152)) (node (lf 55531042086981) (lf 105565330604086) (lf 55531042086981) (lf 55531042086981)) (lf 7852564549) (lf 3506479)) (node (node (lf 1384489) (lf 116558836432926) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 9298113888429124780108) (lf 1679437) (lf 1679437)) (lf 13429720636300764741676) (lf 3342711)))) (node (node (node (node (lf 7158066364012550996100) (lf 819734300642795536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554691563656) (lf 7822194198753371848744) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306155323533) (lf 138552693194836) (lf 130306155323533) (lf 130306155323533)) (lf 140203773485231)) (node (node (lf 1155085) (lf 1144030866671910996) (lf 1155085) (lf 1155085)) (node (lf 7852171301) (lf 7896026213243641315372) (lf 7852171301) (lf 7852171301)) (node (lf 121510330671253) (lf 114358739402766) (lf 121510330671253) (lf 121510330671253)) (lf 136905775440055)) (node (node (lf 14161207443) (lf 9150395787665754980368) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 9371954891426951331886) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 114362363281476) (lf 6376054815) (lf 6376054815)) (lf 3260675)) (node (node (lf 15101075601) (lf 9371720695450234617886) (lf 15101075601) (lf 15101075601)) (node (lf 5839052807) (lf 9371954895824997842998) (lf 5839052807) (lf 5839052807)) (lf 7986798663) (lf 3260743))) (node (node (node (lf 13221798021) (lf 13087522846) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973856059404) (lf 8264952085320225423400) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449698319) (lf 139654620758136) (lf 7449698319) (lf 7449698319)) (lf 16309182643)) (node (node (lf 112711552868493) (lf 1144052856904466556) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691405351) (lf 8265060173910305767468) (lf 3691405351) (lf 3691405351)) (node (lf 118211661586583) (lf 130851816718356) (lf 118211661586583) (lf 118211661586583)) (lf 8121147509)) (node (node (lf 117110136283269) (lf 105562780467216) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523341879) (lf 8265006135112823734324) (lf 8523341879) (lf 8523341879)) (node (lf 193520556802128) (lf 135255500439656) (lf 193520556802128) (lf 193520556802128)) (lf 3277077)) (node (node (lf 125905692598437) (lf 9371756724247253647390) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 9371864829330008408128) (lf 57729259986953) (lf 57729259986953)) (lf 13282128667113555558440) (lf 3424599))) (node (node (node (lf 11208351879) (lf 11677319203) (lf 11208351879) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 9298113868637915480104) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12396644407632368042000) (lf 134149546344456) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 134706483601589)) (node (node (lf 3154370575) (lf 7379454313390888255504) (lf 3154370575) (lf 3154370575)) (node (lf 1107989974220062870) (lf 139649520484396) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827037) (lf 91270471270436) (lf 1827037) (lf 1827037)) (lf 16980484285)) (node (node (lf 14429642887) (lf 123154966773776) (lf 14429642887) (lf 14429642887)) (node (lf 175926223028284) (lf 123157382692916) (lf 175926223028284) (lf 175926223028284)) (lf 1892547) (lf 3195173)) (node (node (lf 96218610196615) (lf 8265042151815214858270) (lf 96218610196615) (lf 96218610196615)) (node (lf 936859236700815496) (lf 139650862661696) (lf 936859236700815496) (lf 936859236700815496)) (lf 7315742763) (lf 3342691))) (node (node (node (lf 110512261111941) (lf 1008911876090232867) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176664227982) (lf 95669054717996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 129751768203276) (lf 16309215443) (lf 16309215443)) (lf 9298276040562678857908)) (node (node (lf 10035389073414974177288) (lf 9371720687753653223440) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1414164371881738282) (lf 8265006131814288850990) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 761933) (lf 129753513033766) (lf 761933) (lf 761933)) (lf 17114800321)) (node (node (lf 156136825651212) (lf 8264898036627138740254) (lf 156136825651212) (lf 156136825651212)) (node (lf 97926681115943859833552900) (lf 7822338321638029361206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443580645) (lf 3359035)) (node (node (lf 2751782921) (lf 117658348077086) (lf 2751782921) (lf 2751782921)) (node (lf 44535388872717) (lf 9371909871923351961676) (lf 44535388872717) (lf 44535388872717)) (lf 139104127590605) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p31040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a0625e84ea9cff00d40624e7d8d2215a2167c2cf05a60c3273dc3cb0ba91ff63c387f68faf1ff43eb854e83e706b40f947f38ff61fca73cc5550ba538ce2d08e329cef0f2c2e84e758bc21892715ce2b0c0d39ce31a86d90ce939c66c087549cdf08bc1864e6d834a168c0ec45378f9614da735c03d02ed397616086c305421d8c72e4e6989ce109a733c6091c57158c33a44d186da0f3471544cf899e13942684ddd80ce3772732c4790999398e31a858b0ad10b7e16f814e8c530dac3144e61806a38ea16fc7450f3d0b7616e830705bd15be0d1856e9cbf19d4147860e9cbb06942cb804f03b10ea61b683a89cb7069408a82c103b2053c3b2c7650e8b1fac3a24e5980c20eb215dc1c1027e0ade15d8303056d395e6aa81869b73019c6dc4e5582b614bc2664e539ca62d1418f8a869ca70c541878311152519fe19b85191c3519e606980d512e1183e33f85550cf1183630785530c19201e2308505086102b627e80ad1c2617cc11f88070ee31fb43b84e518b1e074224dc49b09d5393e04880c29c9b18d433b4e4b8c6a162c33b4e49869e0b5a723ce471a61320665286c3195531f62c384250c1d08e62c38da6836b32043618c7c804b068c01282390369391e3618d368d73024407446b58d6a157435c4e45835a07d62da81f49c870d246eb4e4181da08a404882549c7f0dac2818505072d1e1617f87930f0938f62d686eb0d6538ee04880c49c7311ec32047f18ffa1fc271bc09101d537fe6ff8d129c6b06bc114801e9c670b0c0ec4017802e15a26a1c6c31a8538c6145830c9c5f06b42d885689c5b01547104ded802a37b23fcc22704ed1ee63fc87b89c5700cc1ca4e298ad218ec27548018b4a174a391c8010e461f2c29c437b86c60dea713c1a3036938962d285d09c471894113830c8ef718dc275456f853a15bc01381b68ec70bd43b187fb0ef53886113809701d1387e1f584f1080d38760ad80c98a5e063a063c0c7001a032270dce0d0a71386628483810851385e1a080df031101be19a806e9c2b19b432d85689c270c7c2f986d49c230c5427985131c1f14ec706c35f0f9e1f443c74e0b89de14d23abc50b0cc61b82392c4bb0e4a1d5a704c03d07211cbe00d80150a5e03aa38ec72f0e37002438e871a9c0f179c1fa43b180ca0ec2702c53b1c071ba4700c80d0f910ec61b684c70b660ec26ffc6c11a3537f61ab86f49bf716041c740478b06083c2ea4005800a011c665449d855e050224cc499093a13aa6fcc5330341012e2d581f2800b00140254def8a8611ba6f6c01b01d534e6149830c9a2f19ac36647e18e5a06122c9c28b05b10016002804919dd01be18a835e808b34c43608d3880871d7c3be4005800a03ec6854005808a32542db80431bce0f240028d0280db0d740d04005808616dc1b683b101e637bc139818b098e13140218ded00da01bc02287e10a8e344c68b80f30b26346c360800507ee11b26fbc36b035600fc00f4df588f213aa156c2a7055a0c32025c04b1a0d1cf63fe873c9be70c8c0d04df18b1e00fc1c9475f8ffa1d7a6f7c18b01dd37b61e78deb8b52379a6f4c11906191f8607984bf008613ac64a87bf813203aa3a9c7bf0ea50eae1b683aa8f2f1e5c38e87e10b7d379e1b683ac9bcb03cc0d04ddd86da37726f1c1bd003d37566ea87529adb184413e472d8e5a1d4a3d7cd6d0f5d37862f086229bbf07d42d885b50de937762db83ac9bb716d40f94dd9835a07d26ebc22704f91eb63d68dd5901e1f226e9c1350276007a6e8c5630ced373e28484a49b9b145427a84430e5a1eb26e5c36d076137266d9853a9b8f0db42db83b09b8b06b42db81f49b87141423084289b83203c3d6479b8f361cfe3f5873e8fcf1fd43f34dbf8c6a19d26dec505085136ee3fe87969b7316dc0f947bd901e1ef26dbcd810f951dbe401876e8e5b1cb46dac7c90a7536ce6b187ca8f7f203c3ff47258e4a1efa6d8c19313e536be286842e9b5b0c946c74dab8b9e0f9a3a5c7cb0b831c8c3a5817c800b0014000856d06f617043cb87fd0fc136a6325831b0da5369e2f086089b4b089c13c4da38b4e17426d0c2270c0606fc12745d98aa21aca2ebc5d70aa217626cfc55d0ac6188a6cec5510aa6188a6cdc7291011366604f85ed1b1d365e09f838d0959365640687fe9b0b0c646c24d9386160a026c8c1af03620c326c7c22704a536361f884ea9b170cb430286e09b130154043800d01d5361e02e80ea9b0b140432586d28e4f1c9c39b81009b071e2c6c0c8030e9535fe1948227037635f420f824e9afb06ec194824c9af70dbc1b884ea9af311d425d4d778182071c12a4d75824a190c2534d73851635ba6b8c0d30a4635826b7c22706520c323eac50102f91e4628086d28c53162c1ca46278ff61d8a078c6270ab618a2077c0ef002603c2395c72b0f211c6638c87d50a9d35b63f688129ad7204c3bac7ed0ee935a61ab83490e191dce40787729acf11e42534d658382086a6b1c8031001358619b8d5f86be35760c48d5b8f12356640787529aaf06246aac8150eb71f443ad480d901e20326a9c329049d3546406880f0f11353e19a874f86260d7c054878f02fe1ca6394874e9a9b02a40bf81011a971d2c40187349a93145429d4d4789ea0c4c0be4d458a320cdc0c3453f87de109a29ec44d1811135629f84d50a79) (ReplayFast.packedGroup 6 0x12040914f8f80be07b27c6c16105b53e2e1a285250dd13d260928f488c7718ec2424f898c7a3c526b6c0cb1ad91dde132875b0eed3cc628b8f309f0f0cfc3734e1389fa384a204c3eb08113e1629486f49f07079c7244f818e421e0a7adc51d1eb53dfe32187909efb0ce43734f7b90163ce27bcc31b0ca21b4a7bbc1bb051a0ac205ac0bb01693dd6113835704f93dce76482dc9ee316ac2e840b5816a007a7b7c28b05693db62c383949ed7078c16b4f338a4a3cca7b4c4e908593d9e1f584049ecb04f42534f638b160e4a7b0c47d02453d7e0fd8cf09ebb038c13b47bb8ea21eea7adc6830dcd3d661268f578b12073a7aac3211ea714042f686d49ea306ec7a68f4f8db2093a7a6c1bb05653d2e23c84ca9e93190c15a4f4780be007a7a2c7870a693d0e05f82529e830d146ab86e68f5f187437444458dd21ebc2224f3f8616093a79ec47909453cee27c86490da53ce632487909b2b36543694f37869209f279ac68d0dcd3cce19f8f318d0a1b9a797c5ab03dd3cb63d4874c9e5716cc7564f298d021b9a0e5c58d03953c9e1fa84ea9e4b093411586068fb3128c01e87d89e47161433b8f218ac6181a78fc1430d020b6a78ec1dd04ed3c6e06f8a349e33160c78bc03103990ebe1e983ae9cf7160473d4043836e0a7c0214ea98cf619d41458ea89e2b046414b4ecb80be3b2a789c0611d550ab60068097055a073a764c05f1d913a5e2ae8e969e2300dc0e64f0f8f120d7a77fc58f1dfd3c3610781ce9e1718e414b4f098b1e00fc76a4f0783e235cc0f942af8076163415781ce9e0b13146e54f038b1e00fc1cb4e07812a381a2f4c5e904653c062b185530cf53bfe01f83949dfb090c1864e8580ba3a1277dc03f1dad3a160848e849daf083c76b4eed8b023bb277cc1071c9d06de14f81b69def15fc36585d09bd701946f545798af60dea0dbc579036d3bd609e82b49de70fbc2f542f585160b6a021c04305e93bc62d485d49ddf018c76b4eed87960e4a775c5b703e11e5e3cb837a9dd316340e74ee785160d3c16d4ee589be1332771c3291b1d3b8605f842a9dbf04f46b34edd82aa048a76dc2130062016476b4ed98b06073276bc5ab0b063b560f981f1039e35cc0e64ed38b1e073a768c58f03990eb602d83ac9d9f016c6f544318a9611ba215c42b09c610c2766c6eb0fa13b2e13985b11bb13b2613987c69d8f1f2429c4ec58a723b0e3b487ca9d830a2c1584ebf8b6a07c275ec2931c713aee11785689d7312841cb4eb78bd23a7604982329ce736744004e6d8b4a398e2be85d29c3f15fc2d386c70ba5377e1a9830c9b2f16bc6e54d4d8a061292407c6350d8a3972401c505084d1fee09b81228feb00cc2c083928fdf169c3638e9a8fdb14243f5c4a509d210a23efc05b07550ebe02d83ae8fbb14c40c747db87e202723ecc58707251f466cf8e5c8f9f338c1008cdc8f8f16c40f847c58e7e00221d7c5a9075d1f0e27a85388f830c746a640ad863e02b23d9c1ad1bbd01260248e9c87430dac731437f889a387a1b1c5091b2d06e60d181b8836f068c0db41db86c60dfa0d2c1a503b50d961b283a08f271b1473947518f261d4239cc7930e711e1e3e887ce8e3f1e1c38f47218f8e1c823d0c7c70f411ea63f687a88e6f1fb439b476990061da2398c8030e611e9e40187a68c67203c319476b901e1daa047c80f011d11de3f5847685131fac14447b18fea1ec238bc7fb0e2d18ce3f786328a9f1f7c2a747838fba153a3c0c7db0a9d1de63ec854e89bb1f1426e476b8f8213723b4c7c309b911de3d9847685ff1e0c17f47318f020bfa144c779051108963b482248e3f1dac112408f8e62023a004c71f00111c5e38b80088e431c840044e678db216147334e5980a639b2728c36d1cb115d60d58e50804b15d40124e0786de381a70bc5231c2d15be103856e9c130dac7044dfb86d637ea023c5ab008d08ce0d7823283e306b40f841ef835a07ba1fac36f07e907460d581d0839f06ac0e741cb8356072a0e6c1ab039907b60d681ec87230dac1c8439786d60e5a1d7c36d075d0a5e0d88296890b0dc4242479186421e421c9c36b07250e3e1b5838e85ab018c16a4dc580ce37126f8c36b1be1362e2868d8a9d6b0c2c18482d89d6711e42644eb182a2007a12bc7130cc61c42128c251060a095a757c3cd1bcd3ab602d8de69d5716bc6f34ea78bc2181a741c5871d0535ce1a78d728ecf1e1c3b3474787e210b2165c62d096a0b2c3a34e5d8b5a3a9a6edc52d1bf91ff61008e5c8e8f053c34787fd0e8d0b560d682d51bb51ede40187b6893f06040d0411b823613aa24dc49f09350df61b1837c83b306940ec4ea986560c32753c6eb0d6107d603181ad05aa07d2739c5851ce53a960308dca9d471784750c6eb0c45371e0338dc69d03130c7404e5b809e396a74fc509094d381628b8e049d3b0a8435f81ff05861d8c719477f901e1dfc17f4e778b5239da74dc6350d613a66150849102613a5e2b18624875b0db42d483d3075936e60d68db8895b1a8416e404b835a012a254c4a909c212b274ac6a1099d0e561b583949d27154c3124e9189d2139c2644e8f861609da746c14f0f2a1d063fd87409d070dac01c8e829d1716ac2e94e33834a38ca744c5db0bed3a1e08a814e9d0b062c0754e83884a0e4a211c423082613aa73bc5811ced)) (q (ReplayFast.packedGroup 6 0x41d46c886c90d2e39f41b58d7b083642022c8c591062a429c113905b216e170c34b8d73138e0d7c3c58d631efe1b3285bd0b71072148c86050b786ae42e2853c22720b60ca41ab90751b2222b473e5059a166416438a90a70aa2161c2be90b6a17f1b5482bd057101542de6ed846d2101429e85990590e2a181c2ad85e30342376c11383570a6241d46b986c50d9211b484090c309360adc0dd90a2a0b3089c194831520b2072412a809f0e2a19a415982b70516049485b89c706be1e2c6c081789bb71a646ed5059a1661c541ab822706520c546b98d6f1b2222b414690bf138e0d7c3c48d59140a429c73e90591bf9429e11383290ab617ac27484e309ce0fcc6fe846d0d921a643629081214e0e5c0629035094d42fe1ab90750d921a5c34c8e7d0bd60fcc23690a7003e039c85f50c388da42048538396a1830c5482e8838a17b0a3400f4591839217243348590a16742cc1138329217a180c0e4824ea17f14c40ab818ea17b187c3108357115a42e2859c61f0c420d5c38a86eb2166181c2c2857d0d9942ee33486cca16b14c485a50b9865235bc6c8828f0ad142de01a83570a6238ec85ac171031d42ce1138329049e06ac0e48d6f051e42c645685689fd717b47f550af8a120e0482484a28eef385c1a08776858f097c1638182a15b410419e90ab0e913fae18f85011fd64102855cd5903113f6618f84fd0be61b5440487291fb142a632182b8a0df1aac83750a7a102002c01990a59b960f92851c279213209f2119c3ef07e208ca850c22d05013aee6c88ebb0619271e19b8333138d427e01b8e4ea12b0cd484a509d9da20f8a84dc06107c5426602f81f2a12f034c649509586662bca849c28f06194246068818897e340245f8508f8aaa154435b508da06e0ae2845c30d1b2208ac2b4508981aa034c4d24a55a0122952843c039072d421620f846ca10701543ee508187ce0f7402d8dcaa0ff01640f6507d8702109a83dc097046541e68208ad2a0ef034c2918188a0eb14c41ac86f4a0e737f4838c6210ad141be3528568a0db147c82e506b83ba021410e4409889e1022368c6d10c861b32834c22b1de5419e3c89065824a190c2545063813e15e2830c51f0311417e6c09008a0bb034c6b0505b8c3e3bca82cc51101a60622056c3151c2602b440582fd20af1cac1af505586a20c32829c22b0bd541461459010a09f0354132504d829a412e28f8186a09313a421350478702411609e84a8a0870ccc1af878b1b0241062808fa6a07f0a2c81ec15905b540ee1138d528b230e0c2c85039870212a281bc30b04a940d61528254a06706cc11e50318d2a1a7c2b4502f85060ad2816c7730f1140ae04290278376087a784c20d1e113ece28a8fb29ddf083c7774d798a2635e25a4c353169109fe03a827e9e8314947a04f4d86523d3223bc36908ed0a260d48288844b069c112471f834e1c7a805c31d1fb13de629290269e6b0cfc79a45798642402a015c02b0af13c3627c8f789a87160c78646c18d82350a803c589200d046615481189d73162c75c4ed1807e3b4278cc2131e311fd61ec87f48aeb00fc2ba502986ae18840f08da49fb313fc7ec4e839be23a0c1265027868a1b9a7a4c3210a0236046b1817d1e921e42812c32b027a19c415a502383ba392279ac51d1e69408627d8fa6a03f14946ac880d030e0b14373500989fe402280ec5170a71406e1a8828b02b20b6c34d8714a033144c3e147258e4a061a7b9c53106b21bd40ac8f730fb91f1604580230f89405e29c90159c021b9a78ec34f1e39404e26f84e51ecb19ac7b2501182b20d4416b500f86160c0c0dd824e9e8f09e413e80911e8d3cfe1948f3f0565403618a8f3aa01714040bf5009815605fa73ec6971cf91f761ac87dc857f0afc12f5007806e092c0e84421882210842754e61820e3982802c18d06ae03ba08cc1191e153ae601e8eb89e1301642da8f08a00716bc3114e2b8b0a38aa800c5330e213ffe0b984cc9c4f00ac2bd8e26802f006400b4ffd820e38da7fdc607018218227fcc4171be13fd601b8ff49fef05842664ff58b12092c0e64ef18afa3bc224ec4a1093939ee2d48e7a9fe723bc05989169fe314940c44fef8a020c8436a4eeb80ce3baa7f6c5010da93fae3a8880b0da91f163e281309fd3168c72d4fe782c21a8416d4fe582c205da6e8cdd10c113a8e2d68ea29fc717847174fe186d60db41f14fdf838e09327eec5191f513f6e2db80671e113f66059817e9faf077410e4fd5827a05da7e9c52f0d4205ac2664fd18bce13aa7e7c51709ea1da27e6c47909493f2e116827c9f930dac1b784269f8f197433785689f8b145c7988e010a713f0e2ae85510cf53f061f383df0b52372a7dfc4f51f4d3cc619f8f309f7b13d47d38fbb9b6e14e27dcc4550a2a3ede27a8fa71f6b36dc29d4fb381a611540c48fb19baa13527d7c4d502021ce639c87d29f5b0e8c1ee4fab89d2139c2664fa9831209066ea8538847b090417d823c9f4f0c74054817e9f4b145c28c89dc86970d2c1ac87129f47397c1584f5d860a0c040ef8f5c9f43077c10a427f83c6085213dc27f061209ea7c6c4750ed52df60ee82dc96931ab47c64b2f96fa2d241748b2e96fb0bbc1718b7c9f3f07747ceceb504f13e6e30e82649f331dcc12f4f978b6a07ba7cac4f31b513e4e11180ac9f23) (ReplayFast.packedGroup 6 0x44860e082b6a23f0d5c3108279223b16d483a4ac5824a04f40be817909f602a4562511b8ede36041958ad3220e02a486a8671027a40ca5c4caa120422e22883cad32042305286ac50d0a16441a819c6e1056e17b481941f583ea435483a51198ce240e288bcb99222b0ba461951138db20ada888d0cf0f11443e0ee9010a21b30ec58e8ad716920cd41118c2906be1e246ac8773221743d4504815920221f740e980cb04bd441e1898bf12012408455f504386264022794c4fb02fd1ebe29087ae815b05bc0bb408d811a02b418a90430516441c19c8f28a2130cdc83b51078d9e410c8828a05203630da882c3151ae1410e046831515a6410c5cc51039b72133a880c15f074a133a87fcd5920ed3ca6794835ea1f7395c7bc4f29869e1e243c58d59101a360479490fb0a4a3c7e7bc8f1f030d3ca63c4880d069e056479450fd89c213a421750f986aa3872879c13d051a43da873c23b21a706cc15b50c98666436a85bc1730fba068282cc1b12179023682c808d01594246521901f12fd023619c8259011929f619c8a7c9adb3e2c6b68ff09e530b6c2908f28a0b3416461b5079813e418e36a8d9b0af1416607986cf20c641641998b98a0c70c541af878b015a413e6b18d810a0215e436a8f53813e17b477140ad963201bc3c58d81015a41e2376cd631b020ca42808f490af21b5418586ec815b02b419c831506be1e2c827831506720d7c3c58d631b020ca41858f52815b02b461b4eb184560c326f2c329039219a415942c79ab21dcc163877e959714948484a7da03e1ffa2efc3151e1d09960ab8eb0811b0c541af8501065208d43c590c91b02358c2bc90090f221b5404685710bbd098602a8086815b1b3c14c80f30dc602b41328de505162d2418a8261216e0d7c3c58d81159643e2130c28b202229f40e9861104c1379684a831506be1e2c6c0907904cb099407990f3051642dc194831521fa0d7a376c09f0bda094a132cde50a620d6413280cb031e05c484a8329062a0d7c3c58d811ac63dfc831830b0569099658c86ed00de184484a87890f161dcc6c08d6304ca0884831c329062a3d4e7a990628ddb0d6429886cf20ea07d438a86c90d8a1bb40dd821b02ea0ada82fc78b06bd3e66194830d0562071c71a4b07839219a415b4acb8f121e2c6ac8d81159529f614590752022056435586a503a606b43ee90d301963e6453e8b070a02114c3e04f99862a0cd47cc806f0f121e2c28087731b02358c7a4905f04be05f436986d5060a2afc09286430bda3bcc15b81c321cd43f67a4878aa1e70ca414590f28e4f1c9c3ac4acba1f643d48208acaa1f741044cb50f9a08229f287bc1511ec1356e0a18e6494c7356c0c347e992fe43d453145df8bbe1c7c3f485f6a1931e2c3c48f49215b0a0c3bf4f81815a2f4a30bc341031117c61468d6e8867140419090ef02f90a1e1ac8d6f051a41d438a86c503ae375c142c0e72191075e0e38139056d023e06985232159008606a833b04460c7c28080a90f8241043a4874d0ee61dfc39b877104be0994142828701fa08fc11d859d03ae185c21985f10042023c7c050f581a20d0483050d3a022056486981f0a1e70d4c8088159061a1f7411490f180be03b2877cd9b0f2143b63b8874ca1bf43b486f8a66a1db0bcc1738b9a970340245c04b09a0122c22875cd8106524342874c1c71c75439e428856904462172080c44f020143967a48754a1c7018c0f84f99866a01bc1118f990f11438633a82b4a1bf0ba452150dd861609e286dcd8306bd41f6284907c9abf034c2918d5e9e1f3564787502b856e403676884a8815b2d7c056902b201943660a18176a16f0cd419b89a4a01b42dc80650d786520c2c152824ca01b0c5484a835f0f16358c6c08c33201a3054804813d0f2230043219038a16f0a2c58c806f0f16360483c904f86523d22815c0ad16be30dc82790b70d921a6c81541f583ea1ecc869c05f0fb940ae18a909506be1e2c6c0907920561bb2867cd591c2d3a4e2a88e92a09f30dc5af80ad0de61bac30890cf21a6413a86acecb0f66018c0c7504f862a42541af87890ee62b4c58c8223209d434e308828b05b2074c130cad316320cd4111806f205a0982867c6eb219d4346831830b1e91418e8318252a19f0ca418a8b1900de1e2c6b190cd219e1b342e786eca19f190c33586d309f23052866c28b1e9122a6110830c8ddb2e641738a64815b1c544548c3716be42dc05681a08b230c2c1828eba815b1a6c34b86c90d8a1bb42c880aca1970c2c18282b2a193039400f459186ae164486390a30386021410f50c78ab2155c1858305045a0ad4159803b0266007a2c8c0e7218e063a056c6910d2e164405650c784fa0c2c18290c582e20ad2861c3e52183105c1f150bb81ce077c1404feba1460c2c18290a6815b2b4c05686d1045e0fbc7f585eaa16f41d40d048a991521c52859c28f0c8122a661b8b5f0dd622a4858c5c9217522a661b88a916bd429e15982b500760732429c33306bd214642888530ad1416680d81a09153187c31086d10cb2164456986eb0d9a173c53288a9138f0b9c5cc48a9862a41046c0878b06be0cdc80d8a048da322a485840ad980202b45694591a166416438a83290b22429c30185fd0bda0c5485b85c30d2e35cc4e3835f0f16358c36850a78c0617f46ed83570a62))) (q (q (ReplayFast.packedGroup 6 0x140483141ef90161b5a0f6c80d1e69075681980f303da07540f781f103ca0684194828b1d623d340dd9033110222144098159043e314c16d41f183da03cc0d0903303da2bfc5ba833b03aa07bc0dd81d303ea204c5ec821f0b56376402f8063031e14bc88d41ef81e6325c0f781a105162bfc0e981f100be018c3ee82db17b21a0437241f1851607c42da903c83df2bfc52381ef1f1e16ac06a885c83ab40cc0f681d516ea03cc82881a083ab07540dd8215102706ec61a832902ea269415841d583da03cc0d0903303da2bfc61a9033148e07541758bd506760a6489f880d107233141628cf50d92204c678820b1896015406a9138907303cc0b9815b18962f2c0388f351f022eb2409d033148e30d414c80f30d921b1467881d70416312c584808683db30d460c8839186a064c0f640fb988e318407d8c928fd322a412f41ed8652325c0f6828b190e0b6c3f485b503e2017c00c81ad10263e642e9832922691fa6340828b0fd219e44bf86ad1e8229a2409c28b06523ac44094c8785160ca4031817102a607c4158855f038e38d418641ed83de3e5c0f68f8f0b56018c7cc8a430cf2321c1628c989f33422442e4c97a0fe0164145912a9917311c62180f718992176623820b192d20e641c81bb042a217410b4c538c6a15fc2b44c1983760ca419089a51e9a0ac432181250f22366c3ea49a58a020c84185900f1afa17b483c485d983206ec1948075010a05d415882b703620c2c146900f0d9615fc6be85d10abe156c8394839934a0a2c16b883910ba0a2c0ae817102a63e6241cc9a5186a064c14582d702e60b64194815d02e205840a982b1056a203c3f481c901e643946298c8b216a034441c4c5383fe311c12e8c52a1cb0ab407447e9a1ca1fa2862c28b06521b1486249a5986a064c8988af3134a28cc8a082eb1635450619e86ff163e407c89fc50106420ca43a487ff0faa15e47bf86d5024a027c15a85ed0616094a89ec8010ba644ee2d386f49c43388435c8252a26329948988ceea273321c1608c8aa26f064c0774c1983760ca4017802d18312c265848f80a26b07242bf82b290270a2c40951338b6a017c0f84f7b86421f543a88f7a9a9715e46a580fca26307545cc4e578a3e0d1479a814d1cad44be1a18f5aa25b0a94186512b83e216d40b982da8dcb0d0c372511b97961a343724d6b824a05da372c61d0dc92c265848d6b0f5d445e39485789027379481846e58dca204c3ba8b08a1ab0a2c34d82d88ddb0c8437650c9805a093285ac329061a3e6409c8e34a037089c13b8da50196184480d8ff0a15316ac13c4ebf80b23afa84ac05903e541ce00f80b90c0d417e6378c4f01ea325281bcd8102f540ce1ae808ca03735547c54f6b82d23daa58ec35716392c2630e8b0898771a840b582da983335f418582b0980f0d7c3c4880d0f5d13f627e84010da92e067cb8dc503da018c2674b0981aa099a56cc7d50f22049485441f58a620d640fa4a55862a1b4a4f5c6ad0de902364f58313011a0ce488b835f22361e2a504c6811ef127d64cb902113e927ae60391170cca075c6c5832b01e627ac1138a0903763d34183828f201e093430085fb018a38ec00e8fcb1c5e09da504c9eb222e301c3328d8b011a35cc52a49eba22e301c3328d8b011a27ac0dd8a09056d27ae88b8c070cca362c0468a5506261994195828b0566362c19c835f0f121e2c6ac8d8116122b2c56c8245061a0d444f54ad98cca0cac14582b5024a2e0252ac31306720d7c3c58d8115b20b9c52a4c07811a30163718712941304f4092831306720d7c504878b1b0213ec5f84a09867228224f5d00913d52e0619586e109da05f256cc313170122c633588af827a0ada429c74920410bee194903705610a1e3c4880d0a421b9a046d01b011a0a1c37b8ad906220cac33280a905f61e2c4298b9f05160ad41598ac503661d343b8823b05fa0d7a429c6650dee2b6417d878b0edf0c4442942fb81520c441958d810ede43545629032850f406c17d808d0dee0a1c6b98b9e850f19946c58c0706264324804408d85f6406c04680f318760d5c143828b0d360b6c0ac81a0850f02345ce833305f630ec80d8313050e417c56b80a9116222bc6c0876f158a40248108fa7180a3064276866b202612a425382b70b1e11ec0d9823d047617b4110905b1cfa41ca614c6211bf90a1e04682fb187622c4457901b01e606841ab85f1050e19a458381d721690a1e1ab8287163b188430f90b885f7406c046909505160bec332832b204a0ad409286f7163e306c189833509f6282686d817c85f730ec58e835316921a6c19a8c2905b60b640ac81d31412034487a87591ab21dd43c4825f05f60d7a84ad0952036445c332832b22562c7c8968ad9044602a4189835f1a9e1e2c276876f0dc217b411f512d862619946c59125180d44ae88b86f7203544a633481c3056d445e0468c34a21b13a4265510b81a20b1a80dc08d222e442c80d8c3705160cac07981a120db0d3c0ac9011061a09a43ee501b851630ec80d8b49062628248368c28a217445c886910aa24f0c4c19a9125a1b64022891c51f1ac14436079871303420d4c145832b01e60564808830d0fba025c87847e98fd228ca885d1170516023461d8b1d06a62d241898335185244341af83290f120c346ac87730442442a85ac2852169) (ReplayFast.packedGroup 6 0x8fc11e82fd040a42424fac7330e6a36044fa8b89226b0d1480f513182ea446a07ec0fd0e661cd46ac8d8113ea3fc61a28ff0a2571c14047413f871a04fc6e751218a1210bc27484aaa23742d401882b080570ecc01551178aba174a850c55f0b5a428400f510b87460f92883c5830afe0ada87dc611019609ea877c5630ab61ada876c47921cf0e046e750e58b0a1822869c5b50d6d3e0e3758f82835f06bc0d68278a19329a4562897ea18f14b437a4d579f160d142928d56a18b09f413c805f1c6d42d6158887f039942ae02a8e36a11309dc645805901f541465cc8c3704422812047c08f05493e0e13582d8811f30d4047828b20a200841a48323002e2b5c15a81711f06408c72482db214e431c167408f8326023a841c4790a120e04251408f811e30d2623c55b0c11023e5cc9051011e2812110c80d188e0cf46ac880d1fe20b24065877f044209f20b4cf9b1be9058e0b48163003d41e6645806304ed4156145910ea07b0cf48565033867a41da164c33f0a4a3de416481869f3700d401b82b69917322c13e4df59c9e030c009822d1f96322e13b85b103e531b62848df4957f02a40558abe8bd3025c2f440fb991603ec07a80f918d93dae6c08fa69e3f12042754f1186220d7a61dc3511875353e6a88f34973f21fc78882b0958b14941a28d59101a3c7a43fc2b10b1a0ad238ec3511ed513b6145905485ff0acc2c490a6847708cc186408d80d6040a010c02106561c745cf808d1f360c740548223047621fc14184ed0dc217b411f8771158a0cd417f44ed84460c742768d4f15893e6e5cf9078811b02345cfc02106561c7458c86fb20a20c740548223047621fc141828b173e1dfa5e0c1d305b12ac609c9120804340cc01042c786720d7a11dc31d0e921db40bc82c7047521fe18e82b3056a06cc092887e8f5f0d0c3d748838b56376243fd03d02f10b1e09290d280431c7400b82c717ae2bfc558831f208202a411187490e9a1d443b8880b047606cc15b813d17822b14159830100423ce45ea4021a0821d243b98223110621fc0b880211f362dd45ec8b9d8d360b6a562c28305161dfc19d8b74858f2c64191871d032628141a09051063a088c8418ac50516442c5ce82c714092b16054831d002e1d243b68ac521cd420e054831d002e0acc15a81b3207a2b1238ec71d054902360468afea0f3005c0468ab09f370d0c06a8f9aa0e714242134f998a5e05ac0c7471d83261c725cfc33b06862e7a38ec71d0df63e62831d0cf0e913e6658c8671002e3e645028c3715961d546c0910697e30c748108bf0a0a3005c5694f5f8b6a1aca38ec1930e391cee39d81308e3b2c6438e8c3515af190c82742c7863e0d04068822320821d241638b988e3b005c56b8017132e0d0406886431ebd01ce38e80729ebf1e447af87fea09f43bc820503da1da08ea15fc7550eb21cc43ba82bea037081c67841ef8ea207ba6a5c0a91a953e661a0834314153e5e83d830c9f0302a44cb4f5f8a4642aa7a8c749068635645654f298a6235ea73cc5a52275337634384750e4b147c3924209844e093a101c3131e5107f60fe8ce31ebe31420fec1fd0406082466e44458a4211124d2c05500b209da3f4c15d1f05075618582a7049d005e15281d5065203cc3f481bb002e0d241138f511afa093c14786010c0a1b6415b8e611cfe09f413b801d1fc5005e19481d50fd206ec73c801705163d341588f510cba19bc115817110ba0794368401783aa1fa407981bb002e181436c90cb056e26946be401783760ca4807824f1e7e0ac4115865d0cde05d410a821f0b56005c6ec4e7986520c1c1848f50934b26940ba821483fb31240fe8c4a948f157c2b286228fd31fa46b981d50fd2089c19483491f02064c37d870501e635bc73c828f1f2e16c40f980130032291c7f18ee3049e03141538d8a9f2f281472180cb186630dc7c7cf410d0a2e627c0c329038e3d3c0eb4e79940a22a461b4c858652071c86447e983261fa437d81d48fd328146428361173230dc1458329068a32640e98b1901a22b2c3ac87750fd13266292834505160b6442e8c878d02050c87d4c8594ca32146438c330d0a42247a04c978b4e39e43594c8785d630e2642c70503a93186055817a98a70c848044c478c223e2a60cc2b1175b2eb43a8880b1efd2f2e3418f40975b0494584c3210fa9075681981d517a52b661628c84934b39fc0098dd902ea16ac10f488588fe1a4c32c90b283ab0d840ea42ad82e6133a152d03317a507568198bd3186a30640ea8d7303aa0a94442822701e61c2c15681f3214600645238b1c855b07543858193110a30d431085b51c8637f40658511140a0ab40c4833d17310ab64408754854b07546b981d506521bfc442822701e60ab413e85b103e600640318059148e367c7f1824f02ee0a9475d42ad910a07541948193044e03cc02f90990aa216d42d58e37049a03cc07582ad0d9922160ea8193186a221407981d51b4a089c13b89a50e16187c3108227003203cc85c8a478016004c19481c9049e093430180c4934b1c2c113832901d638dc00e824d03922c72454c3452035221645486ff110922a614582d9218a2172442c88514162e7c19e90ff227d22166d28611227e20347c58a0491030c84827485d85160b5a41cc0572105204e1908ad88dcb027c88b41f18642)) (q (ReplayFast.packedGroup 6 0x1a948b751d9827201028ebc05b0062021a8eacdd5030d474e28c8241030d474683786f49bbf0a2c6ef51cf952e3ef449251cd831605da8e5c45d08ae23828e4c58b0ce933c618583050571312e8e48cf10416312a8e4c1ff040231428e3c15b0995471602e805f10b942f66c890bd0619470e2ae85510ce9470602e805502ed415e18a905714a946fe0dd8214a37b146419b91bb8a7637540c451b985e60b9c4e551b786823f724e0c97713b20bac4e04fa98a323ea28daccef0582332a527c45b149d3ea619e8fa8a367146419b8fa8a1c321fc87051b18f0e13528d7c311062a23f28d6c513096d46ae2b3855f0d6d290e4068d59044e0d3c52151a5810217148d251a9802a002c0a047718cae1dc26c1d00b1b063c428b9c06309953fb61908d811ac615e47f6809f22e5469e0ae81e705b946960f2821ca34715f46d34eb583ba3ad478e41d18b120742168c0631bb10476168811ca0a3003482851a18b12073c8cfc00d001603aa074c01b002a03a2714cd7b1c512f5617682f117a9467614b830ca3370f8c2375167842e459c10a4cb5853e0a7465a411d823a465a8ccc1c100f608528cbc63d052d465628584a28bd3054c2f451938cd63bd23b2c339224906963b281a495970d0c5654bf1869e2fc28c8c29b0e6141ee2f2907aa31f07a416e4c87862a1b525e0c5b31c511b5e18d86d68eeb0d3c0ee83450a4a408c64382d88eb31d543ac87310eea0a0c5e0825ea31b0c4c6b8518b837a44fa8c4c32d0619461e04f81250bda190c8c2ce9f230713a48ba47d58fde1d52151c2a30fa945d6284842f22ea10b28c0c58b0cf545fe12685e10b12181a8bec58b1d51095605c8254a2f7362c30286eb0d5241a470a51798036005407651778d3239928bac38108dd45ce2f682508c7318e433b51718d5a399289fc0c104992dd631f8481052d2cfe196860505fe362a133c349064a099a599cb75167e45045994b7596ea450489f4b7597aa0b945ba516f85260b628b6c1dd069e22a28b5c1dd069e36928b4c4830c81459e04285d0a2cb0a5c31e86cca2c718e43665161852a0c328afd14d0dd1457600d800f0189456e6ac880d14854566189835ea1ff0d1487f87fea2af17b432186d6a24b0c4c89251558cc6362a823c7d50f22049482351539b02296a8a8ca5b1b363c32816c35f1b06296a7c0cd811f01098e8168262a29f06f403d821ea29b1fbc408514b835606b410b5147a28e30da8a4c1bd018209428a3c61d1631451601680c4a2870a4416d514185c60ba45b0513f85de2e6a89dc52f1cc943266ac880d1fe23e2c06590c8a27302140bb512b80f605da86ec305218943263088280a12305643ee50898c6a1aca838c4ff081127ae1a989eaa0a3002c0764f9986a23e62826c6351f861aca7c1c1dd1e3a09ec1858f829f3b173c10e475b869e0774826875b102a3de47c586810c223e72826c3450a4a3fc40c380cb02863e3e7c78f1ca08f190c6b34feb830a050c5be90230dd643727c7c30b20453e063c582c68fdf0c843f745e98522408a136c26d0bd137462c28dd09ee71a6c7b94df5868a41da166c2cd04ed36666ce81ce9adb0a441864c99844e363c1278c73806e160c0e74c718526319e32b8e38988705d41f34bf19ab22034562830b1485099e113899710221d54521426384ce0bf41314b9f8d4205842568eeb099d2e262c18250957f439c2748e188ccf199c32b80f4954300c40bb42a385461e4252dc31909f604bc0be4997864214046c08d63132d290e1a28d6c94430cf482649978af2366436a485382a20a5a428c03f1da51fbe6c08d630faa0a843c847718cce15a23b6c09f03df140419081ef0af10bfe129824f006e3ba2152c37106d6128a11fc6650a1a023a07ac61f20e1005e00b82a4811f0cac17f86e08077327c63b80f518b100be15a803b056500860178214802f023c37d80210692023c1958017047e0a2c81181dd02e605c40b082d91fae1fbc15a423f811e064c3828c37140a30cc0698f8e847b007400880c282d308843a440fd867e407c3a44017986e005c047832b01fa0a2c0b486d905fd06ce2928345030d05a600b8021011e0cac1a480fd0516064c0b48f81157e1434370865d0cde32640f48e6f015221420b4c0f3002e0084047832b069203f40d9828b22624094895819302d21434370865d0cde310c737823d17e2296c8648852847b265c42881e9193106ce1458b9f027205c40618e4905b608b4167416981e6005c0638c6e81fb30dc8958017032600841a4808f14861b645c48017011e0cac17f830b01e600840b485ed18e6288418e823f0bfe03f409e9047056e175c0d98c71047a2e64361876d0442281a07ec017144203f45f88770847f03cc00b802102d2023c19582ff061617b411f813d056e1624305855b0bc23faa11fc017144208fc07e4a43a256005c0c980210692290c5508b8981522b4a550c08f06561434370866f13ea005c0c98021069228843b88aa117122fc60ff820b18ce3a2c6384b89802e064c0108349011e0cac62180fd061644c2550c0f31bea002c09c8b9f061638dc6454a43811e27d400b802114420c745f890510e9127d619586710a161b8207ec017004227d407e8105019611248444a21954228841758ad48ee3290c4bf8a5b067e407c429423f863a2fc43a4874d0ee2) (q (ReplayFast.packedGroup 6 0x167a411c1bb04a1167e2b3843d8da214046a4859f087a0a941b587cb1b02358c93c8b090af21e447f78125013e190c2f691211139167e152859f0f9636046b1857908063fba2cfc6d10a02352221ec6d109aa0a941b587cb24f2224a152c6d1250e14041b582a520ce1f2c6a48566854b0a9444e42cb86da0dac2e7808507c50a9641182a50da24a1c447850122a221bc23188250a2a14ec3e487cb1b02358c5848791091a04a43b586bd06da0dac68e85650abe007421d843d1a4a326c31186251d0a1bac1398ccf1a4e33dc2cf82ca90df121c43792870d9e143c6bd486f8da2140428888630a761f243e58d811ac62c243c8886f091a1dac2b2855f06da0dac68e843b1a4a1bc4311486f86d61444368850110c614ec3e590671139218e943856690471b441b58d1e854b1b4494385010ace208c36892870ace0a9404f886310de0dac19085010a2a14ec3e58d631fde3cec2f6842b1127419c449486f8a020dac44b92890855218e45a86d1250e159c2808d49016614043e58d631b52358c7f785ed10aa43ac43742a58da24a1c2b3888f0a021b3c945928d013e0a942318715250602cc42a83250a2a363c29d88630f92356470b8197107d4a0e3689282a51b1b4494385670a02208e2bc8d811f910a9636892870ace0c84280836b054a20b428a853b0f9636046b18b090f223cec09286430952208a91ec64924790a9604f92870ace4a2c05582a4a5171b4428092898bda3fbc40487871a910a9636892870ace0a949448509116a14046a483210f96358c79d889ca5131b44943856725070a94367836b0a1e135483387ca854b0dbc1b5842f112e4a0c0928f7b1612224c3a8880b0f22190c1525283a50646c68d88808a5070c841b583710f223cec32184ab11253f263e58d488edb11843b646d18da2223a44dc5150a7121a604285d28edb14147e446d188920dac1b6928307be020c3688fc90a0a20948a8876d11351b4643488948acf15942af85570ace1b42434c44f10552096412801710d14a1e2a285491af54a0e224836b0a2a4a143e58d811ac64a0c2bc8fef013e17b42158894a50b140429c5283864236046b184fd0af14a06224836d06d60f7c22a844d01062082833cd811ac6419c584527f81060f7a93ec52f238d49ee6cd8feea4f336046b18b0909221e42924c36b06e2140c9248bad094949261b58371249149de2948d7a9f930dbc1b58fc9085217b493ac09f03e11db61b7836b06e2142425190730852190c2f6876c83b712440ed4d1b9a3612d466552738bc2179413e52718aa2156c305526f8d921742936c6711de949ae36285850db239327b1c4a51ec6129a934c6c31481499e3618042a4cb37c405f8ed09763081c6864b6f8b660e82472c01711c92ce62d582d892eb23740698974965f2cbc5b78b3905ca2ec25e0c36d1781127601f849ca4c70164018820d010d49864b385f31299497e2d285b1043149763638e4c859b0c2c166525b866e146470752598a3213cc8dd5257864a265a8e8c34f23a1495636485d6a4a71e3c3c387c2a4a30ca46b78eb10c491d8e3b18e58a49f436c6a3524d9b022c2240ac517102a3df2925cfb51a8d492628184a289c713a427184a2a48f149c7a55245a48a252422b894ca48b117422d8be6a4870cfc80ac5172029490628484a2a06f40dc3e5523f8a06359a846c3290376423291ec5010a6a36cc3c84e71961239c40c34ef585163bd291dc6651e890ea62d483a8a47317e477952378bfe19b43705235868a3d6a919c5130a7148c618c817ca2d30d0c80b4c6189fe318285dc3552175446609e9118a1ef04d487b505b845e416a7a3c29522d106be0d78f468597014c1654aeb867e2baa701c5171c0614e2917c339066a0ccc57d51ffa3fe46e4916cc550782316a915c31f0da548a618e817ea44f058474a500d827a19ac80688b0930f145c28c8986a44b0c0416d4edd95723f1454b4ced82663b720fdcc4d03f633b2501c5170a32144c50151b781a246da911c5170a32235a484c9091189185e0688616a443004c00580c2a3ab475429d521f952e395c5575087884a421a90ec2310bd548068ff9200a4370c4c7075201a402314290cc4e909c6129a90bc31d02f93d1619586e0902b3d1440a5015a02a14ea90ac5171ef9484e18383010565484628b83391c1d43a6194824f21d2094a907c3391c093e6e7cd8e3aa41b0c2c14590a2a417003c146813721691fee23e87faa3cb0a3c8f243c5878a347a3e0c4f50f81482619481c703ae07541585207813e4816189817ea3ff47fc69083b91a55480e8ff920198aa0edc62b51ff877e0f1468e51cb862a0b1a76ec4811db938260b0885c949f472c52788de871f37c41c78e090b160ada8fec57f0b060aca8fdc4f309de2f1a8fccbbf015625128fbc33920ad47d61a383491b89075619481d4a3e70a340b751f186563f1c37050178a2e405a8f7cce119de07ec62751ed8a1a109a8eec1ab23b91f8628c87e0a3d702f400f47fb851a1fea8f4c5891e2d3b761468edc848314641208184a3cf0cdc1af42d585aa09ea484c9031442242257ec6730565241657e90091209479632f8e38a1170ca484551e388fe1a8c26651e19b0205fa8efcbbb20162ad28eec1ad042946e66948d31077e3162843c587210d27064e091b913060ba44ba51db86a6) (ReplayFast.packedGroup 6 0x10d621a8ca9086e34b221ac4350872327243dc05b1d5d21e62798517113d21c601a8ef890cf165c72d4865833a1c2a431c57d0c111ebe40687ae90b32c4c30e8c30909b11546a44849866e0c4c27a8847a1b605fa420c01104a6093c0488de2907f0d3486347f986160c14158459f807e3b447718ed28acf004405b91ea8abf00442c48fe2880711445f344018022476c07a404998c6311463c8c7b009231a21ffc3ff080231dc1fe8c74880310042018d1e87ff34cc63f83ff1a450046008883f250e22b428c88410aaf0cdc244c4f506d911963d78d551c2d007621f876a8023218c008853310ca122400e8465003a00442858d7b0a2221042a1c31309ea0dae19c8e1a803b1224420854300220dac4338825003a21c41768846891321042a184f5002214cc432889b0f92203424488bf10f24854177835102b21a0417a88708913210427a801111361f2c6c08d47024a2272232c48911790dc618984f505971154707401d89120b2c2cf40119082065445684f50022326c452801d06720db629c87d30e564562012d01d0fa61cac19c9158803b22b42a188bf1126222c3e587d31b021cac2b340199b6e4062008c36d06e214c48e38195115a389c0089075235605643ee8191004a1c5400c801d207e03b42ab851508c9155e1b6836b07ba1fe2232c195115a13d4713889b0f96360400890752356009438a8f290a1a0644420855f0aae174c82a916b08ca0bbc426456789ea21042b38d470656199409282b5056e0a2c43d833305ce21240dd8f1110b136d63418f7c9aa30a2c5624ce38d0235e2628c3390a2e291e2798e5891270094389488b89ea226a432c0251e52389c28587149083222c012c199004920ce17c817e847b0d1c17a4025832608f437d8024847b06744568f8309ea224c11e48198692369211ec53b0f923564406823d0022006400e80eb1c86206441988651c2e2102419cdf50f5e20ca45bc517106d21e645f8f3110f10816671820518a120ae7b587ca8f9f1f3c0fc901a847b066411e8449033a22b40c9882a914b145c28988a490d337246d445f389ea14ea2b2d15b1b6908f60cc823d0ff215942ab860b116e21a42f98d3290d31c1443448b7833a4a0445644458686187406a8444913f1c8c36a41fb83f6339a2b3c567113d225619c86e910fb35448e54855866e3c422f9c5f3116d20ae415883f10aa034c3e04835813e044a152d1e10f950446092809f02f500462b2855f0022188a012c543116d00469438011054a22da008ca471d86112494388ad004a40fc008850d08c63ca443e8def1069004694388ad1d86291c81f84f5021e044408485650abe18941ab844908ce3f84008889510aa14547da900a80230064008832d044e093476b8276a07f0684236850d1e51291e2a188b70df6291a7c1c5170a322102761ca471c4e1fe4434c36d06d621a21b7c727031108f62b2855706de0dac11e842908561434304486987be157c2ab836d06d621a41ee4e85866e456272cc3151c3537be27a8dee9c4f150c37b88b69c233ed452d4def8626496a693c3331c21167e012859e9a2b1ea43e64cf7866a0d7a45dc44d0a75219e2a188ba909b219c805884c912303543e0459f8b3e2242667c351207d326e1b6837124f91eee52d87bb092d1dde11180df0eed31be1458b9c98bf0c8c7b74b9d8cca22d619582b491470a2c1a98b9c913b0dac1b8850b094922660dd82b6912f032c0c2481d8686380a40cc8191c2e2072449c4551055223e3e58d631e1921ce1a990d4906f116c29d482d82863512412c66b2089208634092148ff3009444745f3912a17cc42a46279a36341a21ec527099510ee1a487f8821b0444237402586d62084412882d087620dc108882103ee33bc012875d0c4e39640b991b4804b0dac416843b106e340c1098ce1087a34540fb8e27004a08d4637810d047920de1b58837104121be13980ec887b10ec088836f087a106c1b884eb076637ba21ec43b02220ecc21e847090af0d4c7c1482d86da341c1b5882d106f344c1db8d02905b0ecc2ab855f0ba9209668583b51a051db668f83b71a611b4668183b91a0d159e439812f246110ee21d882107721db2247c52d09d51226331848888770ecc2af836d06d610ec9018ef718b510ee1b68c57073610ea244c36b06e2465221dc8a3105a157c1b685670892317c62b86d1104a15941b8883709921444296862318ba22b444e8489091e10ec7618e0a906f0dac1b6920318b60ecc2ab855f24dd20b62ab855f07660dac1b6920318b617441b884a309be228c36484c8904b159c21ec36f06e210f22b3c36d06d6159c62a8c57076a31622b3c36d06d6159c1b6836b1a3e0ee469445478a320cf48ea4543a50e0a9221ec5470a8613aa152c76d054a10f41da882186da341a21ec43d1a151db61b58d028da30dac62a456787860ef468e45418a32494c8f3452ba4f62c22245c1a703521cc221ec2a50ace0ecc21e846e88cb20b47de8856887b112419085010322066441f925b11150a9621e82a50acd0fe6245876a854b223c152836d06d6119493f42a58a92004400e888f0eda031415286d1104a49e43aa854107f220846bd92770a5622646fa883687f30a94280840307f23fbc3ff88090e522c24245876b0a2235ea412c59f113915061b7837109d6150463b459fa492))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc92e45918612164220ac4151a453f862fe9068857f0cec15f4fc78b6a4282151c31905453e0e09c92089efb0c1c9064f438a5a37f475d8e7c9e1f0a4c3204e0189aa380491a4edf865a18147a14e61815607c26aec357061903de18983370a3237bc1af80f71ab93646189924e9acf01ac08287370f9a13526b0c6e10d961c4a6a9d175024a486267ac33906e1337628c8d60998b0c648044c79862613fc0be454f8c9e191c2a74c698a2a494a624c3130a813066929835e8ac3190c2b04a598a020c4c1af8a5920ad2fb627d874e97d70c4c7874a598c861e2c67a82b694ab1e2c8e545c1824a1702529cdb3246529462798a54949f053466e48759fe243ec7c54561824a48fa2acc4f320ad06b63c78787109906ae2b08559035a06ac43a916693c71e247884875a2961b248ee8173035a0b7443a82c5858a33124efc9df035633824efc1f9035a33ba159cc1905651e5e1e0879692f31b2416c4963815610224a3c5cf0d99239623a87ba9153058425645ad8cc6359a2adc52d22ed107e36485d287c30c0416b42a980f606f410a42a58ce23b7a0f7c5a91d4907562288948833f07742c94197a4c223e2085c33d1f6501261a485f1044e35bc6b98049013e042c0cb8d5303aa072401b81af0c222c740cf80bf1b1607bc0c984f50552145c702853b05f20a92154c4f507c21f2c154925717510f8629d884d24450aa63e487cb1ab2495c50a903312dd07be0c9845511a225a41338966833f06641138d7300920d246b78197201e354c01b841e832f0d2419182a90092092c15b822721261614087819714a6064c7fe41978122092c15b85850db2089c2f08ffb238231e2087c27d117e09da085c0490552042c087824b2225043e1a4810b009235cc6b782271aa6403c0ea80371b16066420f410b869235bc11381ef1aa6403c0e4810b14a21c240cc83e08217089c0f78049069217c41918d91032e067c1f0810b021e156c05a419f8092089c6a98037069235bc8078d730646067c2a5841f017231e44d2855b92f20f9220fce3b1ed6322a0cbc22703de354c02483491ade403c0cb9265033a0f820cbc049033a156c20f819707c1156e08383e0883f0d241138d731ade01240f7900f1aa607242f88037035e2c740ce827719160164033920117d62fb413389de87c3005c4af41ef80920d2411383232126364415485f104960adc2c281ef01720304212841f0bfa31e40d78c69134a25e445f8b1d0b4a497c1f0843b0f9e0a148ff85ac83df0aa4024824b056e161432185ed013e0d243039273020e07bc0ce801683df06740f789628093089c1918ee3049a22a42ad804890cb1814385455b838e16241a48ed7103217842d28c6880930d246b78323044e09341538ee31afa156c36680488ab70d2475188190b6a4832024c3490646089c1268d7d038e35bc4548c7b1ae6322c0708049125e239c17589648093067400b8455069235cc1138d7d1152322c065804900d6067400b80ad8a2a040c39b87cd0be501261a483231b22089c12681c70be235f46b988a919160a146b78c7b01c20a9c771858921260aa402488bf213236e42ad85b5015a31241f286cd0196071c2c488650726181c8ff870702ee050c472924509ea391c3f089e291cb005c4a340ad907e02b2024c34906463644113824d038e17c46be8d731152322c1428d6f18f603841538ee30b12424c40c8dd3163a3a8c624886507ca3b8c1a48323103217846258227049a071c2c48d7d0552181c1c9870723fe239402488de91530c8c113834921260aa452991c10abd01264c08a4f115201240558a589893152c23690c108dd294e721805f10312946745880110310aa6113832306920aa486b830c85530d241138323055244b46a9497980c2019c13b45ad8b5a25e2154cd730692089c15485510c06398413b8a5103e606647b54a51855215f40ba9026840b0814103820b189116b6529826714a10aa61a48d6f0552089c1919093006a17c40d785e118d22c7444e85ad0b4a10ec0838e3b10cb181436688649ed7004c00580c49e5320946f888b09df3083484a4ed389f21da230bc3371e1e185a761c51b08a60e6c2234ebb845e48e2759c57f1b7d3abe6fa8dd5109905962408165099939f635486a30ad1396e27a901c9cb3146430b4e35862a42fa2afc2270abd38be1138dd70abf09dc6c7855f0499389e2f689f49aeb36046b1904699eb04949264ccd9ab23512202cd1508091fce6c08d63161235d436947bb89f604bc3dd4245848a0924186475d8b4e18f42b441b7836e18b43ae87f30d1d0b1616282c119e9331666682c31989385603e8077003d21be02f886e9bc70adc7689120875701841d54dd38bc216bc2b44d7b862a479a6aac4ef0a711f1658487c50af11ade2938eb28d631adc6ef86b09a9300e484383970b161b82691c5e3012a0fd2008c01123a1326e008908a98ff00448f84c7b8022416263cc01121791dc6008877098eb00448bd41638022058a132c01104c903d600880f48ccf0044333428580220a1258ec011163931a600890b898c7004475d459180221642622c01120dd06be00881ae97cf004473e48bf80223f8a45ec011206122b60088dd2914b00447e340b5802202d244fc0111c6922760088e2e9127004470a4569802215a200fc011003d222e6f3855b07e9) (ReplayFast.packedGroup 6 0x1d4c427829b220a27f214dc84f0ea62a344ae8a9f18560ce4450831504b2005c8e58b570f121e2c290880d1b02358c37486190c2614043a7857916121e44050829b0a9e1c7c3bf4a9f92ba005c5ab82ef153e309c1998c1317252a7e4ae8501002e2d5c18a835f20ae38d48a89125153d2e5e1948f6e909f06846d48bcd09e62a344ae884f159a1d3c19c8c30909f0c54279895d08aa213c908884d172e1f2c6b987ef16b943467dc8acc9b532f344278333151a2e546a9c715182705647b9869b16f92a365468c24953f2fec3c58643182617b46c085791612027c6a94a8d8ea6213c19a8b12909f257418a835f21a21e3a3a9c753179a3094941895d249e11544ae8193109e14644ff484f89e627fc29d87cb064230b47db8d811ac61b4c6d98da9109e2c243218a8d024a317c54f833d0a8e05140a587c524b118ee31d84eaa49f25741928997249d4a0e612895d2506064c22a84f30dfe280c29d87cb1b02410456647838e421e0a941c1930dfe27fc1338c30a4f749ec45d50d18f0e41ba6eac84d1baa40ca112c721044922de93d88b69623360486848599cb235643e4906e88bb11747db4753979a064c42c895d2506005c5888b5713fa309c6c287531c2d4a0e4ae84f3162646dc4ff48598326257437f8c3113fe0d1461284f310b21154702528190a210ba93fc15911453d467a88c52a4f71f2c6c08c528e5b14643968e588e4f113c0698726a4cb49944ca4b9786720ccc5cb527986be1e246ac9277a0ee27fa937c5f70ef31f9c3bc47178652094a1b3c3670e2d153e1b3854e8f8b0d9c3e2407386ce01ca004c36700111de61b387788f070d9c3c147d786ce1f5a3c0c3670f011c661b387188e430d9c390471b86ce1c6a936d02302e60872932cdf515a11b5e27c86510dad1c9e3938ff0a4c30f742d99080a4bb2c4c28a90d6a4b71fbc3e5524f8f9641ba358d0930d61212622d8bfc888b115422240f781ee21227f5c9970f95215e0ee885701963faa3acc345159603441118f410d021d62504c80d14110ace19481bb05160aca926c2571b15301e19c8311180d1c8e3918da89b673cec6d98d54a2a7454c3e55249889a1874907523786424842888d11106bd488e3e49284a41b36cc45d42c9868a356440682c90efd4826145877481fb13fc07e9204a4070c0456251e78eaa20447bc81b309fb1a040a1823c89bb16cc8f343698e921f243ff857909fa14ea1b3c4dd09ea0da41b385151d8947fe8bb81769deb0c8c77a51f18cd6317a8f5c1252461479e6e583b100c21f728f0c69d0d2615a2352c3530d4a1bd2859c47f2165477630086e08ab7056c2ad51d5847210b28e8c07b0bd201d400f51c788c62afa68ac38108c6138c21448b99a2a0dfa455c8b90dd1137626e88aaa3570d6470e4a5389e6294c6d4505d8c86362a6bdc3d91a5530ee7c588b988723fc22b0cd631b022c242b087909167149c7324889915a007c1c684a490ef19c46c5486d87263cf2430c5b31ca121161c48fcc907b05ac356913a8f7719343dd4831851630ea414c28b169113760ca84dd107910ce1c084330c8642bc27185ed24ea386226ec4dd0df222e441484dd0e061c1c0698889116611947a088610d021a1443b82ef069e21b40cf82f3108920a60cd882889bb20c426e819d1111223635684ce9063148c41844dd8a020da41b3852309ba1cac6bd47258d0e0cf40a687249063066c0ce8831111a0c4c82e51958a5e3d2a8bdc0d501a6269a8bbc5b310f5063e142818ea2e3005c49e50eb889a25427d8c34f03ba09e41858774916b0a2c45a44d981a63ec40c24445a1d61364222515f916e1fae6db8cc48dcb0d3c7cf44338a1210cc3c8812510121b943f550738a12198c27184a320e611ec8a5c5f90ad1444e28386e09c6707e471950f184e6024487850fb81a6259217ec2fd046e211a875c34308aa187470250d7866a383a45bc4f1116d435618892109b270c1c6c950c186ae36927e3c5a724dd38be2c285e30ad106ae0d58e2e9e8706ac7a14e15835638526e9c1ab1ba539f60d58e7c908306ac42045678356159a200c1ab08012dbe0d58b6e802306ac0084c7f835631fa714c1ab1c511dc60d58770978306ac5e04c75835631d20b1c1ab02c509960d58264988b06ac7e340f5835603d2333c1ab0ccd0a160d5828497cf06ac62249df83562f9a45ec1ab117922b60d588ac914b06ac45240b5835602d21d0c1ab0741224e0d588928ad306ac2b4401f8356007a0dbc6bf036d06ae4ef81aa8eef18743bb48438a4e372a0d5c1ab108542fe279851508a221a285ec69920e942e619b8a46a1434444037508b824a129a0d6c33509ea06b41af508780de1ebe3d78788a0df13cc4264dc989e6372478650698652377a6cacd952469419e0df82089823402460850598a1a1b8282ac0590062163476a4717822a013438b4e2b8db238aa823c2911f2141160338ed6a07f1a5414982daa0630ce428b915ea03b0944428842a97632ec46734e2f869e089c13b81e7065a38bc6b680b49c5f0cb41a782271a7238ba3aec52d0eb9406e1a7830b0526043a448c4551121293e19e8a4e880711342014db58a2e36d20edc02903b50b3618382cc8ebb05848b841b183621d722d6c50b0b5905962978164a01f0d1c2c94f3d8a063cf27fdc32b24d93f8e28692369a47)) (q (ReplayFast.packedGroup 6 0x1344388483d8eda2d021fcc4f50a2a02ac1f58c6107f20dfa3b6c4550a661db40d0482181ea3d0a3b6c76d054613d442687c90f9620346c090431a8e04945c6847921da2cc441e82ef1042303a41ec4f5109a1db43e4880d0f9636048218b8d0546351c09290ed16620b8c41e82ef17092cc62978b4f05d22cc40b5883d16a639925c6c76d0a662eb438984f5109a0b8c3e58d8114b6056c3e48dc10a2a14bc8d580cb08d20bbc5c64bad8eda14cc38984f5109a1f246e085150a5e1db48d580cb16ca0ba40ad8b3508d31ab423489ea96ff46c479c476d88aa1db2410c8211ca91db6299876d03412d5e8418bad21d91db63b682a309ea4b145ab8515109a1f243e58dc11b024a0c82192051a8e296c1718b7f013e04942684b57865a056c5ab52c589ea21343e48dc10a2a14cc24f8710a5071a841a88f9902d63f4c74a80cb1f563b9423f839907463f9c8ee84471f4615a418586110bd51db629981a109ea21343e58d81208648146a3809f024a1db45a684d182b616b4302850d1b1647743628e55099e05dc26890fc8edb13d442687cb1b02351c09290430f923704406852f0a2a0a8c0ad849f0eda11e473290e716a71a0490a8b528edb13d442687cb1b021f4c39583130eda48445b6476da3962da224fd1ab0196056c34c907508d3133c3088399088d0a8e29992b709ea127c49b891308a2145429d87cb05461db40d042a39b02296c49d9231024a358c18c87d912860a8c3698d750c86142425484691be2339a24fd2b703aa14cc24f92b725064b1496482ef11a54b2696292b7250614cc964847910c246ac38952c989aa1f2c6c08a5b258f0bbc4ab52899f324a22962d2b712394a0e95b84f5123a4b143ec85150a761f2c6c08a5b05c64a0c46752c589ea14cc28a853b0f9606841718d8114b64a0c23c8fd325871fbc49952839256056c9418e94935f274c52d89ae8fb311e4285832d0cc616b43ab8d8b0fb14b0675789d2a57f38dc89dc0c116b13aae26684c902be3aaa5c9d13b0d3a2e4a95ecbc914b62d1a95dc4e923d92db65b68a5b1845124665984911a052cbe8d481768edb11bc0ad87130e2a0d2c8d58f91065a218435186a90d5a12f42708fa316ea34a43708eb11dee0e843b68b2e90c3056c2978e5510c2132a95cc5830ba14ade22a92b58a664ace2378d0aa56302ac5dd436b8a2e0daa957c0371c754ab652d8956a5573314918812f176d4aa65df8cc5168d4a9e5e48b4722a22f9294fd29f12b54076060914920394a961c483e284ab05540af8849113e0952951ca5b12254a8649d895705d224aa94fc92322a225ba94ec91d12aa45444b3529ba3563e64359441b883613aa8eec32d0cc2477294cc6991f214a5e19685c30d963e8c3704b5996b202e400f5295889a253286bc30f21ad4a4e1608cfa9253249c1ba89289abb089c6ae4e238aa215542a982971c4546ee28c91ba9f23133c789d0751e261f7214ac2951f214a468bd8c92a51f1a8c3548fa318fe40d475849b5936a27e2946c16d02ce007a170cec905c14a2e22d8bb8a4934924485528992620bbc488440587d61012943d22725073774454501f8672407c3e4520d925224ac488920d1e194a0670a81769dcb1384772516d8bd615a281ac30b20690b8614582e09f43180c2fe856896b32d6400f4f6589e613bc4ac4f279eae4a02618c227049930b65c08068985719946c54c278d8a0ad25ffc09d1f560fcc8f04aeb86720d0c5754bfb8b8617242b4418f86aa063a5cac47f09991ce639c810496af44ec5ab8756881b103407d4b9388f21dc48f08b5d871649025acc89f0fb52d5e30085fb23c12c5e6ee8f131b492c4e29780e516260a12320c47f0c812c4e2408f2695e3058477349ef837601d47d048b9917227ba424c15f10912b361489188917322e44264a038d5a058411e49fd88f214247b249b58ca219244dd484982aa007a407c19317d505a614d8beb0e0e3094407829b17d6257438286fb02d20d1c27a8193159a30c44ff831d1f4e1d245f88759162505a6424834909ea064c5668c31172a27fc18e81691f4d212627a8acd1f4e1d24578819313fd203e14d8beb0e0a1bec383895d06c22c5c11380490326203c5ab89fd1856309c8ad82e50e922e4c662916d167e2fea407c049044e1c1437d8707064e2d6442486051b162cfc8b58f1d0bd2203c8d38840909313d450188490a761f243e58d8116ba2fc44da915f13d12d765ff8cc516b92d665ac8c2d05ca2e5258bcbeb05361c1c4ae8193184a27fc27a91b716252bc66ac880d1cb22c5458b8f3115e13d3e3fc8f4f056d49de206846c9093212461250d183ba45ba1b7c0d306dd2fae4ae8bcd21a227fc19b8beb24ed49e6230838107bd318e0f48c62a1a30654868525d9fc215a2868cc2512ba49745e690d105360cb427a895d109a1f2c6c0904317fa181427a9205013e363a92ec95d08aa2f3418984f524b949661888d70a49f053c882c7450011434e19c84f50e9d3e8e30085fb0ad13c8e6cf82968c7b0b3c31e90d29b530c640bf48379cb235643e4851909e220da14dc29b185d1ba66c087cb10990a6e14d819d0dd12a7e2c58fa2951b3dac71b48a18bda43f2427cf2305fd1d4e6cf919c8e3f0e3425446e9853625740ca8bcd062a27fc19b92788a9f0dd4203429b85360d743a9429b92ba) (ReplayFast.packedGroup 6 0x3a546be824d0bfa084c10691e111521b34785836106193e6e04681930a6611bc22a92909c23023489b8f0d011a14cc7cd86cb0d92172c2e28e11013e030405c884902ee3b947d5846f024a21247cf8e650a22115481bc4f51f9b40dc29d4f9f872a109c7d088851e8e05027cdc325204e087c10e914f037e384405c8243109205dc1b08de916b2078c03389cf099d3c9679282509eaf06ec8658d7c9e1b14cc2388e45a48a342a514cdc51c8a133a4c2ca290e5a25f44b98f0d130928a65188a391e1a28a2791c349064a390c21d8f231b3e3674737889c9e470d241138c8b1c8600547914e9584a616241264e1188de03ea256cd391f4105b60f3816d0959324e11380eb1c6e003412682531eae162430385e11f3d2dd65ba830c984f034c3f04b5388aa2c4c0688c929627111450849d188b62c2a4e7d1e1232e3ac2494ceeb0b56438c74a42d19b8a1b242d582d1099d20f622d8a568fb3418c52d434b89ea3842151c0df2375023604682a30a660d2c15287148697023415185330fb2156c6fc408d8696023236dc52f02b6063a046c5330e260a8c3888665011a37e429783550be2056c0eb818e86970d2c04685330e2a0a8c4e882270a6606848d58fcd21d10d2e151808d1bb6221407a81c9044e0ca42998b130c06093a152c50b054907d61c291d8811b023449f853303420a8c0fa87130e2a46ac1a58d8b0cde11a4494434b8a6607d4151834b0a660a8c38981a123561c54389892910c21a8c35484e10db63e8c1158c7e83eb0a8c2998ced0342056c2978329110a07d44e7871118561994824883d08da1a743648fa3184e38747cd8b52a0930234151853303ea1c44615928b08e2342a6bbc3291aed3f3629685fb0c022c7473e8dfc9f2313848244f8782da059c5ac4e41827a43b26e6c333066a240a5d6c3f31d011f663ec8710811b14cc0d08bad0546089c194815b19da14bc0c781c7227e02325d6c08d175a0a8c299871318561c42642c0f11fc12eb629982a3011a06840fa91ab12521a8c3548fa10e2a1bac7f0876c92530d640ad8f9112521c520facbad0341023629981a102b60a8c676852f03ea11e409e8e65099616cc0468355031e387400692811ca102360fa8c850a6606840ad852f1cca1a0404684f5252a20544b44c858a660a8c0d0815b0a5e399423c84cb0b66273c1a58e512355310e2268952971b16cc2d383e483eb2e34299846d03ea0a8c29981a102b633b4297818f02720d5470e8329044e424c38a87130db601f40bb46db82b621847c884e109d21bac3548fa30bd631fa0facb8d0a660a8c0fa834b8342056c676852f06521c54389834b235624a435186a91f46414471d8b530db619bc9478c9b054e0bea5a9d0511e8a138426583a5113e1c5a494c15b065241d477284cf220216bc73a925116a63d120facb8d0a6606840ad808d054649146698713105207d4950838f252624a468f4c278d8a0c1c9098c271e06310a5c6c533054606840ad8ced0a5e2e341138355031e387409c8c8523992e3629982a31626023427a894d249225a241ecee510792c4e44281a10dee1a648d5850f20ea2e3407a861f162604e458344698dd611a25a7c67316b9019623c84c900ca39923ecc88513ea1f642858fa3252e1a7468b49cf88f204f4412815b1caa47fc8ca408d8a6602340d044db86720ccc4e7449f89b63552046c45509ea21343e68737093e0234151449f893e14cc389849f062613d442687d30e561f2c6c08d47024a481404f9043054614cc4148715169e181467b835f06662bdc17d82f3037628aa5a7cb4f18eb0ba45c1449f89ea21343e9872b06260a8c4188c7509ea21343e48dc10a2a115424f4c75a45e0d7a630c5a9099d2eb68d58b8da0a245e434c907502b64a6426791010b5e03b444f8e7501221c5a5a9c2a71c812d3e67b8b0c93a3362c337865d104102361aa8ced02b6387414280cb027202340bb49af8376082241ed2970d991db62868c7e89a3192482b44699fc239f2151c469127e14cc0d082a3107a11e423485330eda142c4d784d113a21f2c6c08d47024a3f340ad927d079a05da4e8c51509ea22ec4a6476d8eda20f423c846909ea0a8c4e88b530f921f2c6e08d811a8e0b8c9448125019643b493e839908862d3c4a844438a2a0fac226844296a7145445d8967169f2d5c177894e93a31db4151883d08f211a427a8fd313a21f2c17192c293a3259c28a88bb16ae25324d7c83d08f214bc28584eb07d211a48d580cb24fa39541cc8c75252a373241ec4690eda20f43e58d8114b6255241ec5151aaa25523b6c91d08d30a8c3b6883d08d226bc27a884d0f921f2c6ac8d81198a48c409290ed13a23abc8198bbf0eba2dc2598c12521d926be151846908f220f43b6852f08aa145427a8319109a1f243e5880d1b8236046b18cc5246205fc09290ed24fa39541cc85b3135e4ac46c28bbd0a1613ac25383e90cb63734065929a935f39543408fd3093e2dc47c392a889a3095c8414469907a1db4268851508aa13d442687c90f9635646e08d8114b626bc96080d320662f243f08b730a5a050c23444d1907a1db4299852f08aa145426884f5109a1f243e58dc11b02296c5e2815b0e2646ac065846905ca2dca268c76d107a145422a853309ea0c6442687c90f9637046c09231255605fc092809f093e))) (q (q (ReplayFast.packedGroup 6 0x3ec23790830702439c08c8eb10456224c1d185c707c508ae07d870b0a5a1ecc206821d03760f3c69184c8818b030405c884902ee22b401c83a5184d00e67a584cf00d214b42da9089193500d60df808d00ba14cc2388361064a00e43ae870b08da142c3ae832501f6058401a80f11b5605dc09a80c5113e025469c822b171a0e8c2e381e50b7108ae2858fa30dc217ac44940398eba1c2c0b08e21099e142c35386af1f462c4c37082cf0456224a01ac479007200d42524471837e023402e853308e20d84192846d01f618e437d850b01e22d4c73f8f6b1d9e006c11481bb04960c3478586e096a7142c23c84a7094a1b645a983e50b8e224c844822b1d2217aa5a9cdc51cee087231cc4790e1614b43d9821d042a17340dd8243061a18e45148f4b1cca39dc7c484a8945311e40b8811d095239dc2644471811a0174299847118e603ea0dfced7145206fc0b0807b16a506fe5148ed7011a0d8402e8533256e30c438580f10c0a45247f08f8705b61a9c35785690b9a06fa618c52d13d61ab46188f8705b530c60de914924be39d2514ca29010a4ada514ced7186202341b0805d256e3ba40bb8cef0df6362c286860501e23f8451490270b8e31fa514d1a9209a28a426783cf043933be046805d064a14cc82f908519dd3ba60af81551d9e06f45ac4b1788fe2c5a76bcc310a6611b2767c21f042a171c6ec42db85ba3b3c16d41bf837e087a767c29103c62d62722c1bb1e9d309e6e28c2698e73dac1b08c730aba39142d385a50b5620fc1548215237e1c2c06282432312006c14b4e4586c20c948a7821f204e0314121801b233938866ee8c2696a701d45a94cefa29202e4424817719de46a40dd9027237e3cfc6e28eb3099d37a66ee8f2b05b936ae1d281e300d133be0608b59145208541218de882cf059c8234c9b9b161c2a639cdd9162530c622a8d0a984f2c4c2d4821c96a705d48238b58962f1a9c7874b13843a4ae410a4b07843a28d610a85831c491ece29687b31b8a45ca41ecdad255e093a2e5c0d301aa26aa0ffcc4f03fe33ba248cd13040233ba20bc4911a310ab62c28f2481d3017c02a821c80bb023437f832501d20ab411380490692105c30385cb0d96467c39c90c51c6e3674030805d039e133c751824e8e73089c1928f591b591b2e3038349044e0c942e78da1010a087413981e11fc215a48f091630619172e3038049044e0c942e58a8d1b5a468412645cb8b96181e1a48049044e1bfc1928e430876139c6cf8d9d021e157c12780c10172073c42481df010a17860bb8de916b1139e21d8e430b620d2402482270e0a1bfc1928e111ed6367c6ce810f049e00dc76b8ed51e3a3882156c2ad0943105c07744199fde283a20bc19301190ab620b80e9011a1bfc0788607055a3f840c98b9f00ee01f45c08b59090233b40aa84190d961b247a38bfa8833106403587cf09ea115494883d10996137c27385111e4e14ec04f8738855b181c20b80e9011a1c1437f853309ea11540c984a10bc214ec3e68737107a1b241e982ac907b11b45cf8b8100fa064c0358705064a1f3c1b0817502e628d441e809f22f603fa51ac3dd10a23c0c8098f4a907b0e8c1e68a3509861b34774858d110a20f251aca350d8a12f4254850f09d62c1c11585e304a52c1e1fa91e104523a5251ac6cd1dca3eac774858d0ef620f61538c9a8c0f023437f80f1082e03a43038fe103262e7c20c8b8118961b2c3648bfb22023d1c27a8b59018203ec22483cf099e050c8bd87e108372c4c4d3440d84a2103420d4607811a1bfc29984f508da115407d809f032617845a98fcd134e049486c8c268bc3145c28c8a10894320f42f0441988aa28d220bc0e9011a14cc0c980ef0b9e021410f81bf043a409c8a787050dfe0c940788417074a37148fa86a102c23f9c4a3903f02ee0a4433e84a116b211b46d5441787c60f9423684191fc2105c8f08253099e44040aa889e81d34a1c04680e90c0e0c941a48b07032601241138ded061a465c78582970d9a15542ae85d4960f4a1c02486ff1e45181e04691370c0d22de6ac87c90f85181e299846f011a03a40c98e45173e2e0445b86c908aa28d430380fb03f6030405c8c730b06212467685d5099e0e9c5ac48b788aa02341b086ff01d2064c7228b9f064a03c47f088b702ea05cc51a8bb10062475c04384cf002a1a7434991e11f42163c583842b232e3bf251ac4f513021cb451a48b7970203ec625809f018202e44c384f5109235ac7e6460782e63b3c26745e189ea26043968a39147622dc51740e9811a03a41a48f0d0326172c2f080c1017237b44248227035e007c58b90f100ea133c364821c8bc30c946d081930692089c6d68c310bfa0c348f08ded008f012437f9287052e3c2c6cf86cd008e20622e5c3490092089c38283250bc23dac71d800f229e0aa442085cb03ba181c2b182971cdd17861a48227064a36b46188e950c0e0c342b185e122d6206414b8f15041a05540bb4f0d8692089c1928e43087616c40ef86b91c5a030405c8b59109237a48b081771f42498c1044e2d844e30c42af87db037a458400f46b9844e3c7421d834900921c141928e111c42172c02386b9041138868a780c5061a006c78591649c230d2411383251b5a3a5435cd2730c0d03a604683251e1a38447cd8055032603a47168e210d72) (ReplayFast.packedGroup 6 0x1c140b686a11926139a0e7c511119d00d601a808d0e42011c27a81610092064c1a483250a5a1bec4f586ad1692145494a8b7d052614ec20e855f0f96027c6c085790c99011e390808d0a66143c16d80470092064c43282551bda10ea023c193039e37b48cf80490692089c192843b0c06273c3a990c5049a1ce412286cb008d10ee1a48227064a36b43a990c4839f01241a48227064a390c21d86071b3a367c2d8846f1f42157c80e824f0172073c77c884903be178216dc50f011a1c8402481930692089c01a83250a6611b494a82db0e161ae4115919f1bda2a344b286d9049a462414b8d9f1032350c72346b99c8610ec6ce8d9f117e2d4a16dc04903260d2411383250e0a1ae41158ded151a3a5416d824c8d731c141a482271c22181c7b586b91915143e04686fb0dfe1c84299850f04aa02340c98ded006a14b439080490692089c1928b751aba465c2668f0b02e23a7c94e450f811a1c841928d5d011a1c8402486fb006a064c28a86ff252a13d429d87cb1ac62c44287852d11b2032c6f687e1232e356a46cc08d0e42012437d8533006a064c28a86ff252a13d429d87cb1ac62c44287846d0a5a390c70886eb22ba399478581431452151c02289308a1f00d494a84f5011a1c841a48227064a14cc28788d9067a46ec0658e431c22381c247cb75091d2d4e1a48227064a36b48ae919c9627243c06f88d6907b358c41e4b1191a6231c7ca88d4960f16a42644a03864236ca4c2c8d31f8a232246ccf65241a24ca45cc6c11a79223606f890c90cf2364476846511811c8601a808d09ea064c28a85390f923564390484f99760804658483d9eaa2c42390c90b1c2e2342326cda912411636353916e8a23296c46344d38d5a058416e44a19be23a0c127447188da342a16dc2db048910768cf8a8d00921ce207ccc9501f2313a207c20110cd0f5669183e28233046426743618f66174a067c3471a71033606780cd0e41092e263817680bb3f1452240358a66023402e8035049609540c98227064a0d8440c805f1c6e36b474a886508d220fa1b0c533011a017401a824b04aa01240c98227064a09cc1b0870b10ca362c59f8dad049e16348c5809f017221246cf8e370cf601d40308479160e132c8e0838107be14440928449206d0d8601a8533011a0174125825504e601240c98349044e0c9429686eb233e0d8439c80b91092133416e8b7486c314cc046805d006a092c12a81931bda1bac37d852d0196089c1928da101ea11fc266815f108217b422a814309ea21343f087cb1ac6106212ace43087616c40248227064a09543858d9d10ca367c6c58b3f1b5a093c33d8f1d2316077c05c8ef9115a21240bb42558876390c1a4832504aa079c5a48293052244ec2af4255864a0d24721843b04aa16c411383611f4211fc6458db902be0aba12ac227231609521b0ce43087601241a48227064a36b412780c104aa322c0e780151c4509561138da103be03d48b08b588497023401a804903260d24113805d064a14cc12a81611a7206fc125822b1f461c2c35691a71925092e12a8035011a10ec0f38e43064a089c1a48d390abe3c740b081bf00ba14cc12586230e1636742fd824f006e3b52125c4550a6611b401a808d1c860c94113834904aa34e42af8f1d0092017437d884f06c2092c7368bb11c8e29aa1b0c45504aa1d740468035064a35741488049044e390c1a48d390abe027c0b0824f006e05046b38176855f14b437584d284ab023401a836104560abc02481930692089c02e83250a661c2c8c486d9151a11b422a919f1bda093414b8d9f1032350c723825486c300d40468e43055e01241a4822700ba0c94299870b2312367c14b915d0abd0abe04680350092064c11383250df63574157822b151a37b474a82db9e420a5a157c08d0df613d401a83251aba14b4024822706922dd40c9805d0a66390c708846d08aa1bac703809f091e143c732815502e23c2c2548a2906e6391c84b88b8837f07a40df4255981230fc50684f11d5d08ae11383251079048e13982dc807319344fd403585b611c401a805d011a14cc01c819301de11b411583d102ea05cc03b807d16b2120467684cb024614b459f870a845711b40c980ef06c20c94115870b1b1609541028c4b055e3f945c042558a1a362c30283cf07aa387c8808e91099e10bc0aa913a845708ac7758b8104a30584446422b8a5a11b462583cf1cf2174c301858312e208ac20e80c11e3e2d6412a8068845711b493b840f04a100e60469137006a02340c984f508e20b6c02e853308da08ac296803907a205cc03b807d099612045ac4039832613d411586fb0a661284876875d026a04ec0b88b59074a00e2250c193045614b4224884d0f96417c6b1840f083a030405c89851e3e2d644248a03074a30b216dc4a105b525c62be8b888f670e8c2d384ce8e5b137c73441238616048c44f422b88aa08aa31cc52d13d517661f283df0b0220022dcc47f084111c604691371f3510362aa85d8845708ac396898085b7023422a8193252108ae51d8eaf12e1082e1058c4c806b023489b8034837f1abc16e411988fe1aca062c7f91af900d601a80851f35015e02b805b1e9500d60df808d06c201742998035018a30c43858d8b0c0a45247c382db0d5e321444940c5837e00d4046805d0a6611e41b08325018a)) (q (ReplayFast.packedGroup 6 0x2e645ea8c370e7e3004286835d05c62d7c5798e570bf217fc61282e905ce30cc532866523c2221436685c50ad11cc60c88b1f17aa30dc39f8c010a1a28143ba8731241230cc618c2f314c91dd6502873f18022c7c5ea8c3716be0bb41778a65186646940408fd70a1a0d743ba8fb10606188c2fc8d6097ab30c45ea8b9898631cfc6008b1f0dee30cc2c98e6897ab0ba437b8c32963f2c7c5aec19114092c7e5698b19066a278c8678b18963b35d44494af3a4761c4a2c9c50d0516164c7a2808f138e067a2c9c3570cde164a008c5310bf217fc4e3801101ea1b6475e4a67a1063aaa410ca670bf217fc4108e7d0cba42ca533c50d1e8a416c3b6866f0c423d0a504c66d16b91bc6094924e8b27197450480f50b263aec0f488a489573f8c286861f0c4203d4449847b0de2416421084aa83530d740d44a098dd63aec5f341a994ce06a45b049c78bf217fc5f347d98bfe1db239fc35d07ee0292398c28b0cca4824047463185c6296c8318af286c32c7c3ec8c1a855b0c1c144c30b051e043a127c01f115a2112052c0a5180103f60df81330e7d029615686e30e222f4c15680fd014a299419c8d8315a6271c6b982ed16bd07265048c3081630d842eb40a58322229c5028b1914ca0c4c292833906be3e043c4878b1b3231e46ac880d014a02c40d981891f163de408a804d04b6002439882c90c620bb414440fd855a072407e82a91732445412782e316bd093e33289ef037e226400d82cc81fb0ce40c88ad3140a02cc29284ff24521d246ac81b30312050c0658f8f01fa2e620e4c191055a28142328b18835f0cb4113824f1b1e0d5c2f881c9163a06ba154c1dd0bd20aa432646e58d36469c0408eb503ba17a410a87530dca0384677801e94cf2f541778a668553038c07082a9003d06fe11381be96270d4c2c982f516261bd2166c1330272007a156cbd31c46064473f8c37140a148c7418b19059a2e641ab82e316be0ca42f882e714ca27bc15642cd8322281461a83571ae62d7c1778c330d360bb43f78a650eaa0b32741d0a1186939fe5698fd91869388e7118bd29ca7050c06584cd0dd63dd2711ce23186d29a61968227035635cc08380e301c22d8c1268acd003e06f41768a689c47388c37b81911cfe0d5c7188e529cff30cc5028b191c2e1d546c08d9918f2027c09282f314ca0314734c2ef16bd394e1138b3321be17c40dfc9ef037d38c61138357065a06ac0838d8f1d2a34e47d180f503d24302711c19115a6281419b8d829c2339f485940c58376031251fc4750f7506a61798a3e834f069c0d4877e9c0f192c18d8d949b57071c00f454f8a363e32225c4f707d6112c2a747f386421fca6bed12f1af9368672190c5233e1ce26ccc4ff240935f60d98ff11ef2045406d8685249d35ee19686010afe1b82566c227069e2b326bac3e70b520f7a3e2c1150f891e0e0a188b289b32744483439f89e6321a1cec45509b10b861ce839f0f05058e145816306520b82439c69b20ea21cc2d8828b06a649426b3c22d003d28c61968d6690270d64196828b02c63ac415c88130ce228c26b3c28b1d62204a6adc28b05c1350e17c90089a7b288454b4d15869a215a677c1c501e90a4e226829290270a2c1a98cee85c3358c6c0881282c706ec19484ed04520d4c1458eb10392071c5f3816320ea0b843ee4cef9e9a229435581e50b2530b61168c2c990b0a2c1a8918904520ca47588c84860b0c2c18282b48f030a243c04c9ba01623ca649c1e9103107b60f687c8822306ec7ab8111056d32163328de5005e22f40b182f485fb0ce44f1831514fa0b2417e8fee98ff0ce41998b8698e70ccc19b89c2912f225c4a94ac3929a3e9c56048979f722b0a415c82b09a90c46188830f11dd086e0ee821a859b07745be82d90286225c1664c31901a35640d988750286440a616c34f1c61309e05988c2976303845d5c0e3003d2e26180899686d30c84278836897033c7c00f4b5388b6242a5a4c31f1b652cfe30e84511c0922ee28a8db711752c4e2d890e2855b06ec05a8823055a3d5a588d00b155128a622d8c4293d702ac05988fe908b142c42249298a2a22ea074c45501d1172e2e58b1285a324a416849cf8a12345245dc4f1117526ae0148e98935311540ea48d988aa4a52155c2ab22591e5e19490348ea70d3c868473f86523dda390c13b0e3d1b2e1e68d7a841b083482a44db866e136a35cc03502d119361138f1c8c0f1b1c759419f869e067a0edc57703b5180e1908d748adb15b43cb45e1840e499a2c6c335066e26a22afc33506720cdc4d54511866a0cdc4d3450f81be3f72273c09d003d10ee2268451175510762268bb886f3402c55c437786f20ddc3c142db8286228a151c73f00110a4e1a082a284ab0cd4788422b91222ad20dfc0b51af905b6279923681d3113449c408d910a19a42b4404787e6487201bc3191ca500d604687210692089c1928533032601240238161037e13d401a8515006e09546f681230e16219459f8d8b1b5a07748b58da116fa2104074809f0b1a188c7e389a50cf6179c0bb907d024a11247e641238a5a27ac3568122806f05840df8193069205b481f92871f42181c7fe8dac806b1c84046804702c206fc02481930692089c1928533006a34e4149870b1f4636b4115824f218a3c7401b8d98852701240c98349064a) (q (ReplayFast.packedGroup 6 0x258c3e283230d72268486691e69343395c57a4163964a258c3e281990a2e13cc19186b902c614ec3e487cb101a3cd486689a08f8b269c0cc87c489b32d4c26c49638e0a2c8a484c5570dfe078a42fc13902ed216e28c84f310f214e43e487cb0592360411b857889fb10fc76241e389fa066400281e309fa269c42d86b909e648cc3e48d5914421f2c1918f4905162bd242dc005134e1f1628c8a7f1f7a242a27ec1e3000a269c28c84fd21722c0a27ec00503c6269c28c84f310be2c0419b8315244636cc6ac8d45031212de11e8d810f964a1211ec04d0f8a05f20f1c0050aae269c591823d0df606640f18b151652395c27a8345202e2bdc27e91d283c71bec11e851909ea14e43e4880d03c61ae491a8b2483c7146427a85390f9235640f184b70a3224247de8a7b144229d211ec6fb16420a940cc84f50a3214e43e58d810f923564257803503c60d147e290171fe206cc340804d028608f4577885b118a29d2455c5191ab2203445548c5863a48a405186f182fa008c3784557800a155c4d347cd8a321222343c1610d5e0b742db84ce8aaf14642ab8b008223190c08844b7868e35420f1c90f1f7a2a120b1c45511890016002816303262c02002c00502c6064c5a041498c7e0a5a081c45b1699029e05580a9151501ce1cd8d28800b06440c98a2f02c6285c49f800514622fac289853308aa01cc35e87150ce227d46c585ed09ea17cc3e587a712c62ee2039c07301431bdc5ed407394622fac289845509ea28e429d400594622fac51d832903c624fc06a845520321f3439b87c902063ebc00280a701421ef4289888716ee2f0c34382eb08ea35e425b8149073601ca51dcbdb127e1bdc8fd884d14731f2c3768bdc945f064c0b18a2e83c70a2c0ac8ccf1bbe40443ee80972266078c0764a31806a064c517c93f11222aca115c22b128128ae0e18afc914315e47f7809f1141285e0c8819302c62f7c222893e8d772e3435d4813a526334a3fdc18b0ff514d622885348a9f358c6c083210af22c2436a809f024a17b46f1439f8ae249ba0b1c19102c504de3fd8137023e3a7a114c463086506b6286860515e505b611487da82c70d44574816306a2242a0b1c351035a058c0b68b21142e115426a82f30f961edc6c087c906b213d48218d47240a0ba4092809f073e13d435c850d1b1618143218671102611d42498373085e0fa42a7481390262bba50bc35d0d8714cc389439f95da28c451743719f6a410a0b6cfb914fd058e1a881ad02da0dc435c8a3b0a261b0c94287cb05e60ba46b18a510c860e7c2f68d8109e6058c6a392051456049404f908c8d870ca480c87cb1b02351c17982e9024a28e457c81bb1d810dc61b883131f72115428a906f0f96360480482f314ee285c5bf8a79027a358c5288643073e17b42798d81240a027c8908e0f066629d414590110d86078c4578efb1a2505b6593845520de1f2c6c08a5902da2ca46b18a510c860e7c2f68d8109e6058c6a3920515ee049404f82e7211a28da52ccfbf150128ee19490190f921f2c4068db505e60ba45958a3b15f606ec6ad49078d06405a480c515091121ce289848890632b1c8698c2086a313d419a83130a2a386a0d6c351035a1ae44398a59120230ac64286f709ea241c6e68903121e2d4c4184a5986a206b4439891d190a1bdc27a83350d7224bc4b489d18d1a405a439c1ad0d720d444398ae91856321437b89d109ea48bc57a8831164921ce43984450dee2da2439c6b91856321437b8873224e3032439c313224e33dc6a78b82835b06b448581ad06a22474332832b066a23e411183131e2236443c48125205e1dfa418c68d202906b61a881ad15d20d744188beb14fe00647df483189ea1bdc4188a7f245e1d3a1b8cfb915050d461b88ae910e60d4435c8b2315ea0ccc18a84f30a26386a1a8c32906a20a2c6678de51d6222f2439c90b164629fc279874f06720ccc592927f15e90dc653386b906e221ca34ac69518e121ce2898335148e2d9a1b8ca67066a0dc44b38a6910e624bc57f81bb14b12bfe17388e694d3259c628896886e3299c35c83350a260dc2533c1ad235e0cd4634835e8f5b21343d68ec2835b0c4c0d64a3389ea2132505c52d1bb61a643338a6693ab42b456248898a1222224bfce750aa2369a411c15322851dc6007800b02dd1cc63b889468d6b0cbc1864661a45a316232ace971d2619f2318c30906160b5a1b0c6b5211216cc8ca40a586c2208c05286310e621c146158731065a02fc3028d8f032219542328aff15ce0bb4519465593aa25fc17689b68c631cc46c586610caa0cb405f86051b1e1b8c0788fe10ad21c143ab8c2b234a0644398832d017e18146c78a0517a62d7c3188c1490470664602836186c2208c37d8bd2904706645ec40a5833202921b0c19106c21cc4196882317aa30ac05f86050eae363c37b8c1b141618c45b1482386c22f5439880bf0c0a29a45cd8823228129a639880bf0c0a39a4411c82321bd0d860c88c310e620cb45ea8c2b0c0a1d5c37b8a0b16c629a41b04c3198620c4c3988c39140e38c419b9111163530c65ea87310c0a02fc734882318612f561ae80a4913b179c44e4b5d81c23f2a1f0c30307c10a4614881351ec11cc6398819917a52c7e14591fd0ba63a2c2d3900e8eeb1a7c8c7473f88c642ba398cb5d0e62) (ReplayFast.packedGroup 6 0x441c2e98e8b0aba2bcc87044e7926248f4495447193022884522442991c63ef450f438f8a6600ec0d041b19282299c4a1403b83220d5401d81b1182619641c780e501ce0b3415b830508523c6436686970dd63be413c4429836200ec238838f8cb2304c1aa87dd02ae05c415b8305191644a4107c27d04ee187c10789df0d9906c601d81b11072064c29990b701ca139c166832b071e10a404289a9256510a619580e510720d54542911b18f62bcc018866f056d0b565128fb911d506c601d81b109cd07d646f8fbd143906c6195842903ea11c43ee815102ae05c416a81b120ea188430f88a515de0adc1478afc83631f740b8832b211e43bc0d8862b156229fc452462b82ae05441aa8265188a08b435841b1865614c41aa8e7903622bba16ac7dd06560d54017866f0cba03d416a44e783261226299871488e3039407382cd239910a614581590fd21f748e680e505990e3e145906c83eb056c42f81f483b7076c3cd89aa85ef2e3c79a8c22807714cc0c9803b0e210436086842883eb33b436d41c1838207d211fc38121ce2afc27292211f8205cc03e818e80770cac01d828b02b21fa42768e49045a07a41668aee80770bdc46c819305ee00ec5a4866514362fac28984f50a761f2c6c08a19018e14cc2368c77091231fc19c89ea8077115417b80c7047e2d243328a1b0a6611b401d84711e5100ee26a87d30e561f2440682f7018e2d24332823f1562286c0c9853308da11c41c7862b24e23784273813302ea0a1401d44e78cca2ac45ce912906160a3430590bb050a178c273462b818e199450d8beb07fe18ac1898c7f06bd18ae5df8f3516e111c604285cf07ca00ec36685b301ce372a17bcb490cca08fc558819314362fac19590590c5611c417b89a909ea144c329853885ef064c5a4866514362fac289847109ea14ec3e58d81047e2ac419590590c5614cc329846f05ee122419983391269194e3e58d810f921ef404285cf0d9a430c3408399076246b40bb8475024a351c49d447188aa11c2315d0f3202620943fd818f084a1f6c132457790622f0a238c32b1692199482c823f156211c487990131162209488c87fb031e10947fc8173007511c626a87cb1b021f243de832b1692199482c823f0326286c5f5853308e24aca17bc2990cca2ac419590591eda17e43ec83f703ee1af43678d371a3e0bdc2bb877d1b761fc40ed86531972306c3158171180a204a238c0850b9e1b34861868107320ec48d6817708ea04946a38bc2847f08fc144c8d90a6611c211fcb490cca0cac1aa87d9047e4164146828901ca039c14282cd056e00c48e64a1b8a5e056c676818f02722a8415b437986f22efa50ccc9b1271082e1058d0c91db286c50c82e9144523764768f3111b92d260c986c280d305d403482cc84a70d5c2f883291aba0ca411380bf016e28e41298e951692007a27ec5390f9235641a28e03202e3fc40d984b309f91e060a18ce28eff16646b187910c5a358c1908fef0f22122c3bf85710bb61e02634c8d71f4e267a61cc69b033d30c60928af898372be454b4c0583c215a25ecc4f51f7605ea034c1eb00d102de11680e107e202dc04e4bd588c638625a4c0e305111a8e41f86a323ca2d225cdcdb9212a2d8e2da84ce80bb29bc02e8a6a951728444e48fc514191a8e1ab86eb0d462a2a41fc6210d5220fa3ecc5510aa61f625a9c53f0c452d2607a883e96571bac7be8aec9123224446a47fb8ff60a12594cef902252c9e0f085c504392c561de8d2a81f303e46854aff89c23da2545c591214519a622a88e68cb319a432c86c515152bf60e180f4805f322c57d830b005d2bee6b38c8a94570c2c515859095f30c7427a817c95ef171c2e6856895eb360427a8ae88043070401087f895e70c2c14780f504f12bbe1aa8e6f114a0ad216ac2d520e92bb68fe913c95d315e491488fc951703d483a4a8584e6447484c4a839ce6012c13d4a7f83c2359208cc119099528e611383291fbd1f6e11687da827f11e409f495992d23ee456f40dd800a155c1a880dd13fe066427a91b712b90a4e7ec900b14d2256206ec55701ba13c41498a38832f0fdc0cb8d811ac6402c7f788fc94730d4406e8557000a066401a8a390df623444cc8f93141d28e6468899908b628e47db4a17847a061a06eca1701b929de7dc8ac681bb0d442ab800501ba066401a86ff14ed03760cc80dc94071874508489191a6230c46785151691037606e86e3006a29da06ec03501ba2334448899081bb284437d8a7f140613d401a89a90a2a254406e853a9503413c506864913ed03763e5847901b9280e37d80351c8229fc4a8c51512a2266c501899294ff00d446a8fb9133929de53b8a7b9f72234253bc8c3088a267a4a8c31f0a2a28346d989f6906b020441a494f89e20a4a4a5c951129e36cc4a54a75806a250c7ec88f2896f0c8428c8fdd096e474a534cdb71aa9299e4798b49127520f6194883d0f9528ee6ac882d905a05da51cc517142128c645b8e16945f494c03747cd86821f321a8c351142f155c287c4f50682143a4d0c92913d90d462ab8351000a275a4b1c45113c124266aa8bc28de3115446840dd8a121fca06cc31309ea0cdc28c8d552366474c3e580dd01b20ba46c086f102fd1f167e281b31fe20134462455795d2058e0f180050aae24240cc8163164a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c2b8848d06ce3b4c3f283ed07d617da056c0af015a23e40cc8ab2815f08dc056803b071e23440cc89d7015e314450840af807608dc1c780ad11a20f3c27a851513ee00ec18e819913ae14e492987c90f961ef46c08d632452485c3c886d5015e028c09281290ae21914246883b0bde0d7c046833313fe272417082da879f00ec11b8951071f08dc01d8a0e863f145c2a14237846e13d4056896703320c7433f8bdc811b221434c8ddb0c42187c07a808d220e1b3211bc4f5015a0c7c33f823712aa09060cc8bc2846f0c7c28c85390f9636046b186d50cfe485c0929229046e028c05785ef245615c43218e130f921ef46ac82991e761914094848d048206645dc8bdb056e0e3c5ef8345202e380c42d877e871f0664443838f179a28841708b7705b70b6c25c438f9ac6360434c8ddb0a5a0e3c7558eff1141090649f832318be3d2481e892e815b0f3c27a85190a721f2c6c084551f66034c17c8241015a05f40a1806b1ad5137e7578ade896f136c1af44718d422bc21c7c8850d320e3c6ed43cf9f7210a21c7d0b101e906c60ee8e08833f146429c87cb064236cc24584b681b30a2c0cf87812045017602e81b101b204f44fa867123d20ada06cc3cf00ba06c41958471007613d406c838f0a3214e43e48d59101a137c4ae896509ea0cac23885190a7223e43e58d810f922034805892f05d6237441088e089bf288449892350df624d21c7c8c111a60bac46440d9879e13d402e81b1065611c426f85190a721f4c395838f095e139c06c88551281036625785190a721f2c6c0900b01b23f141748945104224e206cc9251256207c06c44e791e623dc47d881b01b10e3e27a85190a721f4c39587c91ab225741c78a2110aa249226fc05d03620cac238803b13810f3e1e785191f7a0f3c28c81b106561f0c3e48d5900ba11c48198aa2879f00ec27a84290de220aa1c7cbeb20321f241c78d5914422a921c7c5190f92356451088ed05e6473a16ac44911b20a4e21989a8850713d46ea8aa483630b54105805d00760a6427a81b1090e04f414985190a721f2c6c082830646446c145838f105e23f44998ae915f20cf405180af23a63f740a283670e750e3e14c813d0646446c14584f50a3214e43e58d63090e197427a88f110360cf425b428389ea146429c87cb1ac636044a1828314310a4e27a88d511863f6446682930f96226a149cd6305073dfc2a741b185aa13d4105803b03620c8c1c785190a721f2c3e989670a3213d46c08ae9013e358c1908f4916123fbc141828b024a17b41e784df052608dc4a5878508560cf422484e689bf23dc79c88fa871f00ec16a8890836306c428c88ca85ab0b5409e820b00ba00ec1c7832322360a2c26f85190aba3ef40858aa68cbb07cc915455d8a3213cc29c87cb1ac604f47bf902a89bf00ec50782d5027a10a456b902a885300ec4cc438f89ea0e3c28c84291f7a146429c87cb1ac6360462987911556190c2a7438f9f72263216ac2d50a323ef410582d50a320e3c214805d064644c416a8519071e13d429c87c91ab20a2c26bd033154d10a67de8ab6871f0b5428c84f50a721f2c6b1820b00ba0e3c08583230a3213d429c87cb1ac63ef42148471851607ec88d4429953a3ce4552438f9f7a2ab479c8ab485ab00ec507803b15022662105c35d071d07ce321902a83d702ac05489908267375454b408f867a053439284d723a5018e6dc81f30b560f9202ec5330076018c2148df303f605c402e813305aa023c62585d70f66174c2aa866f0afa1acc7728f44811f36e410581eb099e04647af908909be0a3c04742d58a6600ec0318df303f605c409c805d0aba05a2031c533007606840bb803b0a6637cc214805d03ea018c0af81330efa441c541880105a907d61a4828b1ede2c7c43f865d18c6312a02ec533007637cc09981f5027a07ec02e41f5885204cc0bb803b130e07d423882a500b911c6299803b1be6018a0fac1770a6637cc14587e91d82058476881a1163e07d46e581e90b66403a214c53302661c2a1e7ced1153e0ada16ac349233e03ac85a81cd045a3df48548204841736e45b181f280c71dc485a8307051a018a0fad20107c607d20fdc28b0fd230b41664133807614cc34b803b071e11c409e82d502e204e409984290a6637cc1ab86690a5a20fc1058db91896175c76c8aed227a0f3c73d83a51efa31ec2be81fb15f61bac04c88d910e23b94217420b871e00ec2148471027a04e40b883570a6637cc334883f0a5a0b541058b2b099d19a616a829b0abb15746258ed923dd15766dc820b1d16423c313420b8416427410242d585aa19a452e8b7f0d6111c60bb838f085214cc01d8df306ae11c42ae920b00c620fc0af86a303e6441c62540638ee205bc85a91c100c63a3a2aec429071e11c4299803b1be60d5c2ae877d989608141058db9213911c6299803b05aa19a43588b7f14ba11c414d84790d4619cc8838b4f08da391a358c51511d23edc51144298a6600ec21486978df60682214c53300760a2c3f48df3185a0b3443f8f6f1bf210a432f80eb01ea0d5c631827a88532c7c414829b0a260a2c3f48c2d059a3b047688f6f2386372c1f19201041607d202ec987085213bc02e465396222e1a105c533041518ae468923512d1082e23789a9041511c628984f50a721f246ac84708abb) (ReplayFast.packedGroup 6 0x8f618987cb1b02139c61e81f385e629b20d3c4f506260cdc28c8299027a121c0d3902b0c860e7436981f3047a1ffa1ced233159d069e27a83130f921f2c6ac8d811a8a069c57082f314490d8e1e78337053202b4243836306260e74788878b1b02139c5d182e918790e761e78299015a0d8c1898337098e121c27a8add073a35140f981a7866e14640d3922286c7088426380ad015e066409e85330a160cac33889f505731c4c1ab84a9094e3b442c384e508f633c415c80f50dea43bc31e860b1b2602dc1b180e318f50f3e28c84f50a7202b40578199098e0f3c7fd8ab309ea1f2c6b18bdd2456190c709854f17710f3e11080af03320f3a2a0c1f309cf13cc19b851913c608f60d38ccc83e704f43a8880b03e629420d3cd590312069c11e44c7815a02bc0cc813d0a660204110828d09720f3c26383371e2228ec3c444c7866e0e7441644b9851607742f487e92332007c070822d1e390f3e27a85190a720aee3e48d5916ee28845e6428d833204f433889f5204a0aec45783050e260c1c147828d038603d40878b5d17550e762ef8ae105d22a9a110c0af033202b41528488825b14643e48d591a8a061c19e8b76815f02b40578519025a078609e866b0be6236481c89a8825b00ec299806d015a02bc806866b027a04b461c920918be2f7a096c2210a6602b4057900d06da0a6c3e48d5914421f2c09e848b025a1bfc0f08aa886db04f44fe8f290b9e021468b8177098e11b41f241e186920c8c4068d5922b621d40f083ce85070a0c47d40af815e14643e142b5856a12e430640af807614cc03687c91ab201741108519007614cc057836d1a2a0682057c0af0f9235643e5805d04421464056813d073a122c19e8a21030e0a6c0a184790a5a05dc26684cb010a01d43548de6891736047df892e873b08841b640af8f92356402e82210a3202bc145902302860db468a839d11e502be245822109ea0174056803b06da02bc1ab87cb1ac61f246ac832309720a6c5108aa70f223d247f78643051e17b4457905b038615a40f08af2897304f423c852d056a10846e7448b8f9636043e48d5900ba088428c85330852122c68a870a891708843e58d81085218343e48d5900ba02b401d836d056a05a45108aa711e2314c54d4429956e23cc6298aaa856b04f4191883f079e10a445782b52432070c14780f522d910a61ab86730cbe03d42b482791e6e17ac0ef87be879f28ac32f830486db14cc3854221807614cc11082418e0a0682110c0ad0a3200ec299823700da088402e80ad0ce222bc09e8305204a0c1c14781c3054a05a47fd89f50f92356451082410bf215a40f090c9174a1bec7dc8924848302b415281690f92356451087cb1b020884338813d060a40941838ffb04821bec7dc8a188483456c3294221815a0a940b4851904421f2411bc5f3046e44644d4423791b217ca110c0ad204a0c1c338813d060a0a947fd8d59025a288437d915b155107d64e68a151e6a2802099c3331399042e5bd833d029a474a057c13311e502b601d80af015a266206cc8d90a7502b628c80ad007613d429c87d30e56036437b8237021606c618984b6821702b406c80af0e0a2aca06cc51909ea036419b836c81b3146427a85390f921ef405780ad0482042c0d8828b069e2b145648ab915a2066406c805c83630f3c0d8921f157106c60cc834900ba05a4110808f1551042e05680af0a3213d429c87c904820f3c0d88edd015a02bc120851909ea14e43e481b103320d2402e82211552042c47f41b186560a2c1a781fb03622b1488d8a2703ea2ae21e7cab515c606641a4822100b9090605780ad0df62aca057c0ad04820f3c05743eda016360450887cb1cb50f3e01d82370dee136c48040af848202bc05686f700760e3c7de87051f490e3e4eb819911a10906120835d0a661c4c120803b015e13d4056838f139220a42c98a0d079e48cc4ff43cf8f921f2c3de8d81201627a44f380d905e625ea1c7c3331201090601d80af09ea02b4120838f079e145c7de85390f921ef41f688cf0332274a1f6c53307da066438943ed869e017406c81b102d10f3e01d8a10871f02b4057803b09ea090454542e193b20664469424180761bec4eb4237865607ec637422f8a3213d480f853b066e22aa057c237015d08864068d5922b621d4116822f03c2077c45282cd060902be05780ad048208843828bc284430c7427a8bc3184206641a4895500ba3e9c904874904422e2a120c0af015a0b84120436797f61b32170c66509ea14647de85390f921f2c6c09217024a2e74182830705b606648ad8bde85b71c1449f4241815e146401d8fbd048225940cc8bda848313d416d819917be0d147e2890704810b6e28c84f50a721f2c6c087c9101a35647de8969104e18ac3e242418a3213d429c87cb1b020c747ee91d3009a122c46240af815e08de18e8540815f02b428c80af1f7a090437d893a815f14647de80ad0dee02b405781990a3224243e58d810f92356405680af033208dc16d91df179e164c5108b7885b71f2c6c0900b03322ee45e68593149e2dda11bc7cb1b02402c057819910422ee2057c51914d21bdc37d8a19128220842c9895d149e2492056c0af015a10a2096cd3d155d02b662480ac82530cdc19085190a7246cc8e987cb1b02358c245817d02fe08f436986d5025a)) (q (ReplayFast.packedGroup 6 0x14bc0ad8e650d02078427a881514ea24e2064c0af026e06445f58479047a00ec299850b019208fc33185ad08da2364251813b026a15d436d8ce7000a0a7c68740c9815e142c09b819117d611e4297815b099639942d98681047a078428b803b09ea077c12080c91f32093c198908901d21b9c25383110b822042120c52f02b6399423c84cb0a163a042d9886100c202641fa88ad0ac621143598291003d077e27a84791fa6236492181de847b064c0578191026e08f42998beb04821c3a0b7c16f048211e4297815b0996218403080ed21060fc40488dd122e9093e0ad80c9066240520b7c4790a5e056c26583551c3a218403080e502dd090623c852f02b6132c73285b318da0fbc44990832482218421080c90602416211fc52f02b6399423c84cb0a163a0411f8f99052221840308099049d08fe297815b1cca11e4265850b1d0216cc06383610d66129c25185550ac604ec1c9917707ea0f2404c80fa847b203c284852f02b611e42658e6517260fbc74041ed85c624d20e1c7eb0a7504de0e1819111b2144c0c981ed09ea3edc29d87cb1b0204dc11e9043158108f601d8aab22be2a1a09bc137198a225a0f6c1930386064446c851309ea14ec3e58d8114320c4c902921113d6254a0e1c5130326070c0f08cf51f722aca0f0c19112b1070e0c88193038625a4485893f180e23e20e1c0af0322144c0e1819303be056414884f5095e25a449f83392436364422489a9024a08fa086c509001a002c09d838d111205dc274802d00fa04320efc92f1f722a8a0e1c1910326144c0e181df08aa3edc1718ab283bf070c171893e838713d401d8137067e1a3480a81a788aa24720b7c8ad21cd02ce33180830e7e0e042318d750bfe41ca057c0b3015e07b40c880b3034e02be0b780050166064405781c309ea078442641c3a58e0012057c16f015e00ec0e181df2355070e0b78005061e02cc0c8880f0a26070c47b8a7909ea08ae19a82ca83873ee44aa416f816605bc0e181ed83262ab20e1c191016605bc0d3cfb9038505be059819102de29dc01d92c7123105be05980af0322304c4aa8ac709ea1d3c1998b8a816702bc0c8803b0166064c8d581ed034e08840b781df04562c0a0b7c193235600ec0b789411f722ad20f6c191016602bc8d584ef007607b400281df14b636043c587cb04422134105c20b1219088652d8d810f960882105c25505de23ea0f6c0b3032202bc8d584ef007605bc0f6820b046f1ba452d4221893e1eea105c0cb08aa1f040bf41ed82b607b417182ef024624c20f6c4ef007623bc28a85390fa61cac3b78123122105be0c986f7065e05ba0f0c30f0f961f4c6c0872b19ee0bbc52c41df82b6064c1ac86f70d3242f494c832f1caa09b432a8b75128e3dca0b7c3591826376c34c826d16ea3952059c1910166203c28990190f96360452d816e816702cc0c8835d17d6144c80c87cb1b02296c7de817f80762a42059c1910076257480c87cb1b0202cc0c992a2816706444ae90190f9636040598a5b000902ce0c8895d20321f4c39587cb1b0211d428984ef015e14c401d831114b605fc47780b3122e1dbc48881591826247c6d989210a1a0bcc46d87690bd22df41f4863a815f064c0578577032202bc4aa41c3832624ea057c19109de02bc0d38a5b1b021f2c0c9884d127d069e01d819312263ee4543416f832600ec4898fbd150d02be0c8831f007602bc6c087cb0a2a355209bc03b12463ee454a40af94b6248c8108a94815b3cd45e6406d9e2e0ada02ed203219900ee02e82990076001403684f501ba058c91987d30e5609544eb8199053200ec002806d01ba08dc02ec05d00db0a6401d850f02c5017614c803b000a266201dc0ad00ba403445881c3027a19ac90c8305007614cc0d3820b00da066411084b903be05bc09b8f290b9e345c388860d13be1a4407a85ea80db00ec299806d007602b402e866b027a02bc0f08c5f13ad07860f68533007602b402e81a7201a082c14d851309ea02bc4eb86ff03c21f243e5880d1b02122c79a8c6883db14cc01d80ad00ba069c806820b0536144c057813d131a47c437f81e1131607b4508420b847a0db20d3d00d027a3fec1528241173a08840ef91f2825b0ba44e4405d825a01741ae8488825b01740568ffb054a27d4338832b0a1604b41ae813d0a660a3415c412d84160176057803b00ba03cc1c7405d825a02bc01d81a70536017411bc5131f7a234202ec12d034e0a6c27a805d015e02b401d899d13362634461832124660c8c1a487cb1b02358c7a48c530da61b54145828f1322190c2f6898b115e3f140e18c6915e6416c60241a789ea04b405780ad00763fec0b48513034e08dc37887c90f963edc4068d8105c223244658f310df631a20d3cffb133626344c586fb1f8a267a096c0ad054a0174057803b0a66275c15a870a815f02b401d85330a3202bc0d3866b201a08840b984b902862c9c0ef812d1a8a35643e4823d02de04dc27a8f290a76173c22490a4847b066409e82a5011a1c42096c4f5015a02bc0d3900d03be088425c866b033200ec096816f026e146415d841d0a75077e09e866b060a038c0ef8f5d04ee0c1c8c9412da01a08840a18519047a04b429d423d93fa1072110c0811fa9069e0568299098e08841e783631ff6069c189848709ea08f42a09233185d) (ReplayFast.packedGroup 6 0xa267dc893e84db0de445d8bbe847b0d0c59f40b39ab2203461d407388a201ca004c00904da146405981cb89ea14e43e48d591c2e2c02004c4f504da146405985390f9636040048ab3024f402c5dc4009801213d413685190a721f2c6b18d810166072c01d8b411b5248c404f812500f22f747ca8bdb047a010415d407989ea146429c87c91ab21bdc5ed82e516ee0a241788a48808302dc34d86e5019201e41c680410e41002613680b30396121c27a85190a721f2c6c087c91ab200ec5a0888715662f7c6d492310256049c1a28e03202e06cc7f880a3009a002421f8fcf096618bc23b428986ae215a136c0110166275a12ac01113ad093e041846307020f7c23c852d21da0e9409a815a848314f46f7423fa4b614d211ec479141508ee4f6900b1b0204c63e589a0816702cc0e584f50262004401d89b9133227b41f6900b1b021f2c171901913921d744ff40b38166004428889008167072c05984f50263121c28c85390fa61cac3e58d81066e474c8d98855023a013401d884b1a8e481401181150262022c15140b3839608ec008803b137227841148a0f01660bbc506423b88a213d41d98011007626e44cc82e305da27244c090d5010207745088fd704f61b9451a41e58682037c22891ba8397072c5e181cb09ea00ec00889d70a3214e43e58d8114b62d020efc7d51c2d072e624801102a2004427a85150a721f2c6c08a5b13ed05be0b78aad14b62a1a0b7d00b15f22edc0978b3a82a300ec4dc41378f961f4c6c0872b14b60b8c4e2899305da09544be89a305de1b944fc411d861e19fa08dc11b028103268d3834f1046007a020c1cb008100460c88011051102be23688d91a1500460c980af0322032401d85330022156c0b791aa8023004422a811d026e0644064880f015e00ec29981e509ba1c540c88533007602bc06481e5065e0d6434d92b502a21f748bc90511c9e465c11d830d20f645d20a8c38102e205cc1ea9038823b00ec09b80c9032202bc299815109ba0cbc1ac8531023a1f7407280e7115a0a943628e4b1ba2373c105847d021a393a0a8c5090a6241d438a86670e42054425484a7071611ec07a4151826a05c40c741378022115409b80af0192064401d81df256a0e040a887dd22f24144727823d138e43f46d78a0907de2f9a11ec6f706b20ad436e824e82a30e0426e86f70a120d64298815902ae0544877908f02b613a40b98e291cf20f8a0efc0c9026e13741ac8531015e077c3ee80e501ce22b4152866d0cb603d475d88931cf208f41c090e707c611f470a423d819214c405781df0fba039c07288ad054a19b432d80f51d76224c01d813724d60644299846f047a0e3414290f70616447a11ed2bb1b9d077e09b80c90a6202bc28486f702b2423c877815702a2056c2748e290b6a11ec07a818b04f504de05780c9032204dc224823f135104de299803b015e06440649075101e0d6409b8e9704821f7411e917920a209b41c08e4f03be0c0c14b8fe3051a36bc1f8886f05b90a3645f82dc83bf077c186824fa4821b7c87e42418a6641d474b835902e20a340ef90392565077e36e86d9049d04de0578137019100460ef8011015e0644224829312cd077e0c884f5101e144c120828f03bd082e87e8dce83bf001406481910a761f4c395893f03be1a6c10542b5a1de465c7cb428f8192090426e801103220a3c40742a58a12129c254847d071a063a147c03b065e00dc0c884f50a2603241ac8531015e14cc08e87dd01ca039c456853b0f96360457a809f02fa0a3c23783812072439c87e8d2308fa3854861428f8076064448e80c90fba039c05780e5115a1fb42ba829d19cd0476284815702a204740ad8e6f061a13a411688ad04ca0e342548d2321ca45d4213802d2335090600881910192203c28980af007614cc12081e5a0ea0cbc1ac871512fe3a5c127828d0fba08f48bc9051052e393c7b982dd22ea07941f78730851b0564429424f861a08ec75b91748483032483a803b006e064427a80af0a1214cc38a86670a761f2c6c08af5013e05f409290390952486423791d4802303241ac8531032202bc29986f7002211244d48381047e137493083df216e01f40428e4f227a17fc215423f870204dc11f87dd20a2393c70c842b0db2138a11fc15702e63f0209bd0750a6204dc0f0c171027604d40c74011815e032437b819109ea203c289803b03c208fc29d87d30e560044002820b127d00463ee853101ce0394456824105220044355818f20b6224c38f42418fba039c07288ad09ba1bdc1ac853121de0904873903908fa224c0c78e151cf24a92120c53308de34a41cd8937122a0b8c493423f8192064440781e10d0202bc27a85130a62050c0ab81510a761f243de815b08e612ea0f0c0c909ea144c83a86110a761f246e081e10fba032c68d844684170bbc105423d9e2611bc6828d11096a33220f0c0c920ea02bc37b819109ea144c0ac8171026e00140ef894105ca24920efc03b06223734707415b8a1213ac1f88888826f188430f84ab11260c0c2548e39071603d2064c193015e04dc0c88beb0a5e056c732823d03c203240ef845509ea1a0428b853b102a1f2c6c08fb70851077e11e80af026e06445f580c9007614bc0ad8e650d0207840ef90eb01d24854408844d0fde245a0efc23d015e04dc0c88beb0192))) (q (q (ReplayFast.packedGroup 6 0xa8e0c889e0852f145c27a856483df145c27a81ee852735cc4dc429183321b0a147c5390f96358c1778d8517b90a0e22b8c0881bb03744dc422f8012089c8ad8a430602265c5f0822f174d093e5098881137508ee5df844b1791078e22b8e0b06ea10120e0c357017617c40d78bb10c020ab46b7407f80fe07020eac3f71451065e2aa8e10817702ec51c417f8532078a0b7c55715cd028e11a80a282930a6406e4121824205220b6c0b902d9058e14c816282570ca4722401189f21342004c0110146093c14b803b13321464004816f0f9636040cb8c53025500260518009158104ae6628a9280130a3c127823b05360a8c149812b09ea00240bf80a30076075437f875d05060a445ab8a9305ca2a9a148cdd5153108ee151828f09ea05fc28480a300760ad41c08a330f9636046b18291016608ec54940b3870248c46d48125013e02cc81c858504150ad6151828f025613d4051803b15122aec92d884c85470a4c28c828f0256093c27a817f0a12028c47e88f508660e04224853b0f9636046b1823a83ab0a4c147812b049e13d40bf80a3056a0a8c1c084f5109a14243e487cb1ab236046b1823b03a90ad612780a311f10a4e00880a313310a3e004812b049e05fc00880a300760a4c54886fb051e146427a88f908aa0a8c29d87c90f9635646c09265166248c2151ceaf15790a3e27a803b1312230c4ca898f0632213414790ec8527002437d803b014605fc004801109ea04ac127870524661f2440687cb1b02266415a9235152a2af49188da90702049404f820b0db212a2095c24f09ea05fc284801101460a4c0958297053611e415182b90a321d7429c87c90f9635643f984d711f90ae627a85150a721f243e58d590fe6075215ac8fb1d5e2b8a151c03b1312267485f899a852f093c27a801101460a5c4cc84df11f104ae14984f5014604ac56e85130076114456d8869152104ae80c87c9101a0a4c00880a3052e04ac4cc42978df60022149c17f00121c1412784f50a120044051829105361bfc28a85350f921f2c6ac860303aa2672148c00902fe1c1412784f5014614cc80c87cb15ba358c6c08509064215e436a87f3051b027c2f6918283ab23f46fa8ae482572b6c91a8ade8147028c127828d09ea146446c853b0f9636048058ac2816740e4873847b0ced028e059824f025605fc051803b03aa3ee44b3891d16ae294c14d40b3849e0a3427a812b02fe028c00481d50df60a441a289071f7213d428c895d016630c487642919f7225a20eacfb912c904ae14684f502fe028c28c824f03aa3f640958fb70a761f2c4a68d811ac614241c0823b91421fca0eacfb9052104ae224843311b1028e7dc824f12920a3412785190076028c095845d09ea247439189648257028c146824f02fe002428c8fd90d9e117427a894d02560a6c27e86ff12d104ae28484f50c061f2c0ea853a81470a3428c845d049e0a4c4b380090df600ec146824f052e0ad428c845d063a13d4151823b0a7204ac3e487cb1ab220346c092290146209c4b48f311afa24bc3ad890a856b146422e891c852f0a3428c845d049e00ec48e828d049e0a5a151c51908ba259214bc51908ba259417888e685270a3428c845d05230024382824f12cd0a3e2e087ca851b00441278a7a82ff0a340bf8ac6846f116c7da417f846e0a340bf828986320a2211bc28d002200240cc88c3007626242778236851b3ee4146824f12a90a361278fb9002200ec468891d062e0a26277812f047509b62778eae84ab454c80c424f8332002202fc05f00c508ee28c874b0a7107be8ad8ec681c303845e1410b82162f420b7c4f10a76116c47c4127941e27dc05089b8821347ec3698651178503865ee80a1911e406203cc30121b901065a18b3d011e2cb2004c4f502120024065803b0a2a0954020841d237614ec3f08345067a1f243e5826d1b8236040b7812715562a5c1f584430eba1da42588aae808304241448079021200ec5a08bdd22a22f0c147810900762d0403c8bdd22a22f0c14682550a2a13d400480cb237614ec19e83410f962ddc5808d6302a203840718d850ace22b40208bda80f308ec146825502120024065803b168201e42248451175e020c05081ef1785028611080a080f313d48dd834100f22c020f7c38107be0f9c12781ee851b04241468288851f11242288433175d0a261448ab2851b0954084851509ea0024065803b15662d045ef8345016646ec9148af914b6114404f81251786471c5d742558212095211dc0111bf10426008853303420c4c00480cb19ba0424008823b133105460a98290826f36043f78a5b13f504260048011133204240a88137062613d40088515051a1bdc147878f0f0e14e2147c35f05de1632146c313002214444d38a0f1e223644111855923221e2a0a8c01102a104de27a80110076157c7888d910f161e3c0928d810f0e481404f89b9025e0a3a084c011133213d428a853900760044070828d13720bb4171829301c613d43e581371b0222b4902809f238e27244c089e10eba020471089ff021201ca147c515051e14ea149c03b002226e400882e305da27243728980851b13d4008803b1372284419c828d1e221e2c6c08d47240a296c092809f051f11444fb91c713c1070e22d81c2801300442998009034102ce3a48d81016614da146c4f521a9) (ReplayFast.packedGroup 6 0x363c5ff8fa3074601a2056c1310a3213d40f2841d0a761f2c6c087c9101a02dc00481cb14862f0c5bb8a5b015a072407e8b4082ff04c428c84f503ca107429d87cb016e00240e5804102fe1bdc0f18997065207ca0f1c4f50a761f2c3d38bc7177a2ecc1a5837506fe078c7a98b4482ff04c428c84f503ca107429d87cb0f4e360405b8009039605fc5da8bc904762efc95e8f5303c505fe098851909ea079420e853b0f9220346ac800903960d1480a88750366290c3408ddd02862ddc26780ac816f010400480b7041e02fc0bf420f816e020c02080090396089c0f281310a3213d4114841d0a761f2c6c08d63132e3fb4584879106020ca412481250c860a5c90c84a917be0e1c42885cf1f3a083c36682730bd6277a114c1e517ba04c428c84f503ca107429d87cb0f4e36040208009065a1bdc3ab86630bda08a45df8f6706e6209425491eb168d08a60208009065a1d5c0e581310a3213d429d87c9101a356405b822703ca0d1480a8297148606cc340830716ee050c63380ad099e0e8c7d140b78012072c0f281310a3213d4114822f016e1f2c0d5853a845f00240e5822704523b7c0f28bdc845300240f281310a3213d421d853b0f9636046b182290262146427a81e5087614ec3e58d81008200240e58bdd1e52089c27a8241024a48c45a041cb83ca04c428c81ca83e707cc5a042299fda08bc58441e5989204c20d5c451175d05fe04184630702273c5ea842b1aea195c71741378652464a098c19113ae05fc09881ab0012089c76f81e509ea145429c8009044e3b7c0c887cb132e0ca44dc87cb032204da0d5c009044e3b7c0f2819109ea08a44b18fc9016f142405b80bf1b02358c4cb8fed0fe6092423e88a10b3e3d746fb4131801205fc0c88041035604c44d087cb132e0ca44fb9151137104c614181310d9e002411385331b02358c4cb8fed1a8e1e441238249024a190c2549219070e167c2e786cd0e22277c37585ea850704c40048d811ac63fb41178d46835706ac0048191134227dc3e58d8114b60a0c4e482e7130203f44dc41ab851e0644507804100120cb43ab85ed0a16477433180830322089c27a89a10f9636043d392051a8e027c092824d0952129c01f837308fa11ec5d8810f0356044c18389c90892464c1718f6713610a3e0048191008213d4201828f052227c44f289fb0a2a26840f1834b0f9617b44de8d81240e3b8a148c009065a13d420181910a2a14ec3e58d81240a027c6c785ed13ee27840f189ec851f100c004822709ea283c1208515024a492a120c32d0cc61284254422f8f2237c4832417f82fe06444eb851500821bdc4d38a2f141d07ce5ee8dc9178505fe0c889d7032213d42af89a71406380c508412995d62c1419d8b7a81bb1f2c92d8d8114b60b8c5c7404183320a3c020800901ba04a411781f307ee118c129817e83e7010429e804117b637bc0f9422f851e01040f9800901ba04a404184f5045e0fdc05f84630226032c0bf8d73049e3f720bfc17f16c908be02081f304820a3c02081f30a3203745dd8be117c60da4494822f0f950a3e0cc828f001203741138edf008207cc127851909ea14f429d8bdb03e61f246ac8519030e050c3e58d810252020c6b58d46851f002406e82271dbe01040f984f51c620d3c0d5853d01960a5c8de8be28083066402041c1966e023c5ad4041891207cc00480dd044e13d41968edf0d860d5c0e08e31051e10741488b2d00820cf42a3852d16ea394c8dd429181ba0024361828f1c620ae2147c00901ba1b0c71881c105de0b2a0f9c199032228340c889d703e6002406e8191025a0a0e0c8829282ff302461e843322a2307206ec19901ba2f6c147817f0f9a0a0a147c0dd16ca03741478bdb0506037409484f50012037c0ef8e17129e46f461e8755181211246c0860514b63b841c08c1c851f0374590428381ba0ad211fc28b10fd037611f85570a1e066411f819113ae155c0c880dd066a21ca11fc23f0a1e06641778b00847f06640f9c19105de275a0f2c191141d06fe37584cc825306640df812918922eba0dfc2a3025306640df851502520794004851509ea2d9461e883d0a69079627a823f187904a60df81f30252093c00481e5052214541ab822709ea14cc19681c11dbe0a0c233853523761f2c0658d811eea09dc310828f013e48146d48b42851f089c594824c825307cc00481e5052206fc28a80a31c620a3c27a8bdb025230f2147cc3d24b64a12127c33d066e2de20f9c199052200240f28191037e114428a84f50a761f2c0f989bb0382093a0f9c29103ca06fc004819113b214cc17189cb1c621c520dfc199055a0a440f28357055e0a3c154800901460b840f985f1037d0aa614781e5055a0abc00480a3055207ce27a85190a721f2c0f98bdd11022d020f9c4f5025207ca147c2ad055e13d428c828e855f0a440f282ad09ea0d5c00482270a660cb471881c11dbe114423382bb060a0cf417485471fba01040a180cb16ea3dd413b8ddd055d0c1627a85190a721f2c6c08b2d23660bcc90280cb106a28f2170cb4105970ba459a42bb801238c417782b985ca2dda156c1990a661c54148800903ca064471889c905d2275a0f2c19905720ab427a81e516410ae615682b583222832156c2ad05320d42156c2ad189213d40f28b00855b06444eb82ef1371)) (q (ReplayFast.packedGroup 6 0x8dc6d440db8a2600640348bc923f204bc5ec40d783262512020c069008101be30e903080830064020841b00dd020e66289f280df2344020c04102c605240378e591ab21f2480c406f8082058c1a0814900760a6400c89691cae24bc145808300de255443b813702f901be00c89691cae24bc1458341007613bc80c89070f921f4c4b28ac50e5630ac1a3896700de24fa041c149003225a472b892f0516209c0b1834100760ca44a684f1120e25948c98955203211d43e487cb0fa645a440e8fdd23a62b143db872b0d121a2c30a80db01ae051c1a38377127e124c24a806f0c86049445a896680830104041817f035e067c1368b0f03862c8c2798eae838713d41a289071642455400441af81c205fe0bf80839216119408e40418082020c0708b0b22be155a070c0191649020e0f28e591ab21f2441b901917f90106485894d03ca2574020834101c2146408e8e57123a24bc18d834701060da208ec01912d10386279893f062a19fa020c04112ce259416d894d09e2047448e40b38032248c62190d6808307944ae80190082243c26c8e00808313d41a081e512ba006448385cb1fb900be94684cc803302cc29980e106ae006401d85f1065203dc020802e82fb05f4468404181c2006401d83570be203dc05980410d72089c19486f7035e424c80c81c30f921f2c6c087a702ae072c17382e914d5072e49f8bb909ea02ac1fc84091c4e2f0a0abc92f16ee410c5c1402f841e14c438a865903ae0a140c7815702e2226401741af844e18146bb81ae83870ca40dd90291f46082207bc329185a07ec1458ec10fd236aa00cc0690012006435c81cb16ce070c0d380f71a4e2cd207bc0e10032072c48e81c301ee26e405985331aa507ce142816d04c9072e034800903e6143407086f703860064059891d16ca03dc4dc81cb05c107ce0e18019016607945f58513169a2474278845b06e1070e00c80b3168105f64b3817d12c903860348019000a07ca00cc0b30082083c00c80e10dee070c60981ab05c62e8a0e1c4f50032002405980410dee0c3c35c8513038606ae0d5925b20dd06ae00486b9014213d428981ab12a9070e4b3822b164506ae16a81c081c302cc00c86f703860c6427a804100121ae4289853301c224fc0d5850920de1f2c6c08d630fe636a414686d481c3010400480e10d71070e05980190dee2f720d5c4f3127e49ec5dc407387de39f200cc0690012070c18781ab003201cc1968605044213d442687cb0fa636043958da919ee027c6c78b20838701cc0598bda803300640f98009016601cc0e1830f03ca2fac27a81ab0a1648cc3e587d31b021cac171822119ee0a648218b8503962c32110c07312c9070e0f28beb0a2613d44a081c31775006600c8009035601cc35c8d8b0c86239460e4019816601cc00c80b303ca2fac03984f524661f2c6c092ad14b6410c5fa4019978a002452d80190d7101ce03482ef00e5082e8218b0a8397089c88f832d06b242445668d3901ce08ea039c1cb041e06ac12082210012115401a86050d7202cc29984d50f96360427a92311b52049404f917509d20fc410590e7071a102c5d7826500e60eac3ee42418166088494584d50f9636046628bb884773e8c370884105fd08be18c8904845333145b84221816624fa0e5c2ef0166072a107c06903e702cc6fc41e5806a00220e5c22117850726951893a82670cdc09941c1a4b614ea0d5c489016701a40594127869a078c3108c928167064c004812700921bec37f8127016600240d381ab006a0a6c28984f50a761f2c92b8009006a0a6c28980b3034e13d429d87cb1b021f246ac8127069a2dac4de81c11f66345417c81c92012188476681e516a106ae19289211fd61352059c1930df602cc0938009064a1bfc27a86b924661f2c0e58d81132e331460540b380121ae437f81ab024e1bfc1a680b283cb469c41192bf03c7089c19284ad1b5907261138da08167002435c81cb0a260c940e48611016613cc7f5853881670a6406984f5051240643d68c1f0f962fbc6c080b28397259c52989648393089c35c82991c864314065919f0e7245ac0e484f51f522e820e4ca53011e2e8a0d5ca0f14a628320cfc6b90011049e37d8193001206ac09386ff00d200d414d855714a62c820bec4f3033d049e00481ab00d200d414d851309e6072493d832110b211544f6853b0f9636046b1857902fa10643c8809f024a17b432181270dda26e2093c0690a660a648c28126839301a401a829b0a2601a451888d083572c8c0348a0f12ce05fe27a91b68263064c463411381562aaa085d03322122dea084d079165d03f64728bc8817f25b41728934816f2fe45f4851508a20d2a056c3032449020e6ac880d13aa062412d8f8a80d30664020c0b70012072c11381e50262010405f8edf00d2020c2318113019602b412980bb97ba2f0c8a88b40815b2f7c28c88b71fe101a600481cb044e010476f80b703ca04c428c81ab00d2094c0f940698a3213d429d87cb17ba01a444092a680d3089c28c84f50a760a5c5c487ca808302dc00481cb03ca04c428c84f5083a14ec3e58d6300822f741908997065204245a04041808205fc04181310a3213d40f2841d0a761f2c6c080b70012072c113832d0dee02b495e80bb1ae62ddc0858547110a33b40a18bb102ee04940bd809f1d2a) (q (ReplayFast.packedGroup 6 0x40c9198297011d00d6020806f12421c1448f8907068a04c2012c06f01422d9c0208513001213d4012806f0356040c29d80350f950286037891c806b3604004806f03562d048218b4c804b009401a80af001100d601284f30106145c29c87cb1b0215e419088791612358c3c8806f16aa12347e783fb0bba19142b880a3034e21ac5a085f7241e18643bc402589ea020c28b85390f92203403780050012010401a82271e6a00941a481ef016e064c4de80a1135902de020806f0326023e3e4880d0f96360446389bd1362402438282f91eb626ea012c08309ea00940378b40810701bc00c8b6880df01a40378083011e010480c87cb0fde010480c87c9101a02dc79a8ba2816f010480c87c9101a35640048035003202dc0578ba91442036a05bc4f5008240643e58d81246204946b183190a2600240028533016e1e4432180bf2012033c74f872109ca11f40d081f30549033e00c80fd05c62e1a05fc01903da251205bc01917ca0b8c5d440af800a1ae41928feb2031023e0478005069e020c00c85330012010411383250a26064c27a831920321f243e58d591b02265c6d4809f1b5a093474a8245203602bc0f788d522be27c40f188650d3e07a416e8173233e2c9c39c40af800a36b419282271d2a0d3c12682452036032c00c8533142a25bc608818503c621940a18774811f020c00c90008107020c04780af000a0d240048041044e13d480c81ef0f921f2c4068d811e6a36a404f8dad0c0a02dc8af8193138502de0c988c8815f01bc041808f00120104057901922be1f244068f3503562e0a057c0410a2e13d429c87c90fa620343958f3501c22492047c005010601bc2998009008213d480c87cb1b0236a404f808f1b5a1814057408f800a002427a804120321f2c6c09231024a1f24113832d069e142c00c85330356023c8af82570e261b8425491dd0bf6129c45e847b0d9a3e8c1b385ab0b8a1fd46f881af219247bc4bd408f8a2e150c49f408380de020c27a800500320024020851320321f2c6c08da9013e02dc3828dad0c0a02fc6628c0f170e023c6d840b7803206ac07e82e3170e410c49a4083800a0d3c27a806f00120104196822720321f2c6c08da9013e020c6d681931d2a17ec0678569021e07a440c8ea30b4a0b748cf81731fae1ce2041c009008240643e58d81003206ac08e8cc5181901be00c806f09ea02dc04185170a721f243e5880d1b02010452d87ef05ed02de03784f50106145c29c87cb1b02296c002800901ae02dc19c8e0324b60bb4308916b14bd035e0028009044e13d428b85390f960d3c19281ef132e064c4fd40b780de13d404185170a721f2c6c08a5b0fde2f1a041c06f0032010412a901924b6308a037c083016e035c02085170a86001427a825520321f243e5880d1b023cd46d48b73013e01bc00440d7808202dc06b830f09ea0daa06bc4af010600140508255178502de0cf825501b1028619380190012089c3828d8b0c0a3f0c17f90671d361d4c33d4083800a079427a80830536144c29c87cb1b02028400480b70672380c176861101ae45ac06e40d784aa496c52f40b7800a020c27a81e50536144c29c87cb1b02028400482270f92203400c80b70692035c192915b132e036e0c981f4816f079414d80b70141035e0f2829b1b0202840028009064a2fc40c981cf132e457c12a8bf6814300645b680a101ad020e27a80830a2e14e43e9872b01b6038618782c681b7010427a80830a2e14e43e58d810f92203479a80db01c21c140028009044e13d428b85390f920d248ad880d1e6a064c4c2915f1385038611481c881b7020c06d84f50106145c29c87cb1b021f24002819317e2073c12a915f13cd036e27a85170a721f2c6c080b7839209540e140838082052404180db05c602dc00c8255172102de00c8041029213d428985390f96360406d80e101d2331405b40e98082001417680e9026f173c83540e98032095453040e18a660064389408389ea010428985390f96360400c80e10326020a070c4f50082144c29c87cb1b0200641448cc517f1036600c8c2081670e9c267406f8c0a36b2002c0050083002403486b8800b01040c9804100d2038405980d90a2601bc0028009035603a422a84f503822c8a074c06f121502ce03780b31215038603780e0816713d405940d980de01040028255161d02ce079851700de010400284d90a761f2c6c0820b045d01be0a3806f088a02ca037c0b3008200140748041000a02cc0378041000a02cc06c806900120bbc0bf40d980d213d428b816301b103a61a1800900d204dc35c84f5120e187411e8e05126e1124074843302f9070e8af8bb6835f056416e41ab803214cc926417f8d72259c4b2825522aa25520bec0690012250c4a09155026d058e18783431c1904de03480090d72095449d40b3808200140598069035503f600c8069026e251206bc01900d21b3c0f2829b0a2613cc5fc927b253d02ce0598041000a002403480d7061e0cd435c85131831035e02080d70326002400c8533249a2f9206bc041000a051c03480090d7200645f2905d01f902ce02080050532006403484f500121ae428980d70166435c22d8c0c816701a435c851309ea02ca0a4c01904aa256a0a3c1930081035e00c806900121ae42898041000a035c0c98137803201a48fc8bbf09ea) (ReplayFast.packedGroup 6 0x1bf4606819513da02fc05787030116302c0be8bb8817f05840a385270d4239945f988a9032a27b437e8c0d14b61d246ac8ff102c6051c0ca89ed05da295c0ee8b0b01a2008a045c19d028d008e0cd8010803b06544f64011802223440ca81ca8023072c0ce8011127e022c177896480230074008896901162594174892f015e02fc01188e6817f022c179896480474824011401183961be4008408b83961c0c008c01112cd008e232890a803b24fc0ce81ca8023072c00e89690dfa25942808701127e0bbc19b8321104e00441af89550f121e2c2b08d591b022574830851f142d007628083210d9e072c4138345017e1c2449f801d12aa4544057835f1c6a1e243c5805d1ab220346c0892f03663fc47c58579161205140a582c905fa022c2ed802304b6089200ec93f068a14940e588270a06041c4ae8185015e45343738f8b0d12007411a914d0dce1664280832123ee0d7c71a864f0f16176c38c8d810fe61f942bc84730bee0fec3b4401d803a23e20c2c1cb127e041c4ae8e57125e05f602e91ca817f1b8c4b385010642072c386896502fa2554083895d1b2a381c72b8643017e3bd4497417d8642454479d80af0ffe358c40691e71e6624ba0b7c16f01ae0724382811c82df05bc5ed870317b905be38487071879058e0ce8bb882931b446274101989e341c1df8d1280bb0a2c3c4805d0f1501be0ca817e80931544623403980720122023cde116a500ee6ab81aa800b1c4c01a80d7008e039c0378005062605240559009224e1d340b7873703ba134c01d9091019604020a4c1c305de067a073c017039500ee5f580d7006a1c4c037800501ce0cdc28f861702de0d7c3c48d5920c2061c06581430075011e02381a081cf06bc17781ac808f035c18980350e26056484880cb008e333c83a82dd0c22074c139816f04c633da023c0350e26424406b86ab0e2a271c02380e501ce416c5f3876d000a17a488791d1003e0c0c0e290590afe086a023c0d7062600d438990910196011c0be831302c606fc0a48017066a40b40c2417d8e2600d406b90910e2a271c35582ef015e0d4c8e2876d0656377c11880ec808f1c5401a87130d56056406b83531ff60014375804717ce224c7f18d8b0606408c16b816f03a60cd467b87890ee6097c111817d05de069a023c15102b2271c91c804706161c7400f88ad225500d60ef803503be07540ef801702c50756174801703a905be0a482ef02dd00860108231003d06de70b8156835302940e4410387b200cc1ca4001858618b40db868f00021fdc3b38e32815f02bc08189b8815f02fc5a08337062602bc6af891c817f067405f4005800a06a20f1c005228d029600280a483bf001459941d5800a24b20e7c005114d072e002895e8393001461a41c3800a300a0e0c00508bd06fe0028c16837b001461241af800a26da0d6c005140d06ae0028a04834f0014547419f800a2d2a0c2c00516c105fe0028ad282fb001456a4163800a25820abc005163105260028b1a828f00146004137800a3052098c005173104760028c32821f001461b4107868a14942b088110eaa3de40c386810f05040e002819516bd015602a909a81c71b3438640b5869e077405a916b02060c0c16c8e4901c604dc8358971080205843e840e3816a45ac071897102060c0c0ee834f0b4a25e42e840e3816a45ac081830303ba49b205ac0b506061934071910f1519038e083864c816b45ac32681dd044e0d3c08780e31ada02d2087c0911ed6457471d9145108206f4753857d0431040e113917f1b1d03f66a19076805f1ab401740e98d5230a2070c00503362f5a06ec00514c9036e2c182130ba9036600280b717a5035e0028bd2816f00140cd80a5186a001406b819b016e0644502800516be0b8c5cc800516be03640028b5f03be2c6206cc6e505da299206bc19b019f00140528710803b147419c850113c6356440681b31fe23de47c584b3003902fe0028b5e816f001405b819b186502de17780af800a066c5af40a3870241f436c84a281431bac0238e7c807300e44d98649137900e63258038811f22e432186bf0d8234fa041c661010634c41e18d2081070f1c1e2406f800a246c49e82ef12c101a629681be809326d45094041869e079c74787e880770d3c0ee8b7d0c62476c72e8280802f001400b4035800a45c200cc30f0013147c30b400581060c7c0418041003213cc002833f13a10016004803b000a0124113803500de2dda00cc009007600140248bdd011e13d40418009007600141138069006a01bc02085130092006429981ad251614ec3e487cb101a360479a8156811f002401d800500d2012449f40838082144c0508083011e0ccc52340a18032310404184f50012010428980690076001402480190a6606b40508c0d03aa0dc2050c009003200ec00280490a6606b4041808f06660c4c27a80410a2601a46218e0e811f002401d8005044e00d403780191749020e004803b000a012400c8bde80df0ca42764035801201a401d8005009237e2012cacd01ed00260348035004a01bc00280090106064c13389b8806b0094037808318a22d02012c06f16ce0094041800500120c94113804106921c140c980350c0a363c04f84f500de001480c81ef0f9626ec6c08833120d00d60378025008200240028083032613d401a82270692))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac6e583ef07e21efc2b4801f01da06340c5829504d20aaa01dc03f1bba0f242c785b710f6048401a8575002e38fc08e80fb09d200ec78f8ea4807700d42ba803f0b6e21ec6ee83c9024203ec033801f007606340c580e51b96371425e82f4807700fc2db887b1bba0f2409080fb00ce007c04b80350aea03cc01d82ab04de03ba01dc0fb02ee12fc7524035807e37741c0858f0b6e21ec1e48fdb024203ec82281bb006a006c04b8099028203ac27084e515fe17f47d082490c0a2f0431b847f0c7e0c3401d91f504de371435280e281d70f2407d80f30b6e019c09180eb098a05da075c42109d621042828325239a068201ac5b710f60f2407d80f300ce007c09180eb01da059413981dd1fc2478401a412387923a9407d412181e600fc2db80670b1e0484048801f0246427c09384230e5e372a093c481090600ec92e412381e638ea090c5b710f637741e480f8823b16dc0338842821f1ecc7d6410d828e020e04183e701a1039e0b1850701cd03762388b9e81b30e6c0684035832a064c01a40b587ca02d4068c0d501a22eba06bc0ab20e103560ce800481a302fc4f080cfa31a031600e8010817f065400240a7814e3fca05bc1eb184e2332052c1210d69026e1ab8f84811b18a42c583a109320fbc1c9406f864a3264736857d017d018652d8d9b0dad00ee0308d96803b066c002401981360c32002c01d00de0014098801d01ae0ccc00880a50e2a00ec05780b7003206a418a819103560d7c00281310f121e2c6ac8d8114422c240de8125011902de008801d01ae064405b81ab007602bc0d680050262055c0d48315161215e4092809f018a05fc11181b701be0afa05bc00502620b9c06e403b803a035c14c80b6803b061c00c800502621bfc08e801705ca02ba00cc01d002201bc0878019037a064c00281311cae06aa00ec199019d006600c80a50e22066400cc01902ae0014098810f067e004401d80d10356149400e80d703123d043aa86851b0205bc133904102fd0076002801d0261034600281310326035c00ec017003900ee008801902ae032c06990f90355006600c803b01aa004201dc0190322037c0d54019821e006406881930075034638880a5002201be00b80d7000a04c400ec2e3015d006612c81e2800b006400281a10032007406c40198332004400281ab00de0064232810e803300440378019023a00140d5801d015e1bec0e48d8522a21ffc09b8d590eba43d40de406f8032047400e80af02ae01bc08786fb039236143258809209e1ca40bf8cc50af2002404f812680df055c00c811d000a06ac00e80af0eb60bc406e4019868e0d7400281ab003a02bc0e786bd0dfe05bc08785010032055c5f882670e923e9c0bf401986322b2c06887591ea21d546ab8d630c2a186c7f787910ae23a243238778800b04340ab801d015e06440c9801101ae0c3c19a8cf7224e1e2c00c8d811ac6296c09b80050392140471a85791612461c369400580de06440c986f7000904360378531003a02bc08681bd02b2304c3ee811d01ca28fc09b81e1024647440bb412380de304c08e819301ae0bcc06e410d82d6048c7cc406f8326043c00e80af0632035c19c90db03220044389871101ae067c0ac801d015e0c6452d8cc5026e00640a882570a1204348aa806f031e02a4272908b02f1067e00e80af0632043c0ab819301ae1ebc67b401d802e00440cf80d703520a2c0d381ab066e06fc0d7801d021e06cc7bc81430d020bd41808f4914a9069e00b81a6835f005c00881a9102220340d741bf802e00440df81a8803b005c008819f01ae06a41458191105206ac0de8337003a228c0a1904b037f1d546ac81af9e92278c194817e803b005c00881a9032206ac0cf80d7023a0bcc06e84b9003906b63a48d59036d069e0c88010833f005c0c3c199002106161168fcb013a09dc6ce8d9f113902fe7458818816b46e405a80bf18ad05f610f8f710429058e28380a4807b00f443641138152044a01ecf3d007a48fa000c5a1000105362ff914a829700cc73541478ba635d42eb414594e2260c52590a1146d044678d8980820f179c21640bf8776316a05ac3c71629022e4bb8a2d08ca293202ec5071af500967b683910c52416200ed0a102ad00260a3808b033600440a38107015e2ee405f8bfd001200745c1819500ba27b200ec147002202fc5fe8009177200740a38107015e0b9c52b83330e06302c28083131442147c0a687551ce236046b181251f4e15e4560809f037622648ab82fa80132ee46048025181a051c18982e905e62e0c52b819513da1be419b8c0b0a021d3c0048ac1016a2c2a012c107015e0c4c19c8f5b102e1cac17482f31e2233dc5c18a5715822c2c01280b4817f00440a38bb9017e30240888c0d003a041c057831305d214945c1861702c20a2c585902305e6295a088cc09020e02bc5dc882918e902fe0a38011017e1bf460640bf828e041c05780bf17060b9c52b83330e06302c28083130e9e2b040ca89ed226a29f43a481110da5041e14c801902c6051a00cc0af028e066c0a38011028a2ff40a5819513da0bbc604810700322c2a083c1470e06041a0a5c2e3170505160a282ef1811051617180bf1705041e0a386fd181a0ce460585010e9e2b0417680b514ad017618981470dfa30341a28703181601741af40bf828e) (ReplayFast.packedGroup 6 0x84c508407388fe11e4274824d017e17b409984bd07460e947d0814d1cce01cc1d683cd011e08bc93a8a1280e70354126847f029a1c3423c8fa11cce12f425f84e1017e17b410c8177024a095c047857d234601cc31c8dd9058a2722099c48108fe095412680bf01aa007412283df016a10941c2813302be05842608849047218147d08b590e1a03a607480ee847311e44fb84e90472084c11fc8d713ba267c26d8bec84731c3443182390bca431c802809c8267091405f847913ee11fc12680d5003a17b40bb823f024a3e840a6870d04a2095c0998f7b11a9095e2958a12826713ec7bd89db02661d3c4ce424588f213a412a824d017e03540ba8173010a133c122879307ba161c50882130dde09442348e7d0322179415b80a484ab035405f89d7003a004412a8339049a02fc50786d9141a449400482e90c0a27244cc80250e9e420c27d89f684ab1b8c12680d50d9e1c32126c0bf04160934507824d018a082c06a8253a31a2f72126c0c50bda094c12690ff1fdd093612980f301aa17b45ef83370499094e07980bf1422035405f89d70bda0ce4126c5011c69092623c8232848f020c10c823f0b720532122c57d0161090610c91e2847f1ecc885423d833a065463041499a0e342c0a38d028133026468f8d1d02aa348204cc0991a5205246984099828e05646954005813200120c6c18d000907a60f4800483cb0794002405d80ba00120e4c1c9000908ee92380048323064400241998332001211bc43d0009062e0c5800484673534002411d823a0012117cdbd000908ae4018004807b00f40024229a2260012112c8b30009088e35b800484433cf4002421fa47e001210ec8070009086e6e180048433149c00242178a520012109c6f90009083e230800484171c0c00242098a9200120fac545000907be282800483db152c002409b81360012083c0050b62141445f81070ad1078e2a8839480ab015471b41bd837a00120d6d279000906762eb81d50ba1066e7978dc520fe02d2039cdfd00e63a0204cc0990122370a0b2c16506dd0636240843c8103078c00840419cce0632012c0050a964a1c0b08041099e00940ca80b4804b058402084cf004a4a1c0cd8081000a07bc0ba81950396391c69b8cb905422d920cdc00502c201041289287248e066c0ce81ed00b2021c0a581ac83db0f840f681ad8bae06b20f6c1f30e1901060b08de902c2377402082dc837f03ec00840419bba1abc26184bd1ca2379c0f68083000a066c02084231ed5010635681bf000a066c07d821d1896010443341eda50e06562eb81d51b4500960b080050a4e152c01288b31e961abc7958de700163bdc046c08d010500960b08025099e377416e402583ea1b74002854b0d5e3bdc0ca8f2b1bce020c0058024832b00140fa86af1dee1b7436c86f90a9600740ca928702c210f405a84e902ea07cc0f691ed1e02188c0fd80c71ed62a34016808722d600440f1929083f70ffc00441f5800a0674943860f10521c320f9c033004907be0cd81751ede0adc18092631c1107b614581ed0d0e149c41481611fca3dbc760887f0336498c42e82dd1c920c2435387930ad203c46f4910d0bd507b62938161027a3d2c6f48fe483d7459c0ea821683d310b457f842b1f560fbc5b7843c81bf037c481410582ca04120f3c5d703aa38920f2c5050e8d078e0b5800883c30adc3cb8f4c83bf32b435f8caa800332346508001194507560ef81d51a15077e2e6801d0861077671b87bf085d05460a88d1e835f06bc6834151989a054468240018d7e00020eac5cd039f00740e5c1650021070e0e180131bcd0726041842b1b7a178c431413798ba34d409b816302ae34ec6928e771a59071619b831314c612da00cc01909d5070e2a9838b07e9070635081611dc906fe4308f98837b152c05a41b78c6a46020d9c7911fde41041cf41af989e054468141ad9a26340c0a48d068357176c3eb41a9893247220d3cf2d01ad06863d480d6833f034c4c041998df2183c6df8329047d05061558140832f1bac801419384663a7421641919da2200c7fa8dbc831f288c51b877714e5063658b814c8147160471240778702028c0ad84a307de01dc58e40ff8156034c22780ff0e661cd46ac8d8101f9062e2818f62823b149c08e8f4a83130ecc2de4187876616fa0bfc3b3038105e61d9837c82df0ecc1bd40d187660d92038c07101a105ae22c80d082cb114c0684163878603420acc3c101a1055e1de80d082ab0eec0684151877203420a4c3b701a1051e1da80d0826f0f1c06841318b760342085cdf5021500060fc8000805f14b4017412981a62232093d22f0251048e2b1819681c303844a141038b02040a074c52d01d1039e0738f44824338b46eb411d8a06149c4598479247e16cc2528de700160232080c0d1029237ec08040f38dfa0012076c0ed05860b0464440ed95b23242032c47900ca39940aa815a81d71a4c5ca40e58b4e107a011cb170d4e1dec7d583f12519005e0028017004500ee00e80ee806b12fc2628420802f00fc6ee83c90b1e16dc43d80f3024203ec00b83970b6e019c01d803502ee22b404c849b01c70474002403582e2062c01a80978a06001201ac4a71e0a00d201dc4791d4900d63df8498802f163c01f85b710f637741e4812101f603cc03380350aea005c71f811d0076)) (q (ReplayFast.packedGroup 6 0x127413f8215059a08c4167400f8d0e058488391390ba5002e23c80970432003c005817502e204ec732823b0b660064030808d1d02020c0e1803c8033002c0b8823b0432399409d813d02ea003c04b80bf003a00041d288ad0032020c75c838701423a0404a8011001202ac0da8c3f0e4e283200cc5b3012e3bb41108d23175a224a005c00f08f2000410f82330b16002c1c480191dda088c11d85a702c221240509088803311e4119800b00e60f34125821f08f208cc0058073074a0f341c480bf04320074112884909321efc04a81be801711e4119821f001e0864030818b00e60034005888b0931003e23c8219001e43b410f823300c20e3403280730b663ab4046400f88f2025c10c817502e204f409a8e65001e420c1c080771a46020a007c1710476086473285b302ea11e400e80611ca2020c21181be8003086406b8019000211e42109240800300740088031001e035c00085ff0bf2181410982190072093405f80d501a600d405887b315ee44e4020811908fe042c1d280fd099a1d546ac82cd0d0236043c48f4103624af201ac0390a46034c018800f01ae00041098019049a02fc06a801d028605cc0af8161006a01240ef81c517b501260b9803101ae13041d8823e806b17fc2fc860503de08643df919f09d611fc0a68af70b5607348f781c5149100c600780d70002181410980190072093405f80d5003a009411e81951bd6050c0b980310022034c0e581df02a2467c7b640318022093c29181c502ca02a455a400f80021b7c007803103e60264007801901ae000436f803103e605cc0128039049a02fc00e805b1d5a3cac6ee8049011e08bc7fe8ba121f603b2018c00f01ae02d40418f6d006a052a007c00101ae003c05a8083006a091a007c0d7000217fc30282130032086401c824d017e00740ba817300fa02140e6800f029a11fc14a812e801f0e8c26786811d4616d43e7800f04f6032c7a08a6e801f03bc0c781111901000600080190b1215f42c3808302ea0adc6708cb5015d000606b80d5049a1c34018846900021bcc03680c1001e3a44267822f02e60e1405180b4801f02fc00e919f01ae0304005800f001a17f400c824d0b5e374c6f386250c8238541c2830302420432036c0d7043211a400c806d1ba611fc7a3812e80db035c10c81ef08d202fc00e8e910992133c78f847f01d22122000c0d701aa08640f7824d0e1a00c42348019017e007404d90c701de0c1c0b686411f42012478f800116b22124059404981ae086427484111d223ffc2d48082800300c406b80c101aa08640f7824d0e1a11a400c90c7060e19047d0801d017e026c0778039095e13ac1178385007e052c01984bf016a16ac00081df026e10d42208d28800304a40e5800119cd00c603680d70c12369c1f785e5013a035c0f7803100160354126870d0c720cbc05f80490dde123a024c0490136376406f40318062401c2ba81c881bf01240f58e631bfe1f3c0a2409d81aa086406b81ef049a1c341f78f1f0c72179419780490032046c0ad81d116ea0d5c377809d1092007c267817722023ab204ecce10092004c6ec81eb1cc637fc3e78cb5148101b606a821901ae09343868019007202fc00e85ed19da20a4091813f02b6064400980e90092369c0d0809d01de37f426080e102ea0214036409d8c1217946d38049002613a406a824d0e1a20a400c8039003a027463e81a71bb206a425e84bf218e0b141838301214e021464a80f901bd06a61ef83dd010a398a0d3c24d1ad209f20d0c24d033a379c7b6809881d3004c7d080e916b1064606b8019027e0354126870d024633b4424801f03223e8423480b28323035c00c813f19da212406a824d0e1a056c2748829007200742f680c3045e3db470a80e182ee0494070852b04a50386295896b01c20ba4499415b81ae0864097c0fd025d04fe09c8ab103ae0adc30483ef032104be12682191092007c26583a5026601847b6808281fb07bc6c640198432035c0f7824d01aa00742c286d90e1a03f4733860f1cbe19d4676832908fe09040b8815f0562071c5ac801f200a006207ec0d50432035c12686d90e1a161423c80650d5239346768e41027e056c03080570119035e004801d002200e42f680d70f4a1eac6ac875101f903ee004844f002100e600e80110072095405f80d50bda03ec4ee89f3034e410a07dc039017e035400e85ed0426275c0d08008807302fc06a89d703e2095412680bf003a17b401c88d311ae084c46a84330a5627dc09782e9118e20a4464403983e207bc01c8219035208e411f83a509d602fc00e84150f7e03ea11fc1ef04320f7c20884ea847308640b983ad099506a60f882190072095412680bf01aa28440d48fff010a1ab44e041a9843206a20f8c219007209340308073026606a62108082826708647958ffe80e708dc0b980b480c308640ce8195160d00e612a824d017e035400e85ed043211cc274847908fe27dc0308073004a00e41098605047d00e64eb8a0f13ee13e464388050f7207c4295809f024a08bc1b98eff03520adc01c849280c302fc23c89f704aa093406a801d0bda38ac0998a110426275c11c81a100c227c20d0c0ab0341018627d852b1cc2018471a812513622e5c639423991a62354295806105d204944638b97119106866cc81f10e9a068446a41338c1a) (ReplayFast.packedGroup 6 0x1e843f1818905d6061a006c173003a00840018013046e11fc267823b020606340198175095e3c2402c8b9b1d7e0b4c043801f057a489c116808922fa0adc0148cd5197633a40288115001900a60148caf1982081c14f9268805316540038cc319b6009c2f0400780a2001a006ce870346009c8824005803a0084001817302ea001400640138066016c1e68086801b00cc10c84af001a021c02b805b020618a46688cb71a561ff4697400d879a1b2c668840f196d00160018173095e0e6402985a30476040c0028cd5040200341eb80d100021e8466b87e30ad6061a006ccd502aa07b46694005800605cc1cc823b0206168c02981d3006600840ba80bf003a12bc160800501a200941308eff001a3fa401c81f919d1003642789751905001616081d30f3e1e8c3a28767029e076408a884e800707b40018d0302e605d405f801d095e0004002802b002634cc67d8cb919a6204c0068573009e42ac1ff8028802700ac03e80050002000c681817302ea02fc06a801d095e00b401b8013197e33646a0804f0ae60ff4014c029022a3a340b74037996233fc68080290ae60ff40b787990fce1ec4744817f046a00dc215804918d500b601580050002000c681817500d600b46588cff1a0200a42b983fd0bb605bc3cc87e70f623a242fa817f0872352a016c00502e6004c1608cd88027000c00280011a0605d405f801d0872004c855842b03f5004e21a83ad002500ae00280031a0605d40108173017e00742578d89001a05640a3802b087234ec1d68d2c805732941d68c9c801b33ec69a8cb919a6204c64f804f0b3a045412e81a5029d00160108173043200341d685a5099e001437586c902310036104800d02e600ac0018021003a00b407d82dd008a204c5d0402d805a1bac6cf8e3d1d020012016c21909d23eac2f38197099500ae000817303de08ac2158fab007a00b2006c00102e603cc00681ef0456011c34e8faa801b00740068001228a07ea006c0f300060004681802102e602fc00e800d021e188c1f9822b005600241ff8055193e0ff4653402b817e00740088491033d004e6478c83193e329c652802907fa165c100856c800705d40108173017e035400e806b00b22e6c012816700fa385400181ed000a0f4c1248219002603cc07586a101ba082c3668d9d0cf9004e76487c704d609c400082490056084c41486eb00d2183c7c8808f082e004a015cd9f1b3a06143868ea9006e0cb41144005804a09449138e7307b9000e0ba817300422e6c0b380251c2a022415e8d03095e000c65f8cd90052045400283d1099e34b42da80510081001625780011a6a35042b983fd02de1e543a0814f009a32a4002802a800705cc0108b9b004a340c0ba800307a616dc1e8800100c21a8406e81c10d9a3eac21380af0012083403283fd197a0a74675406182e600845cd802500060f4400085b71dd618e40ba80d5003a08640308fff1dca02b47738f910e1a1b8410680af00120044227806599ce0a7465c406182e600845cd8003097a00941e8800102ea059c70a8eeb045a0d3c10c80fd005609f2024c0b724b2044a015c09103f5000e0b98021173605d40b380251c2a340c124801d095e133c11b92270d023afc2da82d30d4e11cc0018cca800f045416f80d0800708b4044800300a2341a001c2bd008232dc2cd80d10f3a1e7c6dd875f0e8a053c0038003022e0124657857b005605e41fb84f700c2330424b8ea90f6a161431981ab197901866578643053e0adc0dc8235018e029c63240499db607b41ee4041805204540a787430e8a1cf438d879f135615340d180d119ca0834697403d897a16bc10c8fd11d4100b6000802d004205cc00e84cf046e3e443758f6b010e0f743648e72807308047f440378186031c04a822a802727dc5fa80ff12ad00360068013010d008601081ed007100860f6807500420214012807b02e605d405f80d500d6000401e823b099e08dc0c683951dfe18a457f801f056e027c04980b9008210341058037009212dc05d4049803a00443c687370209010610986ef014900f6042807500f605cc0ba8de7023a078a01cc001004202140b982191f2204cc265402180420214018c01d08d5008600e8011001202140b58d0a803316a40ce400f8032441c00c800f19da002c0008219006a00842d39089032a325c08c80e70061008600080350432132438680e70dba11fc27084cf02be05cc0a18e91017e007400c800f19da002c0208049004200f42e38af70b2217ac03082151d9600e2030c2a7061a09d46838d0b086e3252010c35b11060854153830d00422bdc0c981008093175c2ec8e8b021a3b443fc91ef05620c1c13c812701160c4c25b87891ab2004433c81831381010607386dd1f06227c0958717003e043405c8d48807b06740f3817d0b5609ec77f81dd0102054201ac0bf003a006400580010432084c01a84cf099205cc0af847f0cea0adc01e8eff035d00f610c84c907be3c0c57f8ffd007303e40084035842633b42d381950ba644e4018c08502be0f7c10c84c10c0e0adc78180fd1bed0066007800b0272000410c801d02ea05c411b84cf09c213a423f85a71c7a046411e83df0b0202847148397059a414c9108afe801f33b40008219004a05841288687046e133c27084e9001e05d41ef85811c5202c438680e70dba))) (q (q (ReplayFast.packedGroup 6 0x1e2c6c090410416283a006c3390019000e00180c501e600d2001c00d018a148419c81ed0416283c84389a7112a184400180af22a227dc17189c922d61a5489280111301000e00e8227141e0d746b989c910fa3cd45f5824d110a33b401680091aee000c00f89ef130100560098313005d004e06a80c517b6004c00a80f317bd0056062888713ae37d46ab8f410eaa184c30c8d811ac600a400a403783da002a014c0c50f2218b40144035866e41dc6ac8789009900be0628d71141900b63b280c4803f007c5ac809103c900ae1d58d288053314c0d9402783de07a2011c0f30331006e1078432801f035400740198376078200bc097094500561058bdc8023000c0044007841e001a006c0f31421001e001855503ee011c05a810d070a001c0fe81ef01c6371c0118db8800f000c2aa81f7021a011c00b80b48007000c024820f001a0044003400d8092083c0018029003a01240068015041e0f640df4015801a01241c0801503ee3b44428803f0b1e07bc10780bf003a035400184130486006c00880b5004e00641ad821701e600d42758beb01ca121408f86268033083c83480f100322e342d582dd02a605745ac40278092083c00181f7002a163c00d8011016a214401f802b01e2009c00c828b171a2ce2015c21701e644f2013c01b03ee0124107819b002207fa00dc01503ee3b44121858f001a2144024820f003a03540018d73004e322c4d2907904fa02d407a801a804f01241078003004e00a600880b4804f0d5c00a81f710a23b446b9803f0b1e0124107801d01aa000c1ec801b1dde07fa00dc01b17d61aec313401b81ca133a006c049070200540fb8ed1007e163c10780bf003a03540018ded01de089c00880b5003600a46c3802704ea00645c687b30019009e0a081768037012400e820f017e03bc00a81f71da221446f680f70022017c00180b51f4218142d285c31ad2369200ac0110006009c0f68015000e16040fb8e8b23dd005601381f7000607b4003858101ca00ac1c281ad003a03cc2e18bfb23de006c2c88015005a041c1398271006e48840259227005d00de81d80b901920424031402f81aa00745f581ed03ee009c0158bfb23de000c0038581035a0e142e180e500360054083827104e61644313907902a6121401b401b803a03540fb82d121c6003200ac1f70006001c2c080e50b223bcc00081f5008a121400d80150192012a015c027000607b4003858103ee17542d591ee804f000c00881bc8027035406989d6800707dc001802b004e00bc0278013008616dc0fe40438006013c1c181f70026009c017802b041e07bc2b483ef03fa010c216404f83ee000c013802f0056013c2db87ce809f000c01381f7005e083c0418005210100be2d483cb043608741f78bfb1cc5009e013802b009e0812013c0d500060f2c2d480270056083c0f7802f0ad214fc02880438002371a017c20f0b9215fc2be83cb0e5a08ac7c8805107e207dc6e38db91dd600bc05e80430e1a1ab47fb40438426416473980bf00f100be00e80c2804f00ac001820f03de07dc06080b90086009c2d48fa11f2214fc5fd856900ba01446e380671b723bac783802f00de1c32028c3ad23dd009e0158027009f00146e387ce804f010c0138002808707dc009802b00060f2c0f780c10172104c0218dc703f9010e10c83a5170100ae0fb80030056083c0f785a90796160c2b483ef0a7e3fd4117402b8006083c01583cd009d00ae001820f0106005e00b8c4a803315a47f081cc800700740fb800323ae00aa001c00300320014015c043000600aa00ccddd0fbe07f2001c1ed008600740fb8ef100060062021c1f71cf607dc0098ddd1895004e00e8012800f0f7c0034027841e020a008c01d01aa009c021844900920214008804f002605cc0028beb0c4e344c24882071e123382024c1cf0085004605f801d01aa00145f5801114920c4c4c0819f2245010e0f68d0a804f007406a805700a2009c02c8052804f014425783af02ea05cc65986271a16169c0ca80490d8e036c35e81f7042233848da802700863424013829d00861d8c679405187b6342c02a805080b7007407d40598892016202ac44900aa01661ec803280ab007406a805500af00145f54055803a03ec02983d3010a340c1fb81731996189c08a8e1f03b63462029c449075a0522028c1751965013e04183dd000a371c248404d86263a141638a1080930f6c92a40478aaa445a010c0ab13e5000e1158003075237ac010404588420e5a020c0d5007b00745f5403980e204c462d403783ea108a019c01d0396342a016c5a51bc100ae0f6808280431b247d5400d8c4e2faa001c0070006001c0b4800d0bae05cc3648626801b07547e381730c4d001e0a8800718aa051c62b400782a2055c0b18d1c800b00740ba81730042000c009823b099e08dc0c6847f000a001c00683d71c2a00040148ce519f21b2c65b8b9b1d7e0b4c01382bd244e08b42f0917d1a5d00a67688f0301720792006c007000a000c0b9801d0042004c0128b9b19f1001e002800302e6007401080130476040c0198175017e0034658800704c23bfc31482b7198e33f46478cdf022a068c013829d0ade081c3b088db019a25ca003c4af02ea05cc001801d0042004c11d8103000a003465883d7000233fc6638cfd0ad601442ca800701a2) (ReplayFast.packedGroup 4 0x360401f4005819e00bc01480d5003a01040088005041e001c000800b14922f0c27d8031002a296c0158ab3015e027c676821d00fe0064007801e8063000c3a487511ab2202c0218f3917be084c5ee402b802a15e46d4817b15662f7405781250255007601480d500560046004800d00b600440c0804f003a0112015c00300222f2c5ef821317ba006c5e180bb149e19247bd8b77005a04940118ab2805303540e780290082036401881ed005500c60e78011009d00a60178029006e2f0a014c003008e00c4002802516ee00d43aa8d81039e00440c082e5005202bc55980391afe00ec0274039805e000c52485d70071011e0178003004a2ddc01a87551b02073c00881810002002c5e1800505ca00a462c8c9f015e2acc023803b065226bc524400f805e44041d281b7001e02d2027c1ed193d01160f68c7680470ca41598f6f1ae6008c022402f8d7a000e05f8002802f13fc006802f0e921d343a8876b0f52202c23984070f220dcc321801680970e14025884880430084062404b83ea03f201cc0390189011e03880c4808b07d4589401d803a2a32021cdf5018900fe82180c4806b40cc062402f98a60312016d04f018900a681080c4802b3e9c062401383ea1332008c0d30189003605580c48007004c00a80c50006033c4cc800d1e22)) (q (ReplayFast.packedGroup 3 0x132005c0051422000c06a800500321a14341803d004a2722000c00501aa275c01780d5000a005401e800b13ee007419c801f000200340044001805e0354002801d0672005401e800b13ee000401980190d02007c04f8aff03ca10ac00983851091007e18984fb108d007606a802f000600140198015007a2774026800b00021e2c4fb8d811ac6296c1018f39137e027c0108a1501ce009c57f804b0855005600180190d06005200cc00501aa275c00c800514220a1c0264019867200560028a10802300bc06a8003000a28444eb800b042627dc50782e922a2272441480ae801f04944e4802d015e008c4cc40078f16) (q (ReplayFast.packedGroup 2 0x32004c0d5000a000c00580070002002401e875d0259002602d800907d6146c00b400b800a283a003c0d5000600140008049041e084c3718011141e00f400d89f7147e1924174800f1ef5000606a800513ae0004005820f000e0ce48ac80010016083c3c58d81001b00fc004400781aa00144ee89f3000e) (ReplayFast.packedGroup 0 0x5f80d5000a275c0008213000a000c003800b001227dc79c88090e52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31040 : (runProg 6 (evenMask 217) (s31040,get4 s31040 0) p31040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h76 h80 h88 h92 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u77 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u61 := (R (R (R (R Z6467 u24 24) u44 44) u88 88) u108 108)
  have u125 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u28 := (R (R (R (R (R Z7636 u24 24) u44 44) u88 88) u92 92) u108 108)
  have u128 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88) u108 108)
  have good : Claims4 f s31040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z998 28),Z5301,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1940,(R (R Z5807 u56 56) u120 120),Z1940,Z1940⟩,Z2778⟩,⟨⟨(R u76 Z184 76),Z4534,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1200,Z5428,Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R (R Z7019 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4813,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1484 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7614 u44 44) u108 108),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u128 Z3300 128)⟩,⟨⟨Z724,(R (R Z5204 u56 56) u120 120),Z724,Z724⟩,⟨Z1749,Z5675,Z1749,Z1749⟩,(R u113 Z2551 113),Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4016,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,Z5322,Z1042,Z1042⟩,⟨Z1967,(R (R Z5849 u56 56) u120 120),Z1967,Z1967⟩,Z2831⟩,⟨⟨(R u14 Z249 14),Z4673,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u28 Z1323 28),Z5449,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2182,Z7149,Z2182,Z2182⟩,Z3035⟩,⟨⟨(R u65 Z452 65),Z4836,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5581 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7748 u44 44) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3325⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5223,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1789,(R (R Z5702 u56 56) u120 120),Z1789,Z1789⟩,(R u49 Z2590 49),Z3649⟩⟩,⟨⟨⟨Z87,Z4252,Z87,Z87⟩,⟨(R Z1121 u24 24),Z5349,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1996 39),(R (R Z5871 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2942 u125 125)⟩,⟨⟨Z292,Z4768,Z292,Z292⟩,⟨(R u28 Z1368 28),(R (R Z5477 u56 56) u120 120),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2231,(R (R Z7275 u44 44) u108 108),Z2231,Z2231⟩,(R u28 Z3061 28)⟩,⟨⟨(R Z510 u78 78),Z4856,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1567 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u128 Z2469 128),(R (R Z7823 u44 44) u108 108),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3422⟩,⟨⟨Z923,Z5247,Z923,Z923⟩,⟨Z1830,Z5733,Z1830,Z1830⟩,Z2652,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4407 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1170 u24 24),Z5402,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2067,(R (R Z6889 u24 24) u88 88),Z2067,Z2067⟩,Z2983⟩,⟨⟨Z329,Z4790,Z329,Z329⟩,⟨Z1412,Z5506,Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u76 Z548 76),Z4895,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5644,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u113 Z2514 113),Z3495⟩,⟨⟨Z969,(R (R Z5273 u56 56) u120 120),Z969,Z969⟩,⟨Z1867,Z5750,Z1867,Z1867⟩,(R u113 Z2708 113),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,Z5305,Z1005,Z1005⟩,⟨Z1948,(R (R Z5811 u56 56) u120 120),Z1948,Z1948⟩,(R Z2782 u120 120)⟩,⟨⟨Z194,(R (R Z4539 u56 56) u120 120),Z194,Z194⟩,⟨Z1278,Z5433,Z1278,Z1278⟩,⟨Z2144,Z7066,Z2144,Z2144⟩,Z3011⟩,⟨⟨(R u80 Z388 80),Z4820,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1490 93),Z5554,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),(R (R Z7657 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3309 128)⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5209,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1753,Z5688,Z1753,Z1753⟩,(R u113 Z2555 113),Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4035 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z5327,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1972,Z5855,Z1972,Z1972⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨(R u14 Z261 14),(R (R Z4694 u56 56) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1343,Z5453,Z1343,Z1343⟩,⟨(R Z2186 u108 108),(R (R Z7154 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3042⟩,⟨⟨(R u14 Z466 14),Z4840,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1531 93),Z5585,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),(R (R Z7769 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5232,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1812 u103 103),Z5707,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2604 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4312,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,(R (R Z5369 u56 56) u120 120),Z1139,Z1139⟩,⟨Z2030,(R (R Z6794 u24 24) u88 88),Z2030,Z2030⟩,Z2958⟩,⟨⟨(R Z299 u78 78),Z4772,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1376,Z5493,Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R (R Z7335 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u128 Z3083 128)⟩,⟨⟨Z528,(R (R Z4864 u56 56) u120 120),Z528,Z528⟩,⟨(R u93 Z1581 93),Z5614,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u128 (R u80 Z2477 80) 128),Z3451⟩,⟨⟨Z927,(R (R Z5254 u56 56) u120 120),Z927,Z927⟩,⟨Z1845,Z5737,Z1845,Z1845⟩,Z2668,Z3758⟩⟩,⟨⟨⟨Z139,Z4452,Z139,Z139⟩,⟨Z1186,Z5411,Z1186,Z1186⟩,⟨(R Z2078 u103 103),Z6963,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2987⟩,⟨⟨Z347,Z4796,Z347,Z347⟩,⟨(R u28 Z1420 28),(R (R Z5517 u56 56) u120 120),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u109 Z2322 109),(R (R Z7546 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z555,(R (R Z4900 u56 56) u120 120),Z555,Z555⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5649 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2521 113),Z3524⟩,⟨⟨Z980,Z5279,Z980,Z980⟩,⟨Z1871,Z5760,Z1871,Z1871⟩,(R u113 Z2720 113),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R (R Z5309 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1956,Z5816,Z1956,Z1956⟩,Z2787⟩,⟨⟨(R u65 Z221 65),Z4584,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z7105,Z2156,Z2156⟩,Z3026⟩,⟨⟨(R u80 Z397 80),Z4826,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u29 Z1502 29),Z5572,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R (R Z7665 u24 24) u88 88),Z2382,Z2382⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5213,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1760,Z5692,Z1760,Z1760⟩,Z2574,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4043,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),Z5333,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1976,(R (R Z5859 u56 56) u120 120),Z1976,Z1976⟩,(R u49 Z2908 49)⟩,⟨⟨(R u14 Z265 14),Z4704,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1354 u92 92),Z5459,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2204,(R (R Z7220 u44 44) u108 108),Z2204,Z2204⟩,Z3046⟩,⟨⟨(R Z483 u12 12),Z4846,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1553,Z5589,Z1553,Z1553⟩,⟨(R u109 Z2424 109),(R (R Z7797 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3361⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5238,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1817 u103 103),Z5714,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2614 113),Z3691⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4350,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),Z5380,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z2035 39),(R (R Z6823 u24 24) u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2965⟩,⟨⟨Z308,(R (R Z4780 u56 56) u120 120),Z308,Z308⟩,⟨Z1402,Z5498,Z1402,Z1402⟩,⟨(R Z2240 u108 108),(R (R Z7363 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u76 Z539 76),Z4874,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1591 93),Z5623,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2506 113),Z3458⟩,⟨⟨Z934,Z5259,Z934,Z934⟩,⟨Z1851,Z5742,Z1851,Z1851⟩,(R Z2675 u120 120),Z3763⟩⟩,⟨⟨⟨Z160,Z4464,Z160,Z160⟩,⟨Z1192,Z5415,Z1192,Z1192⟩,⟨(R Z2082 u120 120),(R (R Z6976 u24 24) u88 88),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z2991⟩,⟨⟨(R Z351 u103 103),Z4801,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u28 Z1428 28),Z5526,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u45 Z2331 45),(R (R Z7572 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5194,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5654,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2527 49),Z3531⟩,⟨⟨Z985,Z5283,Z985,Z985⟩,⟨(R u109 Z1906 109),Z5797,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2752,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1038 u88 88),Z5315,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1963,Z5845,Z1963,Z1963⟩,(R u39 Z2804 39)⟩,⟨⟨(R u65 Z233 65),Z4620,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z5444,Z1307,Z1307⟩,⟨Z2170,(R (R Z7116 u24 24) u88 88),Z2170,Z2170⟩,Z3031⟩,⟨⟨(R u65 Z440 65),Z4831,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5577 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2386 45),(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3318⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5218 u56 56) u120 120),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1765,(R (R Z5698 u56 56) u120 120),Z1765,Z1765⟩,(R u49 Z2586 49),Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z5338,Z1114,Z1114⟩,⟨(R u39 Z1987 39),Z5867,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z283,(R (R Z4719 u56 56) u120 120),Z283,Z283⟩,⟨Z1358,Z5463,Z1358,Z1358⟩,⟨(R Z2211 u44 44),(R (R Z7265 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3050⟩,⟨⟨(R u76 Z499 76),Z4850,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1557 29),Z5598,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7801 u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3399⟩,⟨⟨Z908,(R (R Z5243 u56 56) u120 120),Z908,Z908⟩,⟨Z1822,(R (R Z5721 u56 56) u120 120),Z1822,Z1822⟩,Z2626,Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4368,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,Z5389,Z1148,Z1148⟩,⟨Z2043,(R (R Z6856 u44 44) u108 108),Z2043,Z2043⟩,Z2976⟩,⟨⟨(R u39 Z315 39),Z4785,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1408 u92 92),Z5502,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),(R (R Z7379 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u76 Z544 76),Z4887,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1595 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2510 113),Z3464⟩,⟨⟨Z960,Z5265,Z960,Z960⟩,⟨Z1860,Z5746,Z1860,Z1860⟩,(R Z2680 u120 120),Z3769⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4508,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1196 u88 88),Z5424,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),Z7013,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2995⟩,⟨⟨Z360,(R (R Z4809 u56 56) u120 120),Z360,Z360⟩,⟨(R u29 Z1468 29),Z5530,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),(R (R Z7598 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3293 128)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5198,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1730,Z5660,Z1730,Z1730⟩,(R u49 Z2531 49),Z3559⟩,⟨⟨(R u28 Z991 28),Z5295,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1931,Z5801,Z1931,Z1931⟩,Z2768,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z999,Z5302,Z999,Z999⟩,⟨Z1943,Z5808,Z1943,Z1943⟩,Z2779⟩,⟨⟨(R u76 Z185 76),Z4535,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1254,Z5429,Z1254,Z1254⟩,⟨(R u109 Z2128 109),(R (R Z7046 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3005⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4814,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1485 93),Z5539,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3302 128)⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5205,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1750,(R (R Z5676 u56 56) u120 120),Z1750,Z1750⟩,(R u113 Z2552 113),Z3594⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4024,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),Z5324,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1968,Z5852,Z1968,Z1968⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R u14 Z255 14),(R (R Z4680 u56 56) u120 120),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1327,(R (R Z5450 u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2183 u108 108),Z7150,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3037⟩,⟨⟨(R Z455 u77 77),Z4837,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1527 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7749 u44 44) u108 108),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3331⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5228,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,(R (R Z5703 u56 56) u120 120),Z1799,Z1799⟩,(R u49 Z2591 49),Z3651⟩⟩,⟨⟨⟨Z88,(R (R Z4298 u56 56) u120 120),Z88,Z88⟩,⟨Z1127,Z5358,Z1127,Z1127⟩,⟨(R u39 Z1999 39),(R (R Z6719 u24 24) u88 88),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2946⟩,⟨⟨(R Z294 u78 78),Z4769,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u28 Z1369 28),Z5480,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2232,(R (R Z7313 u44 44) u108 108),Z2232,Z2232⟩,(R u28 Z3067 28)⟩,⟨⟨Z512,Z4857,Z512,Z512⟩,⟨(R u29 Z1568 29),Z5605,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2470 80),(R (R Z7830 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3424⟩,⟨⟨Z924,Z5249,Z924,Z924⟩,⟨Z1831,(R (R Z5734 u56 56) u120 120),Z1831,Z1831⟩,Z2662,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4408 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1171 u24 24),Z5403,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2069,Z6909,Z2069,Z2069⟩,Z2984⟩,⟨⟨Z332,Z4792,Z332,Z332⟩,⟨(R u28 Z1414 28),Z5507,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2315 109),(R (R Z7506 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3211⟩,⟨⟨Z550,Z4896,Z550,Z550⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5646,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2515 113),Z3498⟩,⟨⟨Z970,Z5274,Z970,Z970⟩,⟨(R Z1868 u108 108),Z5751,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2713 113),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z1009 28),Z5306,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1951,(R (R Z5812 u56 56) u120 120),Z1951,Z1951⟩,(R Z2783 u120 120)⟩,⟨⟨(R u1 Z195 1),(R (R Z4540 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z5434,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2145,(R (R Z7095 u24 24) u88 88),Z2145,Z2145⟩,Z3016⟩,⟨⟨(R u80 Z390 80),(R (R Z4822 u56 56) u120 120),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1493 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),(R (R (R (R Z7660 u24 24) u44 44) u88 88) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨(R u80 Z755 80),Z5210,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1755,(R (R Z5689 u56 56) u120 120),Z1755,Z1755⟩,(R u113 Z2556 113),Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4036 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z5328,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1973,Z5856,Z1973,Z1973⟩,Z2893⟩,⟨⟨(R u14 Z262 14),(R (R Z4695 u56 56) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1350,Z5455,Z1350,Z1350⟩,⟨Z2187,(R (R Z7155 u44 44) u108 108),Z2187,Z2187⟩,Z3043⟩,⟨⟨(R u14 Z476 14),Z4842,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1533 93),Z5586,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),(R (R Z7776 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5234,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1813 u103 103),Z5708,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2605 113),Z3679⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4317,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,Z5370,Z1140,Z1140⟩,⟨(R u39 Z2031 39),(R (R Z6806 u24 24) u88 88),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z2959⟩,⟨⟨Z300,Z4773,Z300,Z300⟩,⟨Z1380,Z5494,Z1380,Z1380⟩,⟨(R Z2237 u108 108),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u128 Z3089 128)⟩,⟨⟨Z529,Z4869,Z529,Z529⟩,⟨(R u93 Z1582 93),Z5620,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u128 (R u80 Z2481 80) 128),Z3452⟩,⟨⟨Z931,Z5255,Z931,Z931⟩,⟨Z1847,Z5738,Z1847,Z1847⟩,Z2669,Z3759⟩⟩,⟨⟨⟨Z141,(R (R Z4453 u56 56) u120 120),Z141,Z141⟩,⟨Z1187,(R (R Z5412 u56 56) u120 120),Z1187,Z1187⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6964 u44 44) u108 108),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z2988⟩,⟨⟨(R Z348 u103 103),Z4797,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u28 Z1422 28),Z5521,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7547 u44 44) u108 108),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,(R u128 Z3242 128)⟩,⟨⟨Z557,Z4901,Z557,Z557⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5650,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2523 49),Z3525⟩,⟨⟨Z981,Z5280,Z981,Z981⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5781,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z2731 u125 125),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,Z5310,Z1031,Z1031⟩,⟨Z1957,Z5838,Z1957,Z1957⟩,(R u39 Z2801 39)⟩,⟨⟨(R u65 Z226 65),Z4596,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z5441,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2157 u44 44),(R (R Z7110 u24 24) u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3028⟩,⟨⟨(R Z402 u88 88),Z4827,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5573 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2383 45),(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R Z3315 u120 120) 128)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5215,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1761,Z5693,Z1761,Z1761⟩,(R u49 Z2576 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4200,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1091,Z5335,Z1091,Z1091⟩,⟨(R u39 Z1980 39),(R (R Z5863 u56 56) u120 120),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R Z2916 u61 61)⟩,⟨⟨(R u14 Z267 14),(R (R Z4711 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1355 u92 92),(R (R Z5460 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2205,(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),Z2205,Z2205⟩,Z3047⟩,⟨⟨(R u76 Z488 76),Z4847,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1554 29),Z5593,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R (R Z7798 u44 44) u108 108),Z2435,Z2435⟩,Z3392⟩,⟨⟨Z883,Z5240,Z883,Z883⟩,⟨Z1818,Z5715,Z1818,Z1818⟩,(R u113 Z2615 113),Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4352,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),Z5381,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2037 39),(R (R Z6825 u24 24) u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z2968⟩,⟨⟨(R u39 Z309 39),Z4781,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1404,(R (R Z5499 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2241,(R (R Z7370 u44 44) u108 108),Z2241,Z2241⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u76 Z541 76),Z4875,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1592 93),Z5624,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2507 113),Z3460⟩,⟨⟨Z936,Z5261,Z936,Z936⟩,⟨Z1854,(R (R Z5743 u56 56) u120 120),Z1854,Z1854⟩,(R Z2676 u120 120),Z3764⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4468,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1193,Z5416,Z1193,Z1193⟩,⟨Z2083,(R (R Z6979 u24 24) u88 88),Z2083,Z2083⟩,Z2992⟩,⟨⟨Z353,Z4802,Z353,Z353⟩,⟨(R u28 Z1431 28),Z5527,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u45 Z2332 45),(R (R Z7575 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5195,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,(R u49 Z2528 49),Z3536⟩,⟨⟨Z986,Z5284,Z986,Z986⟩,⟨(R u109 Z1917 109),(R (R Z5798 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2754,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3989,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1039 u92 92),Z5316,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1964,Z5846,Z1964,Z1964⟩,Z2805⟩,⟨⟨(R u65 Z239 65),Z4656,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1317,Z5445,Z1317,Z1317⟩,⟨Z2171,(R (R Z7130 u44 44) u108 108),Z2171,Z2171⟩,Z3032⟩,⟨⟨(R u65 Z441 65),Z4833,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1507 29),Z5578,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3319⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5219,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u39 Z1770 39),Z5699,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2587 49),Z3637⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4237 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1116 u24 24),Z5339,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z1989 39),Z5868,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z285,Z4724,Z285,Z285⟩,⟨(R Z1359 u92 92),Z5471,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2212 u44 44),(R (R Z7272 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3051⟩,⟨⟨(R u76 Z500 76),Z4852,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1564 29),Z5599,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7819 u44 44) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3412⟩,⟨⟨Z920,Z5244,Z920,Z920⟩,⟨Z1824,Z5722,Z1824,Z1824⟩,Z2648,Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4373,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1164,Z5398,Z1164,Z1164⟩,⟨Z2045,(R (R Z6863 u44 44) u108 108),Z2045,Z2045⟩,Z2978⟩,⟨⟨Z317,Z4786,Z317,Z317⟩,⟨(R Z1409 u92 92),(R (R Z5503 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2302 45),(R (R Z7380 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u76 Z545 76),Z4888,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1604,Z5641,Z1604,Z1604⟩,(R u113 Z2511 113),Z3465⟩,⟨⟨Z962,Z5266,Z962,Z962⟩,⟨Z1863,(R (R Z5747 u56 56) u120 120),Z1863,Z1863⟩,(R u49 Z2682 49),Z3771⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4512,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1197 u88 88),Z5425,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),Z7014,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2996⟩,⟨⟨Z366,Z4810,Z366,Z366⟩,⟨(R u29 Z1470 29),Z5531,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7605 u44 44) u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u128 Z3294 128)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5199,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1735,Z5662,Z1735,Z1735⟩,(R u49 Z2532 49),Z3581⟩,⟨⟨Z992,Z5296,Z992,Z992⟩,⟨Z1934,Z5802,Z1934,Z1934⟩,Z2769,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u28 Z1003 28),(R (R Z5303 u56 56) u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1945,Z5809,Z1945,Z1945⟩,Z2780⟩,⟨⟨(R u76 Z187 76),Z4536,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1266 29),Z5430,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2133,Z7055,Z2133,Z2133⟩,Z3006⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4815,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1486 93),Z5541,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R (R Z7652 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3303 128)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5206,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1751,Z5677,Z1751,Z1751⟩,(R u113 Z2553 113),Z3596⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4032,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1065,Z5325,Z1065,Z1065⟩,⟨Z1969,(R (R Z5853 u56 56) u120 120),Z1969,Z1969⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u14 Z256 14),Z4692,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1341,Z5451,Z1341,Z1341⟩,⟨(R Z2184 u108 108),(R (R Z7152 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3038⟩,⟨⟨Z459,Z4838,Z459,Z459⟩,⟨(R u93 Z1528 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),(R (R Z7750 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5230,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,(R (R Z5704 u56 56) u120 120),Z1800,Z1800⟩,(R u113 Z2602 113),Z3671⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4299 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,(R (R Z5359 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u39 Z2001 39),Z6723,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2952⟩,⟨⟨(R Z295 u78 78),Z4770,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u28 Z1370 28),Z5489,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2233,(R (R Z7320 u24 24) u88 88),Z2233,Z2233⟩,(R u128 Z3079 128)⟩,⟨⟨Z524,Z4858,Z524,Z524⟩,⟨(R u29 Z1569 29),Z5606,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u128 (R u80 Z2471 80) 128),Z3427⟩,⟨⟨Z925,Z5251,Z925,Z925⟩,⟨Z1834,Z5735,Z1834,Z1834⟩,Z2663,Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4420,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1172 u24 24),(R (R Z5408 u56 56) u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2074,(R (R Z6910 u44 44) u108 108),Z2074,Z2074⟩,Z2985⟩,⟨⟨Z340,Z4794,Z340,Z340⟩,⟨(R u28 Z1417 28),Z5508,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 Z2318 109),(R (R Z7532 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z551,(R (R Z4898 u56 56) u120 120),Z551,Z551⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5647 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2516 113),Z3503⟩,⟨⟨Z971,Z5275,Z971,Z971⟩,⟨(R Z1869 u108 108),Z5752,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2714 113),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R (R Z5307 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1953,(R (R Z5813 u56 56) u120 120),Z1953,Z1953⟩,(R Z2784 u120 120)⟩,⟨⟨(R u1 Z200 1),Z4547,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1286 93),Z5437,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2146,Z7099,Z2146,Z2146⟩,Z3018⟩,⟨⟨Z392,Z4823,Z392,Z392⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5556,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2363 109),(R (R Z7661 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R Z3312 u120 120) 128)⟩,⟨⟨(R u80 Z758 80),Z5211,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1756,Z5690,Z1756,Z1756⟩,(R u113 Z2557 113),Z3617⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4040,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z5329,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1974,(R (R Z5857 u56 56) u120 120),Z1974,Z1974⟩,(R u49 Z2895 49)⟩,⟨⟨Z263,(R (R Z4696 u56 56) u120 120),Z263,Z263⟩,⟨Z1351,Z5457,Z1351,Z1351⟩,⟨(R Z2188 u108 108),(R (R Z7156 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3044⟩,⟨⟨(R u14 Z477 14),Z4844,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1535 93),Z5587,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),(R (R Z7778 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3341⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5235,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1814 u103 103),Z5712,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2612 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4320,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1142 u88 88),Z5372,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2032 39),(R (R Z6821 u24 24) u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2962⟩,⟨⟨Z302,Z4775,Z302,Z302⟩,⟨Z1400,(R (R Z5495 u56 56) u120 120),Z1400,Z1400⟩,⟨(R Z2238 u108 108),(R (R Z7341 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z531,(R (R Z4872 u56 56) u120 120),Z531,Z531⟩,⟨(R u93 Z1583 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2498 49),Z3455⟩,⟨⟨Z932,Z5256,Z932,Z932⟩,⟨Z1848,(R (R Z5739 u56 56) u120 120),Z1848,Z1848⟩,Z2670,Z3761⟩⟩,⟨⟨⟨Z147,(R (R Z4455 u56 56) u120 120),Z147,Z147⟩,⟨Z1190,(R (R Z5413 u56 56) u120 120),Z1190,Z1190⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6974 u24 24) u88 88),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z2989⟩,⟨⟨(R Z349 u103 103),Z4798,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u28 Z1424 28),Z5523,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨Z2329,(R (R Z7570 u24 24) u88 88),Z2329,Z2329⟩,(R u128 Z3243 128)⟩,⟨⟨Z558,Z4902,Z558,Z558⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5652,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2525 49),Z3527⟩,⟨⟨Z983,(R (R Z5281 u56 56) u120 120),Z983,Z983⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5782,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,Z2734,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5312,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1960,(R (R Z5843 u56 56) u120 120),Z1960,Z1960⟩,Z2802⟩,⟨⟨(R u65 Z227 65),(R (R Z4608 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),Z5442,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2158 u44 44),(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3029⟩,⟨⟨(R u1 Z408 1),Z4828,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1504 29),Z5574,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5216,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1762,(R (R Z5694 u56 56) u120 120),Z1762,Z1762⟩,(R u49 Z2578 49),Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4216,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R (R Z5336 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u39 Z1983 39),(R (R Z5864 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u113 Z2921 113)⟩,⟨⟨Z276,(R (R Z4712 u56 56) u120 120),Z276,Z276⟩,⟨(R Z1356 u92 92),Z5461,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2209,(R (R Z7235 u24 24) u88 88),Z2209,Z2209⟩,Z3048⟩,⟨⟨(R u76 Z489 76),Z4848,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1555 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7799 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3393⟩,⟨⟨Z906,Z5241,Z906,Z906⟩,⟨Z1819,Z5716,Z1819,Z1819⟩,(R u113 Z2616 113),Z3707⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4356 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,Z5385,Z1146,Z1146⟩,⟨(R u39 Z2039 39),(R (R Z6841 u44 44) u108 108),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2973⟩,⟨⟨(R u39 Z310 39),Z4782,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1406,Z5500,Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R (R Z7377 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u76 Z542 76),(R (R Z4885 u56 56) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1593 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2508 113),Z3462⟩,⟨⟨Z941,Z5263,Z941,Z941⟩,⟨Z1856,Z5744,Z1856,Z1856⟩,(R Z2677 u120 120),Z3765⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4498 u56 56) u120 120),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1194,Z5419,Z1194,Z1194⟩,⟨(R u45 Z2084 45),(R (R Z6994 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2993⟩,⟨⟨Z354,Z4803,Z354,Z354⟩,⟨(R u28 (R Z1437 u12 12) 28),(R (R Z5528 u56 56) u120 120),(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7576 u24 24) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5196,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1723,Z5658,Z1723,Z1723⟩,(R u49 Z2529 49),Z3540⟩,⟨⟨Z988,Z5293,Z988,Z988⟩,⟨(R Z1920 u103 103),Z5799,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2755 u56 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3996,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5317,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1965,(R (R Z5847 u56 56) u120 120),Z1965,Z1965⟩,(R u39 Z2807 39)⟩,⟨⟨(R Z244 u77 77),(R (R Z4660 u56 56) u120 120),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u28 Z1321 28),Z5447,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2179,(R (R Z7138 u44 44) u108 108),Z2179,Z2179⟩,Z3033⟩,⟨⟨(R u65 Z446 65),(R (R Z4834 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5579,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2394 45),(R (R Z7734 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3320⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5220,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u39 Z1782 39),Z5700,(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u49 Z2588 49),Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4239 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1118 u24 24),Z5340,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z1990 39),(R (R Z5869 u56 56) u120 120),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z286,Z4728,Z286,Z286⟩,⟨Z1360,Z5472,Z1360,Z1360⟩,⟨Z2229,(R (R Z7273 u44 44) u108 108),Z2229,Z2229⟩,Z3052⟩,⟨⟨(R u76 Z501 76),Z4854,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1565 29),Z5602,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7820 u44 44) u108 108),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3413⟩,⟨⟨Z921,Z5245,Z921,Z921⟩,⟨Z1825,Z5723,Z1825,Z1825⟩,(R Z2649 u56 56),Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4404,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z5399 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2048,(R (R Z6865 u44 44) u108 108),Z2048,Z2048⟩,Z2979⟩,⟨⟨(R u39 Z318 39),Z4787,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R Z1410 u92 92),(R (R Z5504 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7489 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u76 Z546 76),(R (R Z4890 u56 56) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1606,Z5642,Z1606,Z1606⟩,(R u113 Z2512 113),Z3488⟩,⟨⟨Z967,Z5267,Z967,Z967⟩,⟨(R Z1865 u108 108),(R (R Z5748 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u49 Z2687 49),Z3773⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4516,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1198 u88 88),Z5426,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z7016 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2997⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4811,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),Z5533,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),(R (R Z7612 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3296 128)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5201,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1736,Z5669,Z1736,Z1736⟩,(R u113 Z2549 113),Z3582⟩,⟨⟨Z993,Z5298,Z993,Z993⟩,⟨Z1936,(R (R Z5803 u56 56) u120 120),Z1936,Z1936⟩,Z2770,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z1004 28),Z5304,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1946,Z5810,Z1946,Z1946⟩,(R Z2781 u120 120)⟩,⟨⟨Z190,(R (R Z4537 u56 56) u120 120),Z190,Z190⟩,⟨(R u29 Z1267 29),Z5432,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,(R (R Z7056 u24 24) u88 88),Z2136,Z2136⟩,Z3009⟩,⟨⟨(R u80 Z381 80),Z4817,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1489 93),Z5546,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 Z3306 128)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5207,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1752,Z5679,Z1752,Z1752⟩,(R u113 Z2554 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4033 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z5326,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1971,Z5854,Z1971,Z1971⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨(R u14 Z258 14),(R (R Z4693 u56 56) u120 120),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1342,Z5452,Z1342,Z1342⟩,⟨(R Z2185 u108 108),(R (R Z7153 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3041⟩,⟨⟨(R u14 Z465 14),Z4839,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1530 93),Z5584,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2409 109),(R (R Z7752 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5231 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1811,Z5705,Z1811,Z1811⟩,(R u113 Z2603 113),Z3672⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4308,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1138,Z5368,Z1138,Z1138⟩,⟨(R u39 Z2002 39),(R (R Z6736 u24 24) u88 88),(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2953⟩,⟨⟨(R Z297 u78 78),Z4771,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1374,(R (R Z5490 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2235,(R (R Z7325 u44 44) u108 108),Z2235,Z2235⟩,Z3080⟩,⟨⟨Z525,Z4863,Z525,Z525⟩,⟨(R u93 Z1580 93),Z5607,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u80 Z2476 80),Z3430⟩,⟨⟨Z926,Z5253,Z926,Z926⟩,⟨Z1837,Z5736,Z1837,Z1837⟩,Z2664,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4436,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1173 u24 24),Z5409,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6959 u24 24) u88 88),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z2986⟩,⟨⟨Z343,(R (R Z4795 u56 56) u120 120),Z343,Z343⟩,⟨(R u28 Z1418 28),Z5516,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2319 109),(R (R Z7539 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z554,(R (R Z4899 u56 56) u120 120),Z554,Z554⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5648 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2518 113),Z3506⟩,⟨⟨Z979,Z5278,Z979,Z979⟩,⟨(R Z1870 u108 108),(R (R Z5757 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u113 Z2719 113),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R (R Z5308 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1954,Z5815,Z1954,Z1954⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z218 u13 13),(R (R Z4576 u56 56) u120 120),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u93 Z1287 93),Z5438,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2153,(R (R Z7100 u44 44) u108 108),Z2153,Z2153⟩,Z3023⟩,⟨⟨(R u80 Z394 80),Z4825,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1501 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2381 u78 78),(R (R Z7664 u24 24) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u128 Z3313 128)⟩,⟨⟨(R Z776 u77 77),Z5212,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1759,Z5691,Z1759,Z1759⟩,(R u113 Z2558 113),Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4041,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z5331,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,(R (R Z5858 u56 56) u120 120),Z1975,Z1975⟩,(R u49 Z2907 49)⟩,⟨⟨(R u14 Z264 14),Z4702,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1353,Z5458,Z1353,Z1353⟩,⟨Z2189,(R (R Z7208 u44 44) u108 108),Z2189,Z2189⟩,Z3045⟩,⟨⟨(R u14 Z478 14),(R (R Z4845 u56 56) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1552 u78 78),Z5588,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2421 109),(R (R Z7779 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5236,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1815,(R (R Z5713 u56 56) u120 120),Z1815,Z1815⟩,(R u113 Z2613 113),Z3684⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4345,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),Z5373,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z2034 39),(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z2964⟩,⟨⟨Z305,Z4777,Z305,Z305⟩,⟨Z1401,Z5497,Z1401,Z1401⟩,⟨(R Z2239 u108 108),(R (R Z7355 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3158⟩,⟨⟨(R Z536 u12 12),Z4873,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1590 93),Z5622,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2505 49),Z3456⟩,⟨⟨Z933,Z5257,Z933,Z933⟩,⟨Z1850,Z5740,Z1850,Z1850⟩,Z2674,Z3762⟩⟩,⟨⟨⟨Z148,(R (R Z4456 u56 56) u120 120),Z148,Z148⟩,⟨Z1191,(R (R Z5414 u56 56) u120 120),Z1191,Z1191⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z2990⟩,⟨⟨(R Z350 u103 103),Z4800,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u28 Z1426 28),Z5525,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u45 Z2330 45),(R (R (R (R Z7571 u24 24) u44 44) u88 88) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3244 128)⟩,⟨⟨Z564,Z4903,Z564,Z564⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5653,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2526 49),Z3528⟩,⟨⟨Z984,Z5282,Z984,Z984⟩,⟨(R u109 Z1905 109),(R (R Z5784 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2743,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5313,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1962,Z5844,Z1962,Z1962⟩,(R u39 Z2803 39)⟩,⟨⟨(R u65 Z232 65),Z4612,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5443,Z1304,Z1304⟩,⟨(R Z2159 u44 44),(R (R Z7112 u24 24) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3030⟩,⟨⟨(R u1 Z420 1),Z4829,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1505 29),Z5576,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3317⟩,⟨⟨(R u80 Z811 80),Z5217,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1763,Z5697,Z1763,Z1763⟩,(R u49 Z2579 49),Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4220,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,Z5337,Z1105,Z1105⟩,⟨(R u39 Z1984 39),(R (R Z5865 u56 56) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u113 Z2927 113)⟩,⟨⟨Z277,(R (R Z4716 u56 56) u120 120),Z277,Z277⟩,⟨(R Z1357 u92 92),Z5462,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2210 u44 44),(R (R Z7258 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3049⟩,⟨⟨Z495,Z4849,Z495,Z495⟩,⟨(R u29 Z1556 29),Z5596,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7800 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3395⟩,⟨⟨Z907,Z5242,Z907,Z907⟩,⟨Z1821,Z5718,Z1821,Z1821⟩,(R u113 Z2617 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4360,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),(R (R Z5386 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2041,(R (R Z6849 u44 44) u108 108),Z2041,Z2041⟩,Z2975⟩,⟨⟨Z314,Z4783,Z314,Z314⟩,⟨(R Z1407 u92 92),Z5501,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2298 45),(R (R Z7378 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u76 Z543 76),Z4886,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1594 93),Z5638,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2509 113),Z3463⟩,⟨⟨Z953,(R (R Z5264 u56 56) u120 120),Z953,Z953⟩,⟨Z1857,Z5745,Z1857,Z1857⟩,(R Z2679 u120 120),Z3767⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4499 u56 56) u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1195 u88 88),Z5422,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2107,(R (R Z7009 u44 44) u108 108),Z2107,Z2107⟩,Z2994⟩,⟨⟨Z357,Z4806,Z357,Z357⟩,⟨(R u28 (R Z1439 u12 12) 28),Z5529,(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,⟨(R u45 Z2334 45),(R (R Z7590 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3291 128)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5197,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1729,(R (R Z5659 u56 56) u120 120),Z1729,Z1729⟩,(R u49 Z2530 49),Z3542⟩,⟨⟨Z989,(R (R Z5294 u56 56) u120 120),Z989,Z989⟩,⟨Z1924,Z5800,Z1924,Z1924⟩,(R Z2757 u56 56),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4001,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5320,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1966,(R (R Z5848 u56 56) u120 120),Z1966,Z1966⟩,Z2828⟩,⟨⟨Z247,Z4672,Z247,Z247⟩,⟨(R u28 Z1322 28),Z5448,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2180,(R (R Z7145 u44 44) u108 108),Z2180,Z2180⟩,Z3034⟩,⟨⟨(R u65 Z447 65),Z4835,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1509 29),Z5580,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),(R (R Z7741 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3323⟩,⟨⟨(R u80 Z823 80),Z5221,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u39 Z1783 39),Z5701,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u49 Z2589 49),Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4240 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1119 u24 24),Z5347,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1993 39),(R (R Z5870 u56 56) u120 120),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u113 Z2939 113)⟩,⟨⟨Z289,Z4732,Z289,Z289⟩,⟨(R u28 Z1362 28),Z5476,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2230,(R (R Z7274 u44 44) u108 108),Z2230,Z2230⟩,(R u28 Z3056 28)⟩,⟨⟨Z505,(R (R Z4855 u56 56) u120 120),Z505,Z505⟩,⟨(R u29 Z1566 29),Z5603,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7821 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3417⟩,⟨⟨Z922,Z5246,Z922,Z922⟩,⟨Z1828,Z5724,Z1828,Z1828⟩,(R Z2651 u56 56),Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4405 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1169 u24 24),Z5401,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2056 u56 56),(R (R Z6866 u44 44) u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z2982⟩,⟨⟨(R u39 Z320 39),Z4789,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1411 u92 92),(R (R Z5505 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z7494 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u76 Z547 76),(R (R Z4894 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5643 u56 56) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2513 113),Z3489⟩,⟨⟨Z968,Z5272,Z968,Z968⟩,⟨(R Z1866 u108 108),(R (R Z5749 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u49 Z2688 49),Z3774⟩⟩,⟨⟨⟨Z183,Z4533,Z183,Z183⟩,⟨(R Z1199 u88 88),(R (R Z5427 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z7017 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2998⟩,⟨⟨(R Z375 u16 16),Z4812,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5537,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7613 u44 44) u108 108),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u128 Z3297 128)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5203,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1737,Z5673,Z1737,Z1737⟩,(R u113 Z2550 113),Z3589⟩,⟨⟨(R u28 Z997 28),(R (R Z5299 u56 56) u120 120),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1937,Z5806,Z1937,Z1937⟩,Z2777,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31040 ok31040)
