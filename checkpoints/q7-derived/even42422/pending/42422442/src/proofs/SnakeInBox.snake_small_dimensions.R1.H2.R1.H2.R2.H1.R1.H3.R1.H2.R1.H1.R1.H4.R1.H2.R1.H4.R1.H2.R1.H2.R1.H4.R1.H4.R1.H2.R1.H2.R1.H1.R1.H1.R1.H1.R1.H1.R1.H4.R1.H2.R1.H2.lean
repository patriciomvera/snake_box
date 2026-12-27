import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s22334 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86866519416862) (lf 57349) (lf 57349)) (node (lf 846763051944411276) (lf 1130531058946473992) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 8781388844198808289288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 8707908145663846449220) (lf 16577847527) (lf 16577847527))) (node (node (lf 13745036271623) (lf 864785696119160848) (lf 13745036271623) (lf 13745036271623)) (node (lf 3020251147) (lf 1130494776001740822) (lf 3020251147) (lf 3020251147)) (node (lf 12322848423038629232654) (lf 135249460641806) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1135041812513980628)) (node (node (lf 96217938927759) (lf 7896161312436369653788) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 1130534359494672422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 936857584211116054) (lf 135804653068487) (lf 135804653068487)) (lf 3522847)) (node (node (lf 47832446984211) (lf 7896161325630509187124) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056383) (lf 138005085552756) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 135255768875116) (lf 14967038111) (lf 14967038111)) (lf 3211609))) (node (node (node (lf 1597579) (lf 900818886352986164) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 137998104920076) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 936849886690082824) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 1071984268622545000) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490004101) (lf 9664299024) (lf 13490004101) (lf 13490004101)) (node (lf 90671650296583557193433100) (lf 1130538756467507222) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8929188018558074372242) (lf 91269397528596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2056435)) (node (node (lf 1225005488064790536) (lf 1008916278297559070) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 31339772698647) (lf 138004547862576) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691760790363645214744) (lf 130853024677926) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522861)) (node (node (lf 7895918115861830975622) (lf 13423345736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091061) (lf 1130538761970434152) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 1107999868683468838) (lf 1876163) (lf 1876163)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 109956263641155) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 1130484879860072462) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906181) (lf 1071971069651173384) (lf 128107668906181) (lf 128107668906181)) (lf 7449731119)) (node (node (lf 1155085) (lf 95667712540696) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 15570526312) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319253) (lf 7305793440084505690132) (lf 134704470319253) (lf 134704470319253)) (lf 3514795)) (node (node (lf 12013723795) (lf 12886310956) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 891820488761327684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 127555697705016) (lf 1810643) (lf 1810643)) (lf 3178821)) (node (node (lf 10330573011789929414664) (lf 16913072200) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864796144030826654) (lf 6051198663690790535176) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258149) (lf 1071965570347876400) (lf 7047258149) (lf 7047258149)) (lf 3506559))) (node (node (node (lf 4764852231) (lf 14362632278) (lf 4764852231) (lf 4764852231)) (node (lf 11208532105) (lf 738675560972320788) (lf 11208532105) (lf 11208532105)) (node (lf 128656485138570) (lf 135249326424076) (lf 128656485138570) (lf 128656485138570)) (lf 892977)) (node (node (lf 774704907479523466) (lf 1008893188418813980) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288702993) (lf 1130533259848810532) (lf 3288702993) (lf 3288702993)) (node (lf 47834326425623) (lf 127553416003606) (lf 47834326425623) (lf 47834326425623)) (lf 3277077)) (node (node (lf 99516339658901) (lf 12886327342) (lf 99516339658901) (lf 99516339658901)) (node (lf 864792845495992472) (lf 1130522267014070342) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241820701) (lf 135253218738246) (lf 6241820701) (lf 6241820701)) (lf 3457357)) (node (node (lf 1269787) (lf 2056219) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 90169080578056) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 1062963873617641528) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 954846689523949592)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10603749406) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 1130538755527983112) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 963880284776317062) (lf 936839991085285384) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 1044949476047650886) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760533807327459983364) (lf 1135001673761390608) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772000427) (lf 882790749182656534) (lf 15772000427) (lf 15772000427)) (node (lf 15034097864) (lf 1071934784022118414) (lf 15034097864) (lf 15034097864)) (lf 1135041811574325428)) (node (node (lf 711647915559436422) (lf 16912711708) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447573) (lf 101165472088112) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 8707836062781040951318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309861)) (node (node (lf 87421443301523) (lf 12886392886) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056363) (lf 1130533263338471512) (lf 2056363) (lf 2056363)) (node (lf 1013431976714764496) (lf 9002902910864219226148) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440987))) (node (node (node (lf 1089541) (lf 107215270101046) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 891797947766325260) (lf 1400995) (lf 1400995)) (node (lf 12101532535098123517960) (lf 7969876220142187741192) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7315497005) (lf 1099008065410072684) (lf 7315497005) (lf 7315497005))) (node (node (lf 13490135177) (lf 15033565200) (lf 13490135177) (lf 13490135177)) (node (lf 130303739125925) (lf 1269808) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972254741) (lf 108861583835156) (lf 48933972254741) (lf 48933972254741)) (lf 1139548161054572732)) (node (node (lf 114908697043081) (lf 963857187447881758) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638307581975) (lf 135250333057072) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509721) (lf 13288128560) (lf 123709622509721) (lf 123709622509721)) (lf 3178801)) (node (node (lf 7896026205551422750854) (lf 15033958478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 1108016360619688046) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 891820483057057840) (lf 1892547) (lf 1892547)) (lf 3162487))) (node (node (node (lf 13221601413) (lf 5235114051) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109418018) (lf 747682759824424974) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128107132035209) (lf 8781623031379431981064) (lf 128107132035209) (lf 128107132035209)) (lf 131407344877742)) (node (node (lf 42334217805837) (lf 100065759117336) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 16509747227) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307415701) (lf 936857584076898324) (lf 119311307415701) (lf 119311307415701)) (lf 3293449)) (node (node (lf 29139004497941) (lf 116559775957036) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 1130522266879852612) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 13960249412) (lf 1827027) (lf 1827027)) (lf 3162439)) (node (node (lf 101715094462613) (lf 1835084) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953567416) (lf 7305577260705321746440) (lf 12953567416) (lf 12953567416)) (node (lf 7852564517) (lf 130855843250224) (lf 7852564517) (lf 7852564517)) (lf 783715955024183312))) (node (node (node (lf 9597689991) (lf 1835075) (lf 9597689991) (lf 9597689991)) (node (lf 15637733513) (lf 882790749048438804) (lf 15637733513) (lf 15637733513)) (node (lf 59928551661581) (lf 8707836057283482812428) (lf 59928551661581) (lf 59928551661581)) (lf 16577896691)) (node (node (lf 25840603766799) (lf 864790094971043868) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170899) (lf 137999849750566) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 747680004737122326) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3424537)) (node (node (lf 117108525670533) (lf 11677581358) (lf 117108525670533) (lf 117108525670533)) (node (lf 516147) (lf 1071965573368102982) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 15973613678) (lf 15101304989) (lf 15101304989)) (lf 3457359)) (node (node (lf 221195) (lf 16845438984) (lf 221195) (lf 221195)) (node (lf 97926681115943859833552900) (lf 107761266884616) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 936857587298123844) (lf 7047274567) (lf 7047274567)) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 107213927071788) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399822) (lf 698140415009931276) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1646665) (lf 891787497708060680) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 8560262136579375169606) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9740205143287027277828) (lf 7895990169053459496976) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1417261) (lf 114359612391446) (lf 1417261) (lf 1417261)) (node (lf 123159329702032) (lf 1071971070053826574) (lf 123159329702032) (lf 123159329702032)) (lf 13798700558169410289718)) (node (node (lf 783713206178758790) (lf 1008901984646184990) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915996881045) (lf 108862053597232) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 108862657576996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227943)) (node (node (lf 118208171548823) (lf 1135017069474545718) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074909) (lf 1130537661385048152) (lf 4094074909) (lf 4094074909)) (node (lf 123709823844560) (lf 114360349753382) (lf 123709823844560) (lf 123709823844560)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 12215148598) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599370608674) (lf 1044920335097200652) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 128107132035271) (lf 7969885227341442498568) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930598572) (lf 8781713156148537688168) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2885804043) (lf 85772107743256) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763674276) (lf 13154607172) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762089264516544363790356) (lf 129752305074196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1720439936224313406)) (node (node (lf 114358941237384) (lf 15033679902) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407757334) (lf 891813891691561016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 977398781112287384) (lf 15838576688) (lf 977398781112287384) (lf 977398781112287384)) (lf 3424567)) (node (node (lf 48929945346069) (lf 1835200) (lf 48929945346069) (lf 48929945346069)) (node (lf 516143) (lf 936825697433911304) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 1062957271447273520) (lf 1925283) (lf 1925283)) (lf 3342711))) (node (node (node (lf 7231862348606289805445) (lf 16912769100) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282355879) (lf 1130511268139532302) (lf 12282355879) (lf 12282355879)) (node (lf 8560226109437932765320) (lf 9003083039456151584776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449976937)) (node (node (lf 95118293049483) (lf 1008916277894905880) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780147877691534) (lf 90170355744804) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406084) (lf 8560262109091584475156) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244301)) (node (node (lf 83418980732527781374738436) (lf 16912842796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107974297) (lf 1130534361507938372) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 130855037943876) (lf 1728715) (lf 1728715)) (lf 3293511)) (node (node (lf 119309428007063) (lf 1835086) (lf 119309428007063) (lf 119309428007063)) (node (lf 614467) (lf 8781316786604770230280) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1071975465952673840) (lf 15638241477) (lf 15638241477)) (lf 963877532305375248))) (node (node (node (lf 10134610055) (lf 2064579) (lf 10134610055) (lf 10134610055)) (node (lf 15637880969) (lf 138002669142036) (lf 15637880969) (lf 15637880969)) (node (lf 12249124504285601153036) (lf 8781325797102559870990) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2007157)) (node (node (lf 43433863667727) (lf 100066027552796) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 891803996086911014) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 882787994900496406) (lf 119311441748119) (lf 119311441748119)) (lf 3473693)) (node (node (lf 7822230218758660702340) (lf 954868686199095348) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564861) (lf 1107994370387132486) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 129756868477016) (lf 6376054863) (lf 6376054863)) (lf 3424597)) (node (node (lf 1269899) (lf 85221278351368) (lf 1269899) (lf 1269899)) (node (lf 954873085387358340) (lf 127552476479496) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927719) (lf 972891881875374148) (lf 7449927719) (lf 7449927719)) (lf 954848888547205148)))) (node (node (node (node (lf 1335431) (lf 900827139535339566) (lf 1335431) (lf 1335431)) (node (lf 855771350710796430) (lf 738675560435449868) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57730333745223) (lf 1062924286098276360) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 9076870049835984470086) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490004103) (lf 12886081552) (lf 13490004103) (lf 13490004103)) (node (lf 26941055082509) (lf 1044920335768289302) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 675621311187435540) (lf 14295916691) (lf 14295916691)) (lf 1112522164304265398)) (node (node (lf 26939175854089) (lf 1008906382692761630) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424759956) (lf 118757658394672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603545) (lf 11140464678) (lf 48934106603545) (lf 48934106603545)) (lf 3375405)) (node (node (lf 100615985488007) (lf 117659958689846) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559197) (lf 1071984265065775208) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 972891879862108198) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260777))) (node (node (node (lf 4630683653) (lf 117660831973462) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 1130537656284774412) (lf 12148121765) (lf 12148121765)) (node (lf 128106595147913) (lf 9002902895471056437256) (lf 128106595147913) (lf 128106595147913)) (lf 138554371768492)) (node (node (lf 13624254603) (lf 774702703892070424) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 1703963) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 8707601874500905631764) (lf 119311307530437) (lf 119311307530437)) (lf 3318163)) (node (node (lf 82814444134824463330082835) (lf 98967589650476) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669463) (lf 1130531062167699512) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 107764488110136) (lf 761931) (lf 761931)) (lf 3473723)) (node (node (lf 31337759285257) (lf 13422411848) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575583) (lf 639585917098639368) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 114362497417264) (lf 1876069) (lf 1876069)) (lf 3416479))) (node (node (node (lf 2617319431) (lf 639043) (lf 2617319431) (lf 2617319431)) (node (lf 15503515783) (lf 1044920335231418382) (lf 15503515783) (lf 15503515783)) (node (lf 1663051) (lf 107761535320076) (lf 1663051) (lf 1663051)) (lf 7449944113)) (node (node (lf 95118293049477) (lf 1008923974476415000) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 891802896575283236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 107762206408726) (lf 1761367) (lf 1761367)) (lf 3457297)) (node (node (lf 99516339626131) (lf 1008906383766503470) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 1130538759554515012) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 118760544075846) (lf 1663131) (lf 1663131)) (lf 3457353)) (node (node (lf 828746454143238280) (lf 15034138710) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663171) (lf 6789077433839769534472) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 936856486981173304) (lf 15906676901) (lf 15906676901)) (lf 810731500307120152))) (node (node (node (lf 13355901063) (lf 6420178585559972954128) (lf 13355901063) (lf 13355901063)) (node (lf 127555698213000) (lf 1130538756333289492) (lf 127555698213000) (lf 127555698213000)) (node (lf 61029271330887) (lf 13959806990) (lf 61029271330887) (lf 61029271330887)) (lf 13724904574675183108148)) (node (node (lf 87420906365067) (lf 109961632350236) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864341) (lf 1130522264866586662) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 1071939182068629526) (lf 119311441649815) (lf 119311441649815)) (lf 3408159)) (node (node (lf 30238650343447) (lf 1135017069340327988) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056381) (lf 138004548681836) (lf 2056381) (lf 2056381)) (node (lf 6375989279) (lf 130857453863016) (lf 6375989279) (lf 6375989279)) (lf 3408215)) (node (node (lf 10478164998020038606868) (lf 891797947497889800) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630279) (lf 135249057988616) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1098992671441977412) (lf 16040927463) (lf 16040927463)) (lf 878297595452440606))))) (node (node (node (node (node (lf 155655) (lf 86866653634590) (lf 155655) (lf 155655)) (node (lf 990878240020267148) (lf 1130533257969762312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 9002749773083725561864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 8781695121958818873412) (lf 16040911047) (lf 16040911047))) (node (node (lf 40133315338247) (lf 7379472327789397770256) (lf 40133315338247) (lf 40133315338247)) (node (lf 3154468875) (lf 85222217875478) (lf 3154468875) (lf 3154468875)) (node (lf 12322920488879339945998) (lf 8781388847497343172622) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1135041812513980596)) (node (node (lf 96217938911371) (lf 116558702215196) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 1130537658029604902) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 972891878788366358) (lf 122609976533143) (lf 122609976533143)) (lf 3178789)) (node (node (lf 47832447049751) (lf 1135023666410192948) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 135253890130038) (lf 1466539) (lf 1466539)) (node (lf 123710025179345) (lf 135255903092846) (lf 123710025179345) (lf 123710025179345)) (lf 3277145))) (node (node (node (lf 1335443) (lf 954862082686738484) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 828747552983023628) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 7969822176946659196936) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 1099005866386817128) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268844169) (lf 138548129398800) (lf 10268844169) (lf 10268844169)) (node (lf 90673421184014633310388236) (lf 11007123492) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1744981) (lf 9932505108) (lf 1744981) (lf 1744981)) (lf 2056427)) (node (node (lf 79724190736521) (lf 109961766567966) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508519) (lf 130852286480432) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509781) (lf 134151559610406) (lf 123709622509781) (lf 123709622509781)) (lf 3359023)) (node (node (lf 7896026205551489900690) (lf 12885540940) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12684992669) (lf 1130534364192292972) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 8781695105466144456742) (lf 1876131) (lf 1876131)) (lf 3195253))) (node (node (node (lf 13221568645) (lf 963880284506996808) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 698140415144149006) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 1098992667415445512) (lf 119310502109321) (lf 119310502109321)) (lf 7449731119)) (node (node (lf 24740957921293) (lf 864790094702608408) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637770711055) (lf 16846225512) (lf 34637770711055) (lf 34637770711055)) (node (lf 134705007239381) (lf 936856484565254164) (lf 134705007239381) (lf 134705007239381)) (lf 3178761)) (node (node (lf 14161207443) (lf 109962706092076) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1130512371275055172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 129754720993336) (lf 1810635) (lf 1810635)) (lf 3195205)) (node (node (lf 10330573028832560988180) (lf 639052) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115624304824) (lf 6124985639985762959368) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 118761215164464) (lf 7315693637) (lf 7315693637)) (lf 878287698908119056))) (node (node (node (lf 2617434119) (lf 14362001475) (lf 2617434119) (lf 2617434119)) (node (lf 15637733541) (lf 1130494775867523092) (lf 15637733541) (lf 15637733541)) (node (lf 42336231399437) (lf 882782497342357516) (lf 42336231399437) (lf 42336231399437)) (lf 860209)) (node (node (lf 774704907278172292) (lf 86871887822876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369121227842879504) (lf 1071946881670430756) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641372183) (lf 129752439291926) (lf 52232641372183) (lf 52232641372183)) (lf 3162391)) (node (node (lf 117108525703317) (lf 109962840309806) (lf 117108525703317) (lf 117108525703317)) (node (lf 516157) (lf 1044943975603830854) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 14497218648) (lf 6241755165) (lf 6241755165)) (lf 3539277)) (node (node (lf 237595) (lf 698134917183275016) (lf 237595) (lf 237595)) (node (lf 97926090784102505085681668) (lf 91268592222216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 1071971072872398904) (lf 1892455) (lf 1892455)) (lf 963877532842246168)))) (node (node (node (node (lf 1106053) (lf 138549068849182) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 698136016963354636) (lf 1302559) (lf 1302559)) (node (lf 1035937878814244998) (lf 8707610875103090622472) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 1062963874557165638) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205138888510980100) (lf 864786795630805008) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452171) (lf 1130511268676403222) (lf 11745452171) (lf 11745452171)) (node (lf 14027391120) (lf 936849887092736014) (lf 14027391120) (lf 14027391120)) (lf 2023543)) (node (node (lf 783705509597364358) (lf 94568603549726) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973625493) (lf 138001057775664) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 8781695096670051434518) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326245)) (node (node (lf 118207768879251) (lf 7896107283534492270646) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056347) (lf 1071975468972752984) (lf 2056347) (lf 2056347)) (node (lf 123709958095064) (lf 8707836070477622345764) (lf 123709958095064) (lf 123709958095064)) (lf 3473755))) (node (node (node (lf 872488965) (lf 900819985864613942) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 1130512367516958732) (lf 1466531) (lf 1466531)) (node (lf 114912455614661) (lf 8560172030501967134728) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127639725) (lf 1108016364176457838) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7379382255801213173892) (lf 16912613392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 2056240) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327403610133) (lf 13959856148) (lf 64327403610133) (lf 64327403610133)) (lf 1139548160517701820)) (node (node (lf 79724123619464) (lf 10603839518) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633159703) (lf 138005219033136) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622493385) (lf 1703984) (lf 123709622493385) (lf 123709622493385)) (lf 3211569)) (node (node (lf 1253401) (lf 1572942) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 1130538762373087342) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 114362363183152) (lf 1892515) (lf 1892515)) (lf 3211639))) (node (node (node (lf 11074183301) (lf 13086867532) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 85221681004558) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906121) (lf 8707908112678497615880) (lf 128107668906121) (lf 128107668906121)) (lf 16040935598)) (node (node (lf 81000834017446539126980612) (lf 954868684320047128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 16510050422) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771093) (lf 7969885233938512265236) (lf 134704738771093) (lf 134704738771093)) (lf 3326217)) (node (node (lf 46731190542357) (lf 1135023665873322028) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 1044942876092203076) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 118760409858116) (lf 1827019) (lf 1827019)) (lf 3211591)) (node (node (lf 119307280507029) (lf 2064460) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953551032) (lf 936830095480487944) (lf 12953551032) (lf 12953551032)) (node (lf 6778560549) (lf 134154378182704) (lf 6778560549) (lf 6778560549)) (lf 878297594512916496))) (node (node (node (lf 10134560903) (lf 1835203) (lf 10134560903) (lf 10134560903)) (node (lf 12416491657) (lf 1130511268542185492) (lf 12416491657) (lf 12416491657)) (node (lf 12249124504285601153092) (lf 8781695091172493295628) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16443662547)) (node (node (lf 43432789811215) (lf 7379508363183486566428) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282388627) (lf 1130504672680280102) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 7305658333195195957270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375389)) (node (node (lf 6641530511650192507012) (lf 117659421818926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516139) (lf 1130534361642156102) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 16376266868) (lf 16980353237) (lf 16980353237)) (lf 3539279)) (node (node (lf 1286299) (lf 1130493675550572552) (lf 1286299) (lf 1286299)) (node (lf 117111478853765) (lf 108860778528776) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 7969885260326791331908) (lf 7047274535) (lf 7047274535)) (lf 138548666195992)))) (node (node (node (node (lf 1597573) (lf 11544059948) (lf 1597573) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 1130485979237498892) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 48933166964805) (lf 114358336487432) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257865) (lf 8781623065464292442182) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731907719) (lf 95667175669776) (lf 9731907719) (lf 9731907719)) (node (lf 26941055131685) (lf 138002669158422) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 8781695092272004923406) (lf 5839167571) (lf 5839167571)) (lf 135805928259798)) (node (node (lf 1187857) (lf 95668115193886) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 138001997414448) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 13959987236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260711)) (node (node (lf 118209782161559) (lf 12214435894) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 1108004265991782488) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 1107976775717486630) (lf 843877) (lf 843877)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 12214362166) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1130533258238197772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455614601) (lf 8560181037701221892104) (lf 114912455614601) (lf 114912455614601)) (lf 130307833233580)) (node (node (lf 80396297311661228071944203) (lf 711652309108768792) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1062944631225090188) (lf 16845930564) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632852) (lf 130851816718356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162371)) (node (node (lf 114358941221000) (lf 16912728094) (lf 114358941221000) (lf 114358941221000)) (node (lf 135802102669491) (lf 1130512370469748792) (lf 135802102669491) (lf 135802102669491)) (node (lf 1008925627905540248) (lf 15972810800) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3506487)) (node (node (lf 31337759301641) (lf 16913268928) (lf 31337759301641) (lf 31337759301641)) (node (lf 516127) (lf 8707493781512778776584) (lf 516127) (lf 516127)) (node (lf 1990851) (lf 1071964470836232240) (lf 1990851) (lf 1990851)) (lf 3449251))) (node (node (node (lf 1105927) (lf 16912056387) (lf 1105927) (lf 1105927)) (node (lf 11745419399) (lf 891797947900542990) (lf 11745419399) (lf 11745419399)) (node (lf 8560262138234951729288) (lf 81373255860236) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 909421)) (node (node (lf 86321394720901) (lf 83568118824984) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260774) (lf 137999715532836) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8117540287063797563540) (lf 8707836061681529323540) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3162383)) (node (node (lf 83418980840614172431630340) (lf 1008905284254859310) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526455) (lf 1098986071620747332) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 134153572876356) (lf 2056403) (lf 2056403)) (lf 3342663)) (node (node (lf 119307280490633) (lf 2064462) (lf 119307280490633) (lf 119307280490633)) (node (lf 680003) (lf 82472499068936) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1062977062656868400) (lf 15638241445) (lf 15638241445)) (lf 9664225296))) (node (node (node (lf 11208351879) (lf 6420151563962208682000) (lf 11208351879) (lf 11208351879)) (node (lf 101166211170440) (lf 1130522263658627092) (lf 101166211170440) (lf 101166211170440)) (node (lf 12249124504285601103884) (lf 91268994875406) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 64329148440629)) (node (node (lf 81604190059559036492267526) (lf 954868684588482588) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 29140480991253) (lf 1130512369261789222) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610110881991) (lf 114359276011542) (lf 122610110881991) (lf 122610110881991)) (lf 3490077)) (node (node (lf 7822230220957683957892) (lf 12886376500) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548467) (lf 1130538759688732742) (lf 1548467) (lf 1548467)) (node (lf 778327) (lf 130856380121176) (lf 778327) (lf 778327)) (lf 3473749)) (node (node (lf 1286173) (lf 137997836484616) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 129751499767816) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798663) (lf 1044949475913433156) (lf 7986798663) (lf 7986798663)) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 95662612439086) (lf 1597575) (lf 1597575)) (node (lf 999886538786652302) (lf 1130493675819008012) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933166964745) (lf 1071931485487235080) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 1044953874765250648) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907717) (lf 7896107262643771342864) (lf 9731907717) (lf 9731907717)) (node (lf 59926672416805) (lf 1130533258909286422) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309215443) (lf 6789077440436839301140) (lf 16309215443) (lf 16309215443)) (lf 135805122822326)) (node (node (lf 26939175837705) (lf 100066161770526) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857884217955877012) (lf 138003205521456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106505241) (lf 108862791794726) (lf 48934106505241) (lf 48934106505241)) (lf 3391789)) (node (node (lf 118208171532423) (lf 15033876534) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980123837) (lf 1130534363923857512) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1062963872409681958) (lf 1892581) (lf 1892581)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 1573027) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 1107970729880502284) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013061) (lf 972891877848842248) (lf 119311039013061) (lf 119311039013061)) (lf 1957999)) (node (node (lf 11476787339) (lf 94568200896536) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 1704091) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704738771155) (lf 882786895388868628) (lf 134704738771155) (lf 134704738771155)) (lf 3350935)) (node (node (lf 10134659219) (lf 1135006073687015468) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 1071957876786708536) (lf 135801968418967) (lf 135801968418967)) (node (lf 680011) (lf 108863999754296) (lf 680011) (lf 680011)) (lf 3506491)) (node (node (lf 48929945329673) (lf 1135023667752370248) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819292335) (lf 8707502788712033533960) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 972886377069330480) (lf 7315726437) (lf 7315726437)) (lf 3359103))) (node (node (node (lf 4764803079) (lf 16912072771) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 1071941932995690510) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302231115) (lf 13959790604) (lf 5302231115) (lf 5302231115)) (lf 909361)) (node (node (lf 6346382602072256233604) (lf 15033630744) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189365777) (lf 1130512369127571492) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426915254343) (lf 108861718052886) (lf 65426915254343) (lf 65426915254343)) (lf 3490065)) (node (node (lf 117108525670547) (lf 100067235512366) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288703129) (lf 114362498113606) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 127556637229126) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375437)) (node (node (lf 972861642219094152) (lf 16913186902) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1728707) (lf 7305586267904576503816) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 936857586492817464) (lf 16443547845) (lf 16443547845)) (lf 819738699561877528))) (node (node (node (lf 13356032135) (lf 7379409277394614468624) (lf 13356032135) (lf 13356032135)) (node (lf 127555698196616) (lf 10403102742) (lf 127555698196616) (lf 127555698196616)) (node (lf 52232104501263) (lf 118756785979406) (lf 52232104501263) (lf 52232104501263)) (lf 139104664576213)) (node (node (lf 96216999387275) (lf 10469605404) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538661720085) (lf 1044926383417786406) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 1107967979624464406) (lf 135804250415255) (lf 135804250415255)) (lf 3440927)) (node (node (lf 47830836387863) (lf 12080218164) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564851) (lf 130855843618926) (lf 1564851) (lf 1564851)) (node (lf 778271) (lf 135255500439656) (lf 778271) (lf 778271)) (lf 3424599)) (node (node (lf 10478164998020038606860) (lf 1130512367248523272) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 47834058006599) (lf 6125057697579801018376) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 8560262135479863541828) (lf 16577798375) (lf 16577798375)) (lf 810734798842003486))))) (node (node (node (node (node (lf 286727) (lf 963877533244899358) (lf 286727) (lf 286727)) (node (lf 990895282651873428) (lf 1071941932593037320) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 127008023060679) (lf 747672308155727880) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 8781713136357328388164) (lf 16040911015) (lf 16040911015))) (node (node (lf 40133852274697) (lf 1008900884195016720) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745468587) (lf 137998776008726) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644899552838074382) (lf 882783596853985294) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1135041812513849524)) (node (node (lf 96217938911367) (lf 117658213859356) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517816152213) (lf 1107976778201088038) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 1044949472826425366) (lf 135804653068439) (lf 135804653068439)) (lf 3195173)) (node (node (lf 84023517438318590189256710) (lf 117659824472116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2056371) (lf 138005219770486) (lf 2056371) (lf 2056371)) (node (lf 123709890961617) (lf 135256305746036) (lf 123709890961617) (lf 123709890961617)) (lf 3359067))) (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 882790748511567884) (lf 1351843) (lf 1351843)) (node (lf 57730333745161) (lf 7305793433487435923464) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 1108013065641574504) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187435657) (lf 9664315408) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307651596) (lf 11141341222) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 64327135158341) (lf 101165002326036) (lf 64327135158341) (lf 64327135158341)) (lf 139104664527069)) (node (node (lf 114908697059469) (lf 1135017067863932958) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508503) (lf 138004682096688) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441764505) (lf 135251071254566) (lf 119311441764505) (lf 119311441764505)) (lf 3408175)) (node (node (lf 7896026202252887867526) (lf 1572940) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091053) (lf 1130537662727225452) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 114361557778480) (lf 1925351) (lf 1925351)) (lf 3277173))) (node (node (node (lf 10000375941) (lf 13422362691) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 10403037198) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 8560262102494514708488) (lf 128106595131529) (lf 128106595131529)) (lf 16040935654)) (node (node (lf 42333143965709) (lf 7379508360984463310872) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049777679) (lf 15838961772) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510599237781) (lf 7969876226739257507860) (lf 121510599237781) (lf 121510599237781)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 11543347244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 114362363895876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 135252279214136) (lf 2056413) (lf 2056413)) (lf 3293509)) (node (node (lf 10330573028832560971784) (lf 14227767372) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115624304824) (lf 666607514862911496) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 127557308317744) (lf 7315693605) (lf 7315693605)) (lf 774708755769425936))) (node (node (node (lf 4764917767) (lf 14362894422) (lf 4764917767) (lf 4764917767)) (node (lf 12416508041) (lf 85222083657748) (lf 12416508041) (lf 12416508041)) (node (lf 59929625468997) (lf 1062926485121531916) (lf 59929625468997) (lf 59929625468997)) (lf 1990771)) (node (node (lf 774704907479523460) (lf 94568469331996) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3691421747) (lf 1098968479434702884) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 130851950936086) (lf 65426780905495) (lf 65426780905495)) (lf 3277079)) (node (node (lf 99516071190661) (lf 963865983540903982) (lf 99516071190661) (lf 99516071190661)) (node (lf 499755) (lf 1130531063107223622) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 15570960488) (lf 15101305045) (lf 15101305045)) (lf 3359055)) (node (node (lf 253979) (lf 698136016694919176) (lf 253979) (lf 253979)) (node (lf 97926681079912863791333380) (lf 9127198728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 1098992670636671032) (lf 7449944167) (lf 7449944167)) (lf 10939990040)))) (node (node (node (node (lf 1138821) (lf 783720904101576748) (lf 1138821) (lf 1138821)) (node (lf 10551960965571011592206) (lf 698139315498287116) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8486466154191170060422) (lf 9002758780282980319240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 1071971073811923014) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740205143286557491204) (lf 7379481334988652527632) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772016811) (lf 891797948437413910) (lf 15772016811) (lf 15772016811)) (node (lf 15034097808) (lf 936856484162600974) (lf 15034097808) (lf 15034097808)) (lf 7986896983)) (node (node (lf 783713206245908618) (lf 783713201815928862) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702591025317) (lf 107762541953072) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 91270471270436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162407)) (node (node (lf 87421443301511) (lf 1008916279908171830) (lf 87421443301511) (lf 87421443301511)) (node (lf 9224227824150015983770) (lf 1130534362850115672) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095056) (lf 828753594659766310) (lf 123709958095056) (lf 123709958095056)) (lf 3539291))) (node (node (node (lf 1409359877) (lf 900827140072210486) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 114359612309516) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 8781532959386884407304) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 8781713147352444665944) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1138699) (lf 864776900562878488) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 16845832248) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135043605) (lf 118757188632596) (lf 64327135043605) (lf 64327135043605)) (lf 9335178535360133824700)) (node (node (lf 936828446616682632) (lf 1008923974879068190) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93694038668630720082395158) (lf 882806692436803640) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622493337) (lf 14496235568) (lf 123709622493337) (lf 123709622493337)) (lf 3391797)) (node (node (lf 13745439023113) (lf 14228652116) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 1130538762775740532) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 972885277557686320) (lf 1990891) (lf 1990891)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 116553870311491) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 828747553117241358) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560262142083443769540) (lf 8781713103371979554824) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040902830)) (node (node (lf 86321394720907) (lf 12886147096) (lf 86321394720907) (lf 86321394720907)) (node (lf 105015105872015) (lf 16846340214) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510330671253) (lf 8560181044298291658772) (lf 121510330671253) (lf 121510330671253)) (lf 3457291)) (node (node (lf 46732801155093) (lf 117659287601196) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 1130533261996294212) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 127556503011396) (lf 2056415) (lf 2056415)) (lf 3227975)) (node (node (lf 101715094462601) (lf 14227767374) (lf 101715094462601) (lf 101715094462601)) (node (lf 565315) (lf 7969660047360073564168) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 135253889826864) (lf 15906709733) (lf 15906709733)) (lf 107215269789712))) (node (node (node (lf 11208302727) (lf 16913268931) (lf 11208302727) (lf 11208302727)) (node (lf 15637880997) (lf 891797948303196180) (lf 15637880997) (lf 15637880997)) (node (lf 12249052438445024641036) (lf 82472901722126) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16443662515)) (node (node (lf 43433863553039) (lf 7896017197248293535772) (lf 43433863553039) (lf 43433863553039)) (node (lf 16308953267) (lf 882796796832153638) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038389123694614) (lf 936839992024809494) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3391773)) (node (node (lf 7822122132367603810436) (lf 15033810990) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 352283) (lf 1098987171132375110) (lf 352283) (lf 352283)) (node (lf 14832803997) (lf 16510484598) (lf 14832803997) (lf 14832803997)) (lf 3375445)) (node (node (lf 1302683) (lf 1130494775062216712) (lf 1302683) (lf 1302683)) (node (lf 125907571875973) (lf 13959757832) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986864231) (lf 8560181070686570725444) (lf 7986864231) (lf 7986864231)) (lf 85767007789084)))) (node (node (node (node (lf 1138823) (lf 11543273516) (lf 1138823) (lf 1138823)) (node (lf 105014031999119) (lf 10403020812) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259987013) (lf 972852292208689160) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 8707908146763358076998) (lf 15638241481) (lf 15638241481))) (node (node (lf 110510650499207) (lf 100065222246416) (lf 110510650499207) (lf 110510650499207)) (node (lf 24741897609229) (lf 972862741730230294) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 9076870019049658892302) (lf 5704933395) (lf 5704933395)) (lf 135805928259766)) (node (node (lf 9346855575561) (lf 1008905283181117470) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 13959913520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 129753378816036) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 100615985488019) (lf 12214452278) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559221) (lf 1130538760896692312) (lf 12953559221) (lf 12953559221)) (node (lf 942183) (lf 936849888703348774) (lf 942183) (lf 942183)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 13087719478) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 1071941932861472780) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107668906183) (lf 8707754990291166740488) (lf 128107668906183) (lf 128107668906183)) (lf 138554371817644)) (node (node (lf 9597722763) (lf 1008893188150378520) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674252) (lf 13288824902) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974708232082422267924) (lf 134150351650836) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3195139)) (node (node (lf 1204243) (lf 95669054717996) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 114361558589496) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008925627771322520) (lf 16375513136) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3359035)) (node (node (lf 48929945346057) (lf 2064576) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575607) (lf 6051171642093026263048) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1098986069003108400) (lf 1990819) (lf 1990819)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 117660831105102) (lf 1006706695) (lf 1006706695)) (node (lf 15503581351) (lf 114359612325902) (lf 15503581351) (lf 15503581351)) (node (lf 8560262142083443769480) (lf 90169349013516) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449976881)) (node (node (lf 95117487743109) (lf 10201169944) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071952929991475342) (lf 828752501791981604) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834406036) (lf 10066722838) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244303)) (node (node (lf 86321931657363) (lf 819750794793762862) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719513) (lf 1130537660042870852) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 135253084520516) (lf 1728667) (lf 1728667)) (lf 3375433)) (node (node (lf 119309428007061) (lf 117661971955796) (lf 119309428007061) (lf 119309428007061)) (node (lf 1614019) (lf 6124994647185017716744) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1071984262045827120) (lf 16443613413) (lf 16443613413)) (lf 13087408144))) (node (node (node (lf 13355835527) (lf 7379382255796850196496) (lf 13355835527) (lf 13355835527)) (node (lf 127555698213028) (lf 1044920335634071572) (lf 127555698213028) (lf 127555698213028)) (node (lf 61028197556295) (lf 9529851918) (lf 61028197556295) (lf 61028197556295)) (lf 1675403390463279188)) (node (node (lf 81605370723237347941498886) (lf 12886179868) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 114360350629926) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 972859988790083606) (lf 122610110881943) (lf 122610110881943)) (lf 3522845)) (node (node (lf 7822230220957885309060) (lf 7822320306140008218676) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548459) (lf 118761215713368) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 135254426697816) (lf 6376054815) (lf 6376054815)) (lf 3539285)) (node (node (lf 10478020865789331144716) (lf 1130504670667014152) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8412670170696942895236) (lf 130851011411976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 1062963874422947908) (lf 7986798631) (lf 7986798631)) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 107214061289518) (lf 1204363) (lf 1204363)) (node (lf 999903581552459926) (lf 747682759690207244) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259986953) (lf 1098953083654111240) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1071975472529522776) (lf 15906726091) (lf 15906726091))) (node (node (lf 110510650499205) (lf 109960827043856) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416781) (lf 1071941933532561430) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 7969669061156398088212) (lf 14430134419) (lf 14430134419)) (lf 1112522164304265398)) (node (node (lf 1225005488064806924) (lf 12886196254) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1499191) (lf 127553751547952) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 13960003622) (lf 48933972287513) (lf 48933972287513)) (lf 3457325)) (node (node (lf 118209782210711) (lf 16912924726) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 1099005862830047336) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1071971071664439334) (lf 1925349) (lf 1925349)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 1572931) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 1130538755796418572) (lf 15369412773) (lf 15369412773)) (node (lf 128107132035269) (lf 1044949471886901256) (lf 128107132035269) (lf 128107132035269)) (lf 909391)) (node (node (lf 13624270987) (lf 783709903146827800) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060967) (lf 2056400) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311307530389) (lf 972858889278455828) (lf 119311307530389) (lf 119311307530389)) (lf 3449251)) (node (node (lf 12013707411) (lf 954868685662224428) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1130534360702631992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955020955674) (lf 13960151096) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3350935)) (node (node (lf 48932092846101) (lf 117661166649416) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819292319) (lf 5534689829625983565832) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1044943972181000240) (lf 7852597349) (lf 7852597349)) (lf 3383707))) (node (node (node (lf 1543626759) (lf 14227767363) (lf 1543626759) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 1130534357884059662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996939) (lf 129751768203276) (lf 5167996939) (lf 5167996939)) (lf 893033)) (node (node (lf 702640716170477700) (lf 16912678936) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719405) (lf 972867689868099620) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 13959872534) (lf 48934106488855) (lf 48934106488855)) (lf 3522835)) (node (node (lf 117110136283283) (lf 105564793847854) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622745) (lf 138002669551686) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 129755660517446) (lf 1810525) (lf 1810525)) (lf 3391821)) (node (node (lf 972878684850667656) (lf 2064608) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1613893) (lf 7969669054559328321544) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 972891881070067768) (lf 16443547813) (lf 16443547813)) (lf 900803493190197272))) (node (node (node (lf 7305658333200028598407) (lf 86871082516496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 738675561106538518) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 129751902421006) (lf 61028197523471) (lf 61028197523471)) (lf 139104664461525)) (node (node (lf 87420906365063) (lf 123155771932700) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987297813) (lf 1130531060959739942) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 936849887629606934) (lf 135804116164807) (lf 135804116164807)) (lf 3473695)) (node (node (lf 47832447000599) (lf 138550545317940) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 138004682899566) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 130857722298476) (lf 15101321431) (lf 15101321431)) (lf 3539287)) (node (node (lf 103914386137229) (lf 114359612276744) (lf 103914386137229) (lf 103914386137229)) (node (lf 47833655336967) (lf 7305649318299359805448) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257863) (lf 8707836088069808390212) (lf 15638257863) (lf 15638257863)) (lf 819741998096760862))))) (node (node (node (node (node (lf 548871) (lf 10940039198) (lf 548871) (lf 548871)) (node (lf 990895282651873420) (lf 1130534357481406472) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035945575462789314) (lf 7305658325498614562824) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 972891882009591878) (lf 16577781959) (lf 16577781959))) (node (node (lf 9739988966106397196292) (lf 94567664025616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611234443) (lf 1130504671606538262) (lf 11611234443) (lf 11611234443)) (node (lf 123709085524113) (lf 1062927584633159694) (lf 123709085524113) (lf 123709085524113)) (lf 1103514964915290292)) (node (node (lf 6420178585566483398790) (lf 15033663516) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322573461) (lf 1130538757541249062) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 1107999867609726998) (lf 135804116066455) (lf 135804116066455)) (lf 3260709)) (node (node (lf 84023517546404981246148614) (lf 15033860148) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1400987) (lf 1044953871208480856) (lf 1400987) (lf 1400987)) (node (lf 1013431976714764496) (lf 9076545771971115532324) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 12080144436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1130511268005314572) (lf 1368227) (lf 1368227)) (node (lf 12101460469257547055112) (lf 936856483759947784) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1941613) (lf 1071986467645800556) (lf 1941613) (lf 1941613))) (node (node (lf 13490069641) (lf 117657408552976) (lf 13490069641) (lf 13490069641)) (node (lf 90673421238059478307602444) (lf 16845684774) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 64327403610181) (lf 107762072190996) (lf 64327403610181) (lf 64327403610181)) (lf 1139548161054703836)) (node (node (lf 114908697059465) (lf 10603823134) (lf 114908697059465) (lf 114908697059465)) (node (lf 30239992635415) (lf 138005084799024) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509769) (lf 13153894448) (lf 123709622509769) (lf 123709622509769)) (lf 3506479)) (node (node (lf 7896026205551489900678) (lf 116561118134350) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16980091037) (lf 1130537662861443182) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 1107986671322202160) (lf 1990887) (lf 1990887)) (lf 3309941))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 738675560569667598) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107668971721) (lf 8707836055084459556872) (lf 128107668971721) (lf 128107668971721)) (lf 131407344877742)) (node (node (lf 42334217707533) (lf 1008906382290108440) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 15973179502) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704738771141) (lf 8560172037099036901396) (lf 134704738771141) (lf 134704738771141)) (lf 3260681)) (node (node (lf 1220629) (lf 11543363628) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 972885282054144068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 108864805060676) (lf 1810587) (lf 1810587)) (lf 3342661)) (node (node (lf 84122774184073) (lf 14362001484) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953567420) (lf 6789068426640514777096) (lf 12953567420) (lf 12953567420)) (node (lf 7852564549) (lf 129756331606064) (lf 7852564549) (lf 7852564549)) (lf 878296495001272336))) (node (node (node (lf 4765048839) (lf 1835171) (lf 4765048839) (lf 4765048839)) (node (lf 15637880999) (lf 137998641790996) (lf 15637880999) (lf 15637880999)) (node (lf 51132458639373) (lf 936857583540027404) (lf 51132458639373) (lf 51132458639373)) (lf 7986913395)) (node (node (lf 1171471) (lf 1008901984511967260) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 91269867372582) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 135249997512726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3408153)) (node (node (lf 99516339626117) (lf 123156979892270) (lf 99516339626117) (lf 99516339626117)) (node (lf 499739) (lf 1130533262130511942) (lf 499739) (lf 499739)) (node (lf 16980386013) (lf 15839395948) (lf 16980386013) (lf 16980386013)) (lf 3408207)) (node (node (lf 221203) (lf 10402988040) (lf 221203) (lf 221203)) (node (lf 97926681115941660810297348) (lf 101164197019656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 1107999869891428408) (lf 7986815079) (lf 7986815079)) (lf 10201096216)))) (node (node (node (node (lf 1204357) (lf 810742501865848876) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 1130484879725854732) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1035945575395639430) (lf 882780298319101960) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 1098992671576195142) (lf 1908841) (lf 1908841))) (node (node (lf 9740205143287027277830) (lf 783705505234534416) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633859947400709554314) (lf 1130512368188047382) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123159329702032) (lf 1062963870799069198) (lf 123159329702032) (lf 123159329702032)) (lf 7986667575)) (node (node (lf 783713206245908614) (lf 7895990176750040891422) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025301) (lf 138001863180336) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 11006246948) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211559)) (node (node (lf 100615985504407) (lf 109963377180726) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074925) (lf 1098997066737025112) (lf 4094074925) (lf 4094074925)) (node (lf 123709958062288) (lf 882796790993518630) (lf 123709958062288) (lf 123709958062288)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 963877534855512118) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 972862741059141644) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119311039013063) (lf 936857583271591944) (lf 119311039013063) (lf 119311039013063)) (node (lf 138554371817700) (lf 9003074076237361938520) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1006739467) (lf 7379400274593406222360) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 13153894427) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632900) (lf 127553281785876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974959)) (node (node (lf 114358941237388) (lf 117658348077086) (lf 114358941237388) (lf 114358941237388)) (node (lf 93696104703966975552176150) (lf 1130511270958104632) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622395033) (lf 15570108464) (lf 123709622395033) (lf 123709622395033)) (lf 3408183)) (node (node (lf 31337759301653) (lf 14362869846) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243487) (lf 630578717843881992) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 1044942872669356080) (lf 1925315) (lf 1925315)) (lf 3277175))) (node (node (node (lf 13221798021) (lf 622659) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 882790748645785614) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7969930299079227113608) (lf 9003074032256896827400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 131407344877742)) (node (node (lf 95117487743115) (lf 7822320290746845429784) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384938639) (lf 747687708499165220) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 1044949472692207636) (lf 134704470204565) (lf 134704470204565)) (lf 3522827)) (node (node (lf 46732801187861) (lf 15033794604) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 1071964473856475204) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 129755526299716) (lf 1826971) (lf 1826971)) (lf 3260743)) (node (node (lf 119307280507017) (lf 14362001486) (lf 119307280507017) (lf 119307280507017)) (node (lf 581699) (lf 8707529810309797806088) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1062968266563715120) (lf 16443580645) (lf 16443580645)) (lf 954842291477438480))) (node (node (node (lf 13355786375) (lf 2064451) (lf 13355786375) (lf 13355786375)) (node (lf 15637717129) (lf 114359612375060) (lf 15637717129) (lf 15637717129)) (node (lf 12249124496039062568972) (lf 936831195394785294) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16577880275)) (node (node (lf 43433863536651) (lf 7379517370382741323804) (lf 43433863536651) (lf 43433863536651)) (node (lf 8929043885775664726162) (lf 1130511269750145062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 828744798566744086) (lf 119311441748167) (lf 119311441748167)) (lf 3440925)) (node (node (lf 7822230220957885309074) (lf 16912859182) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11584834534455200006170) (lf 1130537660177088582) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16980353181) (lf 127557845188696) (lf 16980353181) (lf 16980353181)) (lf 3391829)) (node (node (lf 1269907) (lf 74770012135432) (lf 1269907) (lf 1269907)) (node (lf 1026937276696404162) (lf 118756383326216) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449927751) (lf 8781541999571487998020) (lf 7449927751) (lf 7449927751)) (lf 107212853329948)))) (node (node (node (node (lf 1204359) (lf 810743601377476654) (lf 1204359) (lf 1204359)) (node (lf 122606218043535) (lf 16845471756) (lf 122606218043535) (lf 122606218043535)) (node (lf 40136939708425) (lf 1044909887320358920) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 8781713137456840015942) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10268778631) (lf 123158188392464) (lf 10268778631) (lf 10268778631)) (node (lf 33538393350181) (lf 1130522263792844822) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430150867) (lf 82473304375316) (lf 14430150867) (lf 14430150867)) (lf 135805928128694)) (node (node (lf 26939175854093) (lf 7379517371482252951582) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759972) (lf 16846028848) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603593) (lf 135250937036836) (lf 48934106603593) (lf 48934106603593)) (lf 3326247)) (node (node (lf 118208171532435) (lf 1008923976489680950) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559213) (lf 1130533264412213352) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 936856485773213734) (lf 843843) (lf 843843)) (lf 3211625))) (node (node (node (lf 2483200005) (lf 13087801422) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 1130534357749841932) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 119310502125705) (lf 8781541966586139164680) (lf 119310502125705) (lf 119310502125705)) (lf 1135037413930598572)) (node (node (lf 11476770955) (lf 86871619387416) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763625100) (lf 16845946950) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400518164) (lf 135249863294996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3219847)) (node (node (lf 1543675923) (lf 7822230229749414133804) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 1130522266074546232) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 16509747248) (lf 761939) (lf 761939)) (lf 3391803)) (node (node (lf 48932092846103) (lf 13422395464) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575599) (lf 6124958618387998687240) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 1107993268392067120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847))) (node (node (node (lf 1543577607) (lf 1335374) (lf 1543577607) (lf 1543577607)) (node (lf 15503646887) (lf 972862741193359374) (lf 15503646887) (lf 15503646887)) (node (lf 8560262142083443753096) (lf 9395634188) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 909417)) (node (node (lf 95118293082253) (lf 10201186328) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 882795697320525860) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002017000365523092) (lf 101165136543766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408145)) (node (node (lf 99516071190675) (lf 7896026214343152943150) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 1107993270875504708) (lf 12416639129) (lf 12416639129)) (node (lf 2056395) (lf 13960265798) (lf 2056395) (lf 2056395)) (lf 3408201)) (node (node (lf 119309428007049) (lf 16913170516) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630403) (lf 675614714117668872) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1071986461069115440) (lf 15906676933) (lf 15906676933)) (lf 702645109250031640))) (node (node (node (lf 11208417415) (lf 85771570872336) (lf 11208417415) (lf 11208417415)) (node (lf 127554490237064) (lf 1071941933398343700) (lf 127554490237064) (lf 127554490237064)) (node (lf 43435743043599) (lf 107761669537806) (lf 43435743043599) (lf 43435743043599)) (lf 1675403390463279156)) (node (node (lf 81605370723245044522893318) (lf 7822320292945868685340) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 64325255864357) (lf 972868789379727398) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 1044917583901753366) (lf 135804250415303) (lf 135804250415303)) (lf 3359007)) (node (node (lf 1237015) (lf 1008916279773954100) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 127557308735592) (lf 1548443) (lf 1548443)) (node (lf 778319) (lf 129757942218856) (lf 778319) (lf 778319)) (lf 3359063)) (node (node (lf 10478164980977407000588) (lf 1130511267736879112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026937276495052932) (lf 134149546344456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 1071971073677705284) (lf 6912794663) (lf 6912794663)) (lf 138548934631452)))) (node (node (node (node (lf 1335435) (lf 11678277678) (lf 1335435) (lf 1335435)) (node (lf 999903581552459918) (lf 85221546786828) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57730333745221) (lf 1107960283043069960) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 1062977069367787624) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268778629) (lf 123154966609936) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 1130534358420930582) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309182611) (lf 8707538824106122330132) (lf 16309182611) (lf 16309182611)) (lf 2072827)) (node (node (lf 1225005488064806920) (lf 7896107270340352737310) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 31339772796967) (lf 138004279394352) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549287205854937112) (lf 129753513033766) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3506477)) (node (node (lf 6715326495144419672198) (lf 123158725656648) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058205) (lf 1108013062084804712) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 1098992669428711462) (lf 1990885) (lf 1990885)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 1597632) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 698139315632504846) (lf 15369281669) (lf 15369281669)) (node (lf 114912455598217) (lf 1062963870396416008) (lf 114912455598217) (lf 114912455598217)) (lf 909359)) (node (node (lf 7453250302387237781643) (lf 783709903281045528) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 16846094424) (lf 61026184060943) (lf 61026184060943)) (node (lf 117112149942421) (lf 7969822183543728963604) (lf 117112149942421) (lf 117112149942421)) (lf 3482023)) (node (node (lf 14161191059) (lf 123158188621868) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1130538758749208632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 118759604551736) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 48932092846089) (lf 15034024008) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819226783) (lf 81372987424776) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 1062958370958917680) (lf 7047258181) (lf 7047258181)) (lf 3473791))) (node (node (node (lf 2617368583) (lf 138552692867139) (lf 2617368583) (lf 2617368583)) (node (lf 12416508069) (lf 1107970730014720014) (lf 12416508069) (lf 12416508069)) (node (lf 5302214667) (lf 130851279847436) (lf 5302214667) (lf 5302214667)) (lf 7315726385)) (node (node (lf 774698310208405636) (lf 7379409283991684235292) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719377) (lf 1044925283906158628) (lf 3288719377) (lf 3288719377)) (node (lf 65426915254295) (lf 118757322850326) (lf 65426915254295) (lf 65426915254295)) (lf 3195157)) (node (node (lf 86321931657349) (lf 123158188638254) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526425) (lf 972886381565771846) (lf 12953526425) (lf 12953526425)) (node (lf 6241820749) (lf 130855172161606) (lf 6241820749) (lf 6241820749)) (lf 3440973)) (node (node (lf 972878684850651272) (lf 137998641618964) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 46734412161093) (lf 8707538817509052563464) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1044949475108126776) (lf 15369543845) (lf 15369543845)) (lf 83567984533528))) (node (node (node (lf 1122313) (lf 6420241635954756255760) (lf 1122313) (lf 1122313)) (node (lf 3154485291) (lf 747682760361295894) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879339946054) (lf 130851414065166) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 139104664330421)) (node (node (lf 96216999387271) (lf 10469621788) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337380) (lf 1071947981182058534) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 7969822184643240591382) (lf 118211661586583) (lf 118211661586583)) (lf 3490079)) (node (node (lf 30238650327059) (lf 12080234548) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564827) (lf 134154378502260) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 134156257230956) (lf 15101321375) (lf 15101321375)) (lf 3178841)) (node (node (lf 121506572181645) (lf 1130522262853320712) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 8707601867903835865096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 8781623064364780814404) (lf 15638257831) (lf 15638257831)) (lf 900806791725080606))))))
set_option maxRecDepth 524288 in
private def p22334 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c38a45bb8b76184227ac6010d3a16b432744f189ea13c42ad4f218c223a243ca4f1f857a092a288c3cd0b8e129c1f3450f8a1e15242884f1d80f63a5278dc6690bb616da78cc4a907cd39161ea8e448f5b0cac3d64f178be613942004ee7808a007405b8ee707193c5677f805b0f363c3604686c98f1e1b221a2c60700de10321a1c34306f60d123d6c2231e191b563d686d49e2713e42064f11801e002c0cf4f0f80160682786c5eb00c60932203c3d7080d1b961118137035e0c8412681870e261e7c3724f0b80ea102a784c5651e0f15f42c44f05832216042864f0389ee101a780c43d0ba2185a0d3c1a7194a06ec69f41a7837206fc65641a3834e005c0d14bf7977e2fdc17e8be08d131a246568d3f035e337a344c689194a06dc64b4689837a06c466b46858aca14ac2c446398d12167c34246358c72167431a471d8f421c72390c73f0e413bfe2f486109dfb177c1214efb897e156a19ac61b0c8d087e1bb83710afe087a199c33506660e3212ec3bd077e097277cc3bb06793bde09d81a09deb166c2ce86468ecf1d743dc876684670884019829f04653bce05a80de8d37398434346978d2e169c34d4ef185c2253a776cdc71b9219446e24e5183da39442ad415b82b63bb22c8c3d50aca0fda2c7c5910a7e163a398c7b30e613bbe1ea85db07ee15b42678e329ddb15b4719420783d6081a775c57f0b111ede0f881eb01b91e8e3db87a29dd302d40844ee7860605aa772c229050e009a762c05b1d893b8e71c835f02d53b86191824c9dbf0edc1e14edd8bee0ffe1e783fe9db70f3c03384009db301640338c388f4b1e7c3d24ed785ce0e3276ac377070e0aba769c2270c0a16da768c64d0d853b3e0a184f109413b3613582ae9d97022c382c7051d931edc3624ec78c9a1e52762c3cf07fe3b0e0458ec18e921ed43614ebf802e00740844ebd850a0b423b8c7b30ee13aee1ea844300860fd2753c5b70d4219bc2ad4ea5844239cc11b43e5879a0f92744c7b50e9139f611082329c9301ac0554d3585a21922374c2530c911ade2fc86168d6b1a84335855a8cfb316c08b8c7881cb19fc35440e181c200340724539877a392227fc1e5075605e4107447383ca0ebc078821088df19f433d85b6843b07b410e43cb88de14e4239417589d61af437d416f82de003c0ba43c987960dc41e4440f809a0fc20c9c0090d6e1ad2087c62108c1020e3d986e8810317441f7400380b6046c0018d28800f170411940038236015c0018cd4800b0f5c73e40038006046c089805900aa014c63a8d191a660b3c00240038236000c69540059d06182c1eb810f033a103a001c3d702360204041805900b6014c68c860b1d5610242078ea11a5e34b426c842b0bca349c00280070006343c25184a7194634d409d804b062605c427f81931d11001e00380011d4d0bb6176838c9ce300740d046a5910e23ec06388e48a0f04ec0d2440987ae102227fc60b044e0f5c08d8081010601540298aab18ea2aa41678eab1d42103c6998d2f085e1364281850709fe34b469b8e7108d2000c0028d311946343c09d804b0bb2009c75280bd0946129c2ad8d350d4a0c4c3444eb987aa089402780269d6f128c2904eb58bae0fba759c42d1d511e9e14282ae8dbf1edc36f46b98d721e9a758ca5d14b6156a757c5df009e0fca1f1c78f0e89000e254800300020f8a756c7b70e09102627c842f08113aae2188ea98bfa3a8273ec4f9085e10323cec13d07191c2e025831302e100162f285bf000a000473e8611018e1e7411986bb8d761c2a05fc1f1017d3a9600380010b7e17947524ea78b7e3a963088e6f07cd0f8e29083e30f021edc06286df02a11e0e3cf87829d470f5c2044ea187ae102a74fc6031d3b182c1694e9587ae3a5274dc23b004d3a662408e438d7e1bf23b4ce430ed13a5e30d86449ce3179c7384e958c16102a749c22704b93a460a0819e9d1f04ec0cf4e8d82d2056c0134e8b850a0b5a744cd291d063462102c56d04093a1e1eb840e9d0b0f5c305840e9d07089c305825c9d030e641e346d18f5a1b4273fc39b078d39f62f28e709ceb07ac73a4e7b8e321d963de87648dc31e7c3704e798ace0e84355c69f0d5539de3db87428eef1ef43bb46bf8d7e1da238dc7b90e351af635e877a9cd707ac7354e758732081a739c7450f1e1c221f1c00700020f8c29087430f6e1e02735c56f1cd539c600380010b7e0f943088e6f8e861edc3cb4e6d83da07c40844e6b874e081a734cd770caa35e2733c28505a539962fd86169cc7173c34185a70c2d39862d385ad0c89397e2cd859d0c89397630086949cb70e5c1e14e5986be0f0a72bc22904560e3272ac28505691bb61ba82d28db71ee437646c18d821b6a729c239073a0aba728c14304391cb63dc872c9c9f0f641ed855a9c9b124c2754161873e05847194e4b840e080c1cf81709c9307b40c7821c9c8f173c30b4e458bb60fd2386c7030c9b1ed4386464b8c961694326410d821a00540874e438f421efa391c7bd0e45390609d80269c7f07b410f46f78f7a1bda71ec7c10dff1e4437f47bb8f7a1eea71dc3c306e60cfa71cc359072a0f0a71bc1e3018607ec08e88a18dda1ee436b48879142251406288869143030c06488a09c6b16b42ce83a70ade38cc10286ad02c21a1a102c1eb02c60812719c1eb0409) (ReplayFast.packedGroup 6 0x1e327e9c2f71fa53f5e03c8ea89fab172c1f24fcb8bfa3f2a7e8c5f1005604547e84fd38b9208d21a0c2e706811b862fe8f0a82a71b840a9487b895221ea7e8c2c51f9f022c7e6ced104953f2e2188f0a885b10b41f9408980aa3d5476080889c93073c7244fc980d2048c05a8f489f8f00cc14c8e7c9f8b00e417a82349f87018c190824c9f831dc439d4fbf8a9216227dec03b0b963eec17a87470d7608d27ddc4a907cd21ee2e58e7d1ce60f9a43ac89b10ea05ec43d47498c3e13743a4443980de10e2370c6e10e0d3df626581709ebf00ec1f3823509463df24c5c64d1e923cb400e898a9e9317dc033864d1e92092a78fc2cf0c0a3a4a15bc13b056e3bda262c4c51ebd187e0328f1e86ab0d541e140f58556187c147406180c23d5415f80f49f73137c3484fb7899e0fda7dac5a50c5d3ece3478994851f02dc1474fb187720f1a7d7c54909a53eb62b386a69f570dd41034fa98c063a1a790c5e907fe16fc7904fa78f2a3bfa7d2c61b0f15262e18e81a482bb05740a2491f8b8e0f9a48bc917123e05e44c5491782fa05ec48b469d849a1a742004fa382fa10027d0c54b0b193e7e1cc8e329f3b0ee410c4f8f86423e3a7acc5fb1eb13e6e2678e449f3301bc7514f9780863e562e883f295b72b6456d855a821f02e40874f6b80be3daa7c9c5eb04953e4671980e29f1f3b747c2c69d1e593dee2e686169dcf3b9c76e4f758bae0fca7a6c0cd004d3d1e72f86b69e4f39847bd4f1b877a3c5e2bf8e3e9e2b17e474b4ee78ea61c5c1254e4b8c16103271bc5fd081938d67278f748f7b07c477347b9883a3c523dac1eb1c951ebe1c98e368f4317bc79346d580ce1b523cfc6a31c691e4e20c8f648f1f01547b5478d80b23ca23c5c3d51e351e260338f468f0f0f3c78b473f80ce3d32003c221000d039634f80e483f3078c0fc421183ca0842118c221046108de1108236845f08841174235844208d20fdc1e303f507d60f181f483ef078c0fb43e9879a0fa2109c1e50425083e0f2820e841b0794106424f8446093a123c223048d10061e784008497088c125424984460922201c3cf08051cf620f8f8482731cfc09c40b38e7e02ca380c73f0e011bd639f86f48d971cf436547518f1e1d42359c7a10d651d863d087608eb31e843ac46d98f421b6236ec7b90db91b363dc86cc8ebb1ee43ae47378f7a1cda3c2c79f0f5d00263da80088b331e4c2cc453d8f1a14f239dc7890a791ce63c5853c8e6f1e1429e46dd8f0e14f21b7c73b06dd1b3e39c836e8d9b1cdc1b741398dba04e2059c6cf01651ace36680b280131acc0044f5383d63d4a7aac0611ea93c8e0ea8f229f1b15a47754f098a463c22796c0671e593d0620d8f409e170f5c785425d844e097277ec2251df908ce2e282329d9f0f6c7674edd80ce3b72087c3d9021d11ce2bc8472881f0f542074e5b876e396a204c07908113ad61ea8eb481030f54040400580f200120a2c1ef02890a3e114828e88c30f64230420183d60802101c1eb040508260f582088487089412143f187aa0fc21fbc3d507ed189635186248d531a7c35446a78d3e1a9a206c3d708190bbe11582ee89430f6c250421b83da086a10cc1ed04311ab634f86ac87e70f541f943ef87aa0fba741c07b1d053abe1ea8eae9f170e0c1be833e9f13125c2844f878312009a15bc0f9004d0ace1598375056d3c6620f8f189f0b00e478c4f83803a036a7c0c06f09ef180c7504345886e0f5c27b83449eff186c31747918bae3d42379c6f306de1e4439d4f7d85e205c238bc73d0e2d3dee30086929ef300340854f778b7e3bfa781c6071e051dbe3dc876e9e330f342df8f189e3f0f3c78f4f758d6a156c0a184a09d0b01ec7424efb827e156a266c4cd1df53dce11182c504950f9e1e683e69ee316f4308424d84460932793c2231eaa0b147934f6f822a022a7b6c02d0376023278fc4dd08011ece1118f1e8ef714f43bd87b30f113dae2f58f289ed301d47434f678236022a7b2c5bd1dfd3d8e09b81b1030d3d0e2808f429ec317f42088ea09e2701e47894f5f897a156a372c0630dc93d762fe840b87ae01bc20546d38f6a1b4a795c5d109923caa39ac7bd0e6a0dba79ec5fd1e793d6e09b81b1095200e40a94f2984463ca27acc6690d251b5626e86d49eaf17340474f558bde11f41ff46d5879e17dc36a8f4d86423cb23a4c7490f6a1dfc290443987ae17f421c840a8e8b1a443a287168e9b019c7a643f587aa0fd236ac69d080103d607a86d50e993d4e2b682028dc71ed43714f5187aa01241f94f4f861e132c343430386120c0c1c64f4d8be61a74048c22301213c4e2fe83d7086a3c4a7a5c5a90b56009a7a4c2b902153d1e1e7832b1e2e3cb434ec69d0ea13d161eb85cd009210b41f94f3d8ba23cf27a1c4fd0ab53d0602d85f28f6319b41c647458e7a1ec235cc6b90e891ea63da87a89e7f00740714ee184460164048c5f51dc1023e30d86328003023c00080909e7b10b430b4f3b879a00c41f34f398392141a79bc5f90c913cae1ea8f2a9d931b6c37c47439d921d0a79ac1fd02e5144601885109e67088c2fa832b04993cc62fe83d7086a102a797c5cf0d0d3cae0268f2a9e5b088c2fb824c9e5711041fa4f298576092a793c7510d3a092a2f9c3cf0be6136c2004f25899205b2791c00b002e132c18781708d3b)) (q (ReplayFast.packedGroup 6 0x2bfc578806114912cb611281ef03e20f5c74d47cb86ee0e1c56a82af21e22aa45968263215643541bf82d7044a07bc0f8823b004e04ac3e550f785a642a2780c02b00622892596c377070e2b5415790f103e20e1c1bf81ed0222098c169488b9562105c55a488191160b744404ad583e207bc85f85cd0c6616bc2d8802700523c0487b90f115520e1c1bf81ed21f21044223843121f642a4169826304ce2b540848411022643fc5968aa2a1ff022c000805b037e2d7a596cb2d0cb628d2596c6c51d5a3bdc32d8b4e95ab288c5988b2d15aa016c87ec5cb202d43ee09590f9088e153c2a3858b091943e685f903d8b9a40f43194f018b9a18cc2d28f00a1ef43c4554865b140943d687a841b082e2d1a87acb4108422d7a50cc02f0056286216cc04b05b143c65d490f115813b0e02d8ec31e8143ce26c90d0a1e33c5485f50ef93fa108c5a250eda17629ba875c659169d3a761c3837f03e207b40888e9d1e1543a632c8ac6830f296c53b8a9d0f1e04dc0d68aff030e0c7474950e78cb22e2a872c05500ae295c0028a42a1c719645b450e18c06191286fcb47217a2d0286ec6591551436e2eb808e9d2b3a5413b50d98876131c1f750d7823628b286ac1190236282a030c0af022e11f403050d38c063a5a5d4c66315512c165d486050c022c125d4cba90c122bfa868c05b0801433e30d8ed2a19b16fc2e08b0d009e2b422f3c5e70c21432e12082aea193175c21d83f2a18f016c862c1bf01193d2e0f781f11e95430e2e684470c2d43063828086a17f2aa43308ac4a17b10bc27b50bb80ae06b404340cb815e045c06550b9956a105456050b796b6106c5ba50b58bf23c02859c1f103da0b3c08850b1866e3c42857c1ef03da06ac0dc81ad15aa29f419b819ea15b01643d9509f83e207b484f50aba1560afc15d8afea15715642a785470aaa292415e8eb0a15307c40f68110a14f07c40f681111cda0ae40898fcea14b3b4404550a38b5216bc32250a1824e39b284fc127020d42760bd820c81cb15ac1d080e4a13703240fd509984a20d5c13c50978d4618842ad50959cd60114840419b832e066c01342d986260b620cec3bd0b02067410e50938b4e166c3434e8788ae113c2fe8e86831f0ef40c78218a12316040c8821a8a4b16040c8821c854f0ef40cc821885470a9c1b282a282c714940b1508f9be630f420b8e08a11b1874230508b812604c2844c3a70d51421e2498519096541be2b7906ea10315bc840505586ea0dc4129905485b3177412142d585b20df416a508584a20d0a0b1c16309a53e2e1dd82511f160b4a841c5d3048505862b48160a1030e9c71942c98c860b2283fc57d0a52162283ec5670d5541ee1db8e58a0f30e6c1aa507787361aaa109c57b07661a3c10942f58baa0bd4319466f8cde128283ac33700ee3a3a109c1830d6238f4109472785921bfc3935073872a0d52816c565205941c613f82dd054941be1d386aa840b0e9c102506d88b611c2835c57d0b1941a6122868b0685419e11c82e90629418606a9060a0cb08e418a50638bfe185a830c0cf004d417e11c8272a0bb175c1fa47318e621bea82dc5db07e541662b48e32a0a70e8c82950578932051282ac0ff05a11dd637a8774a0a715a48125051872e40e2827c0d71cd541362be85290b15412e22d8482a093122c2c750479c86120a822c57f0a71410e1cd9038a0670efc81950418c0e101a81fc14903f140f62d28616a0770d641e44e1987f6386281cc3b7078d40de25d855aa06b15a47cf502d8afa40b27efcfdf08d540ce0808f16a06315942c5502f86be0f22816c5230b1540ae3b086f0a053181c205502788c2156a812c0d7040d1b9e36d86e6a0470d4c1e15021851218ba80fc3530791407612882d0a03715a473a4f7d8ad2081a675c0791d450d561da8354980f04745edc6d90df92f566758bdb00ce01945ea4bdb99d6301c0318bda99d7015c02c805b19d53b0602c841b0bee023476084009def172c7e346cf838e3bda359c0550232021a194c1b91f8a1c1400043278276072c0228f7c852f01140b981eb03fe156a149c221079e1b143618ead0c9a3a2473e8f2d07fe100414b829306520c9c0c086cf0326117c3594e4180e2390280cc5f70495405e7e3811b1d9540563648000a02704f41774f1f80e63c7a385c4cb0e154046017811b1d963fda001c08d00060002807c07509ed3c660168f6d0e863c62806c0470265247e256891e8d3b136418e869ca01739dc02c8223006216fc0c983e707ca117c2af848320131afc39c47358bbe10ec7a847198bd6184217ac5ad0d0d0b0e1cc83c28583170401785eb00aa1b143618ead0c9a001c11a878f1f260934172838f05820b0c39a8719054908be17a822e89e7177c27950078e2a1044364808aa00b172417e808720071c1411a4f5f8b963d7a800c5811c7d3ffe09880e09ffb104430b4ffb8cda0bba79ac0451e69139e3bc84e69ff301241f84ff78b823f1a7fac5df009e0fda7f9c03101193fc609f84a09fdf16b42ce86869edf00ac02a8f6e89e7013c1fa44ef89e613bc2ad415382a608d27f6c42b1ea13fae2df8fe29fd313242074fe78b963eea7f2c5d1087a3d427cdc04d1f353f8e1f383e50abe124c7f0c4711fbf1d8439c4fdd8b923f1a216c5d108591ece2f887b29fb701ec7594fd98be2) (q (ReplayFast.packedGroup 6 0x297e1bf838705a201fc050807d0bd2107402987c3158a15642a785470aaa07b404586c30c9a3a2420084d91612292c52487b31e5a3ac418e861b03462ca487f8a5e9653022c361864d1d86024452b81d114992c2620e85e90142014c3e1808b0d863a2420084d90c9a0dfc1c382d100fe01f456281ed1eaa2d2c5918ae70c363cb418e90ff03462ca47618091163207445844b4b883a3dac32590d494b316fc1f240618142014c00587c3158a2c745188a590056444c04586c30c9a018454c807715f61ba62fb878c80c32c7452c8a310142221c03f817700fa2b14005911300c22e64302861b0dd12b7e44380a100a61f0c562838706fe2864502808b0d8a3ab45a58adf04a60b425a5cb6316223cdc0038ad895bf028403f827704b21f0c0298a19158a221c502808b0d863a2456f8b4b2222179480890c096970cd45624adf814201fc13b825900ee1f0c0298a19158a221c502808b0d863a243628ead00322c7456f8a3114b22a6477b901700c21e1c5a585c917322e7c7d28b9c940b3b54050800b140a436c20e9113970e2dda86dcb6308462d0486d90e2970f107420d8417170e43245a55111948e3d5457145e5940a2c445258b1d1646179485dc47d1d89221e050807f00f6221c13b4fd988563dd27e8cb1d08462c3275cc5f10f66092c1628a4a910f0dfc0508075070e01ec168807900a61f0c03f8ac504f2444488689e3110e2c8c5868ae714962c7450f84231fa1221e4438eb914b6196452c4eb9a21e1b0c3268a890f1e3f645cc4a8995f629d632c8afe93c710ac757488788223abc780911314ea108c4438aed1512278c3c78a690e2a1b2485d4a75a2263c045188a9915f63ae45a580af084229d2889ca590846293a888c0a100f601d403c805300161f0c58a911114aa104403f8ac516ee43bc2128a91145a2bd482e8b75005602bc15d84c901e629bc36190ba94eb03cc5c386c313c642ec53a511180a601ec87dc07900ea29545488a2d15ea443c01580af057643ea887cf6f1429443630d910b8c06191a884caf50576295275bc6051d2d29f686a8ae68e9f175c1ea8add084a089c2ac81ef0a9e151c2aa81f1009a165c0138adb00ee17a453e81b509ba187c3a787831d6e0fda883c7b701414416005803d01412cb60f781f11659440e1bb85470c6a18cc2ea86a8a20307bc0f885af0b62009a87fc6010c913e5e2228f96a1fb0ae487e41538b920bf40a950fd8c9a092a87dc0f30d853b4615d81b306421acc7688246a1f3176c86c50f78e1a39f286bc38706ee07ac0f880dd01c2011c1584ecb808a036a2cbc1ef03e2089c03d802682ff172c01d8ecb1cf903ce11186d30c9a092c12380f30b2e05fc00450bf9e963a82850c57b0421427e089810c9e4b002c0884e6f80e604425a3cb1516f61ecc57a4a9596d22a7457f87c71715281658e841d1621221e2118425168d21de44388769033146c0bd8a948f9b07bc0f58f248f9739bc7b846d588361b523e3c1b509ba3b023e1c0a11552285408b811b148a01a44f340a181421f2c55d8aa9142a045c84f40a18f96206405380a115520e1c0f7837703e21f0c0138225055e28143e247c395761f2c40c90bf21e2029c2088aa9070e0ddc0f587c3142a1f3415790a101921f1a3e6c37706fe09ac1e187cca1432a8c5588e738076172c7398ef6a13f428452248818786220240cc7cb10322aec04d848a96bf435c84f8415083e2d7a86bcb41169610645a3509fa1ae2d8a40cc1ef03e22064596c5a10b46009a40cd0bf0f960e1c0f7837703e243dc01385af103209bc596481983e207bc87b80270b5e42fc31981f103de43dc01383d71e9642fc3e58abb21e22aa41c3837706fe0abc13090f910322d0457690fb05a62d3c84f82bd21fa293a87cc38706fe43e41eb8b6315f60e1c1bf82d31732427c15e8a5921fb11f440e481987ae0e1c1bf90fd05a6427c8558819082a438a87ecf4b21f70e1c1bf90f9a1420b4419a50f7a17e0e1c1bb82250b622cb2878c5d7008610fc1f950b9a1722ac286bc413170d39ce73983e4a183196451a4a05940a285279bc5590a9e151c2aa8a2905322b6a75cca5905762bea567cacf0576291a5d4c61b1e6d2b565678f6b15bd281614c8aa293cb0e1c1bf90f68f972aa41c3837f03e207b43e589e513fa2d6c86b90f116f628141698af502220af40968a5508fa223a502c7cb13fa27945ad805b1d722aa486b8a2d17522ddc0f781f1044e43e4689829904ce2cd45028ad5004e0f545a2841721f92b5602d8ad5009a105c5a24a05966a29bc502822fa18208ba56ac2990116405c36285cb1d5a2d141178ad4a1f31f2c5d4826316ed3ae60f781f114323ae478050a986ba09ca74dc5cd0d6d27965d48ac113ca42fc1c383770b9a3a6c30d826316593ff65ba842116893a6e55487cb0cb62dea596c2af0c6527964f287cb13f927e60458ed10f6527964f287cb145927964f28f6113f12b560268a6e940b29bc0dc8b3493f32aa43e590d713ca42fc2e683d7070e07bc1bb81f113f2186c31982af044a3a6a4fcc02b15ea016404586c30c9a1ecc5bd49e58f962ea45bb47cb97521f2c56049e383de07ac025830b03aa05aa3e5d0f1155242fc1c3837706fe173456a82af0f96278c50290f9165a27e413182d31ffa018485489e4a1f308ec7a550d5943a) (ReplayFast.packedGroup 6 0x179439e8b150e9f046452a473d822607ac85e80e105221cf402a81191e322c6239eca4710f6295a2f2ca65023228fa0c3c06103020f5c2cb80450c162b140c38a650cb23a5c53b418783020f5c2cb8061008e16fc03d807f03d61d3c36286c31cee3ab432686e307ce247c39e818721661794689800705223ffa2f2cac5217a2b745c78559800e1754148808e830f01ec1eb8597008e16fc2f2804500fe0e1c0f5837f0f160b5c741827b06ae0cdc0c38ad1162a2c6411a842f029e22ba0c3c60b0ab201ec32c90e716f6061c21784d91c951e2e07385470cb21e823a7c60b00f6022c000805503761564859861ba1ba151a2acc05521ca29522a3c5590a9e151c2aa8eb108ee2dea2f2d0af029a08d2267c059154911d656b8a690bb20ab4121830b04f106060308ac50302186c23a878b005200c4017802d110e2b140f581f10bca038c1568d1315ae29842eb83f72192133c56e874f15ca2b5476387928f1707ac0f887cd0f16044c06e478b8f9a2b140f581f113f2016c04586c51d5a038c3c58291000e17923c5c05b01161b0c32686c51d5a39dc562861b018207ac2a3855503e2038c14882ad000e1e2c6898ad515ae089c30283d50bae0fdc864862f0e9e11bc26a49f9958a07ac0f88b5b0f6e04940718a5305220ab402a8ad901161c1400347cd958a186c3e68047008a002c14880d513f23ab40038aa293f327e40f781ed0d8a1d2c045808d023206ac55a85e90802136473681a1147e06b452149f983e207b402d805900aa2bc452982cf020d1f360238045009203040f581ed01c2044c3e686c50116000402d805900ae06ac5a08a6d15b22bc454685bf065242c459847cd958a3ab43e68a6915ae170411a863305fa17545a947cd9cee2b143c58a6d123e2db42ea86328f17078402d85e901163b143618e891416100223acac51622016c23a878b01161b147569103158a0a44156800715a11e2e0f581f10f1511d602d81eb03e2044c23a802901b911d608981eb03e2037408985e9018207840f58049008e43345868ad101c20a4400387030e123a241f183ff08020f9422d85711fd50606030818102261f345888b2300b61edc01485e9018207840f58049008e2c3456880e10522001c38187091d120f8c23a47cd822615642a785470aaa046432c8eb10f6e002c736447587fe100423c84751fd50606030818113f2438c56281eb03e2016c2f48ec501161b143618e771d5a3a242008659142a1f340038a1d8522038a505c5710b7e282c1f24a158ae203040f08049008e2d3c57185bf1faa282e22d8fe28bcb07ac0f885e501ba038c0928a05855a344a4fccac5005200bc32c87cc910f15640f5854f0a8e15540f8847b15b51f360f581f108f62b8a2f2c1eb03e211ec52341818302018456281eb03e21f342f2878b80521e2a3e6c0730f432c5423bc1251cd90606030838706fe0b4c0c0805921d22c4459187a108ee292a3c5c02f15a211ee15680e288ef07b458a81250219060653a8ae680c30284030807308f606045448ae683030284030807308f62b1444384770f16060401590c1143d06062f580a100a61f0c04586c30c9a3e4c0c082bd1622190476241818142014c2f587c301161b0c326824d1d121b141c3837f00e60b4c03880e7001601fc56281e103da2da454e8a95079e3b14200857109c2060408681332192402c5a7478b8142014c3e18b1d14622bec5cc802b13f111de050800b140a11dc8898b6288ef107423b447b910e02840058ac508f61e2c5028b8708ee2d8a3c5c061158a186c050807100e6221c02987c30f161f345148af1151a00ac04586c30c9a3e4c3d682b921fe2dc23e6c7c30142014c443806100e601c4562861b08f61e2c0058a150bd2039c015808b1d8a1b14361864d1d1229ec2f484010ae20f3c562861b0c7607843c3861f09c21f347c98f2d0572060487f8b93201643245ab47cd8c762b145828e968f172d8c5188afb153200ac2fb878901162e7c36190fd21fd11ee562861b014201840388073110e11ec3c587cd16c62bec54c878921fe2e7a3e6c88700c211ec050807100a6002c3e18a0b0e2a1b243a8808b00023c04015802d035628a45088a0d0f9a17a430f8a2e9417221c030847b0f162b1430d80a100e201cc87f8a0b15e22a343d68b7094170284030807100e62bd4548878917051e2e050807300a60ae43c58b6315e2282c7c9478b8142014c3e1878b14622bec01585f71f9d1e2e05080530f861e2a505c0a100a61f0c38a86c9011600ac50a478b945a2bd401590a51f2511ee5bb841d16b501864438adf00c22d8c5298b1114522b1423b8f6f0d8619347b58af11d6e438a23bc41108463abc5a04061910e0284029800b0f86018420e85e9143a01dc23b802b01163b1436186c91d121e6c3c58a4b08f6196452d447b80ee290c31d847a8f17028403b8ac508fa11ec75b8a9c88f717a40298245158a00643c3861f160a3ddc3c5847b1d2e2e2a3c5c245160a2b145a28b7b1706186c3c58f6516fd11ee1228b0500162b148648e97169d11de2f4841d158a07845058a11221e1b143618e771d120ffc200861f08ee11ec5178a2d21923c047f58a24943b17a420e80a100a6002c562838706fe0b4452f8f010056287c5058a1d0f1e1e8438a8a35145a1d4430d90c9080243fc51784db1475)))) (q (q (ReplayFast.packedGroup 6 0x1eda19ac06113cd0ca601d85cb1cf904b60308ac5014204b401e847713f904b656285cd0259061e1c3837f05a627c45888ae70f420224050803d025b3d2c30b40899622019c59181ed00d201ac5258eb9150611f41628715121a1d4404b840302f622fa030cac5030e018404485ff08223dea044cac500c2061c2088e9b158a02240c3832900c211d423d8aa9066a0af4096447b95e2105c57690c915e911d687a8181216d04b65628089030e0ca419a838706fe0b4c208806100fe11ec23a87911e5602843e18053099e04b40388b470e2a1b242ac802b005a28322acd0ed1521133e0f6810d111e295423e8b5a88f72b140448187065201840c0888a88f3044c3db87c2866b2da420b841b169e2dec8648b8a8653061c2088ac500c207862fe8f7a830f2b1403085cd065207842fe818686530ca40f0c1e115690ca6194808900c22b141eb85971e8a0cd423c8e6d0226133c55883d703e207bc013822503d6038c148859288f30f5c044859708f2016402a8a4888f30dfc1eb80890b2e0e1c1688aa9066a44041948061158a3d142fe864908f10cd61948061158a3d141eb80890b2e2aa41c3837f00a601d416884790bfa0cd223cc74f168a2d1c01890a486530784554808901421f0c029801b16b6165c87d41e183c20ca47808a191fea018419481e1005600b45068f011e5628bc02d87c3143209b451181bf00021b0c74485f3147617ec36387830c9a2b140508aa90946148426e8a1100e201dc74b85e4865307840178aa3158a02240f581f108f5078602d808900c22b140f581f10ab21f340f081810f6e0494071811305220ab404586c31d1244440bf8a4f1eaa2d3a0f0c7cd0ab2016c554808900c20ca40f0874f01161b0c7448a551eaa2dea0f0c263044e03040f781f103da01cc774802702260f5402d808b0d863a243628e7703c22dec5a28d130bde3f542e58ec50802116c23c8fe28653016c1c3837f03da0b4c39e810d0226022c361864d06511cf652a873d15e91f360308f151589164e0bf8aa28ab32b140308f150ab2016c3e1808b0d863a2432680a1155201843e685e500ee21ec2c985ef146a405c131911090f7016c04586c31d123b14200887b153a13745bd8447171521ee23e8a551486111c26e8a568f9b016c3e1808b0d863a2432680a100e601c43d084010f9a1ecc57a8a7f088e137457b47cd814201cc0f6838706fe0b4c086807107f201fc54a844702651e862f785f715fd156656280611d36016c3e1808b0d86193455485cd0ab2418c2f2c3f914fa42ac80c455980b61f0c04586c30c9a02840398329958e1ecc5524181887a3dd2044caa9001602840238045009200a40308ac5030215643d087cd10f6099c194805b123e17940dc8089011a221c3618e89222102265a78a4f023202222f2c00b014201140148a770bca28fc2f790ba923f2cec526878d8bde1e32443c54703723c343844329968229b456c8a531662172c08c832890f7002c050887b03da3ba243dc12515751f362ff800b0142012487a90c308e91e8603085590bfe3a5c56245598ab2060456280611e2a002c050804915da2bc420b802915fe27942f78a490f1b046485d45598302002c050804900c22b1412280590ab243d478a89e521561e34361864d0f66092c2fb8b688f1b002c05080450052022c04681190bca06ec52b455983022b14030855908ee3c543c6478f8bee3b9a3c6c2450052002c4f28a550e7b0164122811901161b0c30dc64d168d11de00580a10b9a111c23b45598016028402485cd082211d423bd0c30b4a18cc06a848a88eb2d1420b8b5a8303002c0508061158a06041608f31008a01245a28a6f00923ff402c8047005211d43628e771a263f9c5ba44759eda2dd20c0c06100163aac0308181154a11d4133800b01420124022804708ed151e2e58fc488ef2d145378d13166a3ef45ba447580163cc2160c5fd0b9a061e21886168303002c7b0806180fe2b14030818108221e447e88ac1083a108c8778b41030e002c0238e94830f0f5c56281eb03e2165c3db80e315da049414882ad0bd6293c56b878d005e1c3400341819582018403f8ac503d607c40c083d7030e00a4018802f005a165c23a80e30e7a28120c3c18100c22b140c382c10a8e11dc1608ac507ae0fe42cb90b3009201140238a4f168a2c345348ad700aa046486f808b03761b148028ead0ab22d4a2a3c0610302061c1eb85470b2e01248758b0c8a8f01840c0818705822b142a3873d16f6196458a4547961a2bb430d8059161a293c08c854701151cf62eb8fec8a8f2c34855873c85832b1406081e103d607c4005805300f601d407187b70f1e0ab40898fd915ae022c57682c1149d061e0c08061158a0e1c0f5837f03e2061c2a3800b00a601d4168910d0f6e038c0898291055a022c0bf8ad1159e1cf23c7cb150f1e2bd22a3c18703020184562854708ef11dc57a80590f4111de1c3837f221a11dc16847a18bd61e823c7ca55023242943c747a1958a0e1c1bf910d214e0b422a3c18703020f5c030807f0a8e2b9c02c87a1008e09da3d0c1ef03d607c43db802701c6044c112829102fe2b422a3c61b2156151c02a873d0f170464045473d8d8619347c98a888c37039c2a3c6590a8d061e0c08061030e2aa439e807b0232186a39ec3d70b2e011c022807b2166) (q (ReplayFast.packedGroup 6 0xebe1d7872685430a84164891101860ecc50c896685b717f42db42a184fe0b241d882a10df228ea164c94f120e25b448c871b05b609fc1d882a10e4a0b2248cca5f130d0a8606182a08f9b41c448c87cc8e371c6c4a748e78cd2424c34a471b920e277438d896d11fa030c52f895906be261c13f839303c6266c47388da92b30e6c52348fd87620eb44ac48e782920b9437981f491c3052446d471b93ba0e6c1dc902285430e4c0f186db0e361b340fa82f305411f061d9857b076e09441a988e10dfe1f041e2837306ea0cfc51a82d291c30d4c1d9857b152a083c07381770e9f1d3c32446c191c2239c360827f11f92b6616983570e9f0e0c3a747bd8f7a3b2a56bc251077238ea56ac8db0696266a568c2eb07192b3e7648a94958f174c15941f9872215840a781f8958300fc0b54a058756281255dc5cf0d052ad64cd8ab18d1e2762524caa31492037a554c00b02d90dbe1b78a3e954b0b5c16980731dd12a8e00a800b01bd2a762bd83b3041d2a661d0867f0ad61ab254ac3b321412a46208888a880b101422a4a8d81822a3249fc2e1127d24b60be817912592a360a382088e63020c37d432d8e620cb2544c0691dd12a0e12a82d494ff1a3c3584a7d81d6301c53d471d8e3a0b520ccc199032a009a53dc3ab141529be537887894ef12742ad495f828e07020e1c6fb0106070a16dc2db12bd190613f864082eb15d428c81748e4f03a4393871e86df1bfc1b742db85b624fa517c919054923f632088fc935301c40cf42c993520ec407682c88c831904517471d8c121a52151c6f10e3a0a8a53ac49d0a1529be18790808dcf228409041c58dce0712536c561029607e2534c14b210d299606281f694c3152c06880be94bf40ec4d84175892605d252dc415185d295e68c8c75058a34ca52ac06b033d294e1c182ae949f17ec34a4a4d9ae235cc3288d6e949701ac0d24a49801e0692523c3b90785100e3208402948b10443084a438a32393251fc57b09fd047e0758579023d1c9e31f8726947725b438f8930946b1a2c31d86b09433282c0758c06942b08ac518471f8af628620c6c18d1f0d1b0647080e911cd0416360871e8207041408149198e3a1bc246cce3f016a28520b3c15902ce009a0cdc19b043922d646c81831169040e0818026918f231c4cb817b123128c61748026945f11cc1d78726945b012422b4a299c66081c02280de944b081c71980451de5288e398832e943f08e413b467d8cfa34aa50cc0e904211a662cf859b0d31285610e8e3f00e2042a508c04907ed283600e81a4941703ac2bc82108f1f15b43c74a05830615d410749fd847a09ea4fcc39f1c65279e14282b08663105419849e580b23b424dec0592189247e20d90c6921b106c76148bf882a3c822f3c5bd0bcd04b62e4812c82c7125c0b1489b81fe422a448c5752139223e1c8903e800700ac00141e980723eea0f3c05f1e5104e60f38138816707a4059488d87261f32445c03b1fa9221e03390188a2310842884881839241d2367c06b0d9d21fe1d190248f0f0f5c781406580ca1e1a2acc3b91e2d0da62ec8368860f0c1c2ac44798bb611e22cbc3d70b2d21ee1cd907c90f315bc844487580f6392a439c04f1df920661dc85248f9b158c84d47b98afe14b42c547af9d5e1e4415747a1840e425406f478f9c66081c05a8e8c82d305a4104474f84a23be22f9c5630be505d60ba820e823f08445ed811e8e7b15d40bd820e8d8f0b843d746498776407229ec45b0abe14f230dc239056117ce06281fa8bcb1a3c4de4369808e0ab41214331806216fc3dc85e90b7e3bfc01887970f2a39dc74483e70a324342197c33106d20cba106c5791d32083212ec25d04390d9e1b387388b2700bc2e087b883fb01140fe8f3f1e69156609e8ffa899f01647c9447b9cee3ab47af4479809a3eda222c4451eb911d601d85cb07cd0cd6035813b038e06920f8c17b02fa246a0c3c04901c504b617e82348133175c86c406d80e20442030c06100da279a044c35f04e501b603691050126028423a8aba80db44148838099025a2b141c3854f06fe15540c380a10f8601bc036806900d60b442858089066a11e45888a83163207c426e889a88f304b40c380a10f860dfc036838700d20b4419a808900de153c2aa806b0a162b140f681f108f2025c43a447994fe0aec52141f196be43c40f8433580de153c2aa806b0a1607b4446889110f2025c40c88728113061c050806f0a9e1554096806b0a162b1474d808904de0cd2044c37f00da0e1c03482d100de2c4457387a101110cd6050806f00d20dfc036838705a21f0c855847b111a224444783fb1e6d061e88287b6825b0cd4096806f086e441485f40ab8156075c13a412d80c2279c55d9105030e04b4562838706fe43c423a8479014201b403482d10ab2133c554455980d22912267c06d21722a9415d8093111911de033878e830f01844f38187013202820f8d1091629061e01e80a70f6d04b6030812d0896279a096cac50b9a418c56285cd0d6e2b142e68061070e0dfc1698187025a0cd403490ab03e211dc049847b8f860e1c1bb887f04de0aba23bc7c306ee0dfc148809304e222020f8c12d00160cd40f581f108ee0a4404980da88ef2b14096800b00a60cd423a879101262b140f581f101b60ab46898b450652186c38144758252) (ReplayFast.packedGroup 6 0xde420884470dca0f143a68a81160e0c94414474d970a0c8c41a46e595d62a1c5998789167d14361eb838507020cf437289f515d62a1c59b8b330a1a2cba372c54d0aa60f5c28986e515022bcc57c8b0709b60c9441746e587ae0d143728aa1152e1d3454746e5864220d2286c0310f8d13d62a6855307ae144c1c28381067a20b4421868f167e2c1c1908aa0868b0d144ff8b61082e2d221a2c34513ee106c5a14345882610844fd42498d42293a020c26104d6092420884f5155a01048148345070a0e0419e854d0aa6142c34b434588220d1428684f3068a14342648b75070a0e0419e869709b2198c5748b0b14ce1b94542450d870a0e0419e850d082a2a2c5778b2f06422c3c57783890d420e0472e82d316ca2d42286c38507020cf458986a10cb239745b5404189ea0924208850d00822af43318b12957b1054559450d955a0924208854d0aa62af42868f9892af0af44ab4abd957a01bc85e84f50cc6195c5924aad849210445568afd170f13e46754afd84922ab403584f515fa10445c5841f09ee2e1a5c5c411163619647c08b8c970f2dec5874afd95fa09225c1c32316cb0af44ad4aad84922ab427a4afd8822010602085df07e52ab655b8411082a3abc55944f584de2b0a124c26f171613d41248b6489eb2e2c1378b830c9a098457e8b1f1d12019c4438f2d169e1ecc15c831d155a136427a8b9a849309bc130826b17162c7c1eb8b830c9a2ce457e86a30aae0e2c2a68545044a2e1c5cd85f1057a09245c7832305fe2e825c7cb9b163e176432a8b969717198c5554aad84d62ab45c1864d01222b325c3c6a321c12e0e130826f0f2a2e0c58f8ae90bd618442dd85bf16422c3c8788b16970709bc3318ac296ff1a8c350822507aa177c2db4b7b8cb22d425bbc65917452dd62f485eb15e511de15e847696e316fc2de8b5496db17dc0f3870d06512da61cd86a896c70a6c73e4b5f8b0a13ba12ec33704b9228e31488a2968f16fc20a8efe84030e6410046058bf2181413b464181e2190247ec57f07720872388c0310b860f9a368c5cb168d08de01b85c9046d19e614d88fc8a03140482045958b2a19e2065c1e701961b443884b5b80563d9a5abc02f01152d4e02c808a969f17dc76d4b4b85ee37e25a3cea507d12aa600b8aa883370ee40cd4b45911e3b2439e4b418bfa101a58ccb19084610746d44ad786a62b5a532c56314c92cee8078e9c923f00bc48f47b98aca1ee2096c0370259262e1c380610c4e0ddc15a431b805e344a149c067052503ce038898a80bb017407942b780e20ada0b3c39f02ce285418d43eb87d605740134b35802a002c07145e58bca263a598cdab1826105c6dc4b2987820e32591c0150016036a58ec60b0b6d2b7e56f8c78963336bc20b8dbc95e32bb46148af118892c5660b8c0f082a3042588c3a10d592c3600e800f01bd2c2609f816c95eb089457a4b058ade1ab205dc0bb0719057624c815c95ff108c6f84afb87b616cc2d486950a112bde0b38e3295db2bb46fd84171c212bd611482b095e310546184aed883a108c6f54ae78c4e01823d0c56f1cd602d43d04ae58ba20fd2571c68f135d28365068d2a95ab089456a415d85d2057256fcd2b02322fb2261c4c3206d2b561138272951b038c0994a7f9c0e386c20e8c3a94fb175c5084a3f98f2316c08a8bec94633a0c13b4a0d98b6046c5f6440d881a169c25049599cae28c41c642bf857e0aec690492d847242a23ddccf5182a06b465e4723802a2832163c0a302610a8e064862905462232107c57b0dee1eec391820f0d620b1c0bb90688f9b032431487cc923315ac23786a8838705ec0e1873c918f0b94177471f8e3e231a48ac5dd0d05058e2b6816291fb02343828e7c916b15b4103472d80e20682083c10713511c7e49688b482bf03640af8200820f007400b81068db315dc07682a0833716040cd41698ada0e8c06c81688d9b031437385f2875b0eb448a43659c86412a180c49d028a0e142ad42ff8c0e3a9a177c27f071e1b32150c64320950a564ee8a7f13620a8483788790ce20e9c2b7869f14be044c14a862b05920bbc81782fe85df17540f583b7050a395c177838d0cda0c1c2db820904aa0da473382d10bf2256217fca5f130e2b544cd82e511fa25b449880e9075e1c7c1b286f90dfa1cb436c8301151a246214ac879074e2b8c56f83b7078a0d241af8a5f130e19c44988ef11336236c17283b303ca28fc37c872d129e27441c78a7d0d9a0a5417f4adf92da2b7c4984ae3874e0b22082c10505492b7e1d7827f129d2b76006801d02e12b6e325860c94ff29fc1504a89a10242540b84a7f936221b61cc8fb085df21b41778a47874a0e3251dc1430ab528d632b8d2e92cf15c48254959855e2a2413b495384a20eec73342a1854226c2177c5b3004a0bba470c01d001e0372150c8e120a20a8249fc3970591246616f811c875f0b7c1d749158ae629fa488c225044e09d2470c96d0226192c246889105be3722448c63f0c7a259a3dec03d01b91c9e1dc8e588e4b0ee41cb83c68543253c48382a10186044c070893f18ad0f0e07588908543241c4ee82a114be261c17083b701860e6c1e1839b0d3e044c1af8c570f7a2384651471b8cd21a52360c56320d90a86150894e85930ed481142a185920b8436082c914be0a8448a895304fe))) (q (ReplayFast.packedGroup 6 0x159c5b442db89463fd215ac52b1fe9095e08d80591f9d09560db8748849f0c7426c83348397016c01681b90119019603d90bc809f088c333832b0b321c5c12740418082089402780650bb2182c13181cb163e2c8435186510c8a2c920e5c225009e01942ec860b0d46072c32f86590c8a2e8a020c041156d019635186a107ae2c72020c04113d201940e5c04f04c62b0a032c04f0d461a842f4841d056a0f542ef8ed300ca1a8c34f85bb039619643178ba283971a8c34f862f1641019616d804f056a2dfc304825904ae0954555841d0bd21e5474490d109b21e6c36480651e822b32032c05b067a00ac016806502ee072c00081ab034a0be409d88290e6a29c20e5c11302320bfc50b8abf0e6a072c5384065866228f40328a1286630cc40328b950e6a2e1219ec08d011606ac0dc81b30226046c08c82f905fe0cc654b873515250bfe39181a5021604ec52042f9941e141c50942db809e0ad435186a10bbe0f54769825f1616196459e42b5809e097c15a866316150ad615a82db05f2198c59342f980b61a8434f85dd05f20c4c17f833d0d8a39dc34084a3085d0bfe1988031083a17a402d81b913be2d1c45f87970f2a39dc744842f14b243442af84930966116c2b88fc085f31a8434f891485b70ad45aa85dd009e2c3c350865f169a19645a890a3219d0ad655982b5083a016c018842f14b212947b287950f361b24045841d0bd2016c74483ff21a215c42af89e11556046c22d87370eb6197c23842b5883a17a43e5404f809e2a9a124c3690265013e02089e904920f1416d82b50c9a1e5417c841d009e0e1432f87150d9201645ad86a30d3e111c2f38a3905fe2e92223c2db056a19343ca82f9083a0164124804f070a196432f87150d922d6c3a88b4f09b2111c23b86970c020d3c5bb8369146d11de351869f1b020bfc51e44478d46191434e8baa870b2d1c587404f85b60be420e82b50c9a1e5412483c5009e3d94593404f84920b6c15a87150d9219343ca82f9083a0f1402c8b5b0cbe013c3c98a3908ee0da45d2404f85b6092477f85bd172211dc0278b8085f30ad432687950e1e39dc16d824905f20e141e28447161e2c6c2888b26888f2dc438c842508461964223442f8b7e108c79d43858d421a7c217838509e910be2f58a451d5d0be616d82f916fe10bc21d8eae885f2c5c5ae86030cb22df217cc2db05f22c5c5ae86590cbe2df48698b7885f309241e282b50c9a1e5438a86c900b20b6c2f586a30d3e0be4208842f16262d6c32f8a2b16ce0bfe2ec82ad0c6d0be65b882f90846184217ccb0f16860be45bd42b580b20b6c17f8411084610747578b0f16861ecc17c8b50809f21cc027838906f20ad227ac5bd1702278c5b742ff84921a8434f838505b60bfc27a850d00b2092416d82ff15561e6c3648b5b0f2a3a243d98f6b0bd6093418e84cf05722d445288a27016a15343d68a8b00e2155c5a18b4f1e9213640898f39011600b453545578d46442a2a6cb510d4643fc5ac450d85b60bfc55584f50f361b24267803105be2d4a27acb710e310f16350869f07090bfe55580590f660bfc1e28b7c88ef177c351869f061a08e431b8ba4878b0f1416d4385861a245217fc2db0bd63dac02c87b305fe1e543cd86c916b60e141e2c4cf07170ae432543859d12177c52e8a370e6a3fb409280b5171a2dac7a4861f00e22a7a17fc0590f662dfc2ef804f07aa0b6c124826d00821a8c2ab86a1071615342a2869f044a197c1c2860105fe2e8c5b590c9171a18dc3c98a1f122a2e9a1c2cb7f078a180c1c243c596fe278c306438596fe133c15c8ada85f31a8c1c483810c06403c69a42db849209b456142b58e6a432415a42498492010413c4249849211dc020850d0bf6184c2fc82db0d3e270216dc38507020cfc11285d305b61b9427982f90f8e2dca17cc38507020cfc1bc841b078a1e2479584c7063220b427a8a6305f22c0a416ca79175a0be617c89728f132e5427a8af88dcb0e141c0833f06f21b943c483c509e9143611285d30d461a842db869f10e10d167c28b4e8493143423b82490082089450085d3105a2dfc1a2482d93da27cc1c48381070a17ec2fc833f14120b4c5c18a06868b0b6c4fd89ed0d461a842db882d14121a741a284fb0d251a762fb80670d421a4c34e8694905b27b41c083850d160c8c19f883485b71a8c35083d705b520a60df81b914e51d362fe827888ef11dc5978b7f0a1a2ce42fd85f9167e1abc59e4477808209e402089f50e9a2ccc20b8aeb044a174c58588290bf211da414cb0b15d61a8c35085b7214611de59e863d08ed1d3635186a1044a0f5c2868b390ba60b6a286c0410c1e09e2223cb6116922e343018b7e867b108c7f94249870a0e0419e8041071215342a982790492111c2fc85fd05a6144c2868b3f160e2cac5508bab06422d92286c381070a0cf4286874d0f8f0e241c082d316262bcc5c18b6a8e9b0e241c082d30e9a2a0458083250c7e256a3a6c3230e9a2a7c4ad82bd15091d3619184e5133114361c4838105a60e1419e8b0b15d62a1c5998b3d065613944ab44f586462622223c225070a0e0419e804104f2174c12486a30d422dfc2db82790a1a0f5c1c28381067a111c27a86e50e9a1e265048b73082e2d623a6c83506460cac54346e593da2bcc20b8aee888f0f5c1c28381067a) (q (ReplayFast.packedGroup 6 0x8e4be89e918a900662b78114802308441ac85b500220ed42d58695045208441dc8371044e08ac112831501122b5400c802301b60c8c67740db8656211c6c640239b4e211c67d40198032008c0e3819e81130844044801106e208ac1128317076e036c177880d05c21f22177c2dd05be1f12114c011076a20c2108c01104220ee44034211802208441db881e8423084400883b5106200441d4882503ca08a2108c011075215ec37c8211076e16c42d582270c9e0afa114c2e505de204a008c01106f20f1a044c3591221007e24386848023004411480190456007c044839b13c60e3407180a081b716ac7238359014e2b52044c813011218a4428408980c2395c0448399072a036c31887f281b716c41138011045216d4112801f1222203c55d877b01b6048c6988d431a2a347c6bf82d118fa0bdc15d88168c630e641ca8011004609c41af8ee3104a1f940a48ca30cc632ba044c399072a089c0088023044a09cc0448ee30fe61f9441285b10b4605243188cb08113089c1128088901f16c43bd85b5044a31746a18d1513be2aec40782f71afd1f2e1dc839b1cad177e3e585de8c5f18bc57a411d81d604724facbcb1992105c66149eb83ca15e44f549ed8abe27ae22d8fe093d30a6c62b49e383d61a7c1d38e5693c318f442b49df92fa345414c8d3092fb0a7c14e8d0e92b317f47b448a3914622224abc601184924ee00a800b01b924661dc8e7e917f005400588be922b11b429d84b0917f15fc0c680fd043521c61cc85691efa38cc47e88430ab1215684388550e7917761428e8b05a239542ee82ae90d70e843544865890e163a0bac17b02e921563b886fa909700bc02c90f704991ea67e986670e061ea43484847864a0c846c9432399f60c8c6744843816a0114009478b80aa1e2a41fc0751d45021e02a802b010d0836075845b041920e62be8f88906f04947794835809229f41fb882f8bb61ab2416c61d105302e42304013802639020cdc01303350fae00983ea903b004c57b41678026059a408c0131429201600989588ff3004c48c4199802606620c6c0130319040e00981028f1f004c3c747ef80263a323f4c01320c10ade00982b68fc7004c772446f802611ba2dbc0130b6d009e00980268fab3a843e8c5a508c11f36755800b085916562de85951ee11f2e3e58beb08262fa23e5c4210836351a3e3c04307e111ee09d81c7007e11ea3dbc97d0c5224ea3bdc5cd0c610106020877b15a6288414f8b208f5b01044f5829b14051dee02087ad0ef62b823d6c29b053228ca3c4c2cf02611dee14e8a1a8ebf0af42f880591f9a2d5a39ac63d0c7e2592393c4970a4613420fbc14b03ed1c5e1c1837506291abe00980d31e991a4e66b8be7035a32922eec0130bb2433a2dfc00f1e1d16ee2728d588b671dc43af45af86ee2b9c35545a99a7a06e465545a1826616fc7c84013802620fa15fc0e7057d004e009886a8b3313946944341876a0d0215fc2bf14ad0d361c98a6c86830d341a0444d87661cf2009c0130ace21c21ebce250cae38aa009c3d70afa004c438844d076a39fa226c5a90b661a4c2268d6c87af1634009c87110f6189c34f80130b060f5a226c8350d1e2192217c77b14850f6e1cb872687b304042ee43d780c2393a1eac3930f990e26020838906f20ac219ec1b919390c6620e8c26855729b40a581c484130fec23f41cd874a1aaa0bec33d195904561d3820880370e5400d40df9a8e13946aa40259a762f9c20e8d408043105c5f8401b85ce0d3418c4013802605f42d485a107ae0f54226861680271f542c7817d039a112443885af0b52191400985990b5e16a4322869f0ace168400d83d907b600842ad8e6b0afe042406f863d004a1fbc4258633102203143148c5c81bf2fd462f811518fd009631e863f103a414441b40138d3e159c0be801b00260f641ed80210f6e037c06e855b20de21e42be857f05563d64084842f004a34cc3578d36804b008400d810905be009440e87f90c7a03ac63f402587ae009400d8aa520a20eec41c81a90709166600d8013220d113624380a7089d07362cc817d907e0f242dd83d707aa05f4226884682fb0f5c01283d50e2e114c243835f06a605f40e6857d15f505f600d802111fa1cd408486970f121f8c41788050fa221540be80eb18d91e261eb87e903e21d261c28cde8e6b0f5c1ed857d0a151c5e2dd88468ddb0ee4800461f876e3af22ddc61f0dda10642dd84110b5216841ea86171a991bb61ea85bb07ae351a2ddc61f0826107c1eb85bb1ab51b962bf86d38ad2162a368c29b065119e629f8e328c3f187c2dd8d6e8c3f19e41ea861e8d3b17c47e14681876e1bb233cc3d71ab118de6b7861f882a352a0bec17902fa2012308caed083610942108dec8c03104c20c8c2a8bd700ec36845e7883e30ca2efcd4b1ab2105c5f745dd877e38fa2dfc38900820ac22ddc4110b3316a42d086168aaf108c52d454d85ce0e74832451181d62a5207bc6d301ed143601e8a2c8a0f171433c44f58b3616943194087822a021a26ec05709b9137e3268e891f46093226ec02f036602320e6c1cd149511de1cc9038888f15fc2c5442f9a5a2fbc08c8c7a878b2c6458a4385870a336c26f8d60870b137426d8ce6867b0cf465384a719690cf625584a91aa50cc6269905b09a90bfe2e28b6285f3) (ReplayFast.packedGroup 6 0x345c2c98793037e06d43ca8d4519ce3a2403b833721e63ce2000c03d0002349201ec03d0d921e6c0038411000a11e46c285bd0e3100f60118007082234dc2da8c61000a00f418583691b02197c69b403d807a183c03f827880cb339c4218c80807b0004307807f04f5000669b80331ac2016c2f48227000e1044002825f1a8a0004630802b0236019404540019ac217a400384110002339c01e8d7505b6095201ec0050c8200f2000c0051086320408c80011aea13247fa40019ac217a40038411000a06fc00080658d9211e43cd8f711b0900ce1168007800a01347cd8d850b7a026413a800717f23abc68b802f1fa63ab43cb803320ba36043288d8300ca3bfc6b0807b09ed0196212841d1aea35840328d6c80673abc68b8099000a3e6c6c2800717f200bc7e98ead0f2e1c1c3d282f7094613242ca84251ae9001e13a800704c2345a003c2991aea09d404c80051f3636142de8153000a3e6c6c282f71fa608c40198c610f22001c69b41539d5a1e5c3c9815285333fa400240238046345a13ac0990692183c7578274813300147cd8d850b7a351404c8d17044a13cc25184c904d6097c6ba8d3717f2349421287190cb21e543cc879b1b0619343c186c91ed616d46408c61201e210c3bd83850a4102666a28005004634947f4826517f200bc69b8299000a35d41608ce700ae06d4808850701310b0609d8881039201dc19b81a50b02103c25f8f1d0a110a66149826517f210740a9429380463492002c0051a6d02ee08582150175001600282578cc635ea127cbf9087e35b20a9cf1d1ac100f632f8d80800b32dc0a98c811a6e00f46b0844517f200b47ed8d25000a345c759807919ce2794117403d9a6e32dc6b68fe5087a31841278d251d5e00f468b424f887a00147578d16845f09b46a2415382a6345c6b6843d1d5d054e65b80231a4a34dc6b68fe51f96318401e8d6080d3099c6a2403d853200dc1348bf90236016c1338d45007a08ba02ec13702a500f60df81b91aea3cac65b4023800a34da003c29b1b0100160038d61000a2fe40378d6d0b46360c75586591af500160038d61005e01746aa80691af617f412784211aea35b40028fcb19ce320401e811900463182127c0691af601746aa85cb005e01640038d6105de318401e824d990202ae7e58d6c80d301746aa80071ac2197c03486591b020ae48868d8280bb01640038d6100ba35ec05587b31ed6360c640900f045b10ac6b640ab805e1c3c3268ead068a3fdc17f8411013331843c88d8080bb001c79e8d60807b0aec0038d61007a0bfc6c080691af601746b6406980b2108c267864d0689017600382c11ac100f615d805915962b3438187090c9a1b243d9824b0f16360c2f18411084235d46b6810f080e2d7c244402380760aec77b80af00ba1c0a003c067007a008c0038bf9082e106c6b68d551aea3f9463090b51b061ecc32a870f1b023ab404c8fdd1b09001e0118411007a17dc03380ab1aaa00ec2098d6d1aea001c1388d4500d21c3c75682ff06523f4c6c082911b0a13d472340698496079c7e182b91902339c0348f791c9102ae7cb803c804700f42fb8067045a02ac5fc8d6d000e11241268d5521e23f946c082b318c2008c11988830e06193416f824a849b00f40558bf91ada11241fc8321049a09c46a240ab807a17dc033802f1ada02ac63082ef0236095c2e2875f057236045d48d82815700bc01e8fe51aaa172c05586c30e061e2c17f8e7d1902360414887c4815717dc033864d0f66092c1c58d82807b019c6bd85c1015600f45fc82ef049e35b201ecd7b015619645648d6d007a3fdc38187090cbe193474483e31b023dac76e8b4f21e215c46aa8e7308ea119c231904b09264022055cd7b0bee08b41228411083a105420c8bf91ada35546ba8007007a010c0558ff700d21c0c640864d03cd00f66bd822d048a31841278411083a105420c8bf91aaa35d4003803d015624ec5518ff90ada0e8c2648e32849f31842e085f700ce2b241278bf9005e0d1432686e9099e320415c8125016a042c0388ce709be0a4c0464345805e1704361870301160b8473e424f8b823e9c3268fc91ed63202003c5f70252049c6308c81053200cc0f38b6d0e1e35547568f97000e35ea126c24d196e151c7de87030e1235d474483e3169e11d426c84a3039e14c2126c5f700ce11ec387874b049a093c5a743219ac209c467385cb1592351439f8f8f06421c3c1a28e771d5a1384271847511161b447e389ec8f8b20dc0928635212a03823bdc1bb036a32dc4218ce68e4f002c7514685874e2c12327c5cf0b9a1a9a320c4c914f917760f787e91315096e1dd828505a2096c34f83a50bba1fa40f78ad08bbb0e9434f83bb050a262c17685dc8c6332fc0d68c2283ef15840fb460188361802317c2dd0c8116d602c8b5a8b63148c41c45af8aca1c9a11bc2fd046d16ae03a8b3a8b4710cc7c0420f8762083a1b8c72314910c8e1cf881c85df00cc80b42bf8d3e291a115c5b10b4618ba109c2bf0455071e43382131076071c403421385de168c2da8213205a20ec17c903b0d0d0c5e3318d7885df159c2d742138d3e20ec42b88610736410c4f08e57103e0ed40788213106108ae6398c7f057a31d2114c3910be508461878360838f07b434f87ca822b15fc10e40db8a4e163a044c9df18ba))))) (q (q (q (ReplayFast.packedGroup 6 0x41e43df83ad10650c1612b87b910b9095e41e82b704b6211443187e707c2095c188880885df15cc17742b7856e148c42e82b706460d2c2b185290a2a0f341e987e7029612c43b681e307a60f44182873686970c8c0f182b70a52148c28a83cd07a60f4442687df0ac2052c258876d07d62122191c84f0fea0c8c41e82b70a4614541e683d307a215a480d8f9f0182051c1a587cf0abe11b42d984b08697414c41e901b0182059c15b852307a62174404881510b2157c31489ea8647213c191883d056e14a42918515079a0e543f0834b0eae1d7420787f1203603041e5862710f6217a207c3cd07a203142b1846c872b20f415b8515079a0f4c2af840f0ee612c40a39035072a1fd2207c323107a0adc2948515079a0f443ac8761069611b406080c520361f5a1cac561107a0adc2948515079a0f4c25884af029619c417c87ea856f20f42be86d30afa103c215839507a60f3c1e887f703c6216c160863d056e1ce21cac57d103210ac81687eb0fee0ee43928635078e0e540b7842d0292052c411442d99461984658442b8ace162a207c55d0b150fae2bb873685df0f4c1e782ee87c7101c751859b00160fca160c57b05810f86431851b0fcd0e8628586071e150e2e12384e686970f341e78085084d0c7e18e831e868b1a5c000432384b62112190c72707e10c7e34b868f0001096e12d883d0623246443743058aee2162177c2470ef213a216dc77514d90b062bb880284eb15fc2b4858c84b7202412d858f04ea121c3e942b78d7e11fa13ac57b079e0f4413a885909021dac3808a9485330f4c1e7868f09d90a4e2bd86b084eb03ac42c425b8a5e1f9c293851510c6095e2ba82570efa1c04226424f879a0be4338824f028e40d43f6425787a60f3c0bd84e884ab0e5476b424f896a14dc25b424d8656212a123c3d107a61b72120cd391a82105469d422f919a0d2c4b9422d8ace1ab205fc1531f5602fa115c3a70f41089e52f8976844b009c0b5817101a222d210bd04f09ea41ba0f4c1e9042e22bc0a788ce842f05240a688f683d323ac462814b12e9072e15d805f048d071e3338fb88023004412d419b802217720ccc0111085063600888be82cf0044438415380221aba009c011002504ee008819a827300441f5411b80220c8a083c01102cd040e00887f881e700440cc40ef8022063205dc011020502ae008878e813300443f7408d80221fa203dc011056d01e6008846e80d300442db40278022009a032c0631e6501763d886a8807b06c40dd8bd6806f12ac01b805c802320ec0088397038e08aa019c3a10d0d00ae07888a48047149c783400784822042002c6790439000669b800104ad000e2d68632800300045fc8007000a3492000c0071a4a008c11780071a4a01640008d5500622b240158d170066000c38787151cee1b243a889bd011a35d40d581b9036632dc673813b1e261c2c6b08d85169e3b742e3857107ca3cec22d855f094a10ba019c0011aaa00c40038d25082e10846b08d751ada3c4c7e5803319cd000e0038d2500b200046aa803100061d043a38e890d9626f4046808b1aea06ac0d9811300ca339c7898d61169e136407940038006358401e8ce700f23aac6b6403d800635840038d25000235540188d6d1f9600ce69b89e51901000e0158d17000e349402c80011aaa00c45658acd0e7e221c7968ce705720c7401987530d9626f4001808d011635d465b81ab0226012c09d870b1b0a171c79d84a302e20c14188803d00cb320408c8d36807b01c405d81068067001c6928f2d063e221c15c873f0056345c5a78edd006636045d48d83215a34da019c57100b200046aa803104462b242e1871107ca124c2af845b00661cec36286bd137a13aa019c45b0ae2339c11280011aaa0f34564849307c2157c39d86bd09d607a465b80330096064c05680ef00263202019c495027214f2015c293000f00046aa85ff04d2098c1338bf91a2e34dc6a28031000e104420b84211ac235d46b68f131f96339c64081b30d661b147568fd31c8e3612003c007196e00046aa82631a2e172c1348bf904ce351469b82270056358402d82ef18c200f43628ead006635b201ec0011aaa00c43c584dd00c900ce0008d5504c6345c2e58d3704d22fe40158d6100b60bbc630803105fe0ca46c082911eae1f146c1878d190100ae0008d5504d22fe40188d3704c6345c01586c51d5a0bfc1948d8105223d5c32d8d82805700046aa826917f200c469b878b0499001e0008d5504d22fe401882671a8a34dc1318d170372151c38486c90d66320400180ab1ac1000e20b81ca800300045fc80031af6001c1348d24800f000c6bd800117f2001613780228007001c1278001800235ec01e8ce70006358403c8eb2800700140008d7b0066345c1368d451596013401e8ce704c6349409d8f2b1aea06fc1128acd083601a464080711086004c63080bd0056000c76086c309b21934796831d0352085c2668ff480d300cc68b80011af600141318d251e5635d420d826d1a8a06fc69b86e90232405438a403d800a00046bd8f2b1aea00cc68b826d1a8a00f46b086d504c6349201ec005000235ec026842c80670a4c00280011af63cac6ba804d085a358423c8d8500d21724017891f05ee400a000c005000e104401e8d25006635842f484791b0a35b421d8d750002) (q (ReplayFast.packedGroup 6 0x1f041d644819392120448344a58a3626fa24ac931075b25b431789d084130eb43b4820886330c64848448d8d2e2ad4000416587e613420abc15702ca009a17ac2f510f112164e880f112d9120612a89d088ff414431a447b8d1e23221cfc5670b1908262b8845b04110c5e168826502610a2e1568276840f0dd41458a288307060c2034159873e27e40ac8153040d09562b1862901922234815906c819b236c46e88cd019a4144392825486070a3c32d8a34851f0c5c699425584aa2352066c8d520860e6c06681672072095445e88b311a618bc45c4255916e230407888d6844b142c287849b1cba1c720f9c3a50c5a173c35641959be6386c2108c3c830720fc069414f850a0eec112411b95e218444ab40f3915a232c0a788c281a7180c78e82d4819b230445d83d5116102662b78e6b209e02640f98195019a095407a828f02360c0a05fcec9069902ae0728948813307cc05f80f90156060c04c837301a6054c079905686c70d8c2f942c1858223b40a6890088c7118c25844758c7e25ba0cac10103290cd610d83350255080e5718988832b0ef471f82190a7e07cc05f819502a61ed4095803f040511ce489864312550a36175828d08c111be0b78c52851b0a34169434b81f603fc0134255a1021a7c1cc81eb076a09541a58a8888db22340648a2e88d7026c13b43b18762231a063c0c7018a239215ecd2b1ad20af468e4467966a04aa222cef50d6d0f3e31e863f12d10c8e02683ce8603125c191415f83de0c02031c2e102bd006e031801a81b30e8c06c443f873a419a21ec5c1046909561da825488771734732431f89b20c7a1e9c11307a5006e2fa801a885f03540994289850e0a24230442d829625c2213c03f025508fe11f85e1008609da015c87d0056224a207ceaf0f5e0ac21f5c0ed12d203ac48943e18fc60aba1e9c0610f86189c86b43838b9a2b1a0adc383028a1f8a06cc15b01b10f466958d650cb235a211cc2390e2e394a1e7cf751f361ab21e6c043007e134a1d7c56b02aa1ab431280788743113c22a80490c2a0fda188c279062209ca1cacd670caa35a21c5c1b3177d069e0d38bbf17ce06f45f743718b363ed21b2c6371ab10d6e776835b1c3e1964713435b8caa197c710434b83de1e72076c0ed01d224aa1a0c425083e309a19dcf0b0a250c8e1d2854109361aa411586aa863306442c083a11e090c462e98616860f269406288f480430c1c188841500410c466ad842317d50c1e6a38d4d083a2fa2182c1ef14ed00960128043048109362fa85cb04990c0e7f7868485d71884173c0bd08c108be1178988856f0b9c1a342a7a11e155c18c8de8854b007424e902681b3034406c422b8c5a1a1a112c2eb057d063e4e083df13ad02ee2c083bf1c7e08740cb80ba827b0abc15985cd204103be1cd907a80070c1c80986850b3e000a002c9db135e03bc002839b114e40e44a6892f12d609fc1d740ef935e0014453905101de0ada05bc017001605c2002c9af016e059c002818f054d02de00289db0d3e15bc4d783b91cea059c0f5839b045628a42468f9d016e0dc41c6833b15ae0c12002c9db0d3e15bc4d783b91f3e059c0f5848d060a00141428e5b027a0c0c112413d8ade0ee47cf81eb060a0a1472d82bf06b204f454441f9818628620c4c0eb0af2144431e836481b30364013415f818e18a415241558c5a18ac03440ef85be25aa002c3bf050a0e8c0af800503f202ec0778a611c7d00160c48155000907ee1c881fa856f229c086864b056e1cd4644427584ea14bc245415f8746057a0c7c3990a720c440c742b7856e243c0768928862314fc51243058c961cd46b442ed8ece41b2027c6a105d9002600487028037006c0274009803600220c9c01b03250bbe7c181a0858724bc4b58473139d0b060a4814b13010ade07480eb12c90a9e4cb869715620002112c3990ada056c0b48e33044a02ec129861e85330ed41a982c281e315e422d847301e2190c823425b8b9e1734342425780923bba127c5810dda0ee4735908103320872123c0fd01f2009a0fcc3bf0176086205fc1f3077a15b410c8e3f032a152c0a980bf030507ce07e82a6830702647a9401b90d220f412b83cd07a60adc2b9824f03c61584182876d030607cc28b82ef058212c425781770d1e051c0a7867111fa1ff400d87fa83e715cc1238779107a095c12d87ff11fa05dc17782990a3220ac82287dc83070adc2b98257049e15840f182470df20c14375883d04b60ecc39e81830fba28140fc882b20e620820c1c24f07660adc2b982570ac2078c12386f90e7a0c143b6875503e620f41e683d3079e145c21382ef058212c403f817703061a2c0a3814f062207641ad8826849f093c15b8323107a0f341e888530fee406c0b380c1101611b40f283050eb50c8e15b8573107a095c251825b079a0f4c1e8887b0c4e3ad4191851710822abc7ef4323907a0be4338887b0c4e15cc12b83cd07a60f3c1e884af0eda1dcc3bb83050ec213a40f2846b02ee23f4400424f856e0c8c12b855f0ae620f41e783d110921fb4429816708ee093c400881b0eda03c4321876509090c8e12b855f04b6145c4204311907a095c3eb87db029e0d043ec42b7856e218a182c3d307a215cc39b42c187a60f3c1c54257860a20f412b82b7079e0f4443182c110b218f423f886f0d7e) (ReplayFast.packedGroup 6 0x40cc006809b1e220124099812b019a06342c28583010212e4268855a8103407c1db809b009201348198f11019a414473f8635025638e44398e81010211ac78f8f1d08fe155c2a6841d08ef336c0d68ca883bb196c6854165878a198c3308e151c02105c625404d809a407c1db83c71d0238e40b7837520a239fc16c84cb0b1e2194731816505ae397c23b4165824e09dc78f8302809b0edc7408e39078e0de41bb8375079201340ee816501f61346175828d04ce0c0a0b2c2d105ae0994087812a809b0edc7408e3902de15941e383750792152402682d105ae0994098812b090e160c0228e5f02c901362a483b71d0238e40b7856509ca2194268804d07e6397c2b6c5d1060513962c183b71d0238e40b7902d078e0dd4257901f2066068c73f8697000233746ab84e513b5155e0f4855683bb05bc2629030814b14bc18c80a503b911fe697847f0cc235da23fc3b71cfe11fa2b5c5670005156634f89b48a0f17c47b940f381e6141c474414d82920534481455799621974657454d8cba195c62645478a8e3304666841f1995151e2a38cd10826331a2a3c4190a8d152e1f78eb5105d0c561ac83148a8f105466245438b0a13c2115cdd91bb6105c610405d8d521aac02e822a8a7b000c4544437869e1532206c00313b90d564d8905311e90c66052848702650a861508a7f084a106c70442b3886e3e6211fc5411f7d08ee00e846084333c2401183f48413338c5f981ad196106fe67281ad19650676277840c832f06fc66f418d86aa06340d681bb19bd06365f781b117a504f62ed822c81df0e1c077413b8a863e82080c56710d502560518101012a000c4d94101812a02641dc8819043212240998131020222443258e0d1882105c20e8df71c4201247ca4095812a02664df801f134102560c690452066192c00f853d0c7e26ac04a85291d4626bc10186971c310256822801f131215fc4d28209135e0c642a0858a803f156407c80fd123223f429e8547032e007c24380950266023431a895105ba34c431489ca803f151c2ac80f9027623f40cb819d01fa2464819801f072e023404c83711d2608ec09e846a813308ec159401f877238e42a3801f1032156407c813b01fa039c48c886d0a7a05bc11f80811d52014404c895105ba026c5984051824a049c028826d079108fe2a3801f123240cc2ac80f90276067407e854b07de166c2ed8e930c6a08fa00fc9190c6a151c2ac8f09003e254409280408a97246431a8547103203342ac80e710da14f404c90330c9615642a3891911fa14f41ad812713ae147452684f9078a0b744a84099937223e44db89430aee02622a3c55901ce2464436853d0e4a276c4e985711396254404c8908803f007c2b2855901f203f42bf81ed033a125c2ad84610faa16b42d286950b6114f629e8919206625ba00fc57f003d14f681989608a73158c1d98b4483eb048445081f4820b0dac082433d8d262f4c0dc8c96837b14e419e81bf037a2ef229ccbd919fe06ec64d439d914621ec44f86291109001e1ce838d100a001c06a837314a5145e20388750e990ad622a82b508a113ae0f48caa88ef398434143ad816a048c3de41ef801a002c0f78110870b1f8c72943418b9a3dfa034c6a10d4601a2176c2ed0db109d62b489f8840f01d47d44205870a16ec0004195875a0d0457f819482c32b7c45440e98a6e013e2b4804f209a0012027c04f02c2297a027c0e908ee013c26c8516809f03a429b89b5077615a40f583a7040a21e483785d50d0e013c142820682cf094456c40e984ea03a482284d90d2e059c2754275852a22a407482750dc913ae275800081d340bc0744537852a22a2290d013165103a648e889912c203a431f82df021a192c64443eb8c7e0faa28bc4eb0689144e18f891a87d718f44ae402b87d600aa287c5ff068512362468904885b01ac0d040f381e6141c21642199d4633ac03a82188a17166c7b445078292053447944f79f323a8c276c075025510fe00e843e89ab15ac26a832309a110fe1ae8157087d13ae26c820284a703fc129449586ba1252252c56114d10d0628a834083df0354252414f83de053a1d7c3a5075d0a960f782a480bb1a8402e42c79bfa334c2568e2e83bb0b1c0ee81de89cf26b41ef89a089bf1d743b78914801300e411080090a8d13760b981ef1df5133e3528876899b378414d8da489930d5c84244bf800233742728d56896f3afc39642538126094c03e411b95e2046c30886010bcd12d62308a3a895f3a7c7b4438b835e0e2a255c6130c2a01a2252c285073a432a236c39308d90cf619e8bdc83bb06640ee44958146417a246c68f11e112163478894890325ac18f895a884f011421343ad868230ea1c7c00f001606a21a0c34103290dbe0388e7100d90d566568c97036a2efa150cc3d14fe1064617427d809a0fca04ec00d1e49025604e8095004d093e25289d8807b1eec01e8c99036a2f12001c24f000641444d8424f800626c439289c9090a24c2077c2890ab5032681780cc81330e4c31480c9054239ec8384003929e000c04c89b110320e6c1aa848c8133000c4d880990902093c2464099800626c404c84808007253c001849501de26c2001c94f126226c481d84ab13620eb424089870d3e0e6c0f583b72102000c1c6827d11b60ecc0f2838f13360b941b744ab9362))) (q (ReplayFast.packedGroup 6 0x14b4291852b107e059c0f986170b4a03f4038836f0afe03e410a813308c2394404640fd8ad60a340b381f3000605fc29586170b4a1a7c07e819b054215fc07c821d026611841bd808d098a415a150c52d019a148c15040fd800605fc29680cd0a4603f4150c64b1ad23374239817b0e6905fe2b583a50d5215ac14682d702fe0a84088807502ce07cc737806d0006007404e90531cfe0adc0b98687212619a43368617068e14bc172c36105a10ade0b382e50a4e3d6400082b704050b9604c905f092a3c8c06689f519ba06b45f6417f82fe0a86067813282ff0b5c00e809d051a000c2b58113052201b40888e6f00a601d4150887b02660ab4817906b0a6210440bf42a187820a84172892d0006414c0b6843685cb15ac146816703e6044c1488687212619a430b8343082209b40bfcd4917da05fc689401d803a005c08842d7800615ac2bf858c85a30764066822f0d250b2e2a88461028a0c4c7f742a781aa1e9c04e428d851a0a862b583a50d510a362b583a5051a131c41a8132851b176c09980d507e609164328002832b065422b8098836f377c3318da4835f06bc0db81b3179909066b3823f9aca197c69540d98132036471b89f4827b3dd409e83f2844f159c52f41dd844e198c0ee422799f2195c67b4201878a02620f6c5d71d7507a61fd809882470a5409140f3835603ca0e2c485114d067e7078df9082e310a0c8c88f029207120c5c455054202620c3d033081905f6010809882cf1144153809882cb046c04c416187be0262083c0c50d8103c6330865d1a5d02664d080991382246449189b7031226e204cc89d0132248c4df804712c626e407889b681b32f2c6618423199d02ee0c680cc80d31a4c1c5833c808301dc133816504ca01040c58069026604c405a80270a1a01240ca858f137d01a60b28041031606441328267066e01dc1228177069201a4013858f115228342868049032a2484113898d07662a74172832c80d309942c788a9141a02d40b0404184ca0594133833700ee05f4749810708ae036434f80690bae0fb41c481670176067c75f8b0d147e0104444416784ca099c083845702fa036403483ed02ca0cdc03b8e9301760994133810708ae05f406c806907da175c1bc8545066e01dc747819f003a168206cc58f066e099c132810708aa03640f68f110b2d0366132833700ee061c06c81e91e22067c00e816683d322a41328267020e05940be833700ee3a4c05d850d141903660c3826704ca041c0b28457066e01dc0be8e9301b221b405d850d141a225a06cc25f066e01dc747819f1d7e03641008a3f112d036658683a301b229f44f3418782ca099c132810708aa140c0be833700ee3a4c001818707b23a4409882cd05960e341cc89b2830f0994099816504ce099408384550a0605f419b80771d2614341ec8003066e01dc748819f003a038c1428131059a0e341cb89b2820f099413381071e3a0a820b3c8a901ba2832083cf1d137e05940b38581020e08fc284410782ce05942c08107048a05dc1a4868b030e0cbc39786db019a16242ae8567111e25e41ac89a0830f0cdc4c74167866e01dc0b2824502ee0d240b3868b0a0a09040c385870ace26420c3c349065e1ccc37f8a9d0b12159c4924107866e01dc0be825f02ca09140bb8349030e3c44747819f02ce00743458241020e237c45781e911dd041e81a83610e36041a120c92111a226340f4c57b144613fa0c3c187133e3e3447c418790da23e20bec26502ca099c19b8077080a182c30482a102ce1604284817d047e0264454417d8a8216042c3829482cf067c0a185090afa26fa0b0c13102c10596742826704ca11540b283370d2e1794000416584ce0994150415f8776059a0a6c5630ede052c28c849308c61b72052c4870149001e0cd8006804b09040128e44824714f44ee40d381a6102a044c1f108f5020632a8d2a80a3026c806404d84f6418c139404787920d7c040901f076e01341e383751c720f248288e811cfe40cc15c8113019a014420880a7090e036c43281310266068c29580fb095e18e407184510052011c133863517aa08243db8bf708ee022c361864d110e348c65082fd1a1901461db83c706ea0f24044805104ca049c1684051876e0f1c1ba901f20aa02240a690511cfe18d4040804d06f20ddc71c83c91d0240cc02881a31e22067c816801d0c72038c095812302ca155a091d02d04ce0a342a185df03d205f44dd4051a0a20edc73f80890c6a033402683c706ea0dcc1e4818d0b0a160c091826700a20b4c168834b05d6415c0af853082470134091414d9d3e3a82091c2090cba11fa028c081076e01341e383750792099c02882d08113033404083b7078e407c82a804d06ea38e41e490511d0239fc819831701f6022409980e31e22048c1338ea905a63d5c0a685650b1a152473184d6829b13ac10486611661048e099831701f6038c02390331e2203342358f1d054e18d41048123122e40b42ab412399aa197c6704089876e0f241e38375203e0c5c026837320a23a04819826b0136048c1a58089205a068c82b4089876e033471c8e7f0c6a32ac044814d127102061db90511d0202040538487026204cc07d81868103020480f83b7009a0f1c1ba837320660fcc1f8902d0346415c1a58e5f05ad020680f83b7009a0f1c1bc83770792) (q (ReplayFast.packedGroup 6 0x3ce00380a3074a15ac00180130d5200440038487019e04a404c905302de0c4c3d3864b079e35cc6a884131abd03be01f80fe803b15f42c540118006004c00383a5090e033c093812900f2026400e80ef019a03cc07a80110c960fac6b940f38a3a26b2008c0ef0006004c003856b01e615f40938129074a1a7c0088e55044a295431582a481eb026478b837d055e09bc1b240f3800e028c079800300260334003856b0b1615241d286890206026c049815a81e7000c00980cd000e15ac2c5857f074a1aa400e8487019e049c04c905300d6068c0a0843701e60df407a827104d23d6419f40f58a8e0b0428d836481e710dc0098007074a00740018487019e04a403c809920a60abc13780f30a8d03be0518006803b000c0098007074a15ac00e40cf808604f2035c06b14963c6c0d0401d8d56162c8788fae800f000c06780070026121c28b856b074a000c0098487000e007406a832301b103560ef81a7019901a607c81af0679007606780070006004c2b583a50d3e160c35586a90c4e18ac030801d0ab6130c35a8ecf094204fc0ec80690199033e00380030026414c2b583a50d3e15f401085290a461aac35480cd0c4e18ac03082a5003a150c034870b02da035408d82af06fa0452010c0030afa0082003c56b074a001c35440bd827e050c05d405d8a3626ba003c0790006004c24380990ad60e9434f8007017a04bc077867b0cfe01742be857f0d56033c14280f5055204ac27b82a7027a177a067c57f0afa121c04c840f09a6046c09d80ce8237012c1538426819f121c2be840f019e15fc2a7905302d6009c08d8f1d09ee2d04145411b83920d5c1298520819f026400a80cf1d460abc136811a825f15ac1d2862d0d5503be2b580030026121c1d2854b000e01742be811121260c3c07780d88223026430b8407023503be67580bb83b602ea05ec54900bb001c00180218ad6162a003c003002615ac1d2869f0b061aac313862b0c5a018400e84c30d6a001c3438155050a0c34157812500b900764168461017a04aa003c56b074a004c00186ab0c4e018431690f90b06121c04c869f0c96001c1be8287051203bc07a84c30d6a3b3c0958f4f043a044400e8075094214a40668021011b06fc5fa40218cb634a45f284171a4d001e2b583a50026000c355862700c218b431590f90b0601e4243869f000e0a940108125105a023435a854316be01f412c8154804315ac1d2801300061aac31380610c56160c34f82af02560c3418082e70ab5001e04c8007055e13dc1368020800f189c0308125105a001c10d855b09861ad476740078c4e0184067882d0ab6130c35a853109421a1c00b83510782001a03cc0030026121c829856b074a21ec1e48e7f0c5a0df4207810300f2035441682ad06be39fc1da837f06f60be448c8099019a04bc2c5857d03460634187816b0277005c75185de825f0be434f85830ab6130c35a8b09062a1a1a03cc3a50026000c17c83c91cfe0df408183b510f618ac023864b1232121c82982af02560c3400e809d06be09b412f80cd02d626a40c6858300f2148c180909311ce0cea03cc69709ee14c43068078820704a476640138026028c1d280030026026c0ab8f09012604ec829856b0206060c0c3812f02fe053c0d1815d045e1aac74b85f9036d060e3258d690cb634aa081c01304e2040c142864b07a1040e0098265014e024c135800304e2055c7848f99033604ec82983a50d3e0ac4157862b075a0394081836100220ccc56d413b8006055c7848013008e0be41e48e7f0c96163c09d867b04e20df41da852b075e1a5c7cc82650c19055e00181570b1d05fe1e8826f04d21e9c1d682d482af000c009856b0d3e05fc2be852702ae0f44325809b0126066c09782a5093a425a097c08d069604ba0abc0030afa004c2b583a50d3e07cc13786170136024c2d282a502ad05fe053853082af02341f041459316112c137809b01260abc3f18289054a130c29840ff82de2c240778e5281fb0d544d289af123a14e44b940f9837a18c40d881b5178d004e1468013032a03e407e8959026103f6009856b1e0e000a07cc28d0026113c06cc5df0131004e009813080bb18145414013851a000c2b58113074a0a4434f80f90572011c07d80ff033603f402e8013085e009c0a2814f20fe14bc0998697013220fc06c816703e6185c2f185a70b4a17fc21f868708c21ab40cf855b04060ab40a18dcd17aa0b8c39587291d5a193411b824b1b0d051600980f901fe03ec0018047030e0a34013814f028a0d8411782d10346149c27c822b0131051607c80ff01f6009c02e80fd03360e94142856b0d3e20141668145054a1184298855b093e12ac50f414581f20a141d2862b0c35004e02e80fd01f203fc0cd80fb050a061c00190530ad60e9434f814502de07bc408802700262c242ad84610c3a08b416582b0828b017407e80f901fe03ec146800320a615ac34f907f0a5e055c099883f01aa059c26e81f30fa2185a02ec0fd01f203fc0cd8003074a011c14281870ad615242be86ab0d5204cc04682ad029e017415f82cd02fe05140c181d504e5060e108827282ff068c0e8827280bb0e941bd82e900b903f607c8003008e061c146856b074a14b4291852b0306059c0f986170bf2254c0d186a901ca132c17240f9851a000c2b5869f02fe) (ReplayFast.packedGroup 6 0x3d1a03cc0af1b75000e00183590b9e173403c89b4800710342e980031a2605ac30a816104e217442e685cf0afa16bc0b4818d025e11a43148185033a04dc022819f1296035c0b781730a52072453a419f800e07f4116419d9306001c49b4137826e0bf40808bca82d3000c30a82710b3605a2040c0811ad1063e1c08379078e1562001c61504e2000c0ce818f02d506767e5859b000e096c2338ea0800705ac30a81610ba217342e7819d0c52067c001800710f616bc49e419f82d618540c7c5d10b9e067c2d7818e833f1854244419d84e217442e68615020505ae2e685cf02d6066e7d6800282d705ac4da418d9c16040461f418597620404633418397da04046ab416b8c2a007c1af8353019a068c0b58533049e1c7c2448d0282d70d7c00f83530346033430a82710ba217345a080470b361674323810308ea05ac3308cf8830336240808c0282d33c2c0984111935e276c2b48e751f3e21fc43d82f90792085c2ea84790c6616b47a782450b1e04a4088407380e609ca0b1c52f12b2113a0afc27f0c7e083a09bccc905fa383a055c0ab127104be7078c43020237e208bcdff1bde0454616410397e6353c07ac1011ab9037e689831b0076309a06ec11b17d9021e0438bec819f2fbc0818bea813f2fc404f8bee8173355c6a480ff1ac902be60a81011b5902b608a80fd181d027e0978be8812f02a42454009801200de2978036801300241e4835f0011021e6b2813b1a9100260048163010e0d5c1289099062217ec2fc8f8a810f0a54294808680130a54296800909ce2692004c097015e00242c185850a5226bc067852d013e073c08983d30f8e2acc63b8cd9022e316406e88e10172156c0ce866f01bd00260e780af19ba19f40898529135e033c296809f012e075c0e98ea30f8e03740568d5701ea34f46558d49026e03fc0048d6504de344a057c0af039e14a484f808702be3c9c264403d807a269a0a8c16118b102be057815102c70b7c4b04151815e0f6c058c2df05c224d2057c037205e0efc2929045010f1a5c1018000807b05844d14037a05e26c200ac169168213640b481811f96060c2fe8d0f04423a847eb800b00a6058c5728037181e27bc60c8bb917ae00ec2e58015178a00f425481370a3e1e043bf8e770dbe064c37183e91eb6054405780b11ec6061423282f305f607ec1d586f2802b17f430b80370bfa3a840058ae5181e172c78e8c051fae2f5c4f989f1002a16742e78c1d094e021c230818d183e066c7a181ab03fe2aa20c6c4a7065617d433381c70f561e8c33a408798320e0c5d7829f129100de2fe8ea100162b9478e8fd709b23f2c09e8db119e22c3c642818d036a39942ce85cf1b6a00dc65d819b18c608cc3828086833713f428085fd1d42005c00a8461052e0d74066418d805e36c46788d8f1b6e171419585f500ca1c3c3898ead0f0a08d40e3869105e236d43328f2e82c705a40c1818117ca17f4750800b002a3f5c68787cd027a00bc25184d91b6233c42e281b5019a147c0b187811d5a08cc73e8a1d18c506060c085d102d217f430b418383c205a20c0cc13027a36aa0b4c1831a52045407e8c0f0ba23f945d7818d1d6a060481e843b0c2e05a460f837109b6001c24885b1138e241406288a6831b34a408a81831a1e306408a80fd181e3f945d785d1216a306c2f78e650c2e307c2ff84db180a08cc03387030c9a3a24201824a8307304c08a8db882170434085807111f905fe032832b0e8905b67cc883f026105ae34b81ab13b60576044800082b72f9c69f81b519ad02662df8b2305dd00860b0809900421d5a0abc363141505562b2833081171044045414f88220f9a0a2c41107c905062088400827f10441ff40998852026209ec421013104ee2118098825f107c04c411b883a026208ac41b0131040e20c80988203105c04c40ff882a026207ec413013103d61fe809881e7109404c40ef8c4e0e7202fc05f0a0d033e08980e8803f007c20640858202297a03cc227162100ce35580330d4d01764d7907713b500fe1028748804b021404c40218abe137a009c591043100461568632800f000c2b58013090e001c0088f990afa162c0018013090e001c008840b0b36169c7cc8129131615ac1d2869f09de148c35482891ca61a1a008c00701460e942b58013000600443548583000e04a4829869f0042132c077402180060044012852301ca0334010807901f9009634f83a50ad6000c00980070252004435486ab0c5600fc0128349047100962c184870a620a940948145004a040c143809b0126009a01fc69f074a15ac0018013000e04a400885830d521aac31581450c5a049c01f8285055e098434d82d4807f192c1814025804a0262010c56b074a004c00180110d5618ac3548583090e001c094898b024e01e404c869f1e2e086c1be83bd039e0abc081826f1ca60084291822f004900860358723096900460098007024e04a40018011004200fc2bf8f17077a0cd201fc0070126004c003801101e60084367803f025201740ae838480bb000c00983a5000e004407980a3019a121c06780210d9e049c03c809920a62b0424c84d501ea0a14325805d04e209941b282130a3625aa02ec64b00ba3d64134834301f3084c24040f58006004c00383a5014604a424380cf019a008403c8099055e09bc02ec05d06c9)))) (q (q (ReplayFast.packedGroup 6 0x5a62bf812282cb121c091415b8b1e048a0a6c58d0245051e2c58122828b161c09141378b0a048a097c569024504b62b3812280cf183c033811b027636a2090c4f5000e0dc208cc2b3040e04c2085ca910e8600c2084d059024503d6229816481d3180c037cea100de13b2056ce8502cd01e603c80e9015a36a2074c079015a04f460840af849209da044c09b015d013e0128120803b007414a404b84e609e40259082803b044c00e804f0199007601280890a4e15a400e408987920a64436801113b640d40a3901b073203a40d581a302261a5c000808901ea02d40848075007d03d6636811919a903a61a489db0a2a0f1c1d481c31265034603f815b0366065a008c1130a6e39ac837882d10da044c1cc83c7076e04341da83c914de15bc35490810baa013c07a8113009e21b41cc83c7076e0ed4008856f0d52420416c8e6b0856163c2be800503462a8c34b812d1d4600fa008d06f0ade0e6435485d5022621b414a862b203640d40749051002203441e48e7f14de0ed4085882d01ea10ac824858f0afa00140d1812d8d2e00fc2198431146103d6325811303d6132c1938f4f11ce1ad42c1857d000a2b7c13883d70112077206fc3570006035e065850f0c2d032e0018e64816f028c24540af809204ca041c697015d00d628c85610296124c2b981e302f60ecc2268b4502ea215437c86fb0d1a1b6c3b780830d7a07dc25881c109d205342e380350202051435c8676815f0714000409189823fc2033cc0f182203fc60b40118bb2004201dc03b08923d1a02fc0030c2d00ee2d180a71a9e35dc07f8d5c806300bc04540038062174430a80031e3a09a400dc1831a91000e2e980311a26000c2e885cd0b9e18542cd801b1bc237d47148d9b00763f4c381864d00ce102c7858c8f1cbe017a033c0030062173400d8de10b9e38a42e98d130ba237d401d8fd30e0619346cd86151c16019c44380910f6602da00dce5f01ae174c0188d13000617442e786150b3616e4057840b1e162d047eb80df09b2006c06580f500be322c648869d18dd03d66ca8d9f18123674676813d1b321e1c6d085ed064a1ea202fc05f1882378c770813d1c561e1c70e40cb9b2e37dc02f8c8c80371c3c756823501961c3c756823501ea37946ca8c211bc6322c67e813d0c320b1400d8ddd0f0e379a07ac2f71ad502be2e98d13000617442e685cf01ea1c3c75680af1b5503d600185d10c2a02466d28dab1b2236e407e80670e7e3cb46e1809119e60c746e684fb0d31035e2dc85cf0b9a174400180310ba6344c14d80d70e0619342cd861504e6102c72f82bd0caa38344438d9c81af02bc11880cb9696376205bc2b91dea389a057c03b065213347e98dcb053638a2032c469053a00d406540539c5a385c07e8e04807336c46df80fd1b9d00c600183c90c2a173c2e681371369009e6e08db301fa374200ac3c91369000e01c8015004e0aec00140278b9a009c1338d1e8007173c2e680271afe02bc2dc86150b9e17342e982710006009c7eb81691682136413380150072014c07a803100ca0fa43a0864d03ce17d40b540658c2a173c2e685d304e2099c00a80d7000602bc01c802716823f5c0b4859b1d42014c562859d094612b40328a9b1a12327c0ea80b7155214d41848b5f10523df2032c0af095a128c30a85cf0b9a174c1388003004e3f5c0b48b4109b2099c00a80d70072166c750805301ea1744032812d1b1632e43c3812f03aa02dc6c0834f06562552032c7030c9a01940b5cd810f0e35c2096c4a30062166c750801709b216742dc8ef7046a0bc4339812d1b0214043c384fd17120b1c6348829052d04b62fa817e81eb2f7c6278c470f0e36042fa866702fd014e2cf85b9027a2ffc6058bdf189e00ec25383e90e82193402f81cb00ca313418e8e5d1b0100e605780d700063f2c30a8039027a31ec06b800301ea3f2c00a826718e6195402940f59f96173463e4053800618547eb8039015e035c7e580150ba61e1c0978ef5190631c464a829b049900e605780d700063f2c00a826704e2174c2e686150b362edc5da8bbb0da21c0c3268ea100a61ecc0978038815f000c00a85d10b9a16746a7865521c23542001c5cd0ba2000c6a780278cc20052001c615000604041338d1b0c2a000c08080150ba603d40578d5f004e1c3485640f58b9a185407a8002804f1b44688400384e22fac30a80fd000604b4138826717c5000e3a087030006035c00a82710ba6173430a859d0b7205a40b5803b06521b4411a8fc707d21eb462382f11766128c0ea80b702de2b7402288290a6214d42b480270b060c120b5c27117c104b600a80670c9a221c3d982b90073005413885cd1dea19846264003802a099c13885d30b9a173c30a812d0072000c0c08c39181a313c17f8ed90e06193444387b305723bd4628412d97922f0c5e08bcf00ce00ec17f87030c9a221c3d982b91dea2f42001c12d095a035c00a82710ba6173430a8bfd186a0bf414d80030bd504b62568039002a099c13885d30b7205a41f487410e8e193435d812d17f6019c44387b305723bd460041698c2a035c001c0030915035e00a85cd0cc2359a00acd2b01ae09c42e98615002a34b209bcfad0336123a097cfcb04ce3d1c16a40d781ae173477a8d330ca634c206bc1230b0a193c13380af136a1a0481c40af8c2a) (q (ReplayFast.packedGroup 6 0xd6a01dc00b026205bc0d390830486142c0e94031806200e60058d2a8063002c0988133007205cc01b81130076011403d865f1a2600c402b805b1a0a10d4680403b806e033401c81730086002c09881130cbe00ec68980811aca00c4133820700b2016c68d4043801604c40898d13010200c4103805b199100c601782ff0e0a00c201ec00b03a500ee0dc8d3c8073002c6b3403381123e52013c18102ea0c8200bc4430f8d003e00581a91b8900360ad800b807a05ac00b81650016049c0068f1d087201bc27b80d30b46178c2cd81210306125c1e683f300ce0f3c6ea8c6b1c06324c6d180651c6100360058165001a3e5c02190f107e6397c007400d8016049c01e816b02ca00340198039001e009c13883c90076067408a403b82ca00f4007800b04e20f242ac80930136017c2d28185030201840d7816b0076068411d806a8077032c6c0805f0b36035c101403982ca048402f83030067003400580d90075003607880e90019002e029800b001b198408b400b802e04ac0068165007a014c0058039008e017c2d282e7030a05ac030816d007a0594029800b002e04ac01c8047001a017c0198499097a04840c080cd030608244da8071203e0692023c04700f1003600b812b0072002c00680f4807300f400b816500de13dc2d585a505ce0232006c00b013e00f2005c0530ada014c00b812b02ca0fcc006800b05ce42342d2805f001f03fc07c400b802e05941f9800b014209f401e808d013a035405d800f012a0d5c01c400f82ca09f401e801707e6002c050809d001e023405d816b038a068204ec16b030a12e40b6405382ca3d1c06780170256059404e82cf04ee3abc02985d90205027606780170256059477a810300a63abc1f986050016028c04e405382ca08040338124807b059407e8f47007a04840b2805f01f900f607e816501e60fbc08780530236375c6d88dbf020230640938271190e0f2401e411b80a6045e3298d3280a7198432d8d7c807b11f401e4027804e198432d8052821f03f400b84391f9604aa07ec0fd021e045c06780f99cd203e46e94117821e03f40b280f307de045c734811b024b19846258e010202385208dc16501e60fbc08780f10075045e07e8d2e821f03cc081830281fb059407983ef00ce189c09080fd02073dfc003808e80cf059407f865d0076033c331806681ff03e433186571bad03f633186571bae3ad46d9813b01fe306c2058dc081f3194c330865d1ba903ce0018e5f060503a60b28f4681b3048474b40cf802e059407440a382d209dc13d825d1d2501be00b816500dd027e00b8165030613dc0be408d831a05ac24b816c806704dc090859b0b4e00cc25d819a80d316fc03440478cb6011a00bc165002e06140678129031a02345a080d8811b005c0c280cf025205940464017819e04a40b28017026e036403e808d813e046c09d80f31a9501f62fe805e802f059400b8829021e169402f8302808f028c08b80fd02ad005e00b81bf033e15542a980cf025204940b28047092e0c1424d805f0b3617f42fc85ff01b2040c0ba84f10066033403e89b52076054c0b786530119011e00b81bf033e033c09481651682036402380f903b6077207cc017008e059409280f903bd011e0b281250792011c80f84450902099c10940f980be3d1c06f85ff05aa03e20efc165019e04a400b8b4101b206fc0cf85550aa614c426181dd8d4e26d200bc1bf033e15542a980cf025205940ee80cd028e05f420484ef080e3a8c2d3801709421314078820883b715542a981da83bb06fc0cf814703ba19ac35389b51cc2011c1e7828e83bb05d40c080cf0252059425080171d4605f20dfc1bf0242059402f41bf82ca04840678129037e101c0be41bf82ca051c0cf85550aa6033c09481bf02f9076e25d8e34833f05b4030862702da0ddc1bf83c7022b1aac4da40cf82ca3d447fc8eaf00921e442ce816b1052033c0c284b9022a05b60c7855a822b07ac1bb838702da2cb2067c165033e04a4067812902ca3f940cf8bf11ade04546ad419f9ff206bc1f1416d85622cd20a1c15b030205fc0cf81df03ba39fc1da869701ca001c0a181db019a011c0b681e303e2078466d81e91f65078e161896b125e25344c289990df207941d841dd833e276c0ee89d283c3067c0ad818102fe050c0ef81db1a0d077e0cf89af135607760ad819f02fe05b40f48d5683b7407c0d1414382d2056c0a6816b0a6101ae0e7855b09e2050c0358247085906a66dc80ff1b5504f65a080868237027c6b7813d1a99033e06780f3023635620abc1011891028e7098117027a30da04bc1570146025a0abc17502b50556083875b0ec61bdc37a8156817b075c05a813080730e3c0d483f1017a0552013c0270ca600e2091ce7902450446088812282c7058c091415582aa048a035c06b024502960528122808f011c09141d9a0d6048a009c0130245075e18c812283ab09d409141d3856a048a0e5c39f024507263698122838f10ac09140db81b6048a011c023024507162238122838740d409141c185f2048a0dfcb5f024506f683f8122836f21ec09141b19efa048a0d7d02d0245069e8298122833f3c24091419d843e048a0cbceeb024506362be8122830b160c09141838a46048a0c0c52d024505fe295812282eb14a409141738a4e048a0b5c5650245) (ReplayFast.packedGroup 6 0x2712007c0030c6a00540098349004a133c070800f11ca005c25180ab0292250403c839b1dbe02c200bceb502a2252200ac003099e18d4070817302fe005400d88e5129a25242b1849303ee1bbc3b880168037000c313863502e605fc00a84cf01c2006c482801f0006240c2af8493099e189c238875b0ec61d8439088ff0ae20d9c031836d0e6d007e22d88fe80370b840bf81730ac60e4c44683d50546095423686c70d9a1bac37886ef005e0dac14080550dee1d843b883cb08e2172c29d8017029e27543a0873d01ed005e28a81ab029612cc338808508dd00564a288fb138e27141c980770ce207044d240138006133c28a80250026251447d82e107260aac0fa89c5029203944bd4013804a145400788e50ac60644055814b0042198c03c400f8006031c070862905c2319427a903d009e1b5c36d875d111a0f2c1ee81611206060c203804c801b01bc4e3400b800600aa003c10d0007006c007800b01b6000c005807f0262256400b400380060034005807f026604c405a8007001e004c0c5819500ea29f409c80ae8027002c03f8133000e0184007817302ce04641e84003801601fc0998007001e000c009817300c202b2009c00b0266003c0c581950a1a3a142eb80128007003400180cd0046099c068400d801601fc0998131016a007c007800300da00340b981a304a201fc003800b02660034030800f02e604c405a801f00da06640148119002a059a014c01f0006068c1dd85bf05a6399c1ba810900b1001e0058007026604c40148d6317da00c40da81bb19ba0664655402980160904011c00f086a005a00fc01f00a604b44da4017802e006e003803c802f006c0078003001601fc016802302fe04cc00b802902ce01840234029801e05cc133826d001601fc09981311a3a17dc11180710182039c02d800f0006044c18d808b00521b14361831d0c9a3a240d28887028204fc09a85710326117c14180b30ed6120c31d82bc802f005c0194023802e002c66e802d001601fc0c5801b001e00e4011816b074204ca011c00f0006002c0cb8023034500e60058041063a0ce401c826d063500e60058113005236644868da08053016c0078113005100ce0058cdc805b000c06680170016337403f800b026204cc0cc85a8802f002c00b8031036634f2014d0071e59005e03f800b002e00a418d802d009201fc007817302fe003c001800b19560c2c01d4017802e00c600180cc802f002c0da8d6300fe002c09981ad0036002c65580c1001e05fc0b9805b0226022c3628ead1cee000c0058045002e00c40b781710c4e29f41b48005026a2ae46a48d1309c613842e5810b0442053c2af819308ba3f8200bc00f00160bc4187830b1a2610f411a85cb0b92388c2208df8801f001c007800b010e005c00586e10261005e00b805f02423d1c00583950071006e0058d56802f002c02b400f801e002c028400f801600ca003c00d014e001c021800b0036005c02581ed001d006e005801a800f000c003800b04e23d1c6d2865b1bc50126136818a802b01241a040078016050c1a48015019a01ac1a4812d000e019c0538065010a01cc029834907922474040808880e7002c0ea815905b201cc098406580d60d24003812d019a0f240068065135a26bc029891d006a0bd447a40538016014a035c00b00d601f2040c8f5135a2504040839314da039c5674089928226240bc88f5135a02fc54e408191ea26b44a0834d0dd61bdc54e81770e9e258416e815e80fb0d2400a407785b6129202bc04d00a302247ba8240809b01a405c403780022332013c69702b9006e3318d64802f371432b8dc880070034000c181006e005c000800b02663fe400d40018006000400b803700ee009a001c077006e000c00081d1002e060402884f30099014601b80170035009e5c380568003060401b8017004e000c02880cb00fa037c0ba800080a3002c028801a804f009c01b8068804f00dc0138017839e005a03cc0c50dce299200bc0a9016e40bc04b89af02b6060401b8017011a01e4040408d8566056a040c15b006e02e2000d02f000226ba03dc513125d01e606584be8037006c03e8086804f009c02b4077806e122a037c68f132501ae09681d8800b044400240698016122a033c5310019019601885308097002c0a14049800e3d5c2fc805f0092048c01840498bf2017c096800b0046002c02480071eae012c2fc827100be1914325862300ca226c743406580ce019434283a704ae06c2033c00b0111019600181b7000e002c1fb8a9906c2192407d8a8c809317e40038f57009609c402f812d0016075c05e81bd0262058c32280490f3e038a025c5f900be04b40058023000e3d5c09185f900be029406680071eae04b40058031032e019413785d304c6090c025806880cb002c032864b0f1209ca032c5f9014e017a030ca7d02fe1e4202cc0e3166a39c2023c04702e600c4508859b047a27f413b834f00ee068c0c38e92808f002c29884f91ff2059a004c17b10f9000604180010012011a013c03702ea009c09e40579aae03746b240478b323352021c0470085014e0b4814c80a3002c04483f4808f002c11f40438016371c3318e1e801f3e040074031814e00c401ec00b17d900c601b80cd02e605fc005803100a200ec01e826d0b5100f6018800b026200f40b9800b040e))) (q (ReplayFast.packedGroup 5 0x2600480150022005a00ac91d0013002400e80050a2a007c01c857503d604bc26c89b5006e0ecc34f8879009e1bf435f8015007e030400c800d0062116431e8482803f03240bd804f0e62008200ec9ab0022274a00dc627003d001e31e80431c7a006a002c005004e001c00b801d0522272c3148022803b001c499872512a1005e4368932800f001c4a8802d13a6007448483b3002d007600e8e810752015a003c20b005e0ae4003804b005a31d2017d05112dd00b6017802d12a20e5c164899c805b00b4017803d12a20e5c7d89051122500f6017802d007a251c8288968807b196c02080390af21bf435f803ba096272a013c9b5000b04b40028027135d00ae0098627135601344d280530ec626b437a81f6805326ac4d282551281005632d8014804f00ac014817300d1003e495892712160954471400b805e0e4c01d8017020a0112002c1b70c4e2464096800b00d200140b98028800b273c002892f00aa271a005d02f019a004448c81b7025a009c00790510016001c1e7864b1921007e01e902b00a5005e00b801e801f003c00f4057823e007a02ac155003d007600e801e8023004400f4053820e007a028c2ed003d013e1e1801e809b0c1c00f404b81da007a024c189003d002600481c8808f08a400f4045823a007a021c511003d010653d801e807f286400f40038006002446c403d8be6007a01dc0c3003d00e6075801e8067031400f40318012156a017c2e1003d00b616f801e805700240a640298012051a013c0090289009647f896711f5008e001863501c2133c62e4021803e00744af81c2803f0024001801f038e22aa00fc023003e0ed473f8020803f00940b9801e804b002401080690395008e00188988043000c455401f8006020a00dc3b3052500160028904802704b40e6400d8cd60242000c001038900260098021031a00244e78003031a14fc004805d0c4e00144538169068a12340068155125d0026001801b002605a4817818d0012068c1da8e7f11550026001801b002603240b480090006004c00f863d19ca192c72f905101de023c671401f8006229200dc18d02d2006c0c2831f004a008c1a28697003e00fc03d899507f208340374025804a004c817818d02d20d4c0d140258792004a00dc01b003e008e009802187920d4c009401f802640bc0c68169004d006e009902f031a05a400d81a319b9006e0018013205e06340b48cdd096e2b7c0018013205e06340b484b70d9e24fc0e180990cf9005e17081f8802b412c4d240138006226400989ab03122692009c1691239003e00184cf0c6a0054012800f128a23ec170839303ea05240a5897b01ca) (q (ReplayFast.packedGroup 3 0x189c48c8009000e238c0059051124e244c2b1803300a1002e0008003123200240078007800a000406480390012000c02786fd0d7e06dc31380070c7a01240378025001624fc4a2400380122424000800d0772272c4e9803304aa254482883cf0c96000c62f400d9266274c01c80050002032402786fd0d7e18f42ba803a800326d44d5800100220052000c00112e6048c31389ab123a005402a89a4800300240968001119a0054009800d072600ac4a0400d802a00344d54015801223d2009c0e5135625cc008c391001b00a4009801b1349002600284d9025e07ac004886d031e26d443c906f210239ac006882d0061) (ReplayFast.packedGroup 1 0x50012000406480031232001c49588ff089a00d437c89cd0db603944bf80471385001e0008003036e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22334 : (runProg 6 (evenMask 217) (s22334,get4 s22334 0) p22334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h63 h64 h80 h84 h88 h102 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u56 Z3266 56) 63) 64)
  have u48 := (R u64 (R u63 (R u56 Z3272 56) 63) 64)
  have u32 := (R u64 (R u63 (R u56 Z3273 56) 63) 64)
  have good : Claims4 f s22334 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4219 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z718 u80 80),Z6008,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1789,Z6802,Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z7754,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z146,(R Z4802 u32 32),Z146,Z146⟩,⟨(R u29 Z1050 29),Z6244,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1999 u40 40),(R (R Z7080 u16 16) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R Z2993 u124 124)⟩,⟨⟨Z334,Z5172,Z334,Z334⟩,⟨Z1330,Z6436,Z1330,Z1330⟩,⟨Z2232,(R Z7362 u40 40),Z2232,Z2232⟩,Z3467⟩,⟨⟨Z528,Z5632,Z528,Z528⟩,⟨(R u93 Z1492 93),(R Z6620 u40 40),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4431,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z6056 u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R Z6831 u40 40),Z1833,Z1833⟩,⟨(R u113 Z2719 113),(R Z7804 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z183 84),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1116,Z6288,Z1116,Z1116⟩,⟨Z2133,(R (R Z7189 u16 16) u80 80),Z2133,Z2133⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z5272 u48 48),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1368,(R Z6476 u88 88),Z1368,Z1368⟩,⟨(R Z2266 u60 60),(R (R Z7419 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3534⟩,⟨⟨Z560,(R (R (R Z5714 u32 32) u60 60) u124 124),Z560,Z560⟩,⟨(R u93 Z1533 93),Z6668,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R Z7610 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4555 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z6104,Z926,Z926⟩,⟨Z1858,(R Z6859 u40 40),Z1858,Z1858⟩,(R u56 Z2797 56)⟩,⟨⟨Z247,(R (R Z4976 u60 60) u124 124),Z247,Z247⟩,⟨Z1160,(R (R Z6326 u16 16) u80 80),Z1160,Z1160⟩,⟨Z2172,Z7248,Z2172,Z2172⟩,Z3337⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5461 u32 32) u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,Z6534,Z1409,Z1409⟩,⟨(R u109 Z2314 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3632⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5786 u60 60) u62 62) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1604 u127 127),Z6750,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2526 49),(R Z7656 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4682 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1018 84),Z6178,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z6944 u16 16) u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R u64 (R u56 Z2855 56) 64)⟩,⟨⟨(R Z297 u102 102),(R Z5068 u48 48),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u56 Z1217 56),Z6384,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2204,(R (R Z7301 u16 16) u80 80),Z2204,Z2204⟩,Z3417⟩,⟨⟨Z497,(R (R (R Z5539 u32 32) u60 60) u124 124),Z497,Z497⟩,⟨(R Z1462 u124 124),Z6576,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2336 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3675⟩,⟨⟨Z618,(R (R Z5894 u16 16) u80 80),Z618,Z618⟩,⟨Z1729,(R (R Z6779 u16 16) u80 80),Z1729,Z1729⟩,⟨Z2574,(R Z7707 u40 40),Z2574,Z2574⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4243 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z722,Z6024,Z722,Z722⟩,⟨(R Z1813 u103 103),(R Z6810 u40 40),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),(R Z7770 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z163,(R Z4811 u62 62),Z163,Z163⟩,⟨(R u93 Z1077 93),Z6254,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z7114 u88 88),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z348 u103 103),(R (R (R Z5190 u60 60) u62 62) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1345,(R Z6450 u88 88),Z1345,Z1345⟩,⟨Z2236,Z7378,Z2236,Z2236⟩,Z3495⟩,⟨⟨Z539,(R (R (R Z5660 u32 32) u60 60) u124 124),Z539,Z539⟩,⟨(R u93 Z1497 93),Z6636,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2483 u80 80),Z7536,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3737⟩⟩,⟨⟨⟨Z35,(R Z4472 u32 32),Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z6066,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1844 u40 40),Z6841,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u56 Z2750 56),(R Z7809 u40 40),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z4895 u48 48) u60 60) u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1128,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1128,Z1128⟩,⟨Z2151,(R (R Z7193 u16 16) u80 80),Z2151,Z2151⟩,(R Z3207 u128 128)⟩,⟨⟨Z392,(R Z5286 u103 103),Z392,Z392⟩,⟨Z1377,(R Z6486 u88 88),Z1377,Z1377⟩,⟨Z2275,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2275,Z2275⟩,Z3545⟩,⟨⟨Z564,(R (R (R Z5727 u32 32) u48 48) u103 103),Z564,Z564⟩,⟨Z1553,Z6694,Z1553,Z1553⟩,⟨(R u113 Z2513 113),(R Z7643 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4591 u102 102) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z958 u20 20),Z6118,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1863,Z6865,Z1863,Z1863⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z267,(R (R Z4999 u60 60) u124 124),Z267,Z267⟩,⟨Z1172,(R (R Z6341 u16 16) u80 80),Z1172,Z1172⟩,⟨Z2177,(R Z7257 u40 40),Z2177,Z2177⟩,Z3357⟩,⟨⟨Z471,(R (R Z5491 u60 60) u124 124),Z471,Z471⟩,⟨Z1413,Z6544,Z1413,Z1413⟩,⟨(R u109 Z2318 109),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3642⟩,⟨⟨Z594,(R (R (R (R Z5808 u48 48) u60 60) u102 102) u124 124),Z594,Z594⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6755,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2531 49),(R (R Z7663 u40 40) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4699 u48 48) u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),Z6194,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1943,Z7017,Z1943,Z1943⟩,(R u113 Z2921 113)⟩,⟨⟨Z308,(R Z5116 u32 32),Z308,Z308⟩,⟨(R u93 Z1286 93),(R Z6404 u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,(R Z7320 u88 88),Z2211,Z2211⟩,Z3434⟩,⟨⟨Z503,(R (R (R Z5563 u60 60) u103 103) u124 124),Z503,Z503⟩,⟨(R u29 Z1473 29),Z6586,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3684⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5972 u16 16) u80 80),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1737,(R (R Z6783 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u49 Z2578 49),(R Z7733 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4112 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4340 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),Z6038,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1818,(R Z6820 u88 88),Z1818,Z1818⟩,⟨(R (R Z2652 u20 20) u60 60),Z7776,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z167 u20 20),Z4820,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1095,(R Z6262 u40 40),Z1095,Z1095⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z7148 u40 40),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z352 u103 103),(R Z5230 u48 48),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1350,(R Z6458 u88 88),Z1350,Z1350⟩,⟨Z2240,(R (R Z7402 u16 16) u80 80),Z2240,Z2240⟩,Z3501⟩,⟨⟨Z545,(R Z5670 u62 62),Z545,Z545⟩,⟨(R u29 Z1506 29),Z6644,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z7570 u40 40) u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4502 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z905 u20 20),Z6078,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1850,Z6849,Z1850,Z1850⟩,⟨(R Z2782 u120 120),Z7833,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4918 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1143 u88 88),(R (R Z6310 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2158,(R (R Z7197 u16 16) u80 80),Z2158,Z2158⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z5304 u48 48) u60 60) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1385,Z6498,Z1385,Z1385⟩,⟨(R Z2292 u124 124),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3575⟩,⟨⟨Z569,(R (R (R (R Z5744 u32 32) u48 48) u60 60) u124 124),Z569,Z569⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6723 u40 40),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2517 113),(R Z7647 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3857⟩⟩,⟨⟨⟨Z87,(R (R Z4614 u62 62) u102 102),Z87,Z87⟩,⟨(R u84 Z967 84),Z6132,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1867,Z6878,Z1867,Z1867⟩,(R u56 Z2841 56)⟩,⟨⟨Z281,(R Z5016 u48 48),Z281,Z281⟩,⟨(R Z1195 u88 88),(R Z6354 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2183,Z7272,Z2183,Z2183⟩,Z3375⟩,⟨⟨Z481,(R (R (R Z5506 u60 60) u62 62) u124 124),Z481,Z481⟩,⟨Z1442,Z6556,Z1442,Z1442⟩,⟨(R u109 Z2322 109),(R (R Z7449 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3649⟩,⟨⟨Z601,(R (R (R (R Z5829 u48 48) u60 60) u103 103) u124 124),Z601,Z601⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6760,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7669 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4724 u60 60) u62 62) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1035 84),(R Z6204 u40 40),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1948 u40 40),Z7064,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2946⟩,⟨⟨Z320,(R (R Z5135 u60 60) u124 124),Z320,Z320⟩,⟨Z1307,Z6414,Z1307,Z1307⟩,⟨Z2219,(R Z7333 u88 88),Z2219,Z2219⟩,Z3455⟩,⟨⟨Z509,(R Z5601 u32 32),Z509,Z509⟩,⟨(R u93 Z1484 93),Z6594,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),(R (R Z7469 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3710⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5982 u88 88),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1760 u102 102),(R (R Z6787 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2588 49),(R Z7741 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z771 u80 80),Z6046,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1826,(R Z6824 u88 88),Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z7792,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 Z177 84),(R (R (R Z4856 u32 32) u60 60) u124 124),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1107,Z6270,Z1107,Z1107⟩,⟨(R u109 Z2116 109),(R Z7176 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3049 u124 124)⟩,⟨⟨Z359,(R Z5253 u48 48),Z359,Z359⟩,⟨Z1356,(R Z6466 u88 88),Z1356,Z1356⟩,⟨Z2246,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2246,Z2246⟩,Z3527⟩,⟨⟨Z555,(R (R Z5695 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1529 93),Z6658,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),(R Z7605 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4532 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z920 84),Z6092,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1854,Z6853,Z1854,Z1854⟩,(R (R Z2786 u102 102) u120 120)⟩,⟨⟨(R u65 Z227 65),(R Z4957 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R (R (R Z6317 u16 16) u40 40) u80 80),Z1148,Z1148⟩,⟨Z2164,Z7210,Z2164,Z2164⟩,Z3326⟩,⟨⟨Z429,(R (R Z5440 u60 60) u124 124),Z429,Z429⟩,⟨Z1396,Z6512,Z1396,Z1396⟩,⟨(R u45 Z2299 45),(R (R Z7434 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3594⟩,⟨⟨Z579,(R (R (R Z5765 u60 60) u103 103) u124 124),Z579,Z579⟩,⟨(R u93 Z1582 93),(R Z6736 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,(R (R Z7652 u40 40) u88 88),Z2522,Z2522⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z972 84),Z6146,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1871,(R (R Z6936 u16 16) u80 80),Z1871,Z1871⟩,(R u56 Z2847 56)⟩,⟨⟨Z290,(R Z5042 u48 48),Z290,Z290⟩,⟨(R Z1199 u88 88),Z6366,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2189,(R (R Z7297 u16 16) u80 80),Z2189,Z2189⟩,Z3395⟩,⟨⟨Z491,(R Z5527 u48 48),Z491,Z491⟩,⟨(R u84 Z1450 84),Z6564,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2326 109),(R (R Z7454 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3656⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5854 u48 48) u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6768,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7689 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4770,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z6228,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1994,(R (R (R Z7074 u16 16) u40 40) u80 80),Z1994,Z1994⟩,(R Z2970 u60 60)⟩,⟨⟨Z328,(R (R Z5154 u60 60) u124 124),Z328,Z328⟩,⟨Z1323,Z6424,Z1323,Z1323⟩,⟨Z2224,(R Z7339 u88 88),Z2224,Z2224⟩,Z3462⟩,⟨⟨Z518,(R Z5615 u62 62),Z518,Z518⟩,⟨(R u93 Z1488 93),(R Z6612 u40 40),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2397 45),(R (R Z7475 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3718⟩,⟨⟨(R Z694 u16 16),Z5994,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1765,(R (R Z6791 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R Z7745 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4223 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z719 u80 80),Z6012,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1791,Z6803,Z1791,Z1791⟩,⟨(R u113 Z2613 113),Z7755,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z148,Z4803,Z148,Z148⟩,⟨(R u29 Z1056 29),(R Z6246 u88 88),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z2001 u40 40),Z7091,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z2994 u124 124)⟩,⟨⟨Z340,(R (R Z5175 u60 60) u124 124),Z340,Z340⟩,⟨Z1336,Z6440,Z1336,Z1336⟩,⟨Z2233,(R Z7370 u40 40),Z2233,Z2233⟩,Z3488⟩,⟨⟨Z531,(R Z5636 u62 62),Z531,Z531⟩,⟨(R u93 Z1493 93),(R Z6622 u40 40),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2466,(R (R Z7484 u16 16) u80 80),Z2466,Z2466⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z6058,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,Z6832,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R Z7805 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4874 u62 62) u102 102),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1118,(R (R Z6294 u16 16) u80 80),Z1118,Z1118⟩,⟨Z2136,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2136,Z2136⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z380,(R (R Z5274 u60 60) u124 124),Z380,Z380⟩,⟨Z1369,(R Z6478 u88 88),Z1369,Z1369⟩,⟨Z2269,(R (R Z7420 u16 16) u80 80),Z2269,Z2269⟩,Z3536⟩,⟨⟨Z561,(R (R (R Z5717 u32 32) u102 102) u103 103),Z561,Z561⟩,⟨(R u93 Z1534 93),Z6676,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z7619,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4568,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z6106,Z934,Z934⟩,⟨Z1859,(R Z6860 u40 40),Z1859,Z1859⟩,(R u63 Z2807 63)⟩,⟨⟨Z261,(R Z4980 u32 32),Z261,Z261⟩,⟨Z1165,(R (R Z6328 u16 16) u80 80),Z1165,Z1165⟩,⟨Z2174,(R Z7249 u40 40),Z2174,Z2174⟩,Z3351⟩,⟨⟨(R u65 Z447 65),(R (R Z5470 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,Z6536,Z1410,Z1410⟩,⟨(R u109 Z2315 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3633⟩,⟨⟨(R Z588 u16 16),(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6751,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R (R Z7660 u40 40) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4683 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1019 84),Z6184,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1931,(R Z6972 u88 88),Z1931,Z1931⟩,(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨(R Z298 u102 102),(R (R Z5070 u60 60) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1222 u20 20) u32 32),Z6386,(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2207,(R (R Z7302 u16 16) u80 80),Z2207,Z2207⟩,Z3422⟩,⟨⟨Z498,(R (R Z5548 u60 60) u124 124),Z498,Z498⟩,⟨(R u29 Z1468 29),Z6578,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),(R (R (R Z7461 u16 16) u40 40) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3679⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5954,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1734,(R (R Z6780 u16 16) u80 80),Z1734,Z1734⟩,⟨Z2575,(R Z7708 u40 40),Z2575,Z2575⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4247 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z6030,Z724,Z724⟩,⟨(R Z1814 u103 103),Z6813,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),(R Z7771 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4815 u32 32),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1082 93),Z6256,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z7120 u40 40),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,Z2999⟩,⟨⟨(R Z349 u103 103),(R (R Z5219 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1347,(R Z6452 u88 88),Z1347,Z1347⟩,⟨Z2237,Z7384,Z2237,Z2237⟩,Z3496⟩,⟨⟨Z542,Z5666,Z542,Z542⟩,⟨(R u93 Z1498 93),Z6638,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7547,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4475,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z6068,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1845,Z6842,Z1845,Z1845⟩,⟨Z2769,(R Z7813 u40 40),Z2769,Z2769⟩⟩,⟨⟨Z189,(R (R (R Z4901 u60 60) u62 62) u124 124),Z189,Z189⟩,⟨Z1131,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1131,Z1131⟩,⟨Z2152,(R (R (R Z7194 u16 16) u40 40) u80 80),Z2152,Z2152⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z5289 u60 60) u103 103) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1380,(R Z6488 u88 88),Z1380,Z1380⟩,⟨Z2279,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),Z2279,Z2279⟩,Z3546⟩,⟨⟨Z565,(R (R (R (R Z5729 u32 32) u60 60) u103 103) u124 124),Z565,Z565⟩,⟨(R u29 Z1565 29),Z6696,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R (R Z7644 u40 40) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4592 u102 102) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z959 u20 20),(R Z6122 u88 88),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1864,Z6869,Z1864,Z1864⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z270,(R Z5005 u32 32),Z270,Z270⟩,⟨Z1186,(R (R Z6342 u16 16) u80 80),Z1186,Z1186⟩,⟨Z2178,Z7258,Z2178,Z2178⟩,Z3359⟩,⟨⟨Z472,(R Z5492 u62 62),Z472,Z472⟩,⟨Z1416,Z6546,Z1416,Z1416⟩,⟨(R u109 Z2319 109),(R (R Z7446 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3644⟩,⟨⟨Z595,(R (R (R (R Z5814 u60 60) u62 62) u102 102) u124 124),Z595,Z595⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z6756 u40 40),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2532 49),(R (R Z7664 u40 40) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4700 u48 48) u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1029 84),Z6196,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1945 u40 40),Z7023,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u113 Z2927 113)⟩,⟨⟨Z309,Z5117,Z309,Z309⟩,⟨(R u93 Z1292 93),Z6408,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,Z7323,Z2212,Z2212⟩,Z3451⟩,⟨⟨Z506,(R (R Z5574 u60 60) u124 124),Z506,Z506⟩,⟨(R u29 Z1474 29),Z6588,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3688⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5976,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1753,(R (R Z6784 u16 16) u80 80),Z1753,Z1753⟩,⟨(R u49 Z2579 49),Z7734,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4115 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4358 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z750,Z6040,Z750,Z750⟩,⟨Z1820,(R (R Z6821 u40 40) u88 88),Z1820,Z1820⟩,⟨(R u84 Z2664 84),Z7778,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4823 u60 60) u124 124),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1096,(R Z6264 u40 40),Z1096,Z1096⟩,⟨(R u45 Z2084 45),Z7159,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z353,(R (R Z5232 u60 60) u124 124),Z353,Z353⟩,⟨Z1353,(R Z6460 u88 88),Z1353,Z1353⟩,⟨Z2241,(R (R (R Z7403 u16 16) u40 40) u80 80),Z2241,Z2241⟩,Z3503⟩,⟨⟨Z548,(R (R (R Z5677 u60 60) u102 102) u124 124),Z548,Z548⟩,⟨(R u29 Z1508 29),Z6646,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),(R Z7576 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4503 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),Z6084,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1851,Z6850,Z1851,Z1851⟩,(R (R Z2783 u102 102) u120 120)⟩,⟨⟨Z218,(R Z4928 u102 102),Z218,Z218⟩,⟨(R Z1144 u88 88),(R (R Z6312 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2159,(R (R Z7198 u16 16) u80 80),Z2159,Z2159⟩,Z3317⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z5310 u60 60) u62 62) u124 124),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1390,Z6500,Z1390,Z1390⟩,⟨(R Z2293 u124 124),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3578⟩,⟨⟨Z573,(R (R (R Z5745 u32 32) u48 48) u62 62),Z573,Z573⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6726,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2518 113),(R Z7648 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z4615 u62 62) u102 102),Z88,Z88⟩,⟨(R u84 Z968 84),Z6134,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1868,(R (R Z6902 u16 16) u80 80),Z1868,Z1868⟩,(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨Z284,(R (R Z5021 u102 102) u103 103),Z284,Z284⟩,⟨(R Z1196 u88 88),(R Z6356 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2184,Z7273,Z2184,Z2184⟩,Z3382⟩,⟨⟨Z483,(R Z5516 u48 48),Z483,Z483⟩,⟨(R u84 Z1444 84),Z6558,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2323 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3651⟩,⟨⟨Z606,(R (R (R (R Z5835 u60 60) u62 62) u103 103) u124 124),Z606,Z606⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6764 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7673 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z4039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4737,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z6208,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1950 u40 40),(R (R Z7069 u16 16) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2956⟩,⟨⟨Z321,(R Z5141 u32 32),Z321,Z321⟩,⟨Z1315,Z6416,Z1315,Z1315⟩,⟨Z2220,(R (R Z7335 u40 40) u88 88),Z2220,Z2220⟩,Z3456⟩,⟨⟨Z510,(R (R (R Z5605 u32 32) u60 60) u124 124),Z510,Z510⟩,⟨(R u93 Z1485 93),Z6596,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7470 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3712⟩,⟨⟨Z671,(R Z5984 u88 88),Z671,Z671⟩,⟨(R Z1761 u102 102),(R (R Z6788 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2589 49),(R Z7742 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z4178 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4387 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z772 u80 80),Z6048,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1827,(R Z6825 u88 88),Z1827,Z1827⟩,⟨(R u113 Z2708 113),(R Z7797 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4862,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1108,Z6276,Z1108,Z1108⟩,⟨(R u109 Z2121 109),Z7177,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z365,(R (R Z5255 u60 60) u124 124),Z365,Z365⟩,⟨Z1358,(R Z6468 u88 88),Z1358,Z1358⟩,⟨Z2251,(R (R Z7414 u16 16) u80 80),Z2251,Z2251⟩,Z3528⟩,⟨⟨Z556,(R (R (R Z5699 u48 48) u60 60) u124 124),Z556,Z556⟩,⟨(R u93 Z1530 93),Z6660,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R Z7607 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4542 u32 32) u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z921 84),Z6094,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1855,(R Z6856 u40 40),Z1855,Z1855⟩,Z2787⟩,⟨⟨(R u65 Z232 65),(R (R Z4963 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,(R (R (R Z6318 u16 16) u40 40) u80 80),Z1154,Z1154⟩,⟨Z2165,(R Z7228 u88 88),Z2165,Z2165⟩,Z3328⟩,⟨⟨(R u65 Z434 65),(R Z5441 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z6518,Z1402,Z1402⟩,⟨(R u45 Z2306 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3595⟩,⟨⟨Z580,(R Z5772 u62 62),Z580,Z580⟩,⟨(R u93 Z1590 93),Z6743,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R Z7653 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4643 u62 62) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z6154,Z979,Z979⟩,⟨(R u45 Z1873 45),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u64 (R u56 Z2849 56) 64)⟩,⟨⟨Z294,(R (R (R Z5048 u48 48) u60 60) u124 124),Z294,Z294⟩,⟨Z1204,Z6368,Z1204,Z1204⟩,⟨Z2197,(R (R Z7298 u16 16) u80 80),Z2197,Z2197⟩,Z3397⟩,⟨⟨Z492,(R (R Z5529 u60 60) u124 124),Z492,Z492⟩,⟨Z1451,(R Z6570 u40 40),Z1451,Z1451⟩,⟨(R u109 Z2328 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3671⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5860 u60 60) u62 62) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6770,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7697 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4075⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z6234 u16 16) u80 80),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1995,(R (R Z7075 u16 16) u80 80),Z1995,Z1995⟩,Z2978⟩,⟨⟨Z329,(R (R (R Z5162 u60 60) u102 102) u124 124),Z329,Z329⟩,⟨Z1324,Z6426,Z1324,Z1324⟩,⟨Z2225,(R Z7341 u88 88),Z2225,Z2225⟩,Z3463⟩,⟨⟨Z519,(R (R (R Z5622 u60 60) u102 102) u124 124),Z519,Z519⟩,⟨(R u93 Z1489 93),(R Z6614 u40 40),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7477 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3719⟩,⟨⟨(R Z695 u16 16),Z5996,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1770,Z6793,Z1770,Z1770⟩,⟨(R u113 Z2603 113),Z7748,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4232,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z720 u80 80),Z6014,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1799,(R Z6806 u88 88),Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z7759,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z159,(R Z4808 u48 48),Z159,Z159⟩,⟨(R u93 Z1070 93),(R Z6248 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2003,(R Z7108 u88 88),Z2003,Z2003⟩,(R Z2995 u124 124)⟩,⟨⟨Z343,(R (R Z5180 u60 60) u124 124),Z343,Z343⟩,⟨Z1341,Z6442,Z1341,Z1341⟩,⟨Z2234,(R Z7371 u40 40),Z2234,Z2234⟩,Z3489⟩,⟨⟨Z534,(R (R Z5640 u60 60) u124 124),Z534,Z534⟩,⟨(R u93 Z1495 93),(R Z6624 u40 40),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2472,(R (R Z7486 u16 16) u80 80),Z2472,Z2472⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4458 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6062,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1838,Z6839,Z1838,Z1838⟩,⟨Z2731,(R Z7806 u40 40),Z2731,Z2731⟩⟩,⟨⟨Z185,(R (R (R Z4880 u60 60) u103 103) u124 124),Z185,Z185⟩,⟨Z1119,(R (R Z6298 u16 16) u80 80),Z1119,Z1119⟩,⟨Z2144,(R (R Z7191 u16 16) u80 80),Z2144,Z2144⟩,Z3201⟩,⟨⟨Z383,(R Z5275 u62 62),Z383,Z383⟩,⟨Z1370,(R Z6480 u88 88),Z1370,Z1370⟩,⟨Z2272,(R (R Z7421 u16 16) u80 80),Z2272,Z2272⟩,Z3538⟩,⟨⟨Z562,(R (R (R (R Z5722 u32 32) u60 60) u102 102) u124 124),Z562,Z562⟩,⟨(R u93 Z1535 93),Z6680,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),(R (R Z7635 u40 40) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4579 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,(R (R Z6110 u16 16) u80 80),Z936,Z936⟩,⟨Z1860,Z6863,Z1860,Z1860⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z262,Z4981,Z262,Z262⟩,⟨Z1167,(R (R Z6330 u16 16) u80 80),Z1167,Z1167⟩,⟨Z2175,Z7250,Z2175,Z2175⟩,Z3352⟩,⟨⟨Z455,(R (R (R Z5478 u60 60) u102 102) u124 124),Z455,Z455⟩,⟨Z1411,(R Z6538 u40 40),Z1411,Z1411⟩,⟨(R u109 Z2316 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3639⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5799 u60 60) u102 102) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6752 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2529 49),(R (R Z7661 u40 40) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4684 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1023 84),(R Z6186 u88 88),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1941,(R Z6977 u88 88),Z1941,Z1941⟩,Z2893⟩,⟨⟨(R Z299 u102 102),(R (R Z5099 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u29 Z1255 29),Z6390,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,(R (R Z7303 u16 16) u80 80),Z2209,Z2209⟩,Z3427⟩,⟨⟨Z499,(R Z5560 u103 103),Z499,Z499⟩,⟨(R u29 Z1470 29),Z6580,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3680⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5958,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1735,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1735,Z1735⟩,⟨(R u49 Z2576 49),(R Z7709 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z4110 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4314,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),Z6034,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1815,Z6815,Z1815,Z1815⟩,⟨Z2626,(R Z7772 u40 40),Z2626,Z2626⟩⟩,⟨⟨(R Z165 u20 20),Z4816,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1083 93),Z6258,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z7129 u40 40),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,(R u63 Z3011 63)⟩,⟨⟨(R Z350 u103 103),(R Z5227 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1348,(R Z6454 u88 88),Z1348,Z1348⟩,⟨Z2238,(R (R Z7398 u16 16) u80 80),Z2238,Z2238⟩,Z3498⟩,⟨⟨Z543,(R Z5667 u48 48),Z543,Z543⟩,⟨(R u93 Z1499 93),Z6640,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7567 u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4476,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,(R Z6070 u40 40),Z883,Z883⟩,⟨Z1847,Z6844,Z1847,Z1847⟩,⟨Z2778,Z7823,Z2778,Z2778⟩⟩,⟨⟨Z194,(R Z4910 u32 32),Z194,Z194⟩,⟨Z1140,(R (R Z6308 u16 16) u80 80),Z1140,Z1140⟩,⟨Z2156,(R (R Z7195 u16 16) u80 80),Z2156,Z2156⟩,Z3209⟩,⟨⟨(R Z402 u88 88),(R Z5298 u48 48),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1381,Z6494,Z1381,Z1381⟩,⟨Z2281,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2281,Z2281⟩,Z3564⟩,⟨⟨Z567,(R (R (R Z5735 u32 32) u60 60) u124 124),Z567,Z567⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6704,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2515 113),(R Z7645 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4595 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z960 u20 20),Z6126,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1865,Z6874,Z1865,Z1865⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z275,(R (R (R Z5009 u32 32) u60 60) u124 124),Z275,Z275⟩,⟨Z1191,(R (R Z6344 u16 16) u80 80),Z1191,Z1191⟩,⟨Z2180,Z7259,Z2180,Z2180⟩,Z3366⟩,⟨⟨Z475,(R (R Z5496 u60 60) u124 124),Z475,Z475⟩,⟨Z1440,Z6552,Z1440,Z1440⟩,⟨(R u109 Z2320 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3645⟩,⟨⟨Z599,(R (R (R Z5820 u60 60) u103 103) u124 124),Z599,Z599⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6757,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7665 u40 40) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z4008 u32 32)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4704 u48 48) u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1030 84),Z6198,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1946 u40 40),(R (R Z7053 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u113 Z2928 113)⟩,⟨⟨Z310,Z5121,Z310,Z310⟩,⟨(R u93 Z1293 93),Z6410,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2215,(R Z7324 u40 40),Z2215,Z2215⟩,Z3452⟩,⟨⟨Z507,(R (R (R Z5578 u48 48) u60 60) u124 124),Z507,Z507⟩,⟨(R u29 Z1480 29),Z6590,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2362 109),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3707⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5980,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1754,(R (R (R Z6785 u16 16) u40 40) u80 80),Z1754,Z1754⟩,⟨(R u49 Z2586 49),Z7735,(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z4155 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4359 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z767,(R (R Z6042 u16 16) u80 80),Z767,Z767⟩,⟨Z1821,(R Z6822 u88 88),Z1821,Z1821⟩,⟨(R u84 Z2670 84),Z7782,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z174,(R (R Z4846 u60 60) u124 124),Z174,Z174⟩,⟨Z1101,Z6266,Z1101,Z1101⟩,⟨(R u45 Z2090 45),Z7168,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z354,(R Z5242 u48 48),Z354,Z354⟩,⟨Z1354,(R (R Z6462 u40 40) u88 88),Z1354,Z1354⟩,⟨Z2242,(R (R Z7406 u16 16) u80 80),Z2242,Z2242⟩,Z3505⟩,⟨⟨Z550,(R (R (R Z5684 u60 60) u103 103) u124 124),Z550,Z550⟩,⟨(R u93 Z1527 93),Z6648,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2496 49),(R Z7580 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4504 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z907 u20 20),Z6086,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1852,Z6851,Z1852,Z1852⟩,(R (R Z2784 u102 102) u120 120)⟩,⟨⟨(R u65 Z221 65),(R Z4932 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),(R (R Z6314 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2160,(R (R Z7199 u16 16) u80 80),Z2160,Z2160⟩,Z3319⟩,⟨⟨Z406,(R (R Z5428 u60 60) u124 124),Z406,Z406⟩,⟨Z1393,(R Z6502 u40 40),Z1393,Z1393⟩,⟨(R Z2294 u124 124),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3589⟩,⟨⟨Z574,(R (R (R (R Z5750 u32 32) u60 60) u62 62) u124 124),Z574,Z574⟩,⟨(R u93 Z1580 93),Z6734,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R Z7649 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4628 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z969 84),(R Z6138 u40 40),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1869,(R (R Z6932 u16 16) u80 80),Z1869,Z1869⟩,(R u56 Z2844 56)⟩,⟨⟨Z285,(R (R (R Z5026 u60 60) u102 102) u124 124),Z285,Z285⟩,⟨(R Z1197 u88 88),Z6358,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2185,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2185,Z2185⟩,Z3385⟩,⟨⟨Z486,(R Z5523 u102 102),Z486,Z486⟩,⟨Z1445,Z6560,Z1445,Z1445⟩,⟨(R u109 Z2324 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3652⟩,⟨⟨Z607,(R (R Z5840 u60 60) u124 124),Z607,Z607⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6766,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7674 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R (R Z4040 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z6210,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1989,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1989,Z1989⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z323,(R (R (R Z5145 u32 32) u60 60) u124 124),Z323,Z323⟩,⟨Z1321,(R Z6418 u40 40),Z1321,Z1321⟩,⟨Z2222,(R Z7336 u88 88),Z2222,Z2222⟩,Z3458⟩,⟨⟨Z511,Z5610,Z511,Z511⟩,⟨(R u93 Z1486 93),(R Z6602 u40 40),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),(R (R Z7472 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3715⟩,⟨⟨(R Z692 u16 16),Z5988,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1762,(R (R Z6789 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u49 Z2590 49),(R Z7743 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4392 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z773 u80 80),Z6050,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1828,(R Z6826 u88 88),Z1828,Z1828⟩,⟨(R u113 Z2713 113),(R Z7799 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z180,(R (R Z4865 u60 60) u124 124),Z180,Z180⟩,⟨Z1111,Z6278,Z1111,Z1111⟩,⟨(R u109 Z2122 109),Z7181,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3051 u127 127)⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R (R Z5265 u32 32) u60 60) u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1360,(R Z6470 u88 88),Z1360,Z1360⟩,⟨Z2257,(R (R (R Z7415 u16 16) u40 40) u80 80),Z2257,Z2257⟩,Z3531⟩,⟨⟨Z557,(R (R (R Z5705 u60 60) u62 62) u124 124),Z557,Z557⟩,⟨(R u93 Z1531 93),Z6662,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R Z7608 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4543 u32 32) u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z924 84),Z6096,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1856,(R Z6857 u40 40),Z1856,Z1856⟩,(R u63 (R u56 Z2795 56) 63)⟩,⟨⟨(R u65 Z233 65),(R Z4970 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1155,(R (R (R Z6320 u16 16) u40 40) u80 80),Z1155,Z1155⟩,⟨Z2166,(R Z7231 u88 88),Z2166,Z2166⟩,Z3333⟩,⟨⟨(R u65 Z440 65),(R Z5457 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,Z6520,Z1407,Z1407⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7436 u16 16) u40 40) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3613⟩,⟨⟨Z581,(R (R Z5776 u60 60) u124 124),Z581,Z581⟩,⟨(R u93 Z1591 93),Z6748,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R Z7654 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4663 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z988,Z6156,Z988,Z988⟩,⟨(R u45 Z1880 45),(R (R Z6941 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5054 u60 60) u62 62) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u56 Z1205 56),Z6374,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2198,(R (R (R Z7299 u16 16) u40 40) u80 80),Z2198,Z2198⟩,Z3410⟩,⟨⟨Z495,(R (R Z5534 u32 32) u103 103),Z495,Z495⟩,⟨(R u84 Z1453 84),(R Z6572 u40 40),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2329,(R (R Z7456 u16 16) u80 80),Z2329,Z2329⟩,Z3672⟩,⟨⟨(R Z616 u80 80),(R (R (R (R Z5866 u48 48) u60 60) u62 62) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1712,Z6772,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z7705 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4083⟩⟩,⟨⟨⟨Z139,(R (R Z4781 u60 60) u124 124),Z139,Z139⟩,⟨Z1042,Z6238,Z1042,Z1042⟩,⟨Z1996,(R (R Z7077 u16 16) u80 80),Z1996,Z1996⟩,Z2989⟩,⟨⟨Z331,(R (R Z5167 u48 48) u103 103),Z331,Z331⟩,⟨Z1327,Z6428,Z1327,Z1327⟩,⟨Z2229,(R Z7345 u40 40),Z2229,Z2229⟩,Z3464⟩,⟨⟨Z522,(R (R Z5623 u62 62) u102 102),Z522,Z522⟩,⟨(R u93 Z1490 93),(R Z6616 u40 40),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R (R Z7479 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3724⟩,⟨⟨Z714,(R Z5998 u40 40),Z714,Z714⟩,⟨Z1774,Z6797,Z1774,Z1774⟩,⟨(R u113 Z2604 113),Z7749,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4242 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z721 u80 80),Z6016,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1812 u103 103),Z6809,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),(R Z7769 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4810 u60 60) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1076 93),Z6252,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2074,(R Z7113 u88 88),Z2074,Z2074⟩,(R Z2996 u124 124)⟩,⟨⟨Z347,(R (R (R Z5184 u48 48) u60 60) u124 124),Z347,Z347⟩,⟨Z1343,Z6444,Z1343,Z1343⟩,⟨Z2235,(R Z7375 u40 40),Z2235,Z2235⟩,Z3493⟩,⟨⟨Z536,(R (R (R Z5644 u48 48) u60 60) u124 124),Z536,Z536⟩,⟨(R u93 Z1496 93),Z6630,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2482 u128 128),Z7499,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4459 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z6064,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1840 u40 40),(R Z6840 u40 40),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2734,(R Z7808 u40 40),Z2734,Z2734⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4891 u60 60) u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1121,(R (R Z6300 u16 16) u80 80),Z1121,Z1121⟩,⟨Z2150,(R (R Z7192 u16 16) u80 80),Z2150,Z2150⟩,(R Z3205 u128 128)⟩,⟨⟨Z386,(R (R (R Z5282 u60 60) u102 102) u124 124),Z386,Z386⟩,⟨Z1374,(R Z6484 u88 88),Z1374,Z1374⟩,⟨Z2273,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2273,Z2273⟩,Z3542⟩,⟨⟨Z563,(R (R Z5725 u32 32) u103 103),Z563,Z563⟩,⟨(R u93 Z1536 93),Z6692,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),(R Z7641 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4580 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z957 u20 20),Z6114,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1861,Z6864,Z1861,Z1861⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z263,(R Z4997 u48 48),Z263,Z263⟩,⟨Z1170,(R (R Z6334 u16 16) u80 80),Z1170,Z1170⟩,⟨Z2176,Z7251,Z2176,Z2176⟩,Z3355⟩,⟨⟨Z459,(R (R (R Z5485 u60 60) u103 103) u124 124),Z459,Z459⟩,⟨Z1412,Z6542,Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3641⟩,⟨⟨Z593,(R (R (R Z5804 u60 60) u102 102) u124 124),Z593,Z593⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6753,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2530 49),(R (R Z7662 u40 40) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4698 u48 48) u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1024 84),(R Z6188 u88 88),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1942,(R Z7001 u40 40),Z1942,Z1942⟩,(R u49 Z2895 49)⟩,⟨⟨Z300,(R Z5110 u48 48),Z300,Z300⟩,⟨(R u93 Z1281 93),(R Z6402 u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2210,(R (R Z7305 u16 16) u80 80),Z2210,Z2210⟩,Z3433⟩,⟨⟨Z502,(R (R Z5561 u48 48) u103 103),Z502,Z502⟩,⟨(R u29 Z1471 29),Z6584,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2358 109),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3682⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5970 u16 16) u80 80),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1736,(R (R Z6782 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u49 Z2577 49),(R Z7710 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z4111 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),Z6036,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1817 u103 103),(R Z6819 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,(R Z7773 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R Z166 u20 20),(R Z4818 u103 103),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1091,Z6260,Z1091,Z1091⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z7147 u40 40),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u63 Z3018 63)⟩,⟨⟨(R Z351 u103 103),Z5229,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1349,(R Z6456 u88 88),Z1349,Z1349⟩,⟨Z2239,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2239,Z2239⟩,Z3500⟩,⟨⟨Z544,(R (R Z5669 u60 60) u124 124),Z544,Z544⟩,⟨(R u29 Z1505 29),Z6642,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7568 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4492,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z904 u20 20),Z6074,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1849,(R Z6848 u40 40),Z1849,Z1849⟩,⟨(R (R Z2781 u102 102) u120 120),Z7824,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4911,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),(R (R Z6309 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2157,(R (R Z7196 u16 16) u80 80),Z2157,Z2157⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5300 u60 60) u124 124),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1384,Z6496,Z1384,Z1384⟩,⟨Z2286,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2286,Z2286⟩,Z3574⟩,⟨⟨Z568,(R (R (R Z5740 u32 32) u60 60) u124 124),Z568,Z568⟩,⟨(R u29 Z1567 29),(R Z6719 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R Z7646 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4611 u60 60) u102 102) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z962,Z6130,Z962,Z962⟩,⟨Z1866,Z6875,Z1866,Z1866⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z276,Z5014,Z276,Z276⟩,⟨Z1193,Z6350,Z1193,Z1193⟩,⟨Z2182,(R Z7266 u40 40),Z2182,Z2182⟩,Z3370⟩,⟨⟨Z478,(R (R (R Z5500 u48 48) u60 60) u124 124),Z478,Z478⟩,⟨(R u84 Z1441 84),Z6554,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2321 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3647⟩,⟨⟨Z600,(R (R (R Z5825 u60 60) u103 103) u124 124),Z600,Z600⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6759,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7668 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4023⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4723 u60 60) u62 62) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1031 84),(R Z6202 u40 40),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1947 u40 40),(R Z7060 u40 40),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u113 Z2933 113)⟩,⟨⟨Z316,Z5128,Z316,Z316⟩,⟨Z1304,Z6412,Z1304,Z1304⟩,⟨Z2217,(R Z7332 u88 88),Z2217,Z2217⟩,Z3454⟩,⟨⟨Z508,(R (R (R Z5584 u60 60) u62 62) u124 124),Z508,Z508⟩,⟨(R (R u29 Z1483 29) u61 61),Z6592,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2365 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3708⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5981 u88 88),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1759 u102 102),(R (R Z6786 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2587 49),Z7737,(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4370,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z768,(R (R Z6044 u16 16) u80 80),Z768,Z768⟩,⟨Z1822,(R Z6823 u88 88),Z1822,Z1822⟩,⟨(R (R Z2675 u120 120) u124 124),Z7787,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4854 u32 32) u48 48),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1106,Z6268,Z1106,Z1106⟩,⟨(R u109 Z2110 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z356,Z5248,Z356,Z356⟩,⟨Z1355,(R (R Z6464 u40 40) u88 88),Z1355,Z1355⟩,⟨Z2244,(R (R Z7409 u16 16) u80 80),Z2244,Z2244⟩,Z3506⟩,⟨⟨Z551,(R Z5693 u48 48),Z551,Z551⟩,⟨(R u93 Z1528 93),Z6656,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),(R Z7589 u40 40),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4524 u32 32) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,Z6088,Z908,Z908⟩,⟨Z1853,Z6852,Z1853,Z1853⟩,(R Z2785 u102 102)⟩,⟨⟨(R u65 Z226 65),(R (R Z4934 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1147 u88 88),(R (R Z6316 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2162,(R (R Z7200 u16 16) u80 80),Z2162,Z2162⟩,Z3320⟩,⟨⟨(R u1 Z408 1),Z5436,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,Z6508,Z1394,Z1394⟩,⟨(R u45 Z2298 45),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3591⟩,⟨⟨Z575,(R (R (R Z5758 u60 60) u102 102) u124 124),Z575,Z575⟩,⟨(R u93 Z1581 93),Z6735,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R Z7650 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z971 84),Z6142,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1870,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1870,Z1870⟩,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨Z287,(R (R (R Z5033 u60 60) u103 103) u124 124),Z287,Z287⟩,⟨(R Z1198 u88 88),Z6362,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2187,(R (R Z7296 u16 16) u80 80),Z2187,Z2187⟩,Z3393⟩,⟨⟨Z488,Z5526,Z488,Z488⟩,⟨(R u84 Z1447 84),Z6562,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2325 109),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3653⟩,⟨⟨Z611,(R (R (R Z5850 u60 60) u62 62) u124 124),Z611,Z611⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6767 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7678 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4051⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4765 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z6218,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1990,(R (R Z7072 u16 16) u80 80),Z1990,Z1990⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z326,Z5150,Z326,Z326⟩,⟨Z1322,Z6422,Z1322,Z1322⟩,⟨Z2223,(R Z7337 u88 88),Z2223,Z2223⟩,Z3460⟩,⟨⟨Z512,(R Z5612 u48 48),Z512,Z512⟩,⟨(R u93 Z1487 93),(R Z6606 u40 40),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7474 u16 16) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3716⟩,⟨⟨(R Z693 u16 16),Z5992,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1763 u102 102),(R (R Z6790 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2591 49),(R Z7744 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4183 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4410 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z774 u80 80),(R Z6054 u88 88),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1832,(R Z6827 u88 88),Z1832,Z1832⟩,⟨(R u113 Z2714 113),(R Z7803 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4871 u48 48) u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1114,Z6280,Z1114,Z1114⟩,⟨(R u109 Z2128 109),Z7183,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5271,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1362,(R Z6472 u88 88),Z1362,Z1362⟩,⟨(R (R Z2265 u48 48) u60 60),(R (R Z7418 u16 16) u80 80),(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,Z3533⟩,⟨⟨Z559,(R (R Z5712 u32 32) u48 48),Z559,Z559⟩,⟨(R u93 Z1532 93),Z6666,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R Z7609 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4544 u32 32) u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z925 84),Z6102,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1857,(R Z6858 u40 40),Z1857,Z1857⟩,(R u63 (R u56 Z2796 56) 63)⟩,⟨⟨Z244,(R Z4971 u103 103),Z244,Z244⟩,⟨Z1158,(R (R Z6324 u16 16) u80 80),Z1158,Z1158⟩,⟨Z2171,Z7241,Z2171,Z2171⟩,Z3335⟩,⟨⟨(R u65 Z441 65),(R (R Z5459 u32 32) u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,Z6528,Z1408,Z1408⟩,⟨(R u109 Z2313 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3620⟩,⟨⟨Z585,(R (R (R Z5780 u48 48) u60 60) u124 124),Z585,Z585⟩,⟨(R u93 Z1593 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),(R Z7655 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4667 u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1017 84),Z6162,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u45 Z1886 45),(R (R Z6942 u16 16) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u56 Z2853 56)⟩,⟨⟨(R Z296 u102 102),Z5063,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u56 Z1211 56),Z6378,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2199,(R (R Z7300 u16 16) u80 80),Z2199,Z2199⟩,Z3413⟩,⟨⟨Z496,(R (R Z5537 u32 32) u48 48),Z496,Z496⟩,⟨(R u84 Z1456 84),Z6574,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2334 45),(R (R Z7457 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3674⟩,⟨⟨(R Z617 u80 80),Z5886,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1723,Z6774,Z1723,Z1723⟩,⟨(R u113 Z2558 113),(R Z7706 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4087 u102 102)⟩⟩,⟨⟨⟨Z141,Z4799,Z141,Z141⟩,⟨(R u29 Z1044 29),Z6242,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1998 u40 40),(R (R Z7078 u16 16) u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2991⟩,⟨⟨Z332,(R (R (R Z5169 u60 60) u103 103) u124 124),Z332,Z332⟩,⟨Z1329,Z6434,Z1329,Z1329⟩,⟨Z2230,Z7346,Z2230,Z2230⟩,Z3465⟩,⟨⟨Z524,(R (R (R Z5629 u60 60) u103 103) u124 124),Z524,Z524⟩,⟨(R u93 Z1491 93),(R Z6618 u40 40),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3725⟩,⟨⟨Z715,Z6004,Z715,Z715⟩,⟨Z1788,Z6801,Z1788,Z1788⟩,⟨(R u113 Z2605 113),Z7750,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4215⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22334 ok22334)
