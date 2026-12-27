import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s32905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 129755660517446) (lf 57349)) (node (lf 303139) (lf 105558217089088) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 8265006128515753967656) (lf 12953559197) (lf 12953559197)) (node (lf 8265118743802991411352) (lf 16509747227) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 4899282953) (lf 3195205) (lf 936856483223175236) (lf 4899282953)) (node (lf 101716168335497) (lf 8264852997332330070040) (lf 101716168335497) (lf 101716168335497)) (node (lf 118210990497927) (lf 116559775957036) (lf 118210990497927) (lf 118210990497927)) (node (lf 12987084341976316444752) (lf 6789149491433807593480) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 10134659219) (lf 3277173) (lf 10134659219) (lf 10134659219)) (node (lf 368681) (lf 6420223628153316507676) (lf 368681) (lf 368681)) (node (lf 100344827939109294114947140) (lf 8265006136212335362102) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 882782501369053196) (lf 15638257863) (lf 15638257863))) (node (node (lf 13745439023113) (lf 86866653634590) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 7895963155152276619294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 138552693194836) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 7231952420594004721684) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335435) (lf 3408153) (lf 134155988795496) (lf 1335435)) (node (lf 125905424130181) (lf 116553870311491) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575607) (lf 117659019165736) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 1071947981182058534) (lf 1810587) (lf 1810587))) (node (node (lf 1138699) (lf 3359055) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 9297933715856727310360) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 9297978763947629002798) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 1044909888931430408) (lf 1892581) (lf 1892581))) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864341) (lf 9297933718055750565916) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364581849158054887438) (lf 123157516910646) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15638257833) (lf 90169483231246) (lf 15638257833) (lf 15638257833))) (node (node (lf 119307280507029) (lf 783720904101576748) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719541) (lf 7084360459103108497438) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151174) (lf 698139315498287116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1103514964915290292) (lf 107762206408726) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 7305739405685070168100) (lf 10000343173)) (node (lf 100616656707719) (lf 963886874261880899) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953567420) (lf 810742496161595436) (lf 12953567420) (lf 12953567420)) (node (lf 6241755165) (lf 76974940848136) (lf 6241755165) (lf 6241755165))) (node (node (lf 94567463469188) (lf 3211609) (lf 94567463469188) (lf 94567463469188)) (node (lf 130304812884133) (lf 9297978751853001097240) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311039013063) (lf 11677581358) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315726437) (lf 666609719254876172) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822230220957683957892) (lf 963853888912908312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 8264961085922410414108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034097864) (lf 116561118134336) (lf 15034097864) (lf 15034097864)) (node (lf 16980484331) (lf 7305793436785970806798) (lf 16980484331) (lf 16980484331))) (node (node (lf 253979) (lf 11543273516) (lf 253979) (lf 253979)) (node (lf 499763) (lf 86866653708318) (lf 499763) (lf 499763)) (node (lf 9076798002144061571270) (lf 698140415144149006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 129753378816036) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 8781623047872106397734) (lf 2617434119)) (node (lf 31338833174537) (lf 16913031292) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 7896071249239915102252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 91268592222216) (lf 1843423) (lf 1843423))) (node (node (lf 95668115988618) (lf 3539297) (lf 95668115988618) (lf 95668115988618)) (node (lf 131403384971407) (lf 117657945423896) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769540) (lf 109963242962996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 6125057699778824273932) (lf 15906676901) (lf 15906676901))) (node (node (lf 118207768879239) (lf 107212853329948) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104703966975552176150) (lf 963856087936237596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 123151745400908) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040911023) (lf 90169885884436) (lf 16040911023) (lf 16040911023))) (node (node (lf 990895282651873428) (lf 864790088998453300) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466523) (lf 8264916056523206393896) (lf 1466523) (lf 1466523)) (node (lf 53332287234073) (lf 738675561106538518) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926889394241) (lf 118759604551736) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 548883) (lf 3375377) (lf 13288603718) (lf 548883)) (node (lf 1400995) (lf 12886237248) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 109962437656616) (lf 16980091061) (lf 16980091061)) (node (lf 1008925627771322520) (lf 1048699) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 110511187370119) (lf 3211591) (lf 8560226107782356140102) (lf 110511187370119)) (node (lf 128105521160357) (lf 8264898033328603856920) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466154191170060422) (lf 123156845821996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764496) (lf 8560117987306438590472) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 14161207443) (lf 3309943) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 8264898035527627112476) (lf 1466419) (lf 1466419)) (node (lf 100344827939107644646129676) (lf 954863182198439990) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911015) (lf 9002902897670079692812) (lf 16040911015) (lf 16040911015))) (node (node (lf 48929945346057) (lf 1008893184392585246) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558581) (lf 6641602572536254922782) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 85221681618958) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 9002839851673342902292) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 15838740588) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 1335372) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292335) (lf 6715398563727063498796) (lf 12819292335) (lf 12819292335)) (node (lf 1728667) (lf 972885282054144068) (lf 1728667) (lf 1728667))) (node (node (lf 13624254603) (lf 3539279) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 7895990173451506008088) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745221) (lf 7822284274044454305838) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 6124958620587021942796) (lf 1876131) (lf 1876131))) (node (node (lf 99516339658901) (lf 702645109250031640) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593222676) (lf 783712102304301084) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 109964048269376) (lf 1712209) (lf 1712209)) (node (lf 1049465172316979368) (lf 108861181181966) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 101715094446217) (lf 878300894926897196) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 98966650126366) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038389123694614) (lf 747682759690207244) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1684411689229664342) (lf 127553416003606) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 8560262117887677497380) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 14228676692) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 581699) (lf 98967589650476) (lf 581699) (lf 581699)) (node (lf 15101304989) (lf 8559919828922833928200) (lf 15101304989) (lf 15101304989))) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 1062944631225090188) (lf 83568118824984) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502125705) (lf 117659421818926) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852630117) (lf 90169349013516) (lf 7852630117) (lf 7852630117))) (node (node (lf 47830836387863) (lf 13087473688) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 864776895462899740) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 123158187999296) (lf 14430150867) (lf 14430150867)) (node (lf 15906676909) (lf 7674737325460087685134) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269907) (lf 878301994572759086) (lf 1269907) (lf 1269907)) (node (lf 516123) (lf 963857187447881758) (lf 516123) (lf 516123)) (node (lf 9076798002144061472918) (lf 747682759824424974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672121417788) (lf 101166210285606) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 7969930289725995352120) (lf 10134560903)) (node (lf 2751766537) (lf 6715317487938654404632) (lf 2751766537) (lf 2751766537)) (node (lf 117111478853765) (lf 900814488574951468) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826975) (lf 114358336749576) (lf 1826975) (lf 1826975))) (node (node (lf 122893) (lf 3211625) (lf 122893) (lf 122893)) (node (lf 855780147877691534) (lf 138548666662936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8560262142083443753096) (lf 1135006070465986612) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 9002749775282748817420) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 118209782145171) (lf 10940022812) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 963856087936253980) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 14227767372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 15906709713) (lf 108861583835156) (lf 15906709713) (lf 15906709713))) (node (node (lf 34636696838159) (lf 954862087988478004) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575925) (lf 783718699374067752) (lf 4362575925) (lf 4362575925)) (node (lf 12691792317210304249880) (lf 13154345028) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162371) (lf 135252279214136) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 134154378182736) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 109956263641155) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808193998979228) (lf 1134999473396219944) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1007709) (lf 891802896575283236) (lf 1007709) (lf 1007709))) (node (node (lf 110512261111941) (lf 3408201) (lf 972886379753832518) (lf 110512261111941)) (node (lf 1044936279962468516) (lf 6641602569237720039448) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964805) (lf 810743595673223214) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709823844560) (lf 7969876220142187741192) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308936883) (lf 6715389547731715719196) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806735) (lf 954863182198456374) (lf 61028331806735) (lf 61028331806735)) (node (lf 1908841) (lf 9002983962463372509196) (lf 1908841) (lf 1908841))) (node (node (lf 48932092846101) (lf 1134993975838007326) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558553) (lf 7895981169550786134046) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 10402988040) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 7674737328758622568468) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 16375611508) (lf 4630585349)) (node (lf 1368103) (lf 138551552344140) (lf 1368103) (lf 1368103)) (node (lf 1564847) (lf 7822203208151649861676) (lf 1564847) (lf 1564847)) (node (lf 6510321749) (lf 936857582399258694) (lf 6510321749) (lf 6510321749))) (node (node (lf 3020136461) (lf 3473749) (lf 3020136461) (lf 3020136461)) (node (lf 4094009381) (lf 8264952076524132401176) (lf 4094009381) (lf 4094009381)) (node (lf 48933703852041) (lf 9298023799943902789678) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 7969633027961332547596) (lf 1892515) (lf 1892515))) (node (node (lf 117110136316053) (lf 810737553325326360) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447589) (lf 9297942725255005323292) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750412361) (lf 1008911876090331200) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943819) (lf 130851414065166) (lf 16040943819) (lf 16040943819))) (node (node (lf 828746454143238280) (lf 900814488306475052) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973658265) (lf 8264961087021922041886) (lf 101716973658265) (lf 101716973658265)) (node (lf 122610110881943) (lf 936833944040112140) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880247) (lf 972859991474765846) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 7969822193439333613606) (lf 13221798021)) (node (lf 1384489) (lf 14362894422) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 819749695416352812) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 7674485120582419595272) (lf 1826911) (lf 1826911))) (node (node (lf 5301985295) (lf 3539291) (lf 5301985295) (lf 5301985295)) (node (lf 1433647) (lf 1134990677303197720) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 8264961099116549947444) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 108861046964236) (lf 7852564517) (lf 7852564517))) (node (node (lf 84022336846697872777953286) (lf 756694358065217564) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 8265006121918684200988) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 954873077803106376) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 7969930266636251168782) (lf 1957999) (lf 1957999))) (node (node (lf 10478164980977407000588) (lf 95668451000366) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564861) (lf 117658348077086) (lf 1564861) (lf 1564861)) (node (lf 48934106603593) (lf 972862741193359374) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104597278908) (lf 118758396592166) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 972878683172438072) (lf 11208351879)) (node (lf 57727112224777) (lf 85772107743256) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 954857684640301100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 70925010313305) (lf 135249057988616) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 663567) (lf 3342697) (lf 663567) (lf 663567)) (node (lf 1071961176664227982) (lf 7084261378811794538524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15772246155) (lf 8265096207105371308084) (lf 15772246155) (lf 15772246155)) (node (lf 7047274567) (lf 7969741114352389636108) (lf 7047274567) (lf 7047274567))) (node (node (lf 118209782145159) (lf 878296495940796446) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 9298113862040845713436) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319301) (lf 15033172044) (lf 134704470319301) (lf 134704470319301)) (node (lf 15973843152) (lf 129752305074196) (lf 15973843152) (lf 15973843152))) (node (node (lf 10551960982613777399822) (lf 12080930868) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 8264952085320225423400) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 13959913552) (lf 123709622509769) (lf 123709622509769)) (node (lf 3318163) (lf 118760409858116) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 134154915053656) (lf 1204359)) (node (lf 99517413531813) (lf 13423370312) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 1134999473396236328) (lf 4362592287) (lf 4362592287)) (node (lf 104576584825608356753915930) (lf 891803996086911014) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 900812293645844612) (lf 3440973) (lf 8781713147352444665944) (lf 900812293645844612)) (node (lf 1044936279962452104) (lf 774702704026288152) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874311) (lf 7084369475098456277038) (lf 57729796874311) (lf 57729796874311)) (node (lf 942183) (lf 8560181037701221892104) (lf 942183) (lf 942183))) (node (node (lf 83418980840614172431630340) (lf 3441021) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 774704903049543708) (lf 1482805) (lf 1482805)) (node (lf 52232104501263) (lf 8265096208204882935862) (lf 52232104501263) (lf 52232104501263)) (node (lf 13282128667113555558440) (lf 81373390077966) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10330573028832560988168) (lf 810740302842593320) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339638497305) (lf 7084333437505344225310) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426915254295) (lf 936833943771676680) (lf 65426915254295) (lf 65426915254295)) (node (lf 134705544077493) (lf 972858891963138068) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 7969741127546529169444) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1335374) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11806492703664705601592) (lf 9297942734051098345516) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6241820749) (lf 118755846455323) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293049483) (lf 3424599) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 819738700165857304) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 11677564974) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990819) (lf 9002650696090946486284) (lf 1990819) (lf 1990819))) (node (node (lf 6641530511650192507012) (lf 83568118751256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 98966515908636) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448841) (lf 963875879145553984) (lf 5436448841) (lf 5436448841)) (node (lf 68726792233005) (lf 7969741115451901263886) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878684850667656) (lf 107213927071788) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 833265998702641304) (lf 105563719991326) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804116164807) (lf 1062934733606715404) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 108862657576996) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764803079) (lf 3244337) (lf 7969885243834116915238) (lf 4764803079)) (node (lf 57727112241189) (lf 15033983072) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 7379562415175108132908) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 6124985639985762959368) (lf 6376054863) (lf 6376054863))) (node (node (lf 96217938911367) (lf 3440993) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049810471) (lf 8265096191712208519192) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668971721) (lf 7896071253637961613364) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 129751768203276) (lf 15638241477) (lf 15638241477))) (node (node (lf 118207768879251) (lf 878297595318222876) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 109961632350236) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 116561655005256) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040943791) (lf 8781623034677966864398) (lf 16040943791) (lf 16040943791))) (node (node (lf 103914386137229) (lf 13087653934) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564851) (lf 7084324435803647606824) (lf 1564851) (lf 1564851)) (node (lf 48934106505241) (lf 9932333076) (lf 48934106505241) (lf 48934106505241)) (node (lf 16510730430) (lf 11141120038) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 8560181070686570725444) (lf 13356032135)) (node (lf 57728185999369) (lf 711652309108768792) (lf 57728185999369) (lf 57728185999369)) (node (lf 47833655336967) (lf 1135001672419475500) (lf 47833655336967) (lf 47833655336967)) (node (lf 12986944728738600517712) (lf 7305649318299359805448) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 663561) (lf 3244399) (lf 663561) (lf 663561)) (node (lf 4362461225) (lf 8264852999531353325596) (lf 4362461225) (lf 4362461225)) (node (lf 59928820162629) (lf 123157382692916) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927719) (lf 7305739392490930634764) (lf 7449927719) (lf 7449927719))) (node (node (lf 7896026202252887867526) (lf 864777994370547742) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 6346436652957855711262) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771141) (lf 15033172046) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 7231862348601457147924) (lf 16577896691) (lf 16577896691))) (node (node (lf 999886538786652302) (lf 864791194952532022) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389107757) (lf 7896026211044618059816) (lf 8389107757) (lf 8389107757)) (node (lf 123709622493337) (lf 15570526312) (lf 123709622493337) (lf 123709622493337)) (node (lf 3514795) (lf 13154385988) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 130855172161606) (lf 286725)) (node (lf 319523) (lf 105558351306816) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 105564391079976) (lf 16980123837) (lf 16980123837)) (node (lf 1008925627905638552) (lf 16510050422) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 40134926082057) (lf 3293509) (lf 8560262135479863541828) (lf 40134926082057)) (node (lf 128105521160359) (lf 86871619387416) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575462789314) (lf 9298113870836938735660) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123710025179345) (lf 8560036922513145774088) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 12013707411) (lf 3309941) (lf 12013707411) (lf 12013707411)) (node (lf 532525) (lf 756690504405811228) (lf 532525) (lf 532525)) (node (lf 100344237589254090412032012) (lf 105565330604086) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 7674737324360576057356) (lf 15638257831) (lf 15638257831))) (node (node (lf 31337759301653) (lf 107212987547678) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 8264898036627138740254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 123159664394326) (lf 134704470204565) (lf 134704470204565)) (node (lf 1108019665060905138) (lf 7305739396888977145876) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1597579) (lf 3424537) (lf 135255500439656) (lf 1597579)) (node (lf 99517413499013) (lf 116561319460940) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 123156577386536) (lf 12953575599) (lf 12953575599)) (node (lf 1827027) (lf 1044936279022436408) (lf 1827027) (lf 1827027))) (node (node (lf 80396297311661228071944203) (lf 3408207) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15772000427) (lf 6715398552731947221016) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852101) (lf 7379562416274619760686) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925349) (lf 5534662810227242549260) (lf 1925349) (lf 1925349))) (node (node (lf 117108525670547) (lf 3244417) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987297813) (lf 6715398554930970476572) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465358) (lf 138550679928886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638241481) (lf 91268994875406) (lf 15638241481) (lf 15638241481))) (node (node (lf 101715094462601) (lf 878297596391964716) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974313) (lf 810734799445983262) (lf 101717107974313) (lf 101717107974313)) (node (lf 103366625961301253300994070) (lf 698140415009931276) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298262528114529304756) (lf 108861718052886) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 7969822192339821985828) (lf 11074084997)) (node (lf 100617059360903) (lf 1008922871206674499) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953567416) (lf 7822230229749414133804) (lf 12953567416) (lf 12953567416)) (node (lf 8389369885) (lf 7231754255613330292744) (lf 8389369885) (lf 8389369885))) (node (node (lf 94568470126730) (lf 3277145) (lf 94568470126730) (lf 94568470126730)) (node (lf 130303739076749) (lf 864774696439644184) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 1135002771931119662) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852597349) (lf 82472767504396) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822230220957885309060) (lf 1008913529116033048) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 100066027552796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 9298113881832055013440) (lf 1728595) (lf 1728595)) (node (lf 15906726061) (lf 7674728318260832927758) (lf 15906726061) (lf 15906726061))) (node (node (lf 221203) (lf 13087637548) (lf 221203) (lf 221203)) (node (lf 499739) (lf 963857187447865374) (lf 499739) (lf 499739)) (node (lf 8191327264458147414166) (lf 10403037198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889558125) (lf 134151425392676) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 972868787567788070) (lf 4764917767)) (node (lf 57728185999399) (lf 6346382606463792283672) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 8265006130714777223212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321375) (lf 101164197019656) (lf 15101321375) (lf 15101321375))) (node (node (lf 95668115988614) (lf 3162467) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015105872015) (lf 9298122867041077215256) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560226109437932765320) (lf 954862082686812212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 7305649320498383061004) (lf 16443547845) (lf 16443547845))) (node (node (lf 118209782161559) (lf 954852741669879836) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 1008892084881031196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 639052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040960233) (lf 91269397528596) (lf 16040960233) (lf 16040960233))) (node (node (lf 990895282651873420) (lf 900818886352986164) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1400987) (lf 94569274638376) (lf 1400987) (lf 1400987)) (node (lf 12691792317210438565912) (lf 11007123492) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1729453183732547648) (lf 127555697705016) (lf 1729453183732547648) (lf 1729453183732547648))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 118761215164496) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 12885450816) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 954855485617045544) (lf 12684992669) (lf 12684992669)) (node (lf 778333) (lf 747687708499165220) (lf 778333) (lf 778333))) (node (node (lf 110512261111943) (lf 3227975) (lf 936857582734803014) (lf 110512261111943)) (node (lf 128104447385737) (lf 92369177608216) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575395639430) (lf 138550008840236) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709958095064) (lf 828737106817253384) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7748434236364146507923) (lf 3342711) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 92369446043676) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114897932) (lf 963870381587398710) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781959) (lf 891789700623810572) (lf 16577781959) (lf 16577781959))) (node (node (lf 48932092846103) (lf 10940039198) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772813353) (lf 7084324430306089467934) (lf 31339772813353) (lf 31339772813353)) (node (lf 9002984002601856041108) (lf 129752774959212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724904574675183108148) (lf 7305793440084505690132) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1089541) (lf 3440925) (lf 135255903092846) (lf 1089541)) (node (lf 8412490009117514285188) (lf 622659) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 7084333445201925619756) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 1044942876092203076) (lf 1663131) (lf 1663131))) (node (node (lf 11476787339) (lf 3375445) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 95667712540696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 7896071250339426730030) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 6789041407241773760524) (lf 1925351) (lf 1925351))) (node (node (lf 117108525703317) (lf 756694357796782104) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740197) (lf 7895990175650529263644) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523156041) (lf 105558351380544) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449976939) (lf 114358739402766) (lf 7449976939) (lf 7449976939))) (node (node (lf 119307280490633) (lf 864785697394393132) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107875993) (lf 9297969747952281223198) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311441748167) (lf 828747552983023628) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684411689229664310) (lf 135249997512726) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 8707836070477622345764) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 1135023662652096579) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 614467) (lf 9297969755648862617644) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 9002641686692668473352) (lf 16980353237) (lf 16980353237))) (node (node (lf 3154239499) (lf 3440987) (lf 3154239499) (lf 3154239499)) (node (lf 1062952877763674252) (lf 954846689524023320) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147913) (lf 123156980039726) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 91268860657676) (lf 7315693637) (lf 7315693637))) (node (node (lf 47832447000599) (lf 1134996726496591896) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 864776895597117468) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 9298167925027583557696) (lf 16309199059) (lf 16309199059)) (node (lf 16980484269) (lf 7969885230639977381902) (lf 16980484269) (lf 16980484269))) (node (node (lf 1269899) (lf 864786796906020910) (lf 1269899) (lf 1269899)) (node (lf 1007679) (lf 10603839518) (lf 1007679) (lf 1007679)) (node (lf 9076798001593970114710) (lf 882790748645785614) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 107763280150566) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 936849886153408568) (lf 11208302727)) (node (lf 7046766629) (lf 702645109988229144) (lf 7046766629) (lf 7046766629)) (node (lf 1026937276696404162) (lf 900814488709169196) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1843297) (lf 118756383326216) (lf 1843297) (lf 1843297))) (node (node (lf 5435940877) (lf 3228009) (lf 5435940877) (lf 5435940877)) (node (lf 1071961176664260774) (lf 6346391615862070296604) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1663051) (lf 954862082686828596) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 738667313292935180) (lf 1892455) (lf 1892455))) (node (node (lf 100615985488007) (lf 10469531676) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091751) (lf 10469621788) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530437) (lf 1135023662652096588) (lf 119311307530437) (lf 119311307530437)) (node (lf 130857723298000) (lf 114359142055956) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10551816850382935736334) (lf 963869282075697204) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575917) (lf 7895990182247599030312) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509781) (lf 13288128539) (lf 123709622509781) (lf 123709622509781)) (node (lf 3187075) (lf 12349079608) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 135253889826896) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 109956397858883) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 963862685006020648) (lf 1564735) (lf 1564735)) (node (lf 778323) (lf 1044925283906158628) (lf 778323) (lf 778323))) (node (node (lf 110512261243017) (lf 3457353) (lf 8560262142076933308496) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 6715389545532692463640) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 7896017207143898185774) (lf 57729259987013) (lf 57729259987013)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877))) (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 7084324429206577840156) (lf 12282388627) (lf 12282388627)) (node (lf 61028197556295) (lf 963870381587415094) (lf 61028197556295) (lf 61028197556295)) (node (lf 1621353597059760200) (lf 972854493916626956) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 48932092846089) (lf 774711505823563816) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772715033) (lf 8264916051025648255006) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106587207) (lf 828747552714588168) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664461525) (lf 7969885233938512265236) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 16509829238) (lf 1409392645)) (node (lf 30239724216359) (lf 116561319460942) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564831) (lf 7895990184446622285868) (lf 1564831) (lf 1564831)) (node (lf 6510321741) (lf 1062958374113345606) (lf 6510321741) (lf 6510321741))) (node (node (lf 5167620109) (lf 3539285) (lf 5167620109) (lf 5167620109)) (node (lf 3020201997) (lf 98966247473176) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874249) (lf 109962840309806) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 8559928838321111941132) (lf 1990891) (lf 1990891))) (node (node (lf 99516339626117) (lf 819744752580083736) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 7084360458003596869660) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436465225) (lf 12885524544) (lf 5436465225) (lf 5436465225)) (node (lf 16040943787) (lf 134149948997646) (lf 16040943787) (lf 16040943787))) (node (node (lf 972861642219094152) (lf 94568939356204) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288604825) (lf 100066161770526) (lf 106115288604825) (lf 106115288604825)) (node (lf 135804250415303) (lf 972862741059141644) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 91270471270436) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 8560118003799113007142) (lf 1006706695)) (node (lf 2751782949) (lf 1135024762163740739) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 7822239236948668891180) (lf 1663171) (lf 1663171)) (node (lf 6510338135) (lf 7969633025762309292040) (lf 6510338135) (lf 6510338135))) (node (node (lf 43433863536651) (lf 3318163) (lf 43433863536651) (lf 43433863536651)) (node (lf 3154436111) (lf 963853888912998424) (lf 3154436111) (lf 3154436111)) (node (lf 128107668906181) (lf 100067638165556) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 114358605185036) (lf 6778560549) (lf 6778560549))) (node (node (lf 84023517546404981246148614) (lf 774708756574732316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 105563585773596) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 1008916274136858696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1648378493627318318) (lf 8560226076996030562318) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10478164998020038606868) (lf 107214061289518) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548467) (lf 123155906297886) (lf 1548467) (lf 1548467)) (node (lf 48934106603545) (lf 1044920335231418382) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104060407996) (lf 127554489745446) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 1044936277210497080) (lf 13355835527)) (node (lf 3825541129) (lf 9297861658262689251352) (lf 3825541129) (lf 3825541129)) (node (lf 1026937276495052932) (lf 963864884029259820) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 70925010313297) (lf 9127854088) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 106505) (lf 3195245) (lf 106505) (lf 106505)) (node (lf 3154485289) (lf 711654508132024348) (lf 3154485289) (lf 3154485289)) (node (lf 128656485138570) (lf 116560312827956) (lf 128656485138570) (lf 128656485138570)) (node (lf 7047274535) (lf 8707610877302113878028) (lf 7047274535) (lf 7047274535))) (node (node (lf 6715326495144419672198) (lf 783715955963707422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418983) (lf 117658213859356) (lf 135801968418983) (lf 135801968418983)) (node (lf 117112149942421) (lf 16912449612) (lf 117112149942421) (lf 117112149942421)) (node (lf 15973810384) (lf 134150351650836) (lf 15973810384) (lf 15973810384))) (node (node (lf 105014031999119) (lf 12080144436) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074909) (lf 98967321215016) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509721) (lf 14496235547) (lf 123709622509721) (lf 123709622509721)) (node (lf 3350935) (lf 127556503011396) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3293463) (lf 135254426697816) (lf 1335431)) (node (lf 125905692598437) (lf 1135017068199903304) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 8265096200508301541416) (lf 4228309039) (lf 4228309039)) (node (lf 1827037) (lf 936839992360697894) (lf 1827037) (lf 1827037))) (node (node (lf 7379454317793297612932) (lf 3457357) (lf 1062968267906056280) (lf 7379454317793297612932)) (node (lf 1400875) (lf 7822194189957278826520) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 7896026214343152943150) (lf 44535120453641) (lf 44535120453641)) (node (lf 843843) (lf 7969930263337716285448) (lf 843843) (lf 843843))) (node (node (lf 86321931657363) (lf 3473789) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412517) (lf 7822194192156302082076) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028197523471) (lf 116560447045686) (lf 61028197523471) (lf 61028197523471)) (node (lf 1621353597059530792) (lf 666610818766503950) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10330573028832560971784) (lf 11275624488) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 7895990176750040891422) (lf 35737953443865) (lf 35737953443865)) (node (lf 47834326425623) (lf 1044920334828765192) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041812513980628) (lf 90170020102166) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 8560036937906308562980) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 639043) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115624304824) (lf 6715425585324827770924) (lf 106115624304824) (lf 106115624304824)) (node (lf 8389369941) (lf 118755846742104) (lf 8389369941) (lf 8389369941))) (node (node (lf 95118293049477) (lf 3473751) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238057828838834188) (lf 7822239225953552613400) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502125765) (lf 1135002771931103278) (lf 119310502125765) (lf 119310502125765)) (node (lf 1597603) (lf 639588121490604044) (lf 1597603) (lf 1597603))) (node (node (lf 7822122132367603810436) (lf 107212584894488) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460773) (lf 7084369465202851627036) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510223437) (lf 1008911876090347584) (lf 6510223437) (lf 6510223437)) (node (lf 13429788191944845590604) (lf 9002758783581515202574) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 972878684850651272) (lf 954857684640227372) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495894168) (lf 900806792127774750) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 135804653068487) (lf 1071941932861472780) (lf 135804653068487) (lf 135804653068487)) (node (lf 1024123) (lf 114360215797796) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1543626759) (lf 3375413) (lf 8560181054193896308774) (lf 1543626759)) (node (lf 3825541159) (lf 1135030259721961539) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 864785691555921964) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376054815) (lf 6789068426640514777096) (lf 6376054815) (lf 6376054815))) (node (node (lf 783713206178758790) (lf 3473761) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026049777679) (lf 116558433779736) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013001) (lf 8265006135112823734324) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241445) (lf 134149814779916) (lf 15638241445) (lf 15638241445))) (node (node (lf 100615985504407) (lf 810737553593761820) (lf 100615985504407) (lf 100615985504407)) (node (lf 93694038668630720082395158) (lf 9298059818845317169180) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610181) (lf 117661166649416) (lf 64327403610181) (lf 64327403610181)) (node (lf 1958119) (lf 9003056021156922195982) (lf 1958119) (lf 1958119))) (node (node (lf 121506572181645) (lf 1135014320159031342) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564843) (lf 7379472340983537303592) (lf 1564843) (lf 1564843)) (node (lf 53332287332425) (lf 747682760227078164) (lf 53332287332425) (lf 53332287332425)) (node (lf 16510599358) (lf 107764488110136) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1122313) (lf 3522881) (lf 891820486949388356) (lf 1122313)) (node (lf 101716168335525) (lf 711652309242986520) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217821735768226848834) (lf 963864884029276204) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 12987084341976450695256) (lf 8560027915313891016712) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1225023080049508360) (lf 3285391) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 385065) (lf 86871887822876) (lf 385065) (lf 385065)) (node (lf 44535388872717) (lf 138550545711156) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 7305793435686459179020) (lf 6912794663) (lf 6912794663))) (node (node (lf 7896026205551489900678) (lf 86866519416862) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 6420223629252828135454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 16912449614) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 7969732111551181389844) (lf 16443662547) (lf 16443662547))) (node (node (lf 999903581552459926) (lf 12215148598) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107741) (lf 8264961092519480180776) (lf 8389107741) (lf 8389107741)) (node (lf 119311307448473) (lf 15838961772) (lf 119311307448473) (lf 119311307448473)) (node (lf 3547567) (lf 114362497499206) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 134153707094086) (lf 548869)) (node (lf 1351843) (lf 954868679756505152) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 900812289551695912) (lf 12685058221) (lf 12685058221)) (node (lf 977398781112287384) (lf 16509788278) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 972885280242204740) (lf 79791760605869319544422404)) (node (lf 128104447402121) (lf 9297870665461944008728) (lf 128104447402121) (lf 128104447402121)) (node (lf 963880284776317062) (lf 8265105209906579554348) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 123709890961617) (lf 9002758780282980319240) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 14161191059) (lf 3162487) (lf 14161191059) (lf 14161191059)) (node (lf 532521) (lf 7822176177757792567324) (lf 532521) (lf 532521)) (node (lf 100344827885064449117683724) (lf 9298023804341949300790) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577847527) (lf 7969885229540465754124) (lf 16577847527) (lf 16577847527))) (node (node (lf 48929945346069) (lf 954849988058832926) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 92369580261406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 138552827412566) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 7969822183543728963604) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335443) (lf 3522841) (lf 15570305128) (lf 1335443)) (node (lf 125906229502117) (lf 117653516156995) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 9298167911833444024360) (lf 12953575583) (lf 12953575583)) (node (lf 1827019) (lf 891820488761327684) (lf 1827019) (lf 1827019))) (node (node (lf 9597722763) (lf 3440975) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 783709903281045528) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 864786791067549742) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 78074720927756) (lf 1990885) (lf 1990885))) (node (node (lf 117110136283283) (lf 3277185) (lf 117110136283283) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 7084333436405832597532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929432590) (lf 900825483691229248) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638241449) (lf 101164599672846) (lf 15638241449) (lf 15638241449))) (node (node (lf 119307280507017) (lf 810742501865848876) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 810734799580200990) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215151126) (lf 10403020812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041811574325428) (lf 114359276273686) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 8560118002699601379364) (lf 13221568645)) (node (lf 127005875364007) (lf 14228414548) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953551032) (lf 7896017206044386557996) (lf 12953551032) (lf 12953551032)) (node (lf 15101305045) (lf 7305541231908302716936) (lf 15101305045) (lf 15101305045))) (node (node (lf 774704907278172292) (lf 3293529) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 846771849111306380) (lf 105563317338136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455614601) (lf 116559910174766) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 7231799293808627335180) (lf 7047258181) (lf 7047258181))) (node (node (lf 1237015) (lf 10939990040) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 9297978754052024352796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 117660629778496) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 7969876223440722624526) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1286299) (lf 1135001672419401772) (lf 1286299) (lf 1286299)) (node (lf 1007677) (lf 10603823134) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571222) (lf 9530466318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889558077) (lf 135250937036836) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4765048839) (lf 3178809) (lf 1044926381605847078) (lf 4765048839)) (node (lf 57727112241161) (lf 6420169582758764707864) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 105564659515436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827031) (lf 107761266884616) (lf 1827031) (lf 1827031))) (node (node (lf 783713206178758790) (lf 3195235) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458746023) (lf 123155503644696) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262138234951729288) (lf 963869282075770932) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 7969732107153134878732) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615985488019) (lf 954848888547205148) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730988573316399126) (lf 10469605404) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762089264516544363790356) (lf 138546787237964) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040960209) (lf 101165002326036) (lf 16040960209) (lf 16040960209))) (node (node (lf 8117414155484147122316) (lf 98961147322420) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855787295240175770) (lf 9297933724652820332584) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 12691760790363645214744) (lf 13153894427) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 211114890362944) (lf 129754720993336) (lf 211114890362944) (lf 211114890362944))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 127557308317776) (lf 1106053)) (node (lf 1351717) (lf 13087801408) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 1008898681950797864) (lf 16980091053) (lf 16980091053)) (node (lf 761939) (lf 828752501791981604) (lf 761939) (lf 761939))) (node (node (lf 92919001325701) (lf 3293511) (lf 8560262136579375169606) (lf 92919001325701)) (node (lf 128105521160329) (lf 9297915701458217795608) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 7084360467899201519662) (lf 1646665) (lf 1646665)) (node (lf 123709958095056) (lf 7305793433487435923464) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 9297915703657241051164) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806791) (lf 1008906378532192310) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577781927) (lf 8707800028486463782924) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759285257) (lf 10603749406) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 774706002426953758) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002017000365523092) (lf 698134917183275016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 7674728321559367811092) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 15972958318) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 1597516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564855) (lf 783720898263105580) (lf 1564855) (lf 1564855)) (node (lf 999920077649821850) (lf 1062957274601717828) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 13624270987) (lf 3391829) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 9297942723055982067736) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 7231763265011608305676) (lf 1990887) (lf 1990887))) (node (node (lf 99516071190661) (lf 774708756306296856) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 8264925057125391384604) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412365) (lf 954868679756578880) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040960235) (lf 118756785979406) (lf 16040960235) (lf 16040960235))) (node (node (lf 119309428007061) (lf 864785690951942188) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703145) (lf 7084369466302363254814) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441748119) (lf 882790748511567884) (lf 119311441748119) (lf 119311441748119)) (node (lf 13798700558169410289718) (lf 10067378198) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 8781623046772594769956) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 14362632278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 680003) (lf 7084369473998944649260) (lf 680003) (lf 680003)) (node (lf 14832803997) (lf 78074452492296) (lf 14832803997) (lf 14832803997))) (node (node (lf 3154370575) (lf 3473755) (lf 3154370575) (lf 3154370575)) (node (lf 8707709974640019669132) (lf 963853888912982040) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013061) (lf 138550143057966) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693605) (lf 101164465455116) (lf 7315693605) (lf 7315693605))) (node (node (lf 47832446984211) (lf 1134990677303123992) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772796967) (lf 7822284264148849655836) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 138551351017536) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590573) (lf 8560181040999756775438) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1286173) (lf 900827139535339566) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 116558836432926) (lf 417835) (lf 417835)) (node (lf 1777753) (lf 891797947900542990) (lf 1777753) (lf 1777753)) (node (lf 139104597410012) (lf 108862791794726) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 8707836081472738623544) (lf 13355786375)) (node (lf 31338833158153) (lf 7895909108658213191704) (lf 31338833158153) (lf 31338833158153)) (node (lf 954873085387358340) (lf 109962706092076) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 53332690018385) (lf 127552476479496) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 122889) (lf 3260777) (lf 122889) (lf 122889)) (node (lf 1071952929991475342) (lf 6420178592157042720796) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5302231115) (lf 963869282075787316) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 7231871351402665394188) (lf 7449944167) (lf 7449944167))) (node (node (lf 118208171532423) (lf 13087506460) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 8265096193911231774748) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 14362001484) (lf 134704738771155) (lf 134704738771155)) (node (lf 15973843176) (lf 118757188632596) (lf 15973843176) (lf 15973843176))) (node (node (lf 10551960965571011592206) (lf 1008905279020490804) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575901) (lf 8264925063722461151272) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764553) (lf 13288824902) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195139) (lf 108864805060676) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 13959692368) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 963880277192015939) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592311) (lf 1008898681950814248) (lf 4362592311) (lf 4362592311)) (node (lf 778315) (lf 1062939682415673380) (lf 778315) (lf 778315))) (node (node (lf 756688309476966532) (lf 3375437) (lf 972891877311971408) (lf 756688309476966532)) (node (lf 8560118005452542083208) (lf 7084324427007554584600) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 8264952088618760306734) (lf 40136939708425) (lf 40136939708425)) (node (lf 827459) (lf 7674737322161552801800) (lf 827459) (lf 827459))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308953267) (lf 7379472334386467536924) (lf 16308953267) (lf 16308953267)) (node (lf 43435743043599) (lf 1008906378532208694) (lf 43435743043599) (lf 43435743043599)) (node (lf 1621353597059760168) (lf 9003056020057410568204) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10330428896601853558792) (lf 878296496611885096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542185) (lf 94568603549726) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254343) (lf 882790748243132424) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 8560181044298291658772) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 6789149506826970382372) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 117653516173379) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581121) (lf 8264925065921484406828) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 1071965573368102982) (lf 8389402717) (lf 8389402717))) (node (node (lf 5167751181) (lf 3359063) (lf 5167751181) (lf 5167751181)) (node (lf 7315234853) (lf 9297969744653746339864) (lf 7315234853) (lf 7315234853)) (node (lf 57730333745161) (lf 95662746730542) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925283) (lf 8707502790911056789516) (lf 1925283) (lf 1925283))) (node (node (lf 117108525670533) (lf 864780748853870616) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025317) (lf 810733699934355484) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223439) (lf 1135012667535753280) (lf 6510223439) (lf 6510223439)) (node (lf 1071986469458493610) (lf 135249460641806) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 972878684850667668) (lf 107213927055404) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495992488) (lf 864777995108745246) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441649815) (lf 1044920335097200652) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 101166076067876) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 828753599491670054) (lf 1543577607)) (node (lf 31338833174565) (lf 15033720928) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 8264961094718503436332) (lf 1728707) (lf 1728707)) (node (lf 6510338127) (lf 81372987424776) (lf 6510338127) (lf 6510338127))) (node (node (lf 43433863667727) (lf 3375457) (lf 43433863667727) (lf 43433863667727)) (node (lf 7449468967) (lf 10201186328) (lf 7449468967) (lf 7449468967)) (node (lf 119310502109321) (lf 864790089602433076) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 118756651761676) (lf 15906709733) (lf 15906709733))) (node (node (lf 87421443301523) (lf 774704902311346204) (lf 87421443301523) (lf 87421443301523)) (node (lf 30239992635415) (lf 9298023790048298139676) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 13422411848) (lf 1744981) (lf 1744981)) (node (lf 13503516619794991923246) (lf 9002947934765865107470) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10478164998020038606860) (lf 11678277678) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548459) (lf 138549069316126) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 1062934733740933134) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139544861982818492) (lf 130853024677926) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 7674737355146901635140) (lf 11208417415)) (node (lf 7046897705) (lf 6346391613663047041048) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 1008900880974053420) (lf 1630279) (lf 1630279)) (node (lf 70925010280529) (lf 6125057697579801018376) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 5435924489) (lf 3244397) (lf 5435924489) (lf 5435924489)) (node (lf 4362461229) (lf 711654508266242076) (lf 4362461229) (lf 4362461229)) (node (lf 44535388921925) (lf 9298113875234985246772) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986864231) (lf 747674512547692556) (lf 7986864231) (lf 7986864231))) (node (node (lf 7895918115861830975622) (lf 878297595452440606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 123155772080156) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007239381) (lf 14227767374) (lf 134705007239381) (lf 134705007239381)) (node (lf 15839592656) (lf 135249863294996) (lf 15839592656) (lf 15839592656))) (node (node (lf 122606218043535) (lf 13087703092) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389107765) (lf 7379517376979811090472) (lf 8389107765) (lf 8389107765)) (node (lf 119311441666201) (lf 14496784472) (lf 119311441666201) (lf 119311441666201)) (node (lf 3449251) (lf 134153572876356) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 3326231) (lf 14496563288) (lf 1597575)) (node (lf 99517145063557) (lf 5235114051) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309023) (lf 116559507521576) (lf 4228309023) (lf 4228309023)) (node (lf 1810643) (lf 1044926383417786406) (lf 1810643) (lf 1810643))) (node (node (lf 900812294652502150) (lf 3490125) (lf 1071975467160813656) (lf 900812294652502150)) (node (lf 3154485291) (lf 7895981166252251250712) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 8264961095818015064110) (lf 57730333745223) (lf 57730333745223)) (node (lf 942147) (lf 8560226073697495678984) (lf 942147) (lf 942147))) (node (node (lf 99516071190675) (lf 3506557) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 7895981168451274506268) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465414) (lf 8265105215404137693238) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1621353596925313064) (lf 82472901722126) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 84122774184073) (lf 11274838056) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511025036863824265240) (lf 8264925058224903012382) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232641372183) (lf 1062934733338279944) (lf 52232641372183) (lf 52232641372183)) (node (lf 1135041812513980596) (lf 91269531746326) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 9002758795676143108132) (lf 4630814725)) (node (lf 100617059377319) (lf 1597518) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115624304824) (lf 7084360466799689891884) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241820701) (lf 1062977065811017832) (lf 6241820701) (lf 6241820701))) (node (node (lf 774704907278172292) (lf 3539287) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739125925) (lf 8264961083723387158552) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 963865983540903982) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 81373255860236) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7822230220957885309074) (lf 954852741401444376) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 819740899189112860) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 12885540928) (lf 6510223433) (lf 6510223433)) (node (lf 13429788191944845590572) (lf 7674674275065304383502) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1269787) (lf 1008900880973979692) (lf 1269787) (lf 1269787)) (node (lf 864792845361676440) (lf 7896107270340352737310) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 122609976533143) (lf 1107970729880502284) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007731) (lf 118758262374436) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 8560262118987189125158) (lf 2617368583)) (node (lf 2751782921) (lf 16912769148) (lf 2751782921) (lf 2751782921)) (node (lf 97926681115943860034904130) (lf 864785691690139692) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6375989279) (lf 82472499068936) (lf 6375989279) (lf 6375989279))) (node (node (lf 86871016292486) (lf 3490145) (lf 86871016292486) (lf 86871016292486)) (node (lf 96218744414351) (lf 9298113859841822457880) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035209) (lf 105565196386356) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 135249326424076) (lf 16443613413) (lf 16443613413))) (node (node (lf 118208171548823) (lf 864776894858919964) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 85767142080540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 123158724870216) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 1098956382994857998) (lf 16040911023) (lf 16040911023))) (node (node (lf 846763051944411276) (lf 819754099167117364) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 774711499985092648) (lf 1564827) (lf 1564827)) (node (lf 53332287332377) (lf 882790749048438804) (lf 53332287332377) (lf 53332287332377)) (node (lf 15973728446) (lf 108863999754296) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 2751668233) (lf 3547567) (lf 7969930296323065118788) (lf 2751668233)) (node (lf 92919941079177) (lf 7822131139562495524888) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 1008900880974069804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12987084341976450695248) (lf 9002749773083725561864) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1543675923) (lf 3309935) (lf 1543675923) (lf 1543675923)) (node (lf 532527) (lf 9297870667660967264284) (lf 532527) (lf 532527)) (node (lf 59928820162573) (lf 864791189114060854) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 7969876222341210996748) (lf 16040927463) (lf 16040927463))) (node (node (lf 7896026205551422750854) (lf 107212987531294) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 7084306415907579953182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771093) (lf 117661971955796) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 8560027921910960783380) (lf 16443662515) (lf 16443662515))) (node (node (lf 999903581552459918) (lf 12214362166) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 100066832859176) (lf 12953559221) (lf 12953559221)) (node (lf 123709622395033) (lf 15973179502) (lf 123709622395033) (lf 123709622395033)) (node (lf 3383707) (lf 118760544075846) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548871) (lf 3457291) (lf 135253218738246) (lf 548871)) (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 7896107275837910876200) (lf 12685058205) (lf 12685058205)) (node (lf 1008925627905540248) (lf 1269888) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 92919001325703) (lf 3162439) (lf 7969930297422576746566) (lf 92919001325703)) (node (lf 101716168319113) (lf 756688305382555672) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035937878814244998) (lf 117659287601196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1013431976714764496) (lf 747672313524437000) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 1369129474180087848) (lf 7895963154052764991516) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 100344827939109294114947084) (lf 109963377180726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 8707754992490189996044) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759301641) (lf 963857187447791646) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515577) (lf 6420241643651337650206) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 138553498501216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329415253) (lf 8560117993903508357140) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1597587) (lf 3375389) (lf 135255768875116) (lf 1597587)) (node (lf 6641602578041397330052) (lf 123151745384515) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581247) (lf 138549740404776) (lf 1581247) (lf 1581247)) (node (lf 1826971) (lf 936856485035114564) (lf 1826971) (lf 1826971))) (node (node (lf 11476770955) (lf 3457359) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 7822203197156533583896) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 864786791201767470) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 6051171644292049518604) (lf 1876163) (lf 1876163))) (node (node (lf 86321931657349) (lf 734172511369134104) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 783712102170083356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644899552838074382) (lf 900825483825446976) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15638012073) (lf 107761669537806) (lf 15638012073) (lf 15638012073))) (node (node (lf 119309428007063) (lf 810742495423397932) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719529) (lf 8264952079822667284510) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511405016791359471638) (lf 738675560435449868) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 118757322850326) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 8560181053094384680996) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 14227767363) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 565315) (lf 8264952087519248678956) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 7969624018563054534664) (lf 16980386013) (lf 16980386013))) (node (node (lf 94568470126724) (lf 3359067) (lf 94568470126724) (lf 94568470126724)) (node (lf 1062952877763674276) (lf 109961363914776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906183) (lf 8265105211006091182126) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258149) (lf 675616918509633548) (lf 7047258149) (lf 7047258149))) (node (node (lf 30238650343447) (lf 10201096216) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 7379562406379015110684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933395) (lf 9298122889031309770816) (lf 5704933395) (lf 5704933395)) (node (lf 16980484325) (lf 8560172033800502018062) (lf 16980484325) (lf 16980484325))) (node (node (lf 1302683) (lf 819750800632234030) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 1134993975838081054) (lf 516147) (lf 516147)) (node (lf 9076770979996205891734) (lf 738675560569667598) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852675792889672658288700) (lf 11006902308) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 7969876246530466807864) (lf 9597689991)) (node (lf 3825541157) (lf 6641530511643681980440) (lf 3825541157) (lf 3825541157)) (node (lf 125908377215173) (lf 9298023798844391161900) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038111) (lf 108860778528776) (lf 14967038111) (lf 14967038111))) (node (node (lf 1006739465) (lf 3178857) (lf 1006739465) (lf 1006739465)) (node (lf 131403384938639) (lf 9298167903037351002136) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769480) (lf 12080218164) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 8707601870102859120652) (lf 15369543845) (lf 15369543845))) (node (node (lf 118208171532435) (lf 963856087936163868) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957927) (lf 1134992876326453276) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 963886874261880908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040927441) (lf 107762072190996) (lf 16040927441) (lf 16040927441))) (node (node (lf 1302559) (lf 98961281540148) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 7084333443002902364200) (lf 1548349) (lf 1548349)) (node (lf 12691792317210438467608) (lf 13154607172) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1729453183732547648) (lf 134152767569976) (lf 1729453183732547648) (lf 1729453183732547648))))) (node (node (node (node (lf 1138821) (lf 3522835) (lf 130855843250256) (lf 1138821)) (node (lf 29140078370853) (lf 1135012667535679552) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091037) (lf 11274911784) (lf 16980091037) (lf 16980091037)) (node (lf 761931) (lf 882795697320525860) (lf 761931) (lf 761931))) (node (node (lf 110511187370117) (lf 3342663) (lf 9002983994349209714758) (lf 110511187370117)) (node (lf 828755251310133384) (lf 6420241640352802766872) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453701) (lf 810743595539005486) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709958062288) (lf 7674728314962298044424) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 29139004497941) (lf 3187075) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 6420241642551826022428) (lf 12148170899) (lf 12148170899)) (node (lf 44535523106831) (lf 12214435894) (lf 44535523106831) (lf 44535523106831)) (node (lf 15503777959) (lf 8707836057283482812428) (lf 15503777959) (lf 15503777959))) (node (node (lf 48929945329673) (lf 13087522846) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558569) (lf 774706002561171486) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834291348) (lf 698139315229851656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664576181) (lf 8560172037099036901396) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 135256305746036) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 138546787221571) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 783720898397323308) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 107760730464324) (lf 1810525) (lf 1810525))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 3020251173) (lf 7084360455804573614104) (lf 3020251173) (lf 3020251173)) (node (lf 57730333810761) (lf 105564793733166) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892547) (lf 7305550241306580729868) (lf 1892547) (lf 1892547))) (node (node (lf 117108257235077) (lf 878297595049787416) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573461) (lf 95667980976156) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465229) (lf 963875879145537600) (lf 5436465229) (lf 5436465229)) (node (lf 15906726091) (lf 127552879132686) (lf 15906726091) (lf 15906726091))) (node (node (lf 119309428007049) (lf 900814488306286627) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703129) (lf 819741998700740638) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610110881991) (lf 891797947766325260) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880279) (lf 7969885235038023893014) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221666949) (lf 3260711) (lf 972867688056160292) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 14362001475) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 819749695282135084) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 7231763262812585050120) (lf 16980353181) (lf 16980353181))) (node (node (lf 5301854223) (lf 3490139) (lf 5301854223) (lf 5301854223)) (node (lf 1062952877763625100) (lf 10201169944) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107132035269) (lf 819754093328646196) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 107761535320076) (lf 7852564549) (lf 7852564549))) (node (node (lf 47832447049751) (lf 878288799225069596) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 7896071240443822080028) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 13422395464) (lf 16309215443) (lf 16309215443)) (node (lf 1135037413930598572) (lf 9002902898769591320590) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10478020865789331144716) (lf 107214061273134) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558540946620442) (lf 8265105202209998159902) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348821) (lf 936833944174329870) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104597409980) (lf 114360350015526) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 10134610055) (lf 3440955) (lf 8781623057767711047736) (lf 10134610055)) (node (lf 57728185999397) (lf 8264843990133075312664) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026930679425286276) (lf 94563235102764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 70925010329689) (lf 134149546344456) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 5435940873) (lf 3309929) (lf 5435940873) (lf 5435940873)) (node (lf 1071961176664260750) (lf 6641539521041959993372) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5302214667) (lf 12080234548) (lf 5302214667) (lf 5302214667)) (node (lf 7986815079) (lf 7305658327697637818380) (lf 7986815079) (lf 7986815079))) (node (node (lf 118209782210711) (lf 774708756708950046) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 116558702215196) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 1135024762163740748) (lf 119311307530389) (lf 119311307530389)) (node (lf 130857723298000) (lf 127553281785876) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10551960982613777399830) (lf 1008913530995081268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 95668786282536) (lf 8389140541) (lf 8389140541)) (node (lf 119311441764505) (lf 13288562758) (lf 119311441764505) (lf 119311441764505)) (node (lf 3219847) (lf 114362363281476) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 127557845188696) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 13422362691) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 11274928168) (lf 4362592303) (lf 4362592303)) (node (lf 680011) (lf 882796796832153638) (lf 680011) (lf 680011))) (node (node (lf 900803497552822404) (lf 3391821) (lf 1044953869396541528) (lf 900803497552822404)) (node (lf 1044936279962468488) (lf 774702703892070424) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852103) (lf 98967723868206) (lf 48933703852103) (lf 48933703852103)) (node (lf 827427) (lf 7969885227341442498568) (lf 827427) (lf 827427))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8929043885775664726162) (lf 774704902915325980) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61029271330887) (lf 12214452278) (lf 61029271330887) (lf 61029271330887)) (node (lf 13282128667113555558440) (lf 1062926486464200716) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10330573028832560988180) (lf 878297596123529256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542169) (lf 9297933719155262193694) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106488855) (lf 891797947497889800) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664330421) (lf 8560226080294565445652) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 7305658340891777351716) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 123151745400899) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8657575993) (lf 95669054717996) (lf 8657575993) (lf 8657575993)) (node (lf 6510321693) (lf 1071971070926241872) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217805837) (lf 3408215) (lf 42334217805837) (lf 42334217805837)) (node (lf 7315234829) (lf 7084369463003828371480) (lf 7315234829) (lf 7315234829)) (node (lf 99135164195684672269221896) (lf 954858784151928878) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 8781289767206029213708) (lf 1990851) (lf 1990851))) (node (node (lf 117110136348821) (lf 107212584878104) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025301) (lf 8264952078723155656732) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 954868679756595264) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941613) (lf 9530507278) (lf 1941613) (lf 1941613))) (node (node (lf 7969822186296669536392) (lf 94568939372588) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845495992472) (lf 8265006123018195828766) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415255) (lf 1062926485121359884) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 107763145932836) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 7969876236634862157862) (lf 2617319431)) (node (lf 22542605918217) (lf 15033172035) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 100067101294636) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 6051198663690790535176) (lf 6510338079) (lf 6510338079))) (node (node (lf 96217938911371) (lf 3408225) (lf 96217938911371) (lf 96217938911371)) (node (lf 7449468943) (lf 1134990677303214104) (lf 7449468943) (lf 7449468943)) (node (lf 128106595131529) (lf 864790089736650804) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 127552744914956) (lf 16443580645) (lf 16443580645))) (node (node (lf 100615582834835) (lf 878296495806578716) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 900805692616146972) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972369477) (lf 7896161336625625464904) (lf 48933972369477) (lf 48933972369477)) (node (lf 1958123) (lf 8560262105793049591822) (lf 1958123) (lf 1958123))) (node (node (lf 85837127663780156267462668) (lf 11677491246) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 6420241649148895789096) (lf 1548443) (lf 1548443)) (node (lf 53332287348761) (lf 1071941932995690510) (lf 53332287348761) (lf 53332287348761)) (node (lf 16510730462) (lf 135251071254566) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 7969885260326791331908) (lf 13355901063)) (node (lf 7046766601) (lf 6420178589958019465240) (lf 7046766601) (lf 7046766601)) (node (lf 47834058006599) (lf 11543347244) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194929471084095537232) (lf 6789140484234552836104) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 663565) (lf 3309933) (lf 663565) (lf 663565)) (node (lf 385069) (lf 7822131141761518780444) (lf 385069) (lf 385069)) (node (lf 42336231399437) (lf 117659824472116) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927751) (lf 7231952416195958210572) (lf 7449927751) (lf 7449927751))) (node (node (lf 7896026205551489900690) (lf 810734798842003486) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802505322663) (lf 138548935098396) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510599237781) (lf 14362001486) (lf 121510599237781) (lf 121510599237781)) (node (lf 1990771) (lf 9933160468) (lf 1990771) (lf 1990771))) (node (node (lf 855771350710796430) (lf 1135006070465912884) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 819747496393097256) (lf 4094009373) (lf 4094009373)) (node (lf 123709622493385) (lf 14496522328) (lf 123709622493385) (lf 123709622493385)) (node (lf 3482023) (lf 135253084520516) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 130857453863016) (lf 1204363)) (node (lf 125906229469349) (lf 13086867532) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 8265105207707556298792) (lf 4228243487) (lf 4228243487)) (node (lf 1810635) (lf 1062940781927301158) (lf 1810635) (lf 1810635))) (node (node (lf 900812294652502148) (lf 3539277) (lf 1108004264179843160) (lf 900812294652502148)) (node (lf 11745468587) (lf 94568200896536) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 100067235512366) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 8560262102494514708488) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117108257235091) (lf 3539325) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864357) (lf 94568469331996) (lf 64325255864357) (lf 64325255864357)) (node (lf 100948774286038799349235726) (lf 117659958689846) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15638257865) (lf 9002686725987477143566) (lf 15638257865) (lf 15638257865))) (node (node (lf 101715094462613) (lf 13087604776) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511056563710483300376) (lf 95668115193886) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 65426780905495) (lf 698136016963354636) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513849524) (lf 101165136543766) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 747687706687225892) (lf 9463472261)) (node (lf 127005338443943) (lf 138546787237955) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115624304824) (lf 810742496027377708) (lf 106115624304824) (lf 106115624304824)) (node (lf 8389369933) (lf 1071986464089030764) (lf 8389369933) (lf 8389369933))) (node (node (lf 85771370446980) (lf 3178841) (lf 85771370446980) (lf 85771370446980)) (node (lf 103915460010125) (lf 100065759117336) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 1008901980485697582) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 7305577262904345001996) (lf 1876069) (lf 1876069))) (node (node (lf 7822230218758660702340) (lf 954846689523949592) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 7822239228152575868956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 1135012667535769664) (lf 15101206729) (lf 15101206729)) (node (lf 13429720636300764741676) (lf 9002839848374808018958) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 237595) (lf 11544059948) (lf 237595) (lf 237595)) (node (lf 516157) (lf 109961766567966) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 698139315632504846) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007723) (lf 127554355527716) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4764852231) (lf 3506485) (lf 8707836071577133973542) (lf 4764852231)) (node (lf 7046766631) (lf 16912449603) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 7822284272944942678060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321431) (lf 90169080578056) (lf 15101321431) (lf 15101321431))) (node (node (lf 95667109314694) (lf 3514795) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403384971431) (lf 8265105198911463276568) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906121) (lf 9298023803242437673012) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676933) (lf 9396289548) (lf 15906676933) (lf 15906676933))) (node (node (lf 100615582834823) (lf 900805692213452828) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 954848888547278876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 138551887888456) (lf 64327403610133) (lf 64327403610133)) (node (lf 1958063) (lf 82473304375316) (lf 1958063) (lf 1958063))) (node (node (lf 990878240020267148) (lf 864790095440904244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 7895981175048344272936) (lf 1466539) (lf 1466539)) (node (lf 48933972287513) (lf 1044920335634071572) (lf 48933972287513) (lf 48933972287513)) (node (lf 135255903944894) (lf 114361557975096) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 4899151881) (lf 3178821) (lf 8560226106682844512324) (lf 4899151881)) (node (lf 128104447402149) (lf 7895918115857467949080) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217821732469624815622) (lf 11543363628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12987084341976450662480) (lf 738665114269679624) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 82814444134824463330082835) (lf 3482023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362444841) (lf 6346436651858344083484) (lf 4362444841) (lf 4362444841)) (node (lf 59928551661581) (lf 864791189248278582) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 8707745985290935238668) (lf 16577798375) (lf 16577798375))) (node (node (lf 1253401) (lf 89620801503262) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 7379454321087469649950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 123159530176596) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 7305658332095684329492) (lf 16577880275) (lf 16577880275))) (node (node (lf 8191210140077751713934) (lf 1135007169977540662) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 7379562412976084877352) (lf 12953559213) (lf 12953559213)) (node (lf 1008925627905638600) (lf 16375513115) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3178761) (lf 127556637229126) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p32905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46461009190909f080c4275215884e43a2909c5b509114846008800d02e5483e0068174909f1bcc030823a89071144241481982a6213c47d8818a41b0a3426f809c869301cc243434586920f4c1a2520b8c8a482632f8688a21301e4884520782ba199c2e25205825619342c452038b66120a66fd20319be0fe461e520387de0fa41f58c4aa403186c0bdc42d0fb505de0bd801902ed47fe1ca91f8a3fb47f48ff8fbf04da3f8a8ffc27104f23ed28fece6d1cc609bc72f4f77a0623f1c1918f76a3f7395473783231cbd47e6559839b19b947de0808138a3eb1e245b747a58c8a17dc344479f8f4a1a943cf485591fe21528f9c6f10e3147c6373822ea3df15cc31651ed814a02f28f5c7790f3947a63bc86e30f3907f61eb83d10cc607f2127c42b085e093a8f3c42906f547960808174a3c7225c48b88a2857321cc4784213840200d415c8212a3c304dc1a151df8e5a1d3a8eec0a501bd476e05280daa3b3029406051d78ef21e828cfc3cf233e244a86cc1c721b218b28e7c123239d475610391d38e1a093a348c0df05420294166468f8d22186c3474863921a218a8e8c44f0dc611cc3268583214d473e32690a6a39b0b1c16782a1017d078e0e281e2a397198c34451c9814a02fa8e3c1cb038a02fa8e2c54b0f05470e05280dca38308241508028a37f42d41d98138a37b108c21d51bb8df611f6224847ca3731124032847e920323ec48051b7861a0f928dac2070e121af28d9c1090b5a154a8d8c2810e1201ac125483f907e46be488880090b3241c42c51ad8e2e08e48d5c0e311cd215e4878856a353221c48787fea34f006400f80dca34b158c8d1c919115f243445751a1889e13540228470a33f24844354461888e118223dc44908f5467641e919b921e221a8ccd1991fa6094c7df519984d6097c7d951978402084a8cac069012d464e22386c5094a11823bdc77b0c59464618e86c7007208528c7c6c509521c62432c39d1092243c432518da31a03dc0748f2aa31b3a940788ed2a3171e5c3e85189820204ea8c3c4ed0c66140a063c66908661f72061c0c3001e031a0adc42b02b5461633287b70fb5460e3ec836f05e146060e0841d028e07ba8bfc1c1083e03540f8517d8f261e3435e517b87f21ce43e4517991ba237c43c41fb838e07ea8bbc4270cc21f6c38284030c8e1f4c39681428a1719848ba45058a0a183c2855175884e1f728b9c65b038205240f691718b4a45be3fa8836888b06fc33d855f03a5050e3e887d30ef21b7435e413d827a00440a14443840a010c3728335050e08b204fc44507a2110a04ec09f001a02728b6c04f08d91fbe2a88027003217142e1870b090d1fb600587ef0fd945ae39884f2a2d302a4060448b80ee122a411c90d1045122e22885bf0e16122a8b3c6d908d54596103836d050609328b1c6ed0e3545863638212a26f114489b515f885a1f622bfc57d0c0515c62b8857f0c59457605582dd01b5456e3bc83710f71456618a83e4a2af0c341be4867a27e219a8aac90f11cd454e8568b65016a2c7a8a8c10102f121a647d8868a29f12e489a514d889e08140288028a297152431651498dbe11aa8a3c4bd2271240e8a287189027244440947f18fe2240a6ebcdd70c59451689f88e8a2871b9c028846ea283234c44148c1918244fe488883ea27b1de43dc513b898644e63809134a26f16d42608488908f013419e813e8fe71fcc42348c391f6230a242c451090944d62288486a2671c1c894c70f05d5447622891288ff720ec33e87fb11c120ce88e8832a263147c897c7f7107144b6127870922571c343ef51298e1e121a893c70d04994496103824ea24704040b950af8c9242ba890c40b03c1447e32a86370a3e19f4450c8a1223b248446a412f826a048c014411f823e04bc014511b853e0bba0f0c64d03c14466228848aa22f1144387848aa22b081c387824ea2271004220511188061102881c1c52205443e49088a0902b23ec40a48f5920e23d2886c7790f35248e4838922a217244444051098e1e0932883c8d5116b248445a48a79052235a3fbc7f7114d441648a88d68feb1fd445c50f1838a43c2881c40103c5440644188d3108943fe1ff90e4a1fb17944408911118143ee42e890d105543e60ae81b8a1e3193c87850f78e3243d6440891111d143ce0e381cb01b943c620781e2a1df0a7c17550ed8ff22472875c3b3087543a61d790b287830f041af50e78412082c1f250e5853e0b2a871c3d505d543263dd90c8a1c3019c04c800f01b9432e20a90caa1bf21dc414c9171051437610c90db880a0b1286cc10903f5435e22984550c5943562a285a4a1a70c34868c29f080a0f92867c1bf0c86074a866c4070252429a3fec7fd116a1692865c30b06bd432632187c682b7071c0ad81faa18f1b8c23848e3907a038e487884881c3038400b80e290f71fec43d47eb8fd6238c34f50c5820200a2861c0a5218302ac16550bf838e07f285ec5490b11245648b8914a177019c06e50b990ea42de4908832a16b0eb4859c3fd087542c620282c6a15f102c0f1482f8caa195c5e547f98ff220ba856c0b1016631da855c6550cf907860e2812b03c142a635986ab038e07ec0ae815b0f71429e0e281e0a14b06fc31b83ed03a5428e0e08657083207ba340c093037519fe340860b0cfd428639a83e30c59) (ReplayFast.packedGroup 6 0x4a6e0368484a51b01b48bd528ba1ea48da8d5d1ab246d49be91b86c5007623a48858462a4bf1bc423e525380ba0b4c3798238a46f1b1438b5223a37616e62dc923aa43b13ec8c94853a5361bec1698852a3ff10ac8f7c663217d46c632481de90a7223c4298238a35b09d412d903aa30f1c2412551838e1e12228bdc701091145de0c29252888b18dc2225161a1ae47ba896c4a12439432e2169182924b1bcc8d649218d824a321acc06506b1245e103912c921f01d4945490d893a49ba47fc057246d1a5e030869691f7113c91148df80ca497a46ec43523fd234e100916091a31eec8bd48cfa2ee142a466c52d230d074e0df81d283d707040f541f1838207c23e5c7bb0f9508461008210842f080410b4215840208520eac1bf03a9075e0df81d6839f06fc0e741d1837e074222ec44708b9117e223845e88cb111c23248cb8712432a0f7c1c103dd07b60e081ec846b080c11a447f889211fa11cc203047108de10182368f8f1eec3e347c98f761f2243ec4a9236103fe43e80fe907721f441d483190fa20c2412c87d104921b646f886c913b237c46e487391be2272402c8731009231646988c4911b234c446481b91a6206a051c8ff0145226e47f889a912723fc449480d91fe203242ec90d10b9203e48b880e8fd3245c3f44897922e225a437c92110dd21864908860919323ec492400b921e002a30cc8d10c31231e465861890e3233430c486f918e1862436c8cf0c31203e4648618879f21bc1e7480790e20f3a3f4c86d079d03fe40780fe8147201c051400b8fd2002a94dc6fb00ca143c23e5257838a495a930c05f24c1472e32491caa41717ac905520d835e483291dc06524750e0e2288382869311441a4424f840e093a8f8c20523e1084e3668212a36711548d951bb80ca46ea8b5c45322d545fe32e917ea32309bc8c8516d889e45b28a4c44f2291459e2279166a26f01dc89b515d80e24572857c1c5215d042e0e4810a85570824155424b840e092a124c207049113ce22984f283bb07140ee41df838a077a0f2c1c503c908be102822e845b08141164229840a08a2115c2050455091e103824688db113c2364473889e11ca244c45109110c5e10583168aa711542a94227840a089a0fcc1c703f107fe0e381fe83ef071c0fb50c987f64322237c44f08dd11ae227846aa24f01d4893526d8e1649b28b2c07522c94a662169184a22b01e488a5143889e450a94bc3df07b60df2472c3b907fa0eea167c4a911c908ee3798203250e08ea164c2c907aa0b3a94ac4bf22694a4e0369118a44312a491051b1807648828d6c25f2359455603690d38e0e44d2424c6f1109245548f942e58dbe493a16fc42921a50936140806b040e46c438482df05ca0932945c10125154a4618c813ea51f235c33c485390e6214a946c2750e2d49461319250910f18742e04849840611244248887047611fc1a5859102f14a2e1bc8178849b0934944c36707c946b610182d52359239601d918f21ea4882427c263109d2076472881c9173186445c85a4a50f46ac38c5285801e037a893c20706f2449a941c6c523e5490e1039242a4071c2c901528191ae22b648b88aca443111c3629220a4ef112493b527f8e1a0dbc89e51ef8ef618b40848552a22f01e488b45818b0247ba231c44708c549f63618718a4f7080c11d525184061bcc92851d380ea081c1bc91d2a4f300b40c78084a4ef165c23f5229840648a293ac619117322e448688caa4e702a431652718d8a1bb438b526f8d8647ca921c70d24850ae640282b90e2d49a615c88048b7706a493443778b760dda909c077242515be2b7862ca4db114403b85bf09112446380848788a201b424347558e561d52479c91111e5241e36785610f1523e648388f8a49b0adc36584ff2499206600f80e486b30d642cf8819247549ae0d592698082026a91cc6d92471499e330868ca47315ec91c486b924221ac1e75265884e1102931c405068d48de101825d246d498637b851b08f9497e1a7923aa4bb06ac0208096a4b7109c85a48bf910e243c45f85e4a4b3114438084cb090d442610391088b1f067404d458b8b1618742c74471889e11c292bc64d03bd215e42b8848a4ab1c0c142924989ae4922929c03b0aba03f4231815310fe205e48788168d2f1a5c3499251869e08ea927c44f009611ba926c72b0e7d492e3c083e4a45f03f40a952138e021144263921292170b4406f45b9a45e22321bbc5b90c590dce1b9837707c92396439890a8d3f2444472869e9107081c12647f18fe2220a482c90f1209492636c8728a48f007c062524588620f92921c36f04994906223803108c545460cf9150a473113c91c51af905220d2440d1af110148fe0ec8140a47b00c42e45239809e48e291dc2030df608ea8b2c70322c948e62698470a46f0b4c11c523585a20392919c43311e319a40fd486591e2214a427c34f064221944275231a2162222917c8d310a116c62d885ad0c5948b638c922ba336239a914c2d50471172622386cf0ab6118a2e3c5c70c46172288ec0792239489e2f792258a921712911c7790dc61af2910c55d08c5468637185792341431e22790c6a43f0d6442748f190e623c438a521da3e6016447780851007234c401521b834a01a404d43838e1601b4244438187020f641c15219807e476290bc6d70e51)) (q (ReplayFast.packedGroup 6 0x4a4a1d543d8c8e499aa1dc40f214d50e632387d2a86f108c17554358e1a0922a19c0af03b950c63c483268877109c21d410b8aa2042aa17c42321d550b620187d2a7e3192420090a7084e19849f8843ea85701c41235429a4da460c1be5405a80a2462a13c16306fd50963329174a84704a40ee54218dc208aa9edc10d27b5507e21190e887e30fdc1f887891062247ca08541d820a506e3bf8552a8330db403a912284531b841145417816a141a9d5c6452755505611e82eaa8271b9437087d4a8231ce431f87caa81f103c3e9540d8c7e2342a05c40f03c150262768506a80f197c3465405915e159aa01c24323cd50063d887b527ff1d243a186bca7fb0fd43c487c6a7f70e9c21d53ed881a4fb29fcc29f08620bba9fbc6df08e14fd6120837aa7e7198434553f1835a1a2a9f7c863106d4fb632393d0a7d71b8c23753e98e1209229f3c75f08620bac03882eea7cb20c445953e387fe11029f0c12906854f7e1ff93b8a7bb15242e153db8f0a0d0a9ecc23306b94f5e32f85f30d154f562768522a7a701c401453d18e961f4a9e7c91d113a19da9d3c287274d4f368978522a797198c0ad53c98e16120a9e3c3ff24c94f1608781d2a787035429153c187be0b1a9dfc3db058d4ef609b90a6a77722bc2b153b9884611029dbc42305dd4ed62b6862c8637192495242bb86360aea9d5c65f27554ece9d4850287e30fc431c80b7022a075a9d8c6450d154ebe1d9809ea227109c88953ada752075a9d5c5eb0d154ea644d882ca74f010c04d53a58e16121a439c87312394e8e3728228a74313cc316539f9236226c283482190522082859c421074242ca9cec23d05d14e6e3249102a68319240f152e780ee1212946c42125cd46a602b849f0df602148d4847ea3cb1b4c9a04807833a4792277c6db06af010c115435584ce4d02158c2af0996058c04d42af89964a320a6d351063e2052051c201089220043ff913f01c6466c8cb923b08fa11fc15882af06ae0d540a688070fda13bc05150c580de43129ccc6fb04711cce39983e4a5d701c497553978afa211a40cc06f103205f29cac6c70e2d4e4e33087daa72301cc86952b38ac24aca9c7c6e7099a493a8c3c071230d4e363798718a7171bcc8c75389880210ea9c3c02d09564c5a9c2c04904554e0e25d84708b5f1b9c2d75359809a4d62948c6d325214e0633390bea6ff09fc116477d8efa0c5a91fc047247d4df6373805126154dee02686e5067a08b29bcc8b70b414dde025846ca6eb1b1c9a053738dce0144239516b815245aa399c73305554dc60188084a6df1acc35187a0a6db1b1c376890326814dae2da84bb230516be02884708b5716bc2d5862c8233046410a53698972493a9afc6c526bd4d9e2bd916ca45b1bb4286922ca6cb1b4c8cb82ad23b14d8e36c84cf249d4d86028930ca53b013c94e535f88c611849aec6390a8a4d6e283889b10e14c3613f930ca4531be4914535985121b6c9abc33304594d4618f9350a6ab01dc89c53538da611829a5c70126954d46368821490cf0c341bf481590ce0e7208cc81502314c3e2ae930ea69f1c0c9a6c6db0e514d2e2618348898f1c04263872886631c3c12542bf86620afa9a4c06b01354d1e9428096a68b126438b5195834a4652916d22d08f943de87b8460a687019c05292eca68300d41599196a67f0d3c5fe533d80760c7410a521b89be010c145921aa67701841a7927aa67316d494d5337915e231a99ac6e504594c8601e84932642085297dd2fb11d14cce186842906fd4cc630d85c4a65f1a84115532d880a4392995c13121794ca60ac810aa64f01a40d1809aa64b0a2c021806b26194c8e36d822aa16b108c85a5321a27e23a48f9531f8e1e4a5298ec6230d114c6e01e86d3262e0c7498cc8850fe6085298bc55d08c54c5613584a9261d0afe15f8226a627165c24b847ea623010c164530f8da6465c8808462a61b1c0c36d930b9106092c11682df04554c261ed82caa60f01142688098a60b1b9c11548bfa4ee165c45f530380d2068c04a53018086089a97fd19125fb1b1c48152fba27e085297cc06d0996026297bc06d24b1205640a8842a5eb011426b809897f30e1c1c0834f17f14bce01e86c70e2e23a489f919725e30ab490c5291807a118c10a8555252146ae37991aaa5df1bcc1328238a56b038c976923b003e4ad222fc03b08bd4bb637d806501c6242c11c52eb85ce4ba63849124a30f0b9c8c34577a51648722b7c5770add49de0319276a5cf0ea421d52e58cf64b8e40788d6a5c309d438d52df862a471296ec2a70d794b6e87a871aa5b323a43895231a462498296bc58308e54b5639980a705554b4e12d88dea5a31094220519389f2464a22fc55d08bd4b3e21683e4a59b191c3e652cb90524292964c6c30e254b1e360871286d30da40bc525180c24942962c40b03c94b0e4378826a5831c1c88c52bf8c8a161a429c05d10a546ae8d59252a57b1bc423e86c524594aee21992b98cd242fa95bc8e723e54ad61a58178824b0494085521d806e4872959c6cf08c54ac60a5847ea55f0b4c11c52ad808a4aae36c846ea553189434650478de61bec82352a78dfe1ca2952c401214d4a8e21281f6a54348ac38d529f885607da911c34f244546b6142806b01311c768d6904504be40d238dc71d0d261c6a94ec583218d) (q (ReplayFast.packedGroup 6 0x36b44ed8da71b4227344b78db4939b1b2c13588d3108a44fc8a088e9232648846d88db309b6434c6d7849323e526ce246871a934f03cc6d2497189fe31da4b7cc770ece26ca47ec1cb038e205e17380e48eef23dc8a08460843b0f8c1ee821d21e60bba39fc88d11f91bd60e481c702fe06340c08e0d1bc20db40b943e18cae517210ec21d01d2072c0e380e51b8508764b883d707c60b2c4ab821d1bfa276c31086270c5618a4850802b1b4e36343668269232e20f407189cd07c236a402b922887c31cac6d386cd005609a48cb884111ea1cfc89f88e9107a205c1008013002a273c6da8703050644941f08dad1366111c37a87eb0eee1c9435e46f58dee36bc9a5896e87c336ac6d38201002600541eb83e1009e1b646d0833f0d7a0c743bb89a70fd61bd43d88dbc939f1bb438b848d095a128425a8dad1b5e36cc027936b230644546d08da30b220d2c02a8181245d27361eb83e30596072c0e38d8b17ad25c66d28957008a0f5c1f182cb043a37f44ed81cb038e25c44e68213108223d492680e901b6372a4e6c0450396071c70784ff185a0b5c06d8dc692e3011412889cd1c1e13fc61682d512e2382a4e6c251008a09ac12989cd09fe38ac4dc8e16939b0bec616421d843a37f24dcc703049508760e581c9229a255c02183d707c60b2c10e94930396071c15b89cd09fe30b44b880e5137125c631383dd2256092a10ec04d0086072c0e4914d00560874a498971139b03cc6ca4971856e071427f86cb249a30b458b8c3f11ee0b548a0846108ca04546ed8d8f04fe12b46ef496f81da367a4abc3d707c60b2c0e483dd0396255c6ea8205041a45344b7802908a225c44e782b7293636ec6d68daf1b52526417582d51b6a0a2c3938d8d092a27324e7c3e3038a0f746dc8e3f29420bac70f82d5139e02dc4ac49719bf60f5c1f182cb039607246ea8205005208344ab83dd29360bac4b84dd592ae0f5c1f182cb03920f740e589db1baa0bac10389c3005137564ed81cb038e525c4b88e3f05ae036c6ea4971a92e072c0e380e50392072c4dc82070052113c4b84d8b85ae03946cf49db93b652546dc49db85660adc70a49b993720b5c1698e20937318ac31386210c52372416a8dd692df07240e589b892af362c1eb83e30596255c0e481cb12de0ad415b8da7040a276c0144d9d8e4e138a4edc2b71b520f8c1ee90f305d2367c4ed82d30e72273a4edcda907c60f5c1ee862105d2367c16987d313b526e611582050d4e00a24b7c3d707c60b2c4ab8d8b1b3a43cc4b749b78ece0a4a4dac419087126ce4d984fd09f236b24d9cdb109fe389a4b7c3e303920f740e581c705d2525c4b88029136e25bc71689b292e3071c4dc89b512e238b606a8dcb09fe367a6cec3d707c60b2c4ab81c9038a072c227914d005226dc4a98d9d1c5a26cc29780b31b6138b626784d10526264c716826b04be382a716ce1304a638726cec1cb0392113c01486a908dd362e0e481cb1b72362c01482051c2a0acc6dc83d707c60b2c0e28953016626ca6c5c3d707c60b2c4ab8e1f1b721d440e581c7089e11447168e33006e1bec0328d8b1c2a0acc3698253232e48d441e4d8b8d4e08ac6c58e3d0516367291ac0e3255e48d26c5c2511c3e114471980650df6113c71680371b160f8c0de81c507ba124c362949f228222342318461243a11f423f863909ee151432c880f1146148c06482d305d2256405b89a2a93f019437d81cb038e21449299235847248d46ea49578392072c10380290d4e527c6dc89571c2a08aca50c27d1b3b03cc6ce4957838a0acc4ab549f889e1144a4d82b50d9a26d4a4f8dad1b5e00f4a508db50de2124ca52c26b2947240c46954a1889e0ad44da949f1b5a13e43b38db0a93f113c01a84ff09fa389ca4f87671c55527e15a8451089e389436686f104d6234ca4ed13f11d21c52a4dc6a708a2113c0e2949b056e255e4da80b312ad526e0e481c51b5a36bc6d386cb0456094413d827d04fe36ac6c68db5006212b402c86f10e2e23a4477910b1006118c042855502fe063409d8da0a93336ec6dc86c107ae0f8c16581c907ba072c6d482eb05aa525c15a8da7040a45340148dad08a236bc03284931249525e0e481cb134626840145495856a369aa49c0431b1a072c0e380ed01ba367aa48c14903d9462e325840923154df6387807926f9523e05b81d4a91b08f41d58296a91714b431980b703aa4ea4a3c54898dbe1b742c254878e6218b2a42c64d015a18b2a41c637278952068788047287551fe0b3816d005151f62a485ed0b0d51ee15282eea8f318cca0454778e8e1d0435e478f8f1e1e5435e54758856199c0b781faa8e71ab435087a0a8e318dca2b546f8cce05740fc546d8a3e51ae3fb88baa8d3199c0ae81faa8cf18dca2b88a70cf5519629a865528c718dca2b9461914e19f2a2fc0cf0a6a07c4419867ea8bb07c4a2dc8330cf551662f79446a8af0fdc05881d4a0ff41fc74e84952111515611e82eca8a71cbc2795451881e1f42a27c5450ba6159aa07c64f281d50ee327943aa87f04a41a244f58c9e50fa178c61709ea1592176c2f107b60bb292bc12b24ad508e203942291a318cc9e788d0a89b1514437544b847a0e02a21c75f2885512601486b509e5509e3db9426a88f04ac2c354458c724d6aa21c4310fb9510632490cca87f) (ReplayFast.packedGroup 6 0x14b4a3c533d8cb6524298cc40727c14c5e1f993c4a627098c9c5530f84d64db2982c06326254abe01d931686d3041c1b441c380ba4aba07fc1c301fd213e0c1884ea2e30fdc8b84df987f637e297ec03d26a54bbe0329398a1e7019c87952d78c764ff291ec4ab24794ace01d92b2a55b067ca0c480780d2201a941c3f9282149a632693bca4a7191c9f952478db64dfa15fc049057d48fe12f9252a40711449015235884a47ba3aac51b0dee0b5c3aa4dcd880207821e3c6e1078d0cbe1978dcc9b831b8c6e04e1d88a23872917c051260948862019438a3ef193ca2844ef851613ba8f8c4d72559460e03c9182a3cb01448f851c78cd2031c709815b0e0a1ee28dac42528d145c6320948ea29b198c2fc868aa28b450c17282c4a26f078ca4080c0a25b429c0f180a5025d44ae09a81e4a2530fec3218829122a074c9ed90c8a20318ec08883fb03a5438e11e91e682f719840bd4ded8c8237b2850c147214538fe32986370cf538f68b881ee9c6f0f441634e35880e0782715c65b029207ba713d0e308793896331868c9c37173c86a4e1988524e72709c66908661f6a708c4ed0c721862707c2eb05de02949e94dfb880a4f041a04df98c8607526f6c0b303a93776218875f0fb1375e32e87db0fae104c3a893cd03e11fae10c829883ef10cc0fb43c780920b0c117436380621b1489686f10d8a47cc01888e911ce442c8cd84630ba6362a1b0c363078e0d823a9c72b0ea5093e38791190cce093c0fd47bf8f7a1efc3f54dd18cb21514a3685a29b9f00bc363912c83b3011c0ec9247247d3736081877c9b97015c9774dc98dc20b041154dc7a21644fc9484dc1809e4b5a6dfc4d7122136d601e86d308c536ae0348101033a05e26d4c14902962eca6cccbef05fa300a0dec1c9039606f26cac00d22693646943823884770d3c11d4d898d8a12a449248fd87660a3a315c6d30c550c8e369803d0645205e04b8099035e0a42315c03d0c550c8e95983232631014e0298d908deb00f436991968c571184880919680a7014c6da8dfa8c4f1b4c99e405380f637ec6de8053091a0b946fc84a1095a366471291c7001a36546d58d88837b0814024802880a737e46de807b1bf607140e581bd08a203e4029802b006200bc0168e1d102e031447e8e3c80a703e46de86f50c4e36f40de80530dea11443158e1d009636a2315cdbd037a03e402986f51bf607240e58da9229a23f47dd8e371c361b1c3154da9a1e636260768dca91fb1b7c9b440539b7a014c37ac00d238d014e07c80530c4f384c8798dc080a7014c36290f301da3724313862b80ae2492029c0f9037a11446de80791c3a011c076805321e636fa029c8fd08a23874024870f00f21b146e980ed0c4e18ac37688e911de49bc89f88030aba1bd404290f300a523f62288e1d0092011c03c88fd1b1236a46e0c0ed1b9d36a66e981c512ae030c15680ed1b8e4c3c6e84d8981da36fa315d2710c4d014e0298da91b9d189e31586270c4218a48798dd68deb1bd40898214902f383c6ee86e1120e0b0c1178333052d06f66de81bd102e00ac8e34817838a072c05f8d890092011c0068dd3055a205c89f88d31bc5205e40b81c9038e2004444808501da05fc6f686f108fe164487981751b7e06046e048178396071c02c805700a6386440b8dcc9b13071406141bd9b7a18ac31386210c5203b407c8e11037a375c71591c6837b1bc46e981c5037a471c061802b009601241568e0f0d8e528a0dec6f100b202bc6e981bd038e00c493888e911ce442c8cd847d08fe145c28991c726be00348e18d889c23374c0e28e35238e389c061802b009238941568e1124e245144694e3d85863eea715c00d21e538a6362846091ff1bec47f4e138eca37ea6f0c4b92285374e6fd82511b6a36447098907043a37840388dd29c2709dc1348e129b2338a46c84dd39b6a09dc0768dd29b5f09dc6d74907809238aa3f8c7f1120d38ce0b181b49c5b067404a4e2b8dc20b0c1154e299c52003401f821c9c53471c6de4881910249e2368c18f2259046636883230231131e14484c69b471b8c6d14e278096471a711c3e307ae07140e580bf018601241634e21892a11f270fc03f013138760e481cb040e01e40144e178bfa17cc2414e158d82099438b4e0d8c860fec3e44e0ba17210e26fec3dd0c4e1f72198c079066137c606a8dc29bc3097413b8e1c924349a449044f789ee21ba6efc1890b2e46a26dec21d1b4a03a40798dc300ce36426dcc03d0da636f48f2421d843a36e431383dd0eca1f726edc6df008a134423749cd939a379a6eac493250536f688084609b774bf46c74db99be203dc6d24db58c4e0f743b187dc9b6710dc33a8c009b6310dc6994daf84e6388a6d1c4cd1b4536b637f87de9b4f238c9144d978b22362a6cac48d21a6365425a84ad0942369a6cacd97092636526cccd99095a12cc7134d999b3212946ca4dab87c60f740e581c701ca44a41a44da980a601546e891371b81369e71489571c49368e2bc846a9b430db414c4d9f80ca24926c7c26b26e9363602791f69b17016423f49db8e5a46d24e7c6df099a11ba4d3c32313e125c61308193010925be355874e843b08746fd49578982434a10ec3d707c60b2c4ab821d134e36444b780451bce0adc4b849cd9bda124c6fc496f8056363402280430082)))) (q (q (ReplayFast.packedGroup 6 0x42ee17582ed054a42ea5e7c14b028e2f3aac2c6b30d561ee2ac1cc2306023222ac0c301180155fe03a82eca807082410382ea86b7090ca01806f05d908fe9f7835a84570cfcab6822a82d708fc176416582d60594014557d883a5162abdc3fd24c955e600680deaa8f193c0e2940f2a8e1cb4063557789d2025aa70c43302de5382abac5510c59066e086819aa3c31e5c8f05573906e55c64118196aadf0d0cab6877b0f354e16ab69385067d55b619f86e50685354e29785391aa54fd621593f4a7b70c349ed4c35986a558a6cdc65b0ba6366a0cac8371046065298cd31907b243a2ab5c291053201ac892556980de05caab3c3fd0875559632c910f116a148c30b85a4aabb332c17b955caac732b417b8c62aa330c34a8c55618cce05bc0ff555f8f6e219aaaed4c91911552621290e89d0720c4aa44e81a8be0f923b5c6dd0dae1daa73ace811cea09bc7415533aa66398c7e482651fc54dfe3a5937e9b5b1bf46d650dfa1be10e2aadc5451c7b196c71e48219042066aaaac63d2aa955668ed800d23915476a9f803f2a39555e31e83ed2aab04440e9415f82be500aaa3ce13018e19a4382950297db2fb460082fb195910f69df843c865710141959546aa371014111951aaa5310141119528aaa7199c0b681feaaa310143ca874d0f9d553e05981d0aa9b0fec6f64daf87f6433a6cdc5451c79364e6d78d9b04ea364aaa5c4931d29550e186837a89d301a427454c9a992550c6a454b787f652daaa4c91f0f95551e15e83e4aa8b07ec03790beaa871014932554185aa40aaa9fc03f012954f63cd8340aa7700fc04b5539801e036aa9bc5530c5954d6a9a826d04c23ecaa9ace6104aa397aa99d53304c6098473655339fa609e4730553190c2209aa97c405044604cc19f552d8ea21f72a95c06902f154a601f82c4aa4f1c0c1755525a7d250d43ec5523848a0baaa90c2ef05d21c24a8fc06b11050d969f78364aa3b005c05f5513891a1c628eac06b23a94ba603592e8a7eb05ac9fa538b8e924e2aa64d48f2946544ca64551b81760b1286ac5d321a954660b7837eaa2f051c1af54518c9a5142a8ac63f09fa1f22a89c429053e101410c83a3047a0b1c87787630521544620a8391087152de86790c9021a52da48bc6690866245aa87c3df068d54361f787c6aa171edc3ef550987ca19a4a66550784320b22a82d1af1bd9540e86b81428ec310c43b082eb0e1a515aa80c75728bd532614f94a10ebe53d49f394c927f153fe1f68deca9fb1d443d39456a9f7019c03781b2a9f3069c0fd54f788325162a5dc20b297553d614f84310ebe3774a57870d21dd53ce8768df8a9e318bc86654ef85460f92a76c067013153ae3d38e12a9d310cc06492b8a9cf14cc23b851e9bf7086439b87851bf553960dd81b500d202621e6c5ef0a9248121aec6430f910b661e682d906b9538e20f81f0a1a3072418790d0a9bb190c1fd94dd03a5436606c90d8a9c31edc1bf51738a8a45ca439d40d10e650e2a08c0cd083e5042a6fc07101bd4cb69968d48a9bb43b486454dba9aa508aa6cc223239147368e6800d0d214cb6996948ea9af00348ec54d5a17e0294a4854d380ea092aa68c66902b5533e6c185d31afd533685f80ab2921532e3cd8342a65b4cb467c54c78f360d123f5c7270fd54cb6a50932d29655256690839115c94cb61f794c7060a1d7c14f93f927ce470c99690dd0e6e3034a4a8c15161252f441680b311365022a63c407038a1d7c218829f21a24fe49f391c3298e0772a23c727288d478620391e0a87318fc39c9438a993470c86e54c7880a0f7c19682c4922f245c03892b895bf0f7c1ea83e325b92a0656f814f150153161ef83d50681436606b80289a3b07ec86c8178957b2af468e81491761530e18887828fe31fc495954c186820d0ca5fc04d045552f631f864316c552ee1878028a973241c1a354b78f0a0d1aa24c7b5289152d6270800d008a446427354b386063222a58c30506062f82a57c2eb29520bbaa53d0a7294e078a96ed0e725ba0f92a56c419082a2ec261ac2fd060630d2a55c7270ed952a60388882a94f011c06054a3860a308aa50c75f018d527e1198f22a9370c441f241eb829e07aaa4cc6a50d421ee23c3c787068d525e47a8840a18719a421990c2a92b30346f68b08a18742fc8619490a9270894164549183f642fc03780dea91f0bf4665548b809611caa42c01f02f12fb618282fd17d951e63bf86bca52703d473944e980ce07da270c4e925261382a36c06b048d517e05582aaa8b3033c32e81f0a8af19a421987dea8a304dc0f254498f621af2896c64d2259511e11e8093052d50e605a94098a5e5022a13c87b087150662fd9446a823196c0f853fd883207c29f0c14703d54f6e21583e4a4d3101c93453d3829e196c0f753c58c86515a9e0c7590ed91e1e1ef82cc8d3f1e1c34f53bd8e723b629cec129080e07929ccc407214d1fae04987eaa7171014112937f853e0b1a3acc7590eba1af28e3d1b5238d389e2118e2686c7124c1b14e158de638529bac1c529090bc630782f0a6db1954a2f445388a651229b5c3f7291525c602b8970a62b00f498a522d893248b2990c6d326414d1637893448aef12942bb51ab894a46aa95ec4932579386e3298e1a849f01e41274e2180b238829b4c42d284d4d7e2a49458a6a7) (ReplayFast.packedGroup 6 0x71c9ed56698e96562aa4bd4970e79599e1f681d4a0ef41dc84184952119599610482c6acc7124c74b5077894212b483b56218c6618c46964cb78c6618c465b4b79ac420c145bc53298aa24ca2b30c2fd1859550e0b195429e1b0ad41598f0c980b14f4602565f8c9e43c4052913686831b5c36d8340acbb594c236565b8db211c26a1c6350c62350ab2cc3ed07d62c7ab2bc6370c6618c45af5655979a173c5e85653880e04cc02581dc8d030ec40988680aca3450c1a2564f81662baab26c46f00261af24d5c37b13960bdc4d5437b86060bf44d0430f861a10b41bd4125861e0492b25c6a90d6a1d3a1abc6e106ad4ca6187932892df1a844b7545b8cae516c0f6564981da03c473453b58f320d025b3c6350c6e18cc5b351c58f2247126adc3d923892b1e56385d70bc2356a06dc00f001a036a2bac575276949b6a2b843324da07ea5b8c6350c6e18c45b856479a6631948b88b52ac8b107c6525643a10e424c2508e9aa9171b7ca45564187b20f441a3563d80820d1ab0ecbb92c3a2e121bec42d0f620df2b1dc0ed01d23902075cf251fbe03ac76652cfa59e58ecb1e8ed2ac7f053c64c563d81ce39a2b1dc0eb01de3902b1cc06d00860262b1bc83303dd4b3e7958ea501ea3932822c65728b607ba81dc0b501622bca81ac04329d93a2618692ce9cf752648864e77989a519c59d4e759cf63a2473b825904e239d2744ce7b04f2098c73a4e779cee099481a4e7b9cf63a2412a826d1ce93a2682982571d1139ee822903b04c239ea5f3d61315c2173c56d4b87970e2f9ab1ac1491f4d58ceb198ed301e639a2b19c0f701f23902b0ad6151a89122624486ad0aa558c60ae85f50b8558be36d92a6ac5b01bc038954296f30c0c5bc562b8c6a18cc5e356298c6a32ae3198d7297b30bdc6554bd797ae2f627eac6350c6634d216bc2d705a63f525f3cb8b05ee2e625eccbe705f60bdc5ec4be798560c045f3506185ae0b4c83056278d5a1a843cd553d840a082ca9e4b7d950617745e64b7b96fa0bf41828b7a96fb2e6417d8b7caa7b1ae4354953c970f0c0c17e8b86ac4b195c20c96238cfa20cc0f8562196fa0c045c5561f84be4bbab0ec38f1765586e56285dd1a81586670581f0ac2f107c1f04c058a7630129ecc41b27b135ae31a86330c6235aab0ac5cf1a81517632b841928b92b1e57085d5158d532e1a187792ada532ab09c5d70bba35f25ebc30305fa0c145eb4d4f8a7a14ec6a756118ca61682b07c5d71a89521600b9484ac1b1adc35787b8ac1700640068140ac131adc35387a08c23192c8be87d086bb0fec41489151bf20d740578610ac0f0524ab98e2a86cf0f941b382e8ac0b469caf74abd82560792540ca811579577620e95dca6bf19349af5603a2ba0dcab00c085107e465aaffc64d03c554e60339539012d57f60378174abf71b84117556986ea0f925e7d5f32ad12a065e78a808e67007c1898732abf310cc0e2840f21ce551aaf8c0bb024e07721bac3752be155e60079578abef003c00680dcabeb19943ee55f3803e006406d5479a1ae51e431651d7a3ae1f6a9f7c41d07160c2c9f755f1820e57be3c08316abdb1e9caf5c30b2bd310749f7550182ae5402af3c3a9013d57961ca8d48a257193420580bb22552db60878b6ca25f44bcae053a38cce4892114d3a304521f3a0cac19503dd578e185959aabc30fbc3e455dfab1e54eaaeec83710c6545e185838d2a2d576e26d925c8f970fd43e54327871a0c9aaecc40125a1575e08783971ec95416a8294588d0317ec34055d5881a0f92ae9c21b059150d60579434ab370fccacd95a890bf008400d80da90b7007c00c80de86bf0e341af46118e6e0b221e7c3f3037e216c42f886b0ff2184498b4325821e0fcc0df959d064a18441e750fba1f64c5aacec3f3021e567498b52278f6e489aa18c3f32b5243eca1855d18e9656643e755bb9a9256ec690437d862a0df2ae7c23d085243baae6c4c5012d572e76680f71fbd572600f8011017d571e1c6832496db044c5b655c5ab5243b496b5427872e437c98b50cfa19e509aae1c205040e0a42ae0c4ed0a5e148aacdc1152b3556fe01f80bea1d7109487555bd884a4f8aaddc38919f156e61ea9590ab6f033c99e55b58e6e50b2ad9d0fb039d542e216950aa7f710849fd556188565582871c42522210f3e42e83ce9c33438c70c55b18e6e1db2871c3df21c555c6ab8882aa19f0fec86755018626438a170c2e12a0156be1d3809ea3db011c8f655ad84860ba2ad5c6db0459433e4148915219e0c848645431822a50c2ad4c3f30c7a04540e955a7905221dcad2c4150871568e0208138a7a710749e955a18d421e72a1ac29b05954fa6a1a93e90fbd567e41481d2ab3b20ac42e8324a7df053c32d835f27de07baacdd0fb064d3a0e32183fb1d0637e2accc2cb058e4cd60249334aabb13142e154c98092011c19f532da9924cb4aae959788464442acac7270531564e1a1804d0681564617782eb00e2470aac7c017001a0302ac6c023002a02f2ac5c4090f2e192c3ea54d7854a535c06e5589880e4e12115c22b00860cfa996d32d1b0d4e16094938528454cb699694c9a992560eac58c88a65b4cb41d694c92b054cb6ac4831926595256a4a8d48ab170c0c6a45589aaba0ff48de4e8784c63a1aac3c6db0dae0d12ac0d58118c5)) (q (ReplayFast.packedGroup 6 0x14fc33591550a32240c879806717b62c543f38f171e0e3bcc77f806504be1b146c882d101c2198c2a9839e8fcf030c58a806717b643cc36087e71e163bd478086f100ca097c6c8871705a223a447380df01c2442c8cd800f0cc6025c4758f130aa71a142a948eba55e49dc760819d1d8d1f9e36080c3162a019c5ed866b18d63b2c1cfc0670186097c379871711d2239c47588ed2216248c43488c3073e1f9c77d8f05255e3afc02081a9012d1f9e8cd86f304be019c976800f012e068c76a92771d850e7e12f80670186027c76892ed001e025c0bf8ed51d9a17a421b839f0fce316469283f1168d31ae36080c3162a43cc341868518d6097c768855380ce497437880650e2e364447382d123364bb407091b9001e007c056859129da025c40b9195050e17e40fd83d907a21f4cab7862d045e1a942a94c6b81863b2a58ac06717b62c546358eef09263bb2635cc6b1da21bcc12f86c1092621946514da3856a465a651c6f304be019cb0f82d101be003c04b9195035e3b1499d8ef698d731ac249849d1df931ae77d84a91e092f6e8a1804508de11b49838eb3012e1b8c322829103525a642c44b159e0e124c24e8eff1d663c3a481c5190a7e455406187670eca240c58a8c6b008a11bc5ed86bf1e0e3bcc3788ca297b7455463591430d822f6c77090471947097c6344c6b9da2124c7674bdb8d82455413582b517b63bbc3798c6897b71bc4249849d1d9e2f6c7788c6990ca48fa5edc0450d0646540fc8c7f019e2e5258aceaf1d6a3aec249849d1d5a3ac48a18da30d0a3a9c3e68eb9056a5ad2481c0c30a7e14a45ed826b0d8e240c37987bf0e2e3ad447482b5227e2c52481c6c704d63bcc77782b50de2240c58a4bdb8a7e2f6c7798eb51dce1efc8a186c51dfd2f6e3608bdb1dde3abc3dfc05d0f7d2f6e75286c100be3b2c3dfc25f05a6364228cc53f22aa030c3b28ca32d623b945ed8ec90de211240618529040209ac363871711d2239c476910b227e466c3df88c3162a0ad46db8eb500be497c23f85150a3231a401e846326ba4bf2634c06b0cd64d1c77f8f0f008a11b404b855502fe17a258acc69162a31ac10891970dea13b432083f300724eb42814bdbad623c2c7838eaf1dc60ad4135871b17b631ac47580d10502216477c8437060d3b96b588ee5093a12a47858f071dc63bec15a804508de11b437186451e121f34b5ac7c319153b96b588ed109264d1c7878f131dfa0114237846d0dc619143e68f110f86322c15a8ee4ad6301ac021827d01314d1e9a380451d9d4d1e03580970bf211b47674eb3808a025c2fc846c994701ac97582e701c24f2c9a349af9946030c3b387650a7e14a43a88eb308920164b5896b504ee1bc40768ed91d961b0470a8d9111ce0bdc8cd8c6b135e46e2b5bc8312a995ad63b396b381863b5ab58c4a11dad553e34285aaa4df1b8c85e4eb3818614fc759489f913e20c48b84eb381da3b449c88ea49947030c29f911d1da214fc3b2876701863acc76b84a10de2016422485290ea203b49378ed90d821c5c473919b24be362c4d7830305ee3a9429f82e7013e328a937ced901da1284378805908921d44360871711ce466c92f8d8b135e5ac413d91871d4926be32c871711ce26bc6348b150f7e13b432095c1037e228c4148897101e553c281854524dd5ac618182b505ee3a9c97582e7230e0e9c6514eb384a2461c13b80ed1d655abe20081dc88fb123c27c86cb08fa000423056ad8e021ca26c8c6f31b215aae08895712aa95aa606785352c495a9e331842503f558060a39181071a55ca99ac0310d96118a845c2b504d25802840c3352669163e03480410b1d20fe41f93508f171a643c5507ba102422c83d84a321215a9603282d52452215e42b8306a1034204842848f2129420623a849721015a8e0338096a3731bec8dc56a18516241a3bbc4ff006e1ddc926473f8e7e1d52840d0810922422a12bcfb51f92095c731569f8c8a161221ec3ff08795a760e8969b914e19e2b4cc6230d155a5e20187cea89f18c4329944f25034a0433c5695828e107482250bd8c8a17ac85e4787880a08643c356939b5e46bc0f75691a62e46bc715568f885e19a495d81fb02aa4362b46c4310fb15a2e23a851ead131c04241568781aa4f32a02d2d70f125012aa3c40f2a8d354e29d8d52aa9f1904aa75319875e4c62a0cc64d2831511e1d594469b9f09c46e751ab84be46aa0f5c41d03d554061d59500a97b18d4a5e514d8c8a4532a41c3f329050f8e1f180530e6e0f5c16540a380ca028a424c06510914ad603792b4a6cb00f49b24e0fa806383a5fcc14517f145de2239176a85301dca14567f87da59fab42ca9f0bae321a7acd0611e720b547ac568387f21f1ab40d171189959fe86f81d4a6530474994567d8dc611cab0bc0cd2c2d43b6876940cacf7106471554e3819a538ab3cc017001a02f2b3bd6370cf959ce32b8827105242dc46b81f101e219f2b1dd63b1c9a03cc7524e53ace6394c0798eb0acc7449c2e05649ac92393407c8f2a981718cc3188c0a85530aa439a4e91a0ee3a44b318e9eaceb01dc0fc5651aca21632b39c0e901da391ab38c01f00220302b37c105027559961029664a9b3101416394d9059559b632787d4acd702ac1f24b5b8c6a18dc5ad5451880e5142092c54d0249471618891c4a7b7) (q (ReplayFast.packedGroup 6 0xc860e28320a08716547d34f3984d6094c82e49a98cbe170a426ca19060f21341838f39013d0c1e18389a9093a12442278ff2a05319942e14ee3884a4e024d4c9a91dc640a2426c84d14193c061ed82c49dc70c1c2548f00935326a4771828d109a424a814c451089e3fb279cc9a9051a3ce2426c84d1e7312344d4801d002a0262780c4511ffd213618389a908a221341468f01092212a47ff4f0188a2113c7f9849d1fd92136426830708a2402422784911ff1368e33188598c921a2a426c30708a210dc7ee844f09223f6a21ec6cd1b450c1e4d48451089e41dc84183071e020a3421e907b086e283483b89a9089e420c1838f010ea70a3404f443da0ce123c8344307a10641dc12889a9089e40a4876828b050a0a34183906720a241b482192d900ca20f407192290ece41ba183d077135243b414590292106094418380650df610f48258767209a0b54914884d11f21d4a21ed083060e019483b90ed20520944227843d210a426c96c883d01c648a43b3909c887b41dc4d490ed051a0a2c814843710b20ad4506843d1385216621b830720ee26a4876828d050a40a450687671c4e426416a89d8860f26a483b90ed050a0a2c8148251003a113c01190572072417c83182b525b210dc4208859060e0b443b3906101be3ce296cc2b50de94a2615a87e6a4bb219411c51978c36429a814d0290ed2405a876d0172053420c2279028a127027c506508388a23ff283bc4511ffa123435786a70e52113c80b902989263fc2780cf0120fa124c8494f018932123c8414ee3891a1abc35387289d8b41dc24f84b5095641e2703c6650c59288e365803d056a525c76249cd8922127474949a99352273424f8491089e39924f7c4a91d3127364d489cd08a2113c2558fec939b114473349a988a2113c4a1cff11ffa1254735435d8cae1074b3b4033806625b2190c6491e1500ce51180331e02114480490ed0922381c80e40339446123435786a708a2007400a844f2512369c4e690291fda3fcc250849d1cca3fc48cb89430cfe235c41489151b5e432401989ef02fe06bc0d28fdb1f42213c7e583212616547c7db834b1dc60532190c44f205211447f68a232512369c7f9849d128619fc46b88291b5e12847328ff1091a465c48a8e0d21921e144f781af1fb606947d0884f1f960c84086827d06ba0d1415b89a893df007400a8096928727bc814844f08a23fb451192891b4e3fcc24e8ff1094239940e687c106324b647b3810f24ba250c0d78fdaa5b3009c00a81ab0271497618c86a70d6e113c190879d1fe9465e814844f08a23fb451192891b4e3fcc24e8ff109423994246801d002a37e4414883111ae247c92e80970cfe43247b381af13de0c847ed5029944640a424992891b4e4092814ca2308a24a246d38fff0952296433f88d7232e28b26d3c45120123c042468495202a39cc35386af0e521da4128828d05160a143b390291fd63f1c7ec902d0d9600f40328da71d894a2651190ed88a2113c7fc848f20113eb60888f6c9e2712b4aa54f0f880a0864a8790dc9e1343b48b84f07874a550a511cfad14b23c245118e079c0e4052511cf07002a07340118a19017e3c3c7848a23016614fc7694f07802a073401180bf1e023c1c78980b314593c3e50c92890bee3c3a963c42f03f54ac618683a122514a2652c8fad945a3c047d688d7232f20a448a8df909fe38327d6cf090c863eb287ac0c92679411e05993b29f5b3eb433e4f0994323c248238f1721ea29642fb8a48a1eb411c78b90f50b9a0fec3218a5914a217f42a289492aaa04448c7c82b115e159287ac5f114b143ce219908b87fa1102784cf091459411e82385290d1d411e78b8a5893df4cb44f74fad8caa28f278bca2d0a5a28f2784c4fb09f23c22787c44f08aa191478785870f0a0434a6e4f0f889e1154b4f4f0b8cc2435a703ce070d061a1486b4f09a9e63832783c55b0aba5372780c44f1ff13bfe2b084648e7712b4362873a9dfb1b348454efb86d64a222ddc06b0b753bde02a8ef69df3038c8cd92b124f53bde017818704da021277ac40127713bce331868a9b7313ec6dc4b158d962c52772cee5202e402c24c8ffc9de33e9c7d286751f5916661358ffe8b2b16547d18599200d16562cb85951f553bbe7778f670ab63dca777c55f0aba3fd2776c58727d61622773c6cd1d893b96772900d093a3fea772c4af092e3ffa344c6450d113b8e13582671fc53b86363826b26893b1e32385529d8b0ad413391969c3b014470e937c9d83164495a4ebf8a6a358a75cc1af01353ace364910b11d24b1a716c0691c591fc616a8dca8b93172487a918e8d331b1495987f122161a6496c4ead80be143c92f4b15806e2c526dbc18b117d34961a585911b551cee47488e711de442c8cd88030e75328e8838678917310dc601473b8de200c4920873b1b16388423085450cb213b431c88b898d70164016818d0109255e026935691e701e44ab473b80aa061c4d7469f91e61a7c39d4c59867a0f1a5edc6c5095a49022dcc5b923712d1e379805711ce23bc071919b100648ec23f814b135d2c5627f8460935f12b49b849238d821c52481c5b525cd23ae26493388d931b242ad84f908b91f9e37d82530386238c37a455388061f421cfc7672d6626bc061839f1c81146612f80651b210e7e06187670eca) (ReplayFast.packedGroup 6 0x4702825c01522f9233e00a88ce828700540a146bd802a1af2014c01500514106144962e85731bcc02b86c704da00bc820927b057202141c692fb27190ae636382b8a0831bcc363826d250d403e89a86ab09e516f689a84850d5616f42379149001e13cc2b84fd380da4a523c5c6c30f1649f278bc04d26193c2e021904a910322049c34df19be2399c2488e649be312ac24f8fec9b8f1184a2284629b8b18eca024da7808a11b26d2c02f00aa0212530c101033a01046e34a5987125692528c06b050a49aa524c703050a547a51ec2811d7128ce378939494631b2c01e82b5294928b60208069143f067404b49d38a6a42aa4bec41907da18dcb3981d48d770e5c35d49618a9217ac2c241d18222074249dc01508520a7c18682df21a2072c1f194c9005258b4ad6484d87be0f5419f45d39f3e398c0c08f6488a32a2c5f9839718050f762ee85d3183d06f600a81bd04390c86008920e806700cc736825d1fa500ce13b825f1cc1005600a8032804f0e9499940238b3e3ff200ac84d002a17cc19089d2803b22bc44c401580662134190801d004619841ee86450d0a192400a8451018e037200ac027002a04ec01180bf12c228cc49d897d143d286696588d6941b0fa41cb843887bb0c8478583dd0fb927d633087d693b3462c30149d38cc21f743eb842d2c19272621687dc938719949ee49a38cd245d21b4c36907c91c7638e826704d6094c829494f875e50fa3bbc4270fb100ce0198a588a231b2c3bb450f893212cc74644518a1e0c842288ffb1e521444801450f8642253c287850d1e61253e79583210a36403a190c03314b20c844a74959a4ea43524a7c03314b2005401180bf1386268c011801d0ebe037c95d8751145a02cc4a7895912c2035432e912f22fd270e516852f14790bc62a2811105e221ba4d1c84d1da61a143418da521ad267e27693cc932f0ffc9df93e2931f177482b462b856a18aa4bec0b302223af24bad13d0fb525b68fb857d287525261fb82b703a924be2139110904318dc9d946bbacf642e44da46af8c1a38f2353c41d029e556a328c4a11d1d166697186788aff555408888208aaf1e149ae444f9136236a0f0c5d7275a59ea0b9c7e12a1900ce35d8027003a00cc0b9954720de103c8fb864f0cca07840ba898f081e47dc32781e126e247dc335943b0afe3e9c52881491291078686681e12c1105ce51689c902e6417401981c50aae166432690d70ca228f4296844e8b3300cc0e2859921ae19943288173147a13b482e8a611492263c52887bb038215142e792e48b3328f430d8975288605cc82e852d0cfa20cc4974557939205cc82e80c70ea228f432a852d09da19f446a910f29d2148a298c29f08ab10c484d444f94c2263cb12867d0192035446b89d9122a1d7ca0693f913850c1e8bc843881cb14b433e403381ca25f44b6803308a2113c22a90091ff228642478da681cb25f44b681730c6e417422a8a19060e173407294430a62263c32b892f216e235478b86788a63384c0ad909281cb05cc50c83070b9a18dc82e866b0d5e1a9c22880150ca2199433485ff14a228f44c7918b01ca11dc29884190ebe377433c960d11aa42dc0f880c928aa1ca44cf822d2196166421b904088ab05cc31b81bf08aa265c3348a3d131e1064a2c83ed106a20a46f68a2c81cb263c51e8637037e114400e802313b2039449780d5216e20ec7948dc511aa3c5c516867909da164c30c4455803a113c011861b0c96510c78b8a2d1492276451e865508aa263c072892f01aa42dc41d8f271b8a23542ab8e1088ab114422a90771c26056cb06497d82e625f44b6863707da25244d18997147a192c32a8f17132a29224d1c9490c6e19ac013801d0cca19a49b8817514a2263c0a484191f4e5a44301918b13e9265e00e80232886435c4ec8a3d038e03946f8898e92fb25f40b949958bba19e4453955492fb4174019492f947a263c8bf89d88d6f4eb48bf417382e624bc506801d0046037400e8995084e4f8c4be86b6932b109c3af8ddd21360bb4921898387aa10ea4bec30105f6268a35bc6b7132924be219866900465284a4846b785ee265a0b9cf17141a56bc9d7801d0d5e260c3af91250046037c3a8926507fa100c35386b70f3a10041ff958d002a08bc013844f0272463495d876702e625d4149809709b6162c5b3897d125d272631a86331461260e21391750fb21994b06497d88a211542e6902917cd25d632a8657130524be33c88d5216e443c4ba892f2302274c20f89c892eb260c4be897527a30344ae053b38cf2229ca4153ad906619e29c0c371013d24de20f9690925f195c49b892f12764df68bf84ed01aa14b49e653719292175c52849d383e2516406689d2a26f193c2079137281d4d76206874b0f9d4d5e20693d0a26f1d2c89b5347ab524f942b3533988b23d9a973ceef1ed943b6325909d8e9650b284dc75f05dd426620781e4a0db0ff483650938d5e1adc3dc9083886651a283dcfed0b3e3fda81ec4951cd939f681e825d1cf941de3339630a0df071432790d6a0db0c341d08342a0d30fbca8850678a5a23426d3c4512012369c2499024a0c75704887882684af54d412b50618e724daa82fc8d7122a4b5a82ec7e114c1415e088969ca0a3037c95d45578aae19e2426c84d209b14fc347504b851608b2019c03314c1))))) (q (q (q (ReplayFast.packedGroup 6 0x10d452292990fba1f6c1dd85b30d6a03144a58a1b0222509c2bf46b18d12251435888fd275625463548013004a1ae4102813b298d23f63588689128a10d44a8929911f925463548013004a1ae43ce8139217a1d4c52a46b18d12251421a9299076e251494c865f0d12004c012820b040a256c358813b068e0f443ee88e50d1e1ad610380130036081429f8097136d1ac635a86b10d521ae4322895112c1256e35a86b10d521ae43cd83370c8a15242c3895192b614fc892468992d225144a886890762266c4d382f913a91a2635486b90f3a1a243a98a4513e2551c94c89fa8d1317cc32f864512c242f40cf93dd229e1a224a8c969128a25444b9498b85fa27524b9ca5d0d521ae43ce8013041627c49b489fb06160e24a188a450c8a25844ad853f08dd254652e833f080a03160628968928b25144b483ed134e25444b9898b1472541451440c5937e004c0108a292c96031405b93bc92e71ac435c93cb0f72384a4a8c419082a105c4b993cb138d25164a2896914ba293472b843312a21ac400980250d72378c70989bf0f72101409c89f1021e23c41b88f649caf25441cb89f1080a26fc6f1c9a705ea2752526c9a7128a190c1048205149a262c4ea967b126e20d44f888291bf202bc17a90db137d29564938f8893f3082c102926293d3151497d49dd874654d219fc20b040a0cfa4d3c66128850cfe19f81312a7926862f8868e856f0adc15a8ec893330acc98a49938cae46020b9c63502e525460e3895092c70fb486f955692b7197c2f5868692a7177490749518866439a49ed58d14a9249e4a88927127925464ad896313d124d632a86789267193c84c48fd926a27744fc839712650876213821c851f195ca71421d8026082400d820b00420a3c20189cb043a0f92147c6a90d720a3c47e809f137e264c1fe840113321e740098205004225444a987370026006c3a989a10eea025c26884db0b15268635886a9051a1ca492484df0b15266647e809f132610041fe8953137e0a3c35886a9040e1ae410281af07661e744cc899b0ea6162c924919893331aa435c879d002608140108951817a25424c9c9bf051e082410583e5040a0ad46f14953802600940d4813892a30adc15a8ee891fb0a3c220809f08020ff447e89510d52081c35c82050f3a24c44cd4951840e08144df895113360ad473f825d207d23f63548013004a1ae410288fd237e1e744a989bf056a3f1a4a9c20512a23dcc4a982b51f8525463e18a5c8ea729743a989f0926324c473e492da072097c824492b894a43da3a9c78914890a3e02990e708020ff40098025004202f43a989a1027224b4147899312a22664b06892a851f1d4c2008013004202f41038205051e0a4c74287692c6524b601280130272081c1028301125a254c03e8e5704a639624d0c013004202f41038209040a23f44cd830105f6268417596330ece466247ec207040a23f23a9c75313360c044df47538802004c01080bd07fa1aa401286b9040a1d4cae191bf0f3a56b475e8edb134e3b22742c40107fa004c0128205076646fc76c8f711f82254a10ec0bd043937c62ee8fac926309a41298e84924f24c408a892692c7043c4b149439be2250a8a7c6b10036453ab0fc30b2861256e088811312b5509ea138f91094e3e2aa13c49509363e324efc63909da4d6a4e8c3f3284d24d64e8838d071224d24e8c9310722277a4e5c1c5081e439a4bfc97f12e6033c4e84815863a46440c88814934b0bdc4e54953934a24b40878952ac1b043c75e497f819a03444bf56098ebe0baa7e0c2b705663f02af1c7672c65264e4c980b112a156b64b480b1137d5696504958d8fc229721afc30b06bd55ce1c495eaaadf1d04ab787dd0c3618943e983d50e6955be1e883db0fa6187c39a555ba172457aaa5c7b3277d551e1c495e2aa871d7c3ef532b8f2e4caaa9ac23d22ad276e17789db05d13a364e68e8ca8070bbca0190d6aa1f005c00680be9c17382c0f7550d8cae18dc2f093b2a9e709f4a8f54dd8c8202ccb3f54c98f7618ec40746178c8204440e88459105a20ac44d88af0a06185c2b25063a0c637b2a5dc6590a6611dc29254a58292175c82254978dae4432a40c83313a551fe2eb867aa8ef49f43ed54498ea2142aa22d0bf2a8a426aa1fc653241d501605780faa8031ecc3d786bc9c7f175c71f53ffaa5600448ca53cd8cc2109c3ed4d8d8b1236342c253c1a16e428a9dfc6650fad4e1eab981eea6e342dc8bf53478cc2191c3ed927d0fb94d06b43917ea66719249f952fb8c7a04549a34d9b8292366a160c2bd05820f92044c08f011200a2971c25d24514b7637886c509261c4a965c0a5008e005294ad0bf07a2078a943c6470cc6103c8539341290247bc0fd80a5002949f638287d30e5a050a71bc29f1c6e43ba6d2c1811b4949d60398484a4d71cb438386bca41f18c433d51c18a8a194c2d1517d8cae58dc33c51799d121ee23eac04b291611cc37187d4a25f1cbc862c0a909e5005600a90c4a25b0054b475125802a593286cc0152975184600a861082cb00540b250d7802a436286ac01525b92b7e00a8adea1730054a2450ab802a500284dc0152259383e00a8e0e93b700544ed5093802a4ffa3acc0150eb141be00a93c0a0bb0054a3f411f802a047a82bc01528ed1e3e00a878e825f00540975053802a) (ReplayFast.packedGroup 6 0x3fa47eb81f520463dd47d5838103060d3c4278aa3205e46840da4817850e58e2269c8ff200d07d60fa8f3509a6404c9b1859b81d23b72269c1f5056703c479a41f583ea019c73881c38386028a0fac2b31f8a07d480d84d32285132e75c8fe883eb451c80382b31f8a132c7388e0326c23f5c12e8f75031e00b402b85cd1bbe46a424f8fab0b2202143ff80e31bc640ac12e8057010a1ffc071923b06964bbc168881903ea07cc3b180510b360a240dd92b48b37038c97782d1264656ac20292ed29aa4302265c0510516135ca7642b380ca3f5c159901326c63b7492a80f31ce10ace0328fd724aa3c2a129c19d1ee9084e15a902680cb084c7388065200e0acc7fb8dbf20461bcc3638253099631a479a44cb842639c4032900705663fdc02284bf06921a8423742b389960acc80944cb902e3cd41098e7100ca401c129859b20564e4424684cb1b72408c76e86f325e5166e40b8f35042639c4032900704a61be46c48db91dba00fc97990230996166a6c4c065200e084c738806d091a129489c90228567205c79a803d042639c4032900704a64d2c522902320560acc469883d227e038c474896924e23eac25488eb20350ace15682b324323b7240bc065200e084c738806d041a08c402e80e91dba00fc0789013098a2914815913b2046205c6c4901a9a4b291481546cda0264d2c1aa42138d9a084c81146cd8d9a3fdc36980570de612b4518892501f2409c8158c078eca404a366c05700ca401c129821320461bcc3669229247e40ac79a939111ff12e405146cd805e212c071913f180e363c21e848d0b3b3b74172902686ab03b479a421380ca401c0768f352696028e07c901280cb028c1aa80651ce2126c24a90131fee070e9b18dca80cb0d5424680a30df6019412982131fee00f424784912026406c9068fe90386212c89f8d24838708e40e1933b05a23cd47d58067250a4652109c0a30db20d54246804508e2155412982132026125c80d9195241a468491c8fab1fd240bc7ba803901fa060c08c421381460194129821286ab028c032825311fe39c4366901306aa3fdc109cddb26c6409c76e8213107a038c914876720550d5605188ff1ce21b3480984dd08ea094c1aa859d1fd20a340d1809c91ff03e480988ff1b9703cc76e48ff805e028c12988ff107a349621e89df8ed2409a47fc6fb00ca038c11c81c305a23cd405280e125da01bc91940a3a04623fc37d8dbb014523fe81186fb04a60834118848d0942124c24e8e711fee406c0518045102e363c033883d1e6a038c0e140a3a04608341188edd014612342508493093a39c47fb901b007e205ca87958f26ee1934205857b214d028e76e86c70df601941298e011c0a277c738802f180e038c47f8dcb1e6a0b4405280df00de3eac77c80a30109301e36388e70e2d277e3638253256e214e0719343247e3cd2366c6fb04a6214c79a86cd20461b1c9a28dbb11ce4d0c76e46cd84a6214c79a806701ee3b7401f9343107a4d947fb84d705ca4bd4813828d0d9a10f415a8fe9007208447ba831f253a40ba2dcc763204d16762ce8f750c4e4c6c41e88452036466c8a091b91b6a16442aa81a50c09167637d806514c2212c444927b1a4a46e22cdc25312220d5403491950132025c80d828d033a3f047f44355a00e094c1aa828d241a406c2e38595180d0d567d586d304a638047028fe911be488c1a7884b0b72442c89f859b0b3a36d497e92d906aa14bc4ef4fc1a6363dd223ec50d25ba23a4473910b233611f2167c6f11baa0b3c4738f7523363eb668e92771f553e267ba8a6111d13cc60c781891eea4b2c7d54f1389be3c2e07c8e709dff18fc27686188afb50ec8fb857d24a53ba6207966c8dab1b5c36a87cc8d0f17dc29f86869db315ac316415381fa0d4c0c181529d5b010c9a44dbb84d636ea742d483114e38fa0b1c66502c539fe1f6887510ee42dc41490a3030a074a11dc061047539f62e791c09cb317bc99546bb87d21aea0e8c63d03a1395e01d8efe939b127c4e64e2d894a3c4a364c4a30d91058e0b1922692471bb44914de380ae4b8a68ec0411c59272e4e5928697f310c4aa149618c8a2582528c4df14a116ee14085ba95bf12647564a5d8dae47aa52ac3db15bd293636d8f0a948b13148aa40a384a6028a51cd5451a390d9e21483668e670724399423b84c608ea514c23117f1286e32c94e685b3106c16c49fb8cd249b24fcd2692cb927c620e951693ab1994a0087da938f108488849bf8cca26de201842728ee45d24c5c635184d25fea6a9256860f0c1c33d494b881a252a4a2c9bf10bf1ac44b983ff2cca27541038945084a217c7ec82d31e6d082e104820b084e0f924b9c6b1131628224a2c73700a6439a19fc3b1067d0b5e16b894492d30184914902b243e407a4adc7a72ae50b361668951881e193c01094a712971d2cb3242cd859a1ac610382090d611ad6206937e859b0b3400d802120a10b3635a82cd2b5a1ad442f897f1d490b361048205081a1d2c16649459e460b54798492787e637b247ec56b23651ad60098021017d1ac621896088d130fec3f0838f087103160098025128a1a2435885eb0276031449385eb0ea61aa435c879b1ee5031610586a9128a1ac435c85eb0f361a240128013027608141a383d112a20e1c4fc85f108e2173432f896907da)) (q (ReplayFast.packedGroup 6 0x70e03c8e71005a013c034819d03863f5c13e8094838701e4738802f005a04040ce81c3205e1b0c034848d01ea401c424825104c60dac7f441c38b06211a07ac0791ce236fc25f802f204501e603c81c3204501e6016802f091a03d47eb8079200e1bc46e0902f0146133480d81f51f8a09c46e7890d032606244738fe91f56466c03a836d1b2e45420fac0f503ea3f5a07ac59b01e63b74102802d01ea0ccc1e390270d8200bc24687bf1e6a4b2c7d58e1511ce466c37993730af6406c93b84d281eb372c017848d005a08ec03c80f484771c4403d8fe91fae0a5c15c8fc5040a4dec81786c304761efc109cfab25963cd207ac1f501e90846038835481eb401c10380f520561c4403d8299230e0d520fac079040e00b437382111fd2372c80386f1005e12340fa8fab0426406c6db855526e5084e01784cd014507d601692cb06a903d613b86f1005e123401680f52036458c473919b24ee49840798fab03ea3cd2108c27b12ad03d602c802f005a15ec2669013245a03d43608edd2916409a0fad2cb1db901e647f802f805a013c94e902f0d8607d423d8573042239c48a18fc5005e4d4489f88e904264fdc813892320560c7c8f9900700f2434a18fc4b5094212cc80d900711e6404a109d1431f8a11ec016929d205e07d41088e71005e4d4489f88e91086240418f85550af61e2c25a901a842315cc016804f00d608447e286e70b5e09f41168131013508462ce901b0ae611ec0fa802d253a40bc36185bd005a4a74817831f26a2084401a8edd05ca084a2ded13f11d224342de459da6ce00b22b9cfd7005a15cc2bd85af0b3701947e245739fae00b423d81f5009e406c2b984b5093a12bc7389007202601b46ed8a45204e40ac49188e701c6494450f8faa8ae711ec1c3871103ea30248a1829088f707d4016929d205e1b0c7f4847b1f8a08142d7836b0aaa15ec143827b203639c47eb84b500ae4e3449288e711da40ac07188c3247e03cc79a8edd27224b2c79885950bc911ee7f4802d00ca3f5c9b3847b050239c4017859b005a406c2b98fab00aa06240798efd0b3915ce08092ad033e01d41b681790cce45b42b9911d0b81166e23d8259050217a4738447b88f639c40328fd70b3617a625085bc8b3707d4604447b805a16ec12cc0651fad07d6016825103ea3fa41b58fc504e2096473885bb1fad0dae373895683eb0944016804f04f209bc1318e711f8a3f5c75686e70b5e04c4116405f95be3cd2028d11d1fad00b60fa902300be3cd41b58fc5005a166c80386f10bd21644028901b093a1c542689013102e1d547eb91872056143423d888d11de4b24817844325c23fa23aac49d04be1d5240cc4431fd1205e24e825104fa3f5c3aad2a12371014602f8f35005a0dac7e2805103ea408c3aa8f748bd300b41b58fc500a2017c79a81f520463dd42f4875589aa468481794ed050e09f48ca8fe91fae213c7d544cb84a209d426545e986d63f142f493728e5b037c0f9966a8bd307d4811802d0e2a1344809859b200e406c24e86f100be3cd41b58fc500a23dd42f48287088640bc361871311ce466c98293031f5517a62aa9023203612743788fe904ea06446db871b1f56239c47688c30bd21cb429d8c0e8e5b09f404992b51fad1c561b591431f89166e016836b1f8a12fc8a1402d86d63f1402f8f3503ea39c42cd802d200e1c5424691428e2b3f5c73890230da21c54396870720551b460518e70805b39c405181f5204612842cd8fd700ae09dc7ba836b1f8a1d5401690271c2a23bc0798816805b3dd4016805103ea408c4e786d120351d560fa902300be3cd41b58fc50b363f5c396902b0d821d94813472d80ae014449280f30d823b7481382c323b1166e0fa902304ee3dd41b58fc50b36409c360872d20561bb43aa90070942016438b80f901e623bc80988179dba200c9c7927920351d5602f8f350e1e1d52396c59b204e07d4811836b1f8a017c79a8f75230e1c2413d8fe90e5a401c3aac71501451cb613b84a10de22484635471589720d222cdc1f5204609dc1b58fc50b36200c47789b32285166e0fa902304ee0dac7e280511eea03e48098de12286273c803848d2036016493c436b80be3cd40fa90231eea00e4135859b1032409c36f836b11d244fc6c788d31dba0ab402591d886d739c4811826b06d61c54803436b80ca3f5c811826b041a1c3c40b87550e1e01c4103918725d61cb414c836b13aa446240cce7100ca3f5c811826b0072083421e8845227e200c4748715200e1c3c40b93951b4a1bb47d5902b230e36849754817891a0d2238ac4a11465166e0328fd7204609ac2cd913f11d2205c38a9006902f01c498f459b84d6363c46992f11db9017e0fa902300be3f14363826b0b3603b473884bf09a2401c8098adf24564d123aad02b0dda4e5238ac6c70de21c522cdc05f1f8a07d48118f75007201947eb80e91dba166c2ded11d200d166e378826b0d8e0b94813949d0879017e373805103ea408c70180ed1ce2166c13e806b1c3a4c2c803870900be40ac28d96b1091a497c074888b1dba23e44838755204d166e0768e710dce03240fa90231fae0b4c91f885101c6223447385bd200e2b7c80984d1249e166a2dec1f520463f5c12f86f30dce380c7e9806d097e1c1c81582ed102e206438a89230d86409c2de902e9033) (q (ReplayFast.packedGroup 6 0x54738807925ee401c37d84ef149a101402d802f1fee4dec817855b1b6e3eac6d58807252e4f6a042c0792699016e03c80151ce200bc7fb848d00b6406c2488911200d01e600a8e7100aa070c7eb405b891a01e47e286db00b65ab4803405b80aa3f5c02d8fe9002a39c403c8fc5008612340178ff7091e404c3b394ed20563cd428d825b00aa00547388fd71fd2486c7d5834f07022fda02dc015241a39c200ac0551fae00bc7fb80151fd2016c24a84ab200e406c0328fc50db6131a02dc0551fae09740178ff700aa3f5c02d80d31eea021402b88810d9616e2069c0151fd201547eb93590b35021602a8fd704ba40ac02d80151fd201547eb805700f23f149ac8f7524f21ffc0718de280b700547f4901b00aa3f5c02d80791f8a1b6c1448de320561bf439487671e26404a02dc0551fae166c425910b002a3fa40178ff726b20a247ba92b3205e42046e5401580aa3f5c02b802f1fee00c47008e0504c201e47e2805b002a212c428910b100622344b88085203605fc0c681871eea3eac0809213272e401c81791b923761b3c32c8461248213b431c855912b1016e01780f51fed005602a8fd704c2015c0178ff70062005443f8885233620144b88085203605fc0c383551f56484c8038ec12371005603c8fc500aa3f5c1308057005e3fdc0188015200e016c7d5921300ee406c89d923d202640bc07f86930d9608e4069902681ff00bc7fb8461255e13e427d8f75204e316476e405b802a401c02a8fd704c200bc7fb803126761a5c37c846120561d8c81384f90d99005603c8fc500aa3f5c1308057005e3fdc0188e0311be4bbc91d8fab05a20d2c00a888f100a25c402d808520363dd40bf804d02024e5c81786cf2482155409f832d06720d54037872d179d005602a8fd704c248ec1a692ef11be01e47e291b92376005481387631bc640aa00ac65900ae00bc7fb80310406380470286cb266a11842a2863909da005446388010fea25c42d240d380aa3f5c3b19540802b13b432c8fab040a00bc7fb84471c0238142a2845b0c72231c3fa85a5255e3dd407f804d0fda028406980151e6903fe2a380ff1c2101e612c8055805e3fdc02a82851ce201e407ac495094e1b34803407980f23dd402a827f1f8a0a1473882831fd2081c0798edd02ae200489f80f50da1055e0768ef7042503d60178ff700aa09fc7e282851ce200c41418fe91dce277a03cc02f1fee01541428e7105063fa413f8fc504a2055c422880301da3cd402d900726961b4202dc49518d501560c98fc501ea01e402d8e71005e3fdc02a8f75007603b479a934b200e125402c8efd13bd064e02d8e711c0603cc0768edd1e6a0124038930c82af09b431340f580b61b4203cc05b1ce201547ba818d03023fa48b28faa80b7016c76e807901d23cd203cc05b1dba00bc7fb8e03264a3f14369870300aa3dd48c3902b01ee404c26e8769204e13fc92688f72282485c72b902e80b700bc7fb8e03264a3f14369806b13721c0ca8f8429069601547ba803f00f2016c8c382dd1c1e4be48d68095200e123426f815720363eac031819280f3137470f405b9e6a00fc035901301ea016c92c900680b73eac02d802f1fee380c9928fc50da61c0ca8f834b00d601547ba8475091e064c80d84df147a01e404d41938b2a45da03cce03264a3f1402a8f750e063fa40da807909be485c81740f5807e00bc7fb8e03264a3f14381951f00d601547ba91651fd20ac4803848f0326069407a4193807e00bc7fb809b09be03d680d8267263501e60178ff7091e099c191405580f2164402a8e7114a20abc80d8d1d0b2901560518079005e3fdc70180f51ce200c402a848d09b2130c80d90070b2a01648b280751fd23c5c13981931f8a0214400913f03e9015607a8e7100f21644381802f1fee380c8c19007092a485c817823b1f5601547e282111e2d01560178ff7006209a402a8fe884d33bdc136883e847703d4738802f1fee01e42c89183200e12548b28fe904e6302207ac0790b22294426e82af2036163c2ca407980f24d647e280f500aa39c426e85ba80ab015444287f303eb00bc7fb8769204e09a496c4055a2ca3eac02a802f1fee1b4c01e87030ed2409c3b3902b20661cac13482b525b2210447a873d0f8640bc90b848d09b2130c29f92411dfa406c2e383dc81eb01e40518e7100d601040d4809480f303d403c8e711fd200bc7fb8e0300e2461c78b902b04e63f1407c901326961da48039027092a016437b92d9233a11fa07acf3500f203b473840799a3a01ac4dc87032a3e10a470193251f8a01047f48207005e3fdc1bf8313005201e424684dd202603c479a80a51dba099c6dc4079808246b2017c0791ce200bc81180f524aa3f5a07ac0f5005a00bc8119239203601e473884d703ea163c2ca85c71f5601947e293591fd2096c51441f5805e408c03c8e7103870a2c2cd402f81ea401c03c8e71005e134480981c31f8a07d444688ef1dc107d60fa80791ce200bc26a901b091a03d480386f11f5a00b20fac1c31f8a01e4738802f09a2404c26a901b091a03d480386f1005a07d4473919b24ee2b7c7d58f3500ca3f5c10392cb1b763b720fac25103863f14363802f091a03d48f99006838700b40e18dc1205d070e017848d01ea401c37880791ce2135480d81c31f5649dc44688ef2591) (ReplayFast.packedGroup 6 0x1c4474910b227e081c7018031162a4b6476e8fc5014a470c02480df085e435c8e480c105ba102c1f281070206015e8cb81fa806314a40018fd7000239c40178ff7006200dc0768f3500e2005481188e9221638a45ed88e72336081c02c86c51c023814813876520561bb402b90070982406c9578f7501e63b748e192cb049d015e31c8e211b16145c289854501e64d6a01bc05b002a1c6c8114003805e3fdc02d801520461b149c680011ce200bc7fb8015204603e480980590006401c260901b00ca3f14102805700b6239c47780e3100648fc4d780f31e6a3cc476e4003800239c400a90230de600bc7fb805b00b23804702847506c6139400188e7168e1cec071919b1f563fa491f8d8b034e3b0479a4003802a408c02d86f3005e48dc7fb400180b6016400a9023005e3fdc0018fd700ca3f14000901309b6131480d9007006e24349898819205d00de02c80012026131480380152046000c7eb86f300b600bc7fb88e700be214c01b8edc8003000481380031fae01947e2801520461bcc02d802f1fee15dc8d58edd1e6a0b0c90c4001802a408c0018fd70de6016c02c802f1fee1b1438b87bf11d2239c79a910b00ce2c5476e9343014a401c2629013232600044858d908007016c02c8015204600bc7fb8e0300d6000c37586f1200e13142649013203603d403c902709f218ac7e2827d26161b9481792db0d9101e600a902300b2000c3789007098a404c264901b0dda40ac02d802f1fee1b14701871b11d2442c89f92af243a3dd476e80d31f8a00f437a82151b6a0ab418c855503b209347f480792066027c04988b881a709f448340038006016c02c802f1fee005481186c50e2e43dc473919b00be404c27c8577204e3b7406984c9200e2b7c79a92f324320b0c7e240d3805e3fdc02d80152046000c362871700be404c2bb8edd11d2442c80d85c9205e03fc7e292f3056501e637a82ad007e59c4948405f805e3fdc00a90230d8a23a488584630aaa239c8cd805b00b2136c262901b200e17249579277205e3dd47d5819d14c204044238fc48007016c02c8015204600bc7fb8037007a3b747e2827d120e409c00184f92026136c262901b059e401a001c05b005e3fdc00a90230d8a00dc76e803d1f8a09f448390270e2e239c8cd88e9221600ec7ba937b205e000c02c844708ba156c34f901b0e56132426d902b200e404c8c3805e80b701e402d8e7080f3005413b902280b70054811819300b6409c03c8fd704a200548118e03120e1b8402183571dba08b46e482bd04ea3fa41958efb01d251b41718f3480f3005412f902280b7094400a9023005e3fdc13b825f04d609d47388fd71f8a3fa402d8edd01d2144479a91872055016e221902f00d6016400a9023005e3fdc70182bf049a40ac376805b200e131426480792025016e00a90230dda01640178ff700b6404c26d953f203605fc0d1855b117e3eaa02dc01520461bb4017847d1fed016600a902300b639c413b80d311ce038c02c900700b639c400a902301da3cd49c8834920561c3c3f88fd680b300bc7fb805b1ce2005481183631baa406c474910b17b6155402c40d3805e3fdc00a90230d8a47cc38c900700c7005481186f300a10166378805911ce23bc8cd88031b1626bc2c8817f0c09016e02d81571811016e0ab80152046034c80386f100b63f5c0178ff704fa0a047e28fe900c6375497f8f8880c709f47e28fab00c6005481186f1005e3fdc518803d0d8a38047028dd5257a23a4473910b227e466c97e8db51b1e1bd423f84ed0a8a3b7415686592432017c6e34157802a408c0ab819384d63f120abc25101a6016c7eb806b002a408c017804304ea132c7f4901b08864c9c2dd85950b163bbc2e38d56821709ac26580431f8903d600a9023005e3fdc01f804100863b747ba8fc50aba2662069c05b00a10216189810a80b70054811825f00b501e6759901a80b7016c8138015204600bc7fb86c500f2401c6cf902b180e005481186f3005e3fdc362934511ce15dc4298edc80f3021403c8f34810b00bc7fb801520461b148d5805d20262494692407980da01947e28043002a408c0178ff70d8a4e44815892524e201844748fab221623ac80d92af04a6025a02dc0651f8a010c102801520461bcc0178ff70d8a1c5c47488e72216038c58a8edd00b6401cb1c82871fd248fc9288f351f564b2c8ca8f7510fa406a02dc02f1fee005481186f30d8a1c5c474910b162a3b7442988e680ab06949ff401580aa3f5c2cd805b00f20054738802f1fee1b6c02192f7200e021480d84df01a63dd407a81af0886026c394902f00ce1bf49598f35246240aa07ac0151ce2021480d921b1f56137c02d80551fae3fa41c0834f1a0d034e00a8e71010a406c90d8fab09be016c03c80551fae4d647f48381069e096c5fa4085802a39c403c92f70b9a02147ba935901a634742e34085810a1bf481580151ce201e497b90070086016c07a901309ba53b479a876924c21cfc81340f5810a1bf481580151ce24bdc803805b00aa3f5c0178ff70a1a46ec444910b08be13e427d90272d423b72042c0151ce201e497b90070086016c02a8fd7005e3fdc042935908863dd481792b310fe466c8dc93030b29021604280151ce213747f490130b9a01e402a8fd704b640cc04f868f1b65034e7f480551fae)))) (q (q (ReplayFast.packedGroup 6 0x15921aaca2b06c61374269845b0be617ac2e6844708960d5449f845f1122225c26f8965273602bc28185050c7e1cdc9108a4a89bf111c22580b30c82140a1aac4d308b617cc2e68447089a18e427788b10aca043418d896b06aa137a277c36309ba134c22d85f30b9a111c22588931136117c28180af01664e6c49444dd863e13bc26e8a1089df14e42998a1c89bf18f4269845b0be61734223844d0aca158c08887851d8e2532199c41f0665116e22d84d289bb14bc509445b94564ccc347850b278e0e7c059845a89ab36bc32192c289a7114c505436d889a11241b644cba5764e444fd4331931a0cc451d44c789061214350800d08dd1316237896088c3120c9e484608663106419844c38b8612de385834888ff191c345447d888e113496b8789234911ee2e88a4e8663033c198446384d24de2230c75b13e9117e223844900fe12da229c66108a511763249267038a19848fb940f21e251cc36e87410eca44bc0fa89f488b702d44aa4453a8860bf44eb44438d4613ca1eed3370ac90dfe32d82e322de59ea1b1c31f142d0cce06a8330863f14fc18f833286af040c234947c869b05bc3db93a2863f0d342e685f70bfa0c7c5238947088e113431e8111231e555a18fc357063e297c4c6896b0866272a1abc33306ae17f42fb85cd148e0d8c4a3437b861a0e949b44333863e0dec1a68a2b066614bc51d437b931a472c4b5436d84d222dc2d1436b9236226c28443638c86111c2268111231e44021a6c53f14160d341abd2670c9225aa1a6c34d279a1e9c330831f0f4a1a3c2e685f10bfa0d5c0a29233130a25ec1aa96b711650d5e226844906ae0d545108a410b4e22dc1afc8292a990d5e2268449115622cc45a88310b4e553451243558c86111c22685650222251a1a6d3cd0f4e026c330831f088e113422489912d4e499c3d2868f028a18bc52585cd0be217f4529894d0b4e044445b833f915a159219cc6630c921a32199c447089653fc320904686631124225865d226207c2196c1c1089a112c30c883b03dd00de29f803686570fbc4da431fa09a17f44a385f10b9a111c226831f115a293c32d82e3117a20ecb3d832b065a026c198895d0c7a04442b243318cb60b8c45e883b081e08242098e2a865b17dc523432b8be217dc18f8a4f0b9a196c1918a470382113422594c90c7228ba191c65b05c622f441d81c104d20f2c715431f8be20c7c32e865b14690c7e45b85cd05c6293a189d3bb118d0b8e22684490292168a16ec66727b90b3e3858fd2859b086c392829885873ce449642bf85d22f5a15ed58b0f2e52e2130d0731d42098483242b9853e0f4c18982c721ca012401442b38c9a034c2c642b191ba114213fc8a7124d09c63a5940e84db4c5ca98835e84d3112c226880e84bf177496b8dc5123a184c44e895284bb3f6c7f184931fb9096612c838d0722337212ccab307122b12129c07322f5093e67c8d7f0f12361a126c66302ca07ea125c2e7014a537a11dc40f2cbd08d60148139027e02e4aff41e38816078a02ec2d300ba08d2009c013136d08e600989be845b004c4ea421d80264b2a10ac0132ab5022600980888427004c935421180265002105c01324f908260099346840f004ca224205802624ea101c013225907d6009947883b3004c3084165802605920e1c01321ad064e00990b882af004c85541438026540a097c0132135047e00990928217004c3ac4107802641ba081c01320b90406009811e81ff004c82b40f580261e3a069c013025d031600988fa8183004c825409b8026233a02fc0130285016e00986bc8053004c0144059886210b4124402589da286a010c61b03f5004e0098973043a0ffcb3287371ba6082a00dc56f0c09004e4cd809b0026017c1038209003608140108649004a102c85782c724ce14fc3b4953b0525008602f8021004b1ac44d540218042017c4a580588043217c02f86b1128a0dec4d240139336026c4a880130042009492b91210181009602d87530d521ae43ce805f018a0714009801b004a1ae401086490cc24ccc22985f32a6d031602c90308137026c10e83ff2cca1cdc029820a8137026c50482cd0189026e50482cd00b2026a051c6450c09026e181894480f3191434340718c6a274a033c635279e4b5a032c4051d11018e33189a72921017e0e284010415016e203833e80b3569449e8a0680a34424b3140378be24822018c22321b100be14b8043052100561028029054a414c997824a80071ef43d6400180060054811802f1fee00042568e710926401c03684a9203612340854003802a408c0178ff70002124c803848d00c61b144328015204600bc7fb8001095a39c425290130926401c0018fc50086291403684a92036123401885b51f5625a47eb870f04fa0d24a7983310136009c298930080630054811802f1fee00042568e710926401c246929a800700c47f48001091a00bc7fb80152046124c80380630952406c2568e71000606940d58fab1eea464441e80e326760142001c001091a00bc7fb80152046124c80384ad1ce201b4a9d8edd002a408c0178ff70002124c803848d000500c600a9023005e3fdc00084ad1ce2124c803806d0952406c24681af2a763b749d38fc5000701947eb870f01d20d2479a4001800239c405180031fae016c0008e71005e3fdc01b80ed1e6a) (ReplayFast.packedGroup 6 0x10fc505415188c618d43f0898d2106251c0ed89f302a214120edc1db070e0e444fe84330f6e54620edc7e103da054632a8a3a825f113422581c10cae4b92093c6570c6a0db200ec96b08c604bc093801d2876194c223844d021a04ac1918a210aca22b446b83dd0cf1007609781270a7650ec086812b21e202bc00e8a46824f077409381db08c6194c284817f088e112c0a88a010a760cfc0e0836b0cee234446b89ad112e102ca19850286d725e423e87a7018e280c3a8845e867f194c3dd8269251d0546329869d0012001c226869b08920db43f0837f05c6235445a96110b460d4c0a8881b12121eaa189c44708960dacaf041db88c6049cb578dcd03ba14243dd81db0a121eec189833f07bb14d450e433f8ca61134225833f0a1a25ea19fd2a50c361124225847b084a42fc0a280c91ba22872189c6532d5e02bc3dd8447089a1124225853b0a06225444c88b510de22bc73e81c10ac605143c2878908f64c644bb41db8ca602bc223844d0892112c510853b0a06225445a886f0b4607040a284fe824f077428487bb088e1134225810d024e04ac0948313067e02bc0ed83dd0ca612ec510853b0a06225443781c12bb2261225dc3dd0ca610d426e43dd863e290c513801d0a5e28da189c12902560c7c1ee84d31312070432d831287bb04ac09483dd024e043428487bb088e1134224844b0ca6132c26f8a050fc24b946f98de5097637aa26fc653088e11342248565115622b445a88d72c221e9c23e853b0ced11f63f08e1312f10f7618f8a271402288423e89e4867f04ac08681dd0f760c7c19f8a271442194c1ee81c12bb225ea19fc401025204ac0868509063e111c226833f148627b42b28789115e246494187cb137a1cdc26f433fa206186c28487bb089a112c329853b067e2634286c1c10b310cfe21281fb033e4e220eec31f088e11345178a5b0a76194c31981dd021a04ac52592810ac9077618f8a5b0c66194c29d844708960cfc33c88d7112e140c05a89c50816077219fc31f14b618cc329853b088e112c19f4509863e18d431f8a2686470c7c2848323148511f63f0847c8a1318c43198a20897712ec236436d8f760db2189c31f14860c4c4f644cb83821eec31a84cb06db1f841b644dd8c6a111c22484dd06261e246f28df31bd637fc371938289bb111c22689e1254a04344f385650a6a4a02265ca050626278223ec63b08f90c4e3dd8447089a112c31d878906250f76223844d089618c41ee412f825e251a1e4c449089614741e1c8a10cf10db6226844b03824b92097c12f12d50b8e226844b0cf60f2446a83c5078621ba0f6c63507de0f22097c1ed0292118c32982e30b22132c505836d148e26340a5814514be27f4097929e86db111c226844b0f7618d43f083ef25ca0f2426e8de51be6060c2bd8dd8825f103ca1d812f00e60db2282c3e9072e0f26226844b060e0f241e592e489ff11ec4c244cb829210fa1b6c44708923fb42bd8ffc83db118c0f6896b06da10feaec898c86db10fc171846312d607b4223836d2876132c8fb8a0512da160c7f844cb8892113432985a3117a2094a1d810d086e065a1b6c449089a194c2d187f511b20db41bf8a5e86db194c223844912f2283c3dd863506da37ac6f28df30976132a21fc4630892113432985a30fea236433f867b0c6a18cc4b581ed087e14d451f443fabf225ea1bfc6350fc219ea009c64b002507b6224844d0ca6168c45e8825107607041bf81ef07960db4317896b03de104c0f680cf14064a94200810d032e0e1c21f44fb8ebe573a27cc401084a081a277c40f0c9e1f54499804f1b8211cc36f8ee889bb0c7c22384491be637ac26e8de488f7109401092a4867f02bc2818897251d0b8e171896b067e297c23d898c89bb12ec300447b8c7611342248e130f4e11ec26986530fc258443fa88d90cf2576429a8a0289a7031c3a88e130f4e0c7c2268449089628dc32c85a111761fdca74852688f7384c224923309164022231c31f14ad114e21c8a0a86ab0514919433f867e18c43298447089a47dcafc87850ac622b446b8679130214b44bd433f863e57e44c442e3863e113422581c10cb6052417188bd0fea20ec0f783cb118e18c4191c639144d0c7e26984530aaa0d5418f832308c6259c277833e803b111c226844b0039118e23d84dd08c6134a277d3f10c0911ee1918453063e173419f85d12666257a19fc32306aa4ccc4b3432388a60d5418f8323142a11ec19184f908a618f4223844d067e13ba27cc4d308a60d540888115128248544f544ef89de0c8c1aa84d30a161d4426e88a3146a112422585210cba032495d898689df0c8c1aa84d30136294c2858751037e1374229844d0892112ca6488a30a3a28d2191c4ef09f2196c229863d037e134c223844d0892026c9e687a70b42116c45b87bb115a0c8c4a68565242a04544fb44f988a60c7c2e88a1689df0c7c50b845309ba134c2e884ef09a648d406484530892137422596a7028a374431e8447089a4f343d385a7116e22b42b28111022a24e490a89e689df142c9e687510f4e117c4c044dfa6124f8a229c4531416291c32286610d1a1a2c2e68355149e14a4231d3cd0f4e142c3a88a3b08bf1134224844b0cb21474a3585a088b71134224846286c71a0c32492a527360714285916b0add007631c8503003a)) (q (ReplayFast.packedGroup 6 0xa09ac42d2abd03be2318089000a18dc0778e09025d03be0448449201202242238ff908c6195c04480050c6e06fc16e826911ae19f4225844d0c3220ec09a84bf06660efc0f880ef1ce50cce00284630c6e195c225844d037e0b7430c883103aa04d425f84630cae02240028637037e0b7413488d7252619f209ac00508c618dc32b844b089a06fc16e861910620ccc09a917108c628442ed8a208667103423591490dc61f3a0edc6e308d504d623189bb0bb626c2091c4630246076c09a42dd811238220edc12308c6195c04480050c6e06fc226844b149e175c4a3833303b6043409881d313e6209c41490b710de21dc9e983cb13fa07bc0f882dd028a03241ab8a0b08720e544ce8e1913ae45fc51d43578c96022422385530b0638ba199c64b000a0fb41f98a0b13e61e5c2a941db88c6195c19988e103b50cce2318123149e175c4a385cd0cae001431b81bf089a112c41d887b27a627f40ed88d510de0f2c0f78145036a0b7604483870752114a0edc089000a118c31b837f0cf9048e00284630c6e022409783c50cae19ec46b882903aa0f2c07483e081130224213911108c628ec32a8089000a18dc0df81230eae45d43bb86650f4e561452f87bb149e116c2eb95e7128d048e51d846306da118c51d8655024602240028637037e1134224844b084e08b452f87bb10e2186452787f710760b7428e898d0ea24f4c10a89fc8247118c0ed86750d461a8404480050c6e111c22583330806076452381232d2e1cdc3a689c106ae28aa1aad3a90a01048e00284630c6e1e1407a89f302464f94ad4433388c6076c33a866f0b9a1a8c3508089000a18dc0df844d0892112c52f8a3b0f760c4c438810d0fee14743a891750eee188c30d8665026a161c062858883b700142318637037e113422583dd03b628ec32a8a5f0f7616620edc6a30d420224201833103b203d452381db13e50cc63a396968113282c1b58463000a18dc0df844d0892112c3f08a5f147619541aa867506621d443ad875f0eae14744eb88a30666203c4c683c9045a1d1c21f9469011110fe32580c10f990f2670987570eb6118c33a8449026a0c7c32580c11c621d943e6433188c60d5433a80c706610d56231836b14761954002863707ba0f243a887dd0fb219943d38355149d0f76231837f94760db62968a2a86d7118c2198431145626344eb836b0a5a28ea1b5c33314750d5e44f850086ab00142318637089a1124651961085bb00140df84630c6e09a445b8e130f4e113422482dc863f4464245807303ed076e23180052b52045441588af03b50c4e00281bf089a112c26a42dd86aa16a210ec3ed029e196c70541438fba37f41e881430c5a1cbc3e942178eae55ba0eed4570a9219a40fb821d0b8905c63db8bf882470014223844d022a15a2002c31f000a295a08bc08d2a02021c014401d80fe3932004c667020607fa002c96b003a00140048a5f026a0224841898d1476195400e8009038243c4a07948b0e6e47dc3c280af28760434223844d089637a47fc86710cea21bc9ad88ab1442111c22686310ad1002600e80050012502c52f40d383ee0b7403980ad0386037a004c9470bae297c19f8a4e800b0074002808901a6251c32685cd0bc2175c50b8a0b149e00242a48665131a48cc95d812326ea0d5a069c0890c9a18d43dd81c50b9a11342259103254a251c2f085d7142e293c2a481230cca18b44c680a90382195c069880f090220d49ee918102e227f2044c9470bba291a004c7e10c6a1eec226844b0382195c20c886f065a21d40c5832a800b00145158a472242373492b80af141618d43f083130e722702002c01d145618d43dd844d0896155410b8135000a002450589f321061e244c68dff0cae21b448e9283278e2702004c55502523bbc9b9894f1415001600e8555026a176c0bf86350f761734223844d08961e141ee8319080e508c0448005001237940ee886e8013012c8e84005803a173c2ed85550c6a1f042238009000a1134455856906fe045a10bc6350fc2085c086812913e6111c226878925ae468c2b44217803a28ac3f083ef0b9e176c2aa817f0c6a1f043dd844700120014226869b0896085c4898919123622bc44d836d0ad20dfc08b831907ba37fc7fa836b10de4dcc3368fc31b76140a1eec7c10f3d0dfe34e84470d361a544088813120a23a43d4871300020dac3bc837f292e3fca1bfc6e308e6594c3d1436b888e11248028ff506d640821b6c5db0c6a1eec223844d0892112c3c287890abe3bbc6ec8f6910de19b42818f6b015e12e4a1189e2842f1554002869b0d2a1124a0687c725ae1e142af8eef1ed24dcc7b08217227e23a43898f6f06d712f48b341dd8cae263209aca4f0b9e291a044d46f02ba04a4a119329036602940448a168247199c2a48123026a07749ba81030052120416e41dd8cce152432681c503f24a54939810283b7111c22686310ac9049e2a4864d03ba1e5cac5813728a20b942c6401d88c600744b5812703b6297c332836b148e18c4afc898d0cae28aca0787410e8e08443eb8a3b0ea214b41e4436b92d60cfea0791f70e820304191c75b2a9508762e585ed272107b63338ee3084a43c4a1d821d03f5077632785490f2e04dc2f6858883b700745274127824e293a0a8c65520cd049e2318151024e444c505415182a2) (q (ReplayFast.packedGroup 6 0x169e29a853b1a55168629a853b1ac516765e68789175113fe14f866508621d7c5fc87af0f6613fa0acc1590051166e82983e48b331e2456d458f80e600a22c1c42127c515de37291cc8ae70fcca8245698cae1fec147456395c2520c67b455f801624bc223455ba78e111a2accc1f060232122a9c7a71bb9151e0c98ddc8a270064006813e888f35142898d4500164d5c30d9443088d14c606890628a4f2f9c0a145218e961034861451d817600a228bc24522ad0c4e20c950482431d343a2805a81ef071c1d18219061a3a2442693f52a5e0a8409080288017361400580f70a2e027c1d983128a370c0458345178a2635120aac429282903de9e38155134e03da239c0e11e6503de6c1800b01ee11cc28b851b29421d7c5b98bd1190e35dca388301104e308485b83b32afa389c11e8d1e8a371004a1783128a2f4ebc1714473a78e03de28b851b1a8a360c31a87e108e61064b5480f72ce637e45b444738fc22f24038847311a9146e28b851b1a8a0c0c5c88c8518f618d43f096a88a37146c0e28517053e102c218812f07c9146e28b8d4505fa331c5cd86350fc25aa465e4517a9420552289c303190d05562238d44823719541fd90630ea2031a02bc1550236015a288c4df040514361f981d48a1301140dd4505aa1e470a280c4590a05137626e8cf689ff047cac890e4822f1c9408b948c89fb10cca6d44df881657c226ec7891af90d8e32b836289ab506c31644d393a620ccabe44cb8caa34e225ec6350cfa4414a0644bb905251c225cc3ff087511f68d7947084f309e4743447b88f602d40598b1c88f731cc0588b608017002c6c24473a16e2f4420c8bd128b235da231cd1f028e2f42225c2192161002e00589a7063d000e001883c84d3064c709400b888e09a2001c003001509a657082690896351222fc827216e1136664917f1aed112e18f8b73134e35b4231954d105a226c4068827221e42dc05983fb0c86142c3a8844d0896117c23d8cbd08e60bdc9fd83ff18f511ee32e906288e732f417d8c12889b2e6c5e480d10a5e13b417d80fb0a42140c5c0807b00fe11d422b844d1779118e059842527c6030c21293e30a160e7c769852f1aed117e225845f0cba32f4689841f27c1117ea7191811935116e32e80cf20c5114e05985390bbe185a226c53f1b3909a618f82691a89112e06680cf19790db69bb916d23610cce3219316863f360c199831f06da0c0c2238c8708160dce14f842f038e19a45fc875f0ec20f94877878106e61ee21abc4330cd20d5a224c6551aed0db61b68d4486f30a7c205842f038e4e2ca4d951b02164344a014357a9aa541a199cae11b0a0db418f83330cd210cc919954516e60d5c5fc875f21de243c1bc817921a20edc6a295d719ed0d5e1ab8449257648cc21986690c6a071ca4880ab290a0194225807111ae20a4a4182fd1925112e65e8ced082e2742224c357257648cc2198669038e524469c80ab290a01c446b88292906019466c444785fa3322199d4a10666318417e8c32888b0c2c9ec436d86da360a1eec79f20310db618f94a106d90f2632a8ad286ff14ec468436d9b0a0c7caec866922ea1d445b98cc907f635dc32a80d120c635b21b5d49b22f10c7e6c18d8517a20c7c31a87e12d5235da18fc31f1a890d8e32a8bc886af1f846a2435392fa03de07480f72c490cce1818bd8863f360c18f84230ebe4f1cb469265013e0f549f382eb24860dbc141958529321d3c3b6431fa78e0c7c55482f715390c7e88980e1278e0c7c9e3926507fa0ccc17b8b2b197a02c406780c31d490cce58e8c33188a0a3c196d1af29050c7e5cd82f717210c4e643830118410b8e1718c3306022faa171c2f705f62f7a16ec433038e100c4d191c705c2492c70942cfa856091c03a92a284d30c6c9cd8649038a198428593cd24ce4ccc8b58363283a18b2126c42b049a02948f74213823e0ae2105c64f213906deaee91808287180c80e41238c6a048a097c29f08621d7c6ee90ef2b221e04386811f21c9048ea06910501c903be0708f3681130e1c6fd402d8c86209c48989491c19000e0018a2a800b1c2c18f40039476118c0018089000a1124225852d2576032488f4003931a000c00284630c6e022401680ef025d00b623186570112001431b81bf089a112c01681230f760fec30c886d04d220c448e88d703aa432433e9515088a2882091c00314bd00b6001802d01df1eec52f402d8006022400281bf0896113423186370cae21b448e80ef005a1e148648a5e81df118c32b8003021a0c4c52f402d800a118c31b8657089611340df861910761734001858b005a0efc1f683f307f60cb450789f7028a41b44ff918127a6253452983af0a92199491281b7059e170a016c00508c618dc32b844b089a06fc044826911ae21b448e8003005a383451780e5147d00b600284630c6e195c225844d037e186441881d5011209a446b867d09fa28aa001c00508c618dc0448143025e37dc09180ef028600142318637011204bc3258239078a195c33d88d71052074c08683cb208a164422384491bd237bc2d9802d00060b8c5054143824603bc2a4864b0b9a19940a99489000e1f443c6820b277e552c0a1420b8416084c2e040078cca001a0a9c6650a92192c3e687d30f26001e1e883d7045a521c3ee4003800e1a6c1a98153103a) (ReplayFast.packedGroup 6 0x510a1a9d35d042e0c8c07a41018c2e384a018c5490b8201dc91240218202101417784ff00420bbc08080312cd22d9c17e83528903543c9674353965e0d4c5cf42ef8202101401081c705de0404010834d8cce101495d84330c56216cabc91c92a8a414c16540318202101401884ff00620d3431b83530d2d00c61a684810c6e274c46b88292cce02bc2908101053e071c20292bb046a036406b8031058914861a686370902274c46b88292cce02bc08082fd0c56541c1828bee8903071c0808405004211a4177c29f085e4e2ca4d810b05de18aca6c446985fa33021c4c3051b310d3635e80212cae5aa457d86bd0042595c4e988d7122a040420281c7069a0a7c217938b2936042c17794d90e6e1d2caf08b76869b008418bc2fd165d075629d8b5c82cf1954276852d0a3d04060b3810100420d3418b863707e6274c46b88290c7a07521a6c1011a790c5e010810116a5059e66e81018b420402090c53519dd04060108101024218dc1a9816713a6235c41494ff1789059e31b83531795048657d8b6b2d5218cc5b241018a4218dc08089d311c221ec46b882929fe048433a85ed19ce05841a68d0e8243148431b810113a6235c41488e110f619d40b395a92906058435485f50c6e274c470887b02c2235c41495a929061aa40ae88d5221e195433392bb0192048468d41678a4218dc08089d311ae20a4a7f8ce682431edca8585250b8d040633381c70cea008495d8389081a0c5c2a485ed0c9618b40b380ad20ee481c38584810f5e037c080812128fa11a405f90e4862f33bc29094751aea0c5c68b438999de148433a85b30bea1b241a68d17082a0e24a6e8d628d9335d4ae28d7a8a4319d429085ed0a921b2435e86550cce071c01092bb069a0324365840d0c9618b4275816720ee11d428f88a90fee21ec46d816113a618cc59e4167a576199c2a481c70c5a02b41a68433246652440b38d8d0efa08d2365c0210cea14842f6834d0a921b2435e86550d964aec06485b3018e149483b46cb91521fdc43d88db02c201c45a2452180421af436486cb29421482365cb7113a6235c48a8b6f25ae2dda364c02116711b063a895c08d7b00845b546a9a8ea2aea292c75108ea149233ac0210cea1aa429a853d1a4e2eec35c8b568d531aa401086bd0d821b245a941718cca05c2364c6570c6e19f446a90b71a7a34a466e957d2a1a340c0b18ac48d831af433a8bb88d7b008435e84190d721b049b68b6a8d831b0420686b90832195c5b58b592d52033ca2c860f10720bf440687f7165e147c2e5849f28091b0635c8b7716d618d4b5446bd804219d457d83ed0c6e2f2c4e988d7105237b45e246a98cea008435485350a7a349c6a88bbb16ae18c41a946a98cd61aa235cc63706a51aceb54835316d516762ce8bd48d6318d431b8b548d53150480a46a38c6e18c45a6469f819a329a261c4c325751a7632593568d2b0f6ca484675a10605ba337c5af0591130e0ae86670986481a31ecd3301662d4a30bc5b72465182602491c88b6751d428ec3b701763faa233c4670a3a124c81e451d9ffe12b473344679fda3fcc2508e64862f0fa4ad483892b4d0b6e1c4961e84b30ec43f54235853e49120f1c6572c4505669c881f6804309c401041038e6202b427940218cca102c010864d2256040c2f7935f02560f3430b846703ca02e40ac922527ba47ac240851c82df4a6431e80bb8cde02ea081c0210c9a040c0f180b90816473c934912b214e08d40e286650a9218b4279916b0d661a8c151950b062e1e741f2843101c205bc2e6858508de12042e185c123a63f6431e8f37205a0b6c3378cae82df0edc335816f0cde3f842f68d4f0b6505be2d3867f11aa42dc33a4103881619940108433040d02ee12c8d028043102c010908309fe35ac05d8695105e168433e40bb9ad64a645dc8d3d290219c2010cd6b02de586c304862b086605bcb0d8d6b0b9a199420581c50b92195429a89d311aa443c34e829f21ca115405d81030192070c01085512aea170c275968a8d3b0bf455585dd198918263048b7c8d375aa46bd4687905e19f2304d6a90b9105be205816f09fe1a1c6b586090d2b235485b86950d2f0bf45cf4695851e1a4eb548cc08d0f35ac30488d5216e2ee41478cae8ceb2ee4338c28f194e55f464c466f84b219ba31ed299076e3faa304c67f0cf6274c29d83578cae2f02125c0f11e4905be31e83570c12420c12c83870cca102c315866f2a161edcab0816f049519be55f839719a5097e6b98ce7159e097c6b44609a8ea420c1ab83b70cd618f42d08305294241c483589171b32182426d84d9052d092ea70838107be092c165466d8722345a1bccd2307222ba21abc63d0c560de418283571b310e168c383848c7b420c31e8ac519ba353412f8d408ca333746a687891a8118f63158379195e0bec1ab8c028c5710cc3a187490459185e30b935e8a3b102c09493290a39186630e93308c2f4fac1e64385861a0e1213cc27904c1184683f8e2d0ca241d2081c0b90205097e089825e820702ec0814601a23a4e4487745e9803e15449d045e5801e04fc49945db8d6613cc3bd416187d229620acc16102b114760f280b90a39172e3a590e48b9335d42ee8ad48b7b18c43198d688b7701b4ae645b9950628345d445b38a823f7a2d4c667085e42fc0fd81670385)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c10b8747000e0c4c35681d88113022409392990cca105c2de81350bba17246b48d1b22fe035430b8391028e20e441b87a70fee218c3878360826b195c8be8679028e23549b88d16824f1994567821715aa45fc30b88350f661ebc108882901fe054ca07871715b629c4ad48ab281132a0c5e28633105e02245be864b26ae1d4a044c67901122f3419f918b15f64ecc5d4408991ae20a4aab8afb04e21d4a02cc0591faa0f345628bb91a66107c94c80891a06051c8be85e12c3634a469e864d0cae4a646819181106e218c41a88970cca185c3d389f119ba04dca28947d015e115c466408980b24a641e68bb90cae34cc5628d4d1a062d4c8c0835f10690166699866500b2107c1e68ac50c6602240e2864f23ee503c36e8127042e0c4c19f85e90ef613cc05485e4824f4a64093961b22fa051c6814089a532195c044961b1a062d4c8c59181065a3372044c6332532107c32b917d0cf2051c46a90b70e7d01661e68bb880430d4c0448657083205bc01080590cfa235447090b710f607bc0a28aab214210645068ccd06560e1c64f8135192d00860b7962906a6022417a962501aa008463f416f85f232e417c808906a64a640b787310ea210e468786572302051c17a883906ba31bc3fb860f278510e617a8a9685f30d4c04486570c6619f446a90b705f2428421c9299193d10e604486570c6619f446a90b706a60be4850962501aa0bd40b7929918a10be65558353011218ccb1280d515a902261e68bc5079a2e7c1a983cd0eaa18cc3a9841705f22f545c2868707de235c470891510f657843e385b9011210e23aac353079a05bc3a9c2f517291cc610b93bf2a961ebc10880ff0e611d3632a8bca85470a8415184f28e8b3414a068c4c86a732bc69983cd0c661cf41a9867c8e832bc498b8ba086a7235485b8bb922fe34f20b7c35302dd1cfe5d6917f19fd1cf632a865717691cbe25e940d0e7218549cf47198c6618c456547158c661c62278d171262e30f21f5d68116750f3639783cd07d61f84666872f07d61f841e6802105ea322a1f5c3eb19720fac397802105ea31da1f5c0210e5e0f3439f84f107d60c0c61743eb8c66195407288d511c2443c43d871507d612f439e43eb987232841f5951089e32a3c55284f115591cfe17e872e8e7b41a4614473b98fe35ec7848b6a8e631c5c0b743cdabf21cbc94c8e130f661ebc18980ff0e2e054c1e6472f80421cb63888cae8e3719e446b88292c8d1c56333950b2ac21d4438a4719816e263a38bc4090f2a1f3a38ac0c90dc51c4e61580b519491c4617b8c6485ab0b541b0470f85aa1b8a381c2f718b913c632a84bc855313c415446fd81e6398a026c22f009a0124499422184421ba402282928d7b0a4414b8043012d06f614f81bc87c7014c35e83e280bb096c02e46fb8086010442695288df34f1c010459babde166a37bd143228a0b1a37ac7570da11bb606686eb819e3302373d579239113ae2758cc1019e2e7a371c65527a91b6e392805a8da3109c11646cf8bba35a2366c42122b1090e3e987cf0c9651ca109c41b04d906f61218213037a0f92365c4671811099614f83ff04c91b260298dbd0d7b1cdc7114213862a091410942d38c6e263a02ec2d3069e215c02e46a98a92161c33a80968b0f011402085868ceb01a403693dc82d3474c2e1408582d20212172c2e51fdd182679980ed1cdd09e60898f7284cb43fc30482c6803f033433a4009803e004442d800884c3098413c8e8b04ca415234fd3550b81061e0c38e548ac34b9c80c85611fe119d60678cc28ce3543ca9d45778c6a18cc568444b819a034453d434d8cae4eb414740dbabe6036c09f420785961b8416240598c6a18cc65d4021804201643329443253232bc2d38d3d08961994a218207069a0162103c0210cca510c657929900b2169c69e820708972ee433888390fee034432a86651a66570427687511bae552c3ee87af023e0f6c22583c385f6300a103c0210cca510c65780591a7a03442d380c721061d4410386551a6618cc1e195c0840f49a4b0d402180b200841a982068627085c108805b0eb64efa103c7e10cca510c33a405989fe0c4c02c935d26ae192c9b7874b281e103494c8207177219c441a88291a6633744938b52862713fc02c935d26ae192c9b7874b281e103410382fd192e2e7c6608cb9165e0fa418944eb81a203345e543cd81760edc09e8f6505fa325c6628115165d081e70992bb0aee084202cc0210cd61994a21869f19ba32bc2d38d3d040e034427583cd0ea2031c3ee93bf2a9603843d7811f0b661504a55805905aa3c8a275c3f507e62d521e6c6551a66418c5a9420780421994a2192990d3e34f42d381c5040e14940708bb90d521524326862d09d6375c35e935f23d20f3235ec0bb076e3c92354c0210cd64a6433294430d3e081c5dc867110721fdc32b80e10a4a169c657879f0ca23d542a08d3d0d521f749df954b0f5e047ca5580591e76340c1198c028d531d44ae08d32840f102c3328433040e008494c9083076e02ec33294430d3e1e7c3288fe68d3f1f8433ac2fd19990c9e185810f064d18ae31b89948c2f13b406a8dd685df5514348402180420bbc27f80e10a4a3cda2f6c0e10a4a3cb22e3c64b1cb116ce0708f2b0a4b149434f8bb48a4b033c0688b988a4314a4b1244ff8cca) (ReplayFast.packedGroup 6 0x158c20091bd070e510c30d81c50de21d7c0a485d70ca618cc29d8da90cf24fec86588d9170a57dc8ec882300fa066c0f24563829236a45cf93fb05f62e120f6d57b000e157c9e385d70ca618cc2b281490a7619e48be841d0ac607b45a145658c66159429d969a8e67444c40845e5842a1d6c39981d901fe456496a85e50555204605d83b71f3d201e0a581491759016632b80588427052c10941d191ae22b441488d51696074469b46b78a5a1ada402c2170dab1d7ca2185470c361d1c36a876c8f532d3c66c87a91a71200e20194430c361fb2400c8d511ae42dc41487411c56107c59293171919158e2eb86530ac619e43af88d511ae42dc4148565267a03243ffc4552196260a3fdcb6b104233ba1b7d3b9013e0f541b782ea8ac7175c329867911aa235c85b88290ac615948bf878f992e4c5c59745638bae194c5b5878f104238ac20f8c9088bf2f4422f856285e322bc0df82f0885746bcb2340b98856102c0e3829f017109b60a5826c8fe714ec1e6c6530c6619e43f98b6f079a2ce23f9c8d7115a20a446a931703a233ca3f8c65328fd1fb610b85470e8e1f4a3f5d48503ed1f66334843329990196150806529091f56aa68ccc899b001c29d84cd0f791f46292933c899b19ac2eb84cc8f7b001c2af46f1825e08d2375d4110dd64cf21d1c3bf1bd90af69e98c4c826f0c3409b945123c20e8c15e45278cd6149a1b4c6690866551491992bb038e100c4d1809f05c20da2339caeb281a2bf21e2d35d042e384c063870501e90e161dd8f9e844b5614a2b4223870e027a10cc915105252da0b2c219080a4f6c150842d061a071ca7782250446064c0b29457070a07da0e8c1bf0a8a55540e881110789159657d93171751158e2b18b7289b71c141b54307854a19ca16fc5d7060d03de0e282df173e03dc5f742b987be0f541a14143a316050a05cc0b922b21d2408f810b2a4502e614f842b0816071487282c7017206f41f282e901b20ae2266d01d202a181c30184c1099a136c26c848d0aaa40247fc8e73204a1bc403e928b17b513de0a587bc878b15941e284f6879b044c1e644f982ee36a47d341ed91ae13e40f647cb883e52921abc65506ad1cc62a48e0683170fb431b86570832062c33d83070e6241123e3c8d710521eaa3dfc6372d291ef603e839303311ebe667948316791eb6579931717451eae5b2931719cd1df65e296951a1d054e325948902a51d7632595b526d50b4eaa682d28323040c0c884f28e7f235c3aa4689953e45c453844bd8a7612f20b5c75d02d519ce21491b68c2702d4588460f8eba1df20c8c2a705d5062e1f681910d1226d4413818b2781064685283ed0d1206444da45dda9062d4a2b3c41912c51146228839923f1141e5c2820f172913e646a88d7216e20a48c0931722e230ea169d31722e2312a0f6c82903d908e6141877283db4c5c8b88b8881cb4c5c8b88c4880b3051c20e8058800f13fc0728cb90e7e001c0729113278e33346608b2f20c230da072c0e5000e0b4c307862f0c1618cc31a86730cca45d411c84f90ea207b45e393411ac90b4e37c87a5000e159c17b82390c9e199400986f90bba320454f8b1f0a7602cc08882d303a21854309882d1056226c45785068acf001c33291750ea21be417b8c8b18fe03443ca8b952bb2046c58f45078a0e159c39b87aa85770fe439c87bb22e202dc413882d1d0621ac42a82ba8f5314b441047958cae4df2333c0b501662c7a072c0e50f5232e20f6c66703d913e6317879483db07b427c8d6a8f571e14b4b47a981ca1be43d2c2f718ed1e8e6479317164d1e5611c8b668e774f1c63740e5800e1e54072852d0e7e0ab4889873a8f3b14b4660479581ca001c9e3852d18fd1cbe319872e8bbb2a7c2ee8c8081cb1cfc37c80e5186e33344398cc08eb33334a068c368d8302d4b2740e5800e1d64aec86f90f2a195407288d5221e19948ba80d10d811e56319856905ee2e3a3acc7590cce1be439f80071dc6032439d865501ca45d446a87510f291d6637c80c301c23b7c79b80d10eb11e5688786868f2710848c2478f974a2bd4a418a7a8f171d24a4947098e12534a0b4c1690b811df638f87728ec302cc05a8b0e8eb302cc05a8b188eab1954072475391aa443ca7486868e7f24bc003473183062862387c16f1a7903de20280f6843b107410e42bd88120af2371c7bb1dfd018e21980628d1318dc73f40e58c660392343c52d0dc50c9e1f983268bc3173ca1f42b1886a0ac22e5c40d0b95156e37c855a8b9310a44ee45b9875a1e7a21cc6c51255105e20c8e0a879b175ca274379882a1a2208cc26f102900e601c8118829b09bc0a64205880a08120f0c65b03c10d7e31b867886bb59a459a43538722343a196c41708322e7a09ac21702690be62ee9694826b102401080f50c3a1f3c3a380ff0422530a003c135000d0b563f08d72800f358c29a800683df18dc1f6830682df1f846bd41358a76001a093c52d15a90226a068a9480b3043cb494021881203d43e840078042001c02c87e1199a4a6402c8007079a2aac5cf8cb9193e10643198147198245f42ee8cc50c96054c19f93570e6e2cbc9b58c3680b332bc003c021079a016400387e115d22f5494c86650fc235cc69183791af6195c8c0883710c620e43fb814701aa185c37187a705a9001e04485490c96)) (q (ReplayFast.packedGroup 6 0x343c31a87f111c221ec8348d328317444c05c80e5000e062c6b6821303c20d4c69941e18bae194c0f0421381ca02e4687418b80b243cc5b3800701ca02e46b685d70ef9016602c818b2bf219a405c80e5000e117c05d8d6d0bae194c68781e19a6610540f78b648317078405c800701ca35b432985d7178a0894109818a844b333c3df8b348427043c5b240598172001c02c83372466521495d8669086602e400382130c9a28e4081822509e50be60a58149175d016602c81e1800e03946b68bc505f2444c699418bac02343a02cc0b901ca001c5b380590bae1fc446b88290f5a5a543d740599ade342c5b08bc300b2339209bc6352bc102e60f0813703160394699825f1a6602e41d0c30318ed097e17e8cb88427039412f41378742084c0c580e5000e10e409b8bc50d9e35b42de81490cae070433d94a528b623541e58419116a34b42a28e7d25ca14546954021842e00841b0c6a106c110e60728bc501ca084c00383a1031635b49348d6b294a106469943a18316084c21683a12711084e21c8212889b59ecb228e2a8873062c20780e5000e19ac10b8271281e47dc36e8193042a01343ad87650ec6076436784ef0c06425c842909f212a413c377826b007a10e2109c0e5000e07846b6844d0c6a58ac7ea86bb19d10786889818b8426062c0f084f1842e031c709875b099b1ec40c980ff0e2d0786072800716ca18dc0f0445f81ca001c33580130d9e180c09e8f99079b086459a811316bd0866087811119c5062e072821921662d94072800703160f3471f421981ca08645b243618eb6085210cc0e5000e18dc10c818b0fe2235446b90b710524c5c1b0418b9a5e062c5e142198c6e084c072800710062f146b687f10f96235c41487a2842703945b280e51ae60cdc1098b67000e03946b687f111ae20a46fc90ad02cb0c340b284050431084e5b3800701ca084c6b6844d8fe20f3646a90b71a6659ec5e2436199aa59ec3d6421396ce03940038d6d0fe2235c19b8b650696084a19bcb67000e03940f0c1e11ad90cc63af87fe85f31aec67342d38162313a109c3fd1ae64ac468741e18f8e1fc20cdd69119cd05be17c8d6681cb001c0cd816f01ca157c2eb940f0e8e47dcafc82170cd607844ec83cd01e907862af85d70ca6103cafc8271042e078429485370a5a35545e58cef18fe10640a48397270e044c17a8d751982183c0ec41e18abe57e4138863303c22e5417a8b9f100a05dc6d4873281cb05bc0cd84cd000e085c21a8213018e384ca50875b088e194c2eb82d301ca102407a87cf0e8e03fc0c9836081cb18cc07286790a5a31fc17a8cc081cb235c41480e50f1e0bd458f42d38bae031c3ad82170e964d741e2843f05a5084e319866b105e0cc42eb8337089a462c4ec8df708be14b45b58c7f1aea084c8b8445f8c66078457d8b950e2a2f32226c82f0c6611342968bcb16d633bc20c9690889b175c0f08afb10422ea219bc5d7042e19ac9ab935d0c961e14301833701ea55441e6c75b042a13e219bc5d7079a04f42968f6d16d6043c6774331905e2f445b98331190e45c441390b7230211344028d1e86632dcc335935726ba186c32594430c062f9c6be843708be3f8419b8df082df13340cd800709e205bc06387510fc210d43198d850e1e194c2eb833089e3001c266819b0fc213c40b7c52d02dd13c63198d8503c22f521b4c7510f290bc608192ba858b56f41b44213904e0bc441541ed821e55c20cdc5470336031c3ad87572942384c334843303da1d2c9ae840d078a10fc3bc87a10fb2535437282c483db001c0cd81ed2c1e151cafc8e130f4e031c3ad8757294218cc2f687b906c210242b28653042614b433c88d7105213c42ee8b328427329c5a58cd7042633fa2f6d60f0c661ec40c980ff0e2e15943298d3d0a5a1c6a2b2cd390caa1ea22a3c19b03da001c26680c70ea218ccb07870f0caa14b4198c7530cf107b6063875b1c26001c0f6833108060f063dc8361818e1d5ca508e130866071c3bc878126ba0d841f2433183da0cc43de43618556517c3f54331a942031c3a895d90662175c31986530a7619e446c882311ae20a446a8861221e496c1b093d10faa2c0427b8b4286c30ff421d83872bb2384c3d394a116d6345c3ea8ded0296106c1e043318bae18cc329853b0cf2235c41488d5221e1fec9e8878e83db1ef42eb95d91c26031c3ad87570cd21ec40c981ed002603fc198871705a71e143f941ed818e384c3d8875b2942071c00381ed07fa1f648bc41ed8f7a175c31986530a7619e446b88971052235488795d9018e1d44a508e130ff61a1c06481f706e212e416993d1163e50e459841d18bae20820cdc633000e19ac0cd84470ca6175c0f685a706c219e42b294430c36235c41488d5216e377410b85470f6a1fb43a38021081e10fc0e895b70e8115960bb88070ac73e9c4ec881086c307b4003819b088e175c329866b0c66169c33c88d5216e1f445cc82f70bda2e2c4ec8271100107b6003819b088e175c32984cd0c66169c33c88d5216e2ee4adb870e83cb14ec1a6419b83da3bd40cd81ed0802001c2af85d70ca60794319853b17962e7c33c82f701a22354887886127a2059c17d8751170a1ddc9fd87a708762ecc1c396a506c10796003855f0bae194c319853b0cf2235485b86ea833707b420080070abe) (q (ReplayFast.packedGroup 6 0x1e0466681351992173c8c58cc48f0301943c08b9f199a462c65b8caf199232e420c8021193e053c3ce917c8f0304d4666477d8bae1d64adb476b84322aaa3acc83307dd1d4e65787e119991d064148b2f28e230da07bc8a728e1019603280f721e6325a07bc06501ee32ba356c6ad2b411c6e20190ea80cb01949e3871a80cb01943a04745816602c461f474185ee3122399d46519dd1c6e03280f719b91c5e8429097209e4c848484715aaf25a8a017c291005e57ea08dc0052582515a032c065086643a408d43c591ae178208dc0f700ca1c54334843329b60f1469e8b531a9a034408d8d328e2b0194aa480f70e21087e10f93b480cb43cc07b86690866071c91994910e221be403247098bae2b12383cd450baa34a2377c5cf16dd183e3a28cfc89fb2b24a068a988893183ca3143c98b9e33ca072cce901ca2ad21bccaab01ca32e2191d17115390b7e32983c882cb194c22440f785fa325c17e80f70fc20c8c66640f785fa03dc1e28c371982519459784f5033503de17e81e7199a330403888d711c2245443d86ef0ab619a40b28b2f01ee13f455540f785be0c1407b8c9e82cb24540b98785026e1cdc414863502ca4294b338c9f021a02bc1bc878717dd1bbe3ac8cb88dd71f8467d4323878a102410b81350645075629a81d48d9f55e48ec46bba0c6084a31ccc8b28e22dda307c53b159d181e3f08b768bdb19ac563860720390fbe29a893485bf194c20a83ef0fc218d41c882de85c3071c21980c71c264aec17092328a331d7c713425d9fc63f2412e85191fb90df6214875f06fa295417545e58ebe5a34218809f24ca08fe1ea93e724860baa0f5c14f047e07aa2eec011001a05f22ccc41107c90b86170956883133db47af81891ca9159674e9643093a3a522b1c04f08dd151ea5a967c8a6f1904ace42cb85920b2c37283db23ad066e0108409018e04d43ad819a8a57112c38682ec8a031dac10a4197842e384c0638705087d030610b8361018105be087819702de078216ec2dd257505be0b7881e86cb053c1b293d289e310d42788cf8809b103c327941300990aee07a875b05761f5a188c3df0622276a27cc1b10b6e06ea266c40f23ee51cc225c2171bba510c30d805e862713b41b54153842e054c189822d04221e346ad40c1842e10fc0608747089603fa191c1c7257610cc70980c728be136a09ac3230269008610b802124021ed426644f7861a5622278d5e51845117e216915710ce1c243ef444d823a04b401441538bde15240a9444b83264b7a1e0c4ed1436478ca1c436f88962a940678a768037269c00d436b8cb251321a9c63909da14ac28042c588421d7c1b78ddc85771bfc3b6429d87824f1c1e08ae5134e2b3c15d9113058a142c1cf809f24ca0a7447242bba226026c16280c30a1619841cf868d1da619141a9836b1bf220c448f82bb0a5e2a6215dd2830b3242cc559429d813e0eb404d926524ce0f9c32285b9027a117c2268ab3037e16647b9811515362a9c55d829d08360aea22fca6314ca299c5348a7323ea0a7420d830b0f7637fc8cf9282889b026c57443c195ca269c1e044398c8a16221e0c33715890efe3c492fa871f10b40bd87dd02ae1ec43da87570db61dd21b5c52f15ad0d5e1c78abe86a714bc535433785fa2aaa198c19302f50b56afb96a283bf0b54241401b818e384c21981c70cc2192419c8da30a7e535491992bb03be16dc081801a863f0c341a342d5a4ea0b5217cce911d8a3a3216ac707223a0bb2158c2b115890b1605a80b314c50aae32c800a8447039c07280070cd6088cafc822502ee35b42eb82f9055627647d342ab81ca039c11182252bf2001c10c8d6d05f205dc4084225a81e1d1c138864f042e103c0e2842d00421fb42f24223844a086688980e781ca2d9407280070556031c3ad80e70432088c204819a844718dc6b685d71a1e052c0f68ce68433039c00382ab1c26031c3ab875b01ca19ac27887b11ada03fc2eb843f0c0604f410c8f6c81cf016407382228557039c07280070cd60aac0bb82251ada175c17c8562855719ac073863701ca001c1ab8225042e20146b685d7178a05242268835216e20a446a86790f5614a4204918b13b200841868ef124020c841b88193231255b2112c05904470394109c2d51a65066e1e08e12831714d441040e7800e039c16280e50cd62d9431b8d6d0bae2f140a4818b02ee066c673918b0c06175cb1a8bc4833707b4687418b800e03946b680e7058a2f142eb8b650c6e062c8598ce68317052411181e081cf066c1fe818b018e384c38287a70ea2071c3358007063e175c3298b67084e03945b2836b29421d5c6b18ebf0cf2235446b88d91052208c8598d0f0296559406481f7290a0aac25c925b070e066407384f71821039e0738df8833719ac003831f0bae194c0728b651d7e2084673418b884e422c00380e51ada066c0c541ed871a07820cdcb6716ca2f1420e819a8317001c072818b1ad907860f6931683172f146878b6516ce339c3d58937104e32e485b90f50661016602c818b01ca001c3358d6d0bae050a0b7c60d0ff902e6889800703160b1402c818b2316595c05c80e5000e19ac0bb81e102de175c17c86031f6105be0b78bc283c3595c6858b3d1a122ebc3f88111294a235c1df959e831703946b9866b000e0c7c07280b90316) (ReplayFast.packedGroup 6 0x40ec5c64011823a005400883af074a049c03a85c703a6340c20e84f50d4606ea0e9c015024e01d42e384f52cae005403a84f50d6604720ddc15f1a79047600a811d002105f629d872e824f005400883a5075e0e1ca50844700ea102427a81270b9a06ec0e981312b161e5c32581b30b16162491786df0a9a0d1c0be83d929f60c420e9c5cf0dde585410e8d1a824f005427a83af088e194c1d28387024e074c73b841d029e1fc482241d38ca610640f78b430ca6053cb2c8416824f0ebc5bc4075802a00441d794a1024e01d20e5cd0309a634f20ddcbb9030f0c0c5ca415f8a6a033c0f1412d9a7a55f4681411d875e52845bc40bd85da14843b9407593162e1460196a9182d01be5b586b91a79009e186815f004e1132008c075002a00440dd81b929421d7c08e843100de11340be82a50cca52bc175870d17f101be037957e80eb004400a81bb061a057c2268431054a06e43af81d305d5009e0e583068023005405e80270342095c3af84312942061c2ee80750bf6097448180112b0e4c8c394884d2a4d004600886ca80eb528405e8027002a068412b81870bba10c43af8075242a173433585ff025a1c7c991884d295d095e33284f917f104b65b8814506c6004433d88d5216e04b203ac40728464e141ef9590802347f4a99807502fa220c008932e830f005405e8027034210c42e694a109ee061c2fd825d04ae561c95385170e51095e1868431002a0deca148363242a05142338b5b0cf6235485b825723fa54cc6c98245224e2fe48e286230c36163419d86e521a909762bc87be84af2dfc8518bfe830f528400a837b06c602f401384f7242a06840a2875f0b9a19ac2ff8b710cf6235485b812d030e561c38f837d03a7449c8af4187891a005427b94a123fa54cc6c980c3030e0cec744915d2c75061e8fe922f0632061a096cc0321462e1205ec5cd29420054204813523160d8ca218ddd0896186c38686ff04c2302c33d90cd0585009e00a81b1025204c45b8812d0ebe10c42e694a1004e074c3c2833d2c4e52bc15280bd04ae485c8fe8c0504ba19fa12bd6270f0a2dc42e685f506c619ec12e91fd04ae1364a54918c84bb235c48a82df2d062f8a0e9c015026219ac0e984ff0bfd074e3af843103a60d0438f94ae83a70054094813116e21734a5084310bea0d8c33d88d7122a04b490a875f03a653148fe959105be2f8c1fc82b70f91074e5b885cd0cf6235c48a875f08620b44a5f922f28421afc350876f295e1304061963b0192457417f961d04b9009e00a81b1025204c45b8810d242a1d7c21885cd29420c341bd802702be479c1b1844d0cf6072ca3d88d72c060324414891507ce074c5a9945d0ce62bca17fc3e128ba107430742df98322c34a328be485a7069491942c38286235a0b9c66917f1050e4148be328e22c2a093c301060a3192091c0b305a5005600a840506321ebc3da808987c61bc200ac3190f5e00546ee87a72886186c311875f0446001c3da80890ffe2a0c92d90b32b0a52643a7876d0ee21bfc953913d099e13642c287f30d4d022618c87af04461ed43e080210112048cacb87ad024d048e0038ae08113088c54140158446050c8c581230446050c8c58577000e0c643d782df0ebe1ed433d82c311aa235c470830d216642dc414891510f61f4417f8089065605cc851945d070e1e140a280c908aa38641ad830f024a531434c80148113022456142ffa31649a417f4123800e0b7cb428acf15d2048c56a42ff95a22a848b88a728587001c16f867b11aa235c85b89150fa213f43ea93d30669050e003822306321ebc16f875f0e321ed45f3867b11ae24543c382c302860084562945d019251542778137153e1ce417f8a8689df2a8417f8a8c866b001c5668ae302a22a720a1c7b50f0e001c11182df0e322f9c33d88d7122a235485b866b02861f549e98ae085871a24203800704460c643d78be70cd6180c3e591bd09de112c8fb8ddd0dfe49fc19a870b05861c5a344c00704460b7c38c8be70d111e1e003822305be1c645f3866b0c0629e43c38a7d14f615142768e391c764b92344c67b11ae20a434447ff958a1f8457446a795b62b843538abe8ffb526495347cb8f6a1ff416f867b1506235485b90b30f962b823fec6350c622b723fdc4ff00151fce27f8be68fe318dc5a947eb95f62e543efd46517951f5655c8a93281a2b023e8ca79150a503453a47cba7a62afa3d6c419083a2ada191c0070f5a0c8c53643638ca60d8a3e3d1a72bf903de07b835e8f7f48bc2bd834485f3567c46b42779d220be476289cd13dd09ce24d908c830f09cc0c38e5484e709cc13b8fe28f7b010cb1e434187be0f541a0469987be0f54ac94341868253020c3ce6d1cde1a6473241838306061a3dac31929421eba27ec4fd15ad1a263448ace812b01ac04a421f87be087c52a47b187ee18dc0e9411b81d203b4722407780ee046a3d7d57b0f5d049e2c88a8315d200848c58acf0b7a2afc5f3814f024e45f23d7c69305fa088c56247ad81ce2b323d5c2f717291e8eabd84470f521e8a0b4d11502d11ea617e86928f471a4c3d0c6f90e2115a629d85688f3b2ee43f08bd48f1f18d431b8afc8f1b18dc3188af68f0f016453f4781829e45f2290c0c90a411a4e64b837986f248543c087c10ea601945cf8caf0c6a1a4a3c0c379242a)))) (q (q (ReplayFast.packedGroup 6 0x5034640402983f600a20e9c067039657e400881d282a300a417a8c80805300a462f40678396420c12b855f2466051495d80c92bf25764032806702a20bf438141518b9e194c318853502a20972033c5cf0ca6019c65a8c2f06fe330a033c5cf0ca60194318853502a2019c65d425d80ce31e417a8d3484af48cc0a290830abe05cc3d38e1b0fea23642f0422b9a2221cc62941fb817a21cc69b41d3988633ac671887319e9072e0e581d3060e32020e9cb6f0397074c0e581fb236a087e69e946518c907ee0e5863103f656a441488d713a608761818c7e83f700441818c488397074c8da81cb16a5074e00881d303c6194c2e785e128ce235c41495a91891078e22382dd0015074e219866903a60b740fd800b028a178446a88b529d6386a0e9cb53002210d422386530b9e178446b8829039656a4a338c4883970c0c58f41bb88064a320d8c3ab289505ae883867682a3173c29684ed0cee235488788b50a4653f470d41258ca6132a016ca550e6900a60a88d36802300a40d8812502d60c640088065005a2f5457d8f09178900b618c802d02d704940dd8b6702d506ee01481b19c6a00520bec2fd18c905ae18c80110f4605f41bc816b02520bf45a9416b863200440b5837882fb04940148319002a00443d183791b9a2d9c20f817d0252057c5b5417d96ce05ae2b48c76825b10ac9e94125a31600a618c801100ca0de40968319002a00a40be80110f460de40b5812482fb53c45b8416b8b2201be17b806e824b0c64008961706f100a618c801100ca0494014801509ea2bea092c029063200441bc8015024a13d40b586310d460bd458d416b863200443d185910052005427a822b024a0de420f83e101aa05ac17a8b4a82d70c6400887a30b2200a400a84f504560de420f83e101aa2c62096cb9505ea2ee4092d215002900a618c80110f46194c2c8806500525954a338124825311f4a084029863200441bc87a30c6e00a431b81cd061e585a092c319005b00440328b94805316440379616802300a41818015002206ea014c01104b9009e6a3814f1a090046094802d0022009c31a83031915009e32b867d0606087a008c02d083200a400a80270262004420383b10cae235485b81f1019205ac0968454805b00a400a80270252195c6e681e318c900a600881290cae009c00a81d30d0200a441a90b710520494005802d0606072a016c8d50cf6175431c8c6d005a2d62092c0150022087409481d3060605f2014c01508320ec432b8131214607c40a280c9024a06c4046808704ae00a20e9c1d30252098212bc2a508a9074e09486570396074c33e821f8a7631da0e9c8d7105204a400a941f0586319a096c21f0f220ae2094d18b004f5284013818703a6009e2de8257060600540138011216a13fc32b8129080e5284b0a867b11aa42dc15b8015004e00441d88129080e0b7c09642b792660af4ac791c284af095c15b8011216a319215bc2b72d5231fa16fc30d29961722096c011216a04b215bc6350c62320a12bc01509ea009ea5082b7004e2e5205ecc5f0b9e3182013c027056e13fc0374027856e009c58f801504ae195c20486370cf6235485b875f09fe00842258ddd0dfe1c3405e81e8856f0adc16f94a1056e1e3417f94a109fe595217fd4a109fe0d8c33d88d7105245c45e242dfa9422bea15bc2b705be13fc11542df856e2dbc15b82ff004e102431882de85ff009c00a825716a50ade15b8637004e10243af968d08961c3437f80bc85bf517406482bd8ebe14acb4642578812095a15bc6370cae005427f941f2c2a19ec46b882922e234ca10ec429043907a615e8c60824f07a428a85a2804f049c01386ef0ff5009e01382b70d7213fc92d9614856f52843f5421d847a3c1a093c12724b60042093c1270cae0bfc181821c824f52843a682b717290046093918b002a049c27a8015024e102412b801084571bbc5b9406f83de321a008c2df002a0044093840904560bfcb2b831100dd0bfe58f86b918c90b7e00a8127081252845bc8257875e46f2115c30d074a095a0f1cdcd05bd049e093822b03c60986130865705bf353425e8d328457049c1308c64839718d431b8b2082fb2d9c17f4027824e0044a508015004e08ac16f817d283e350c0e5417d802a04a45dc8bd52d5e2f14057817c85bf00540088027045652845ca8c8b18ae18d416f402784c2009a188c15f28ca10745a1430f8b9e1bbc183d4651ae90bfe62b82df883a057c63f41ef8b9e3202013c1e316e2009c09381cb2c2a0dec00a4027804e49a409394a104c207ba15bd46715f50976a508b9483df1ac415b865704ba07bc32b867b11ae20a4161cb132a9a316a15bcb8b15e21cf4a334027824e09840138d4c84c3507c00a402783c6195c31a867b11aa42dc00a8011004e08ac093812c845704a4203830d074a08aa013c1e30cae2dc433d88d71052009c31c425d96aa519c633402783c6195c5b8867b11aa42dc0938011043a009cabe825d28ce2daa12ec027002a0ebc1fe865716e219ec46b825d22522c7a12ecb71083a0f84064834b08460f7ca904027802a0ebc1fe865716e219ec46b891504ba519cb4187851686009c836425d802a315c1868257804e08aa10ecc6503df519c5a941bba94206ea0f1c12703a7528400a81bba83e2ee2093c305023b0c0c5f140758d82) (ReplayFast.packedGroup 6 0xbf43a940278f3a1c3c0b384311bba1d7c27f87a7054a055c0338027022f058c08b40278e0e002c3ce85351a061074013829480cf13fc005875f1bfa37743d38431288e1c9c0498d03293256143b6830b2bd21d3c1c3806705820a620abc79d02ce0a9427f800b1bba1e9c18c8c0327de340c0ab830118c90c4e2e69615240a47a4a0c41578ebe3774218829f27f2055c87795912bee1db492382c8854b13fc0058ddd0f4e1d7c21887e12ae6348c0b18305184e045e11e83ab05d60df4152811682cf1d4c17e87a10ea61c3c3ce81c10016059c10940278c1a18d40138e3c86230e2c222430f8b4e0b0a0f8c6530cf2235485b81c10a4a0d340f88ca9194e32941e58312860f1cdc12142ff801e11b217cc0af05950bd658995a918bd049e1fd87bb029206fc2a281112aaa5a4c41390b7116a0dac093933c83d7173c4f4414b8bae1e3c57d814b1765035659c8b4316d62c2c57d8b2f01aa07aa16fc015156619ac3018be7027a2b6c08a8f6c83db1bac66e414b829607b216ec545077d04b6060864b1a064d5c096427f885a085c3ee8501042a186c3a387cc800b001470941678ca609fc06a917f107220ec6a687f70dc6164c0b342c38ca619e446a90b727a633f464c827f19fd01be46a88d7216e20a49e9806e857b1d6c3b942b39a521f846af4295883a1e0213fc6330d6d04de48a813684c30e1caf6425d884e100c84e874b26ba186c121897484af0304293424787e6235c86788e0847710343a58243089503d6206874b042e4d5c3e787710eea186c36b875b0e4e03d402d95990ef20f6c3ed42338c662d9c1ae965683d708cc0f5422b81921152102c3a5040907ae185838b03d5067e0cf8d6c83d710740f542238c0e2d4a10fc65d2681019e1e980668433584ca67420f82fe08620e4c4032379058e3558360817305fc05c415182fe088a09bc7e1026d04be3498c9480b305fc02c40e782fe039a055c40d2ba1029e0e485e880cf5284097404d8afa1172014c0a7009a02ac0148dcd040605441078067043e195c0b182298a765184aa6421f80222e24575892710521cfc5c7406780222c845cb80671895083e0538c76840718dc3198b1682c7029c055804d1b9a2c7a053c163014e195c2d0946282c7029c055804d1b9a058c32b84bd16c9058e0b193af0155058e055804d1b9a2ddc055804d1b9a004459c804d0156100c6e680110452030c5859153041e3baa0a2cf0d1f75029e0558029275e17945c282f3173d01360268c81015601340a891130022312464595c5163d01c61f98162809b02ac889804d060e2dba026c04d222602aa026c0a7009a4b5c48e87f9113a51c40388b6a809b01345bb94651af5029e00887331671013631880ab005200442018203038a0134a1d90f1275e3bd489b91f7251a08ecac78247014e0cbc1f28413028a3f1c79b815f019a1a4c1078be8828b00440268ba90a0e2e145cf81451765080e06191531dbd0806acb869282c718c408a816283f72bbc2b48b3483c7184c59e41638cae0be433d4151925e02aa0a2c233207d02ae0a28c6502a2195c0b186330a7619f446b889711aa12f405a80ab028a07ec32680291a9a103c0f14151828a0542012c0cf0049078e0f1844726be115c4668d3c83c742dc5dc8657097a353431981e283f7051401481fb177234ccb0a96210ad213fc65741fb828a058c0fd80b50a761cbc6a641fb82c60514b1080ab0052004439e867b11ae225c5dc80b50ad2103ca0791f70e6e51cc9a9844b194d078e5dc93d30ad2340c3f68cae83bb350422c8d2882c734cc0a2c3a102c6195c181863303ba07ec0f183e90c66106432b88d511c242dc43d90a303e226d40a280c918ae0e1c1ca856917c6386461b41dd8c66058c18181dc83f718cc32b816110f222740f1c53b0cf9077600896a91881058e181816283a71e246b9419f8b9e35a201dc0932b29000e01d82010006189a0cbd05f0bc103661e895b8815702ac10f8b53015702ac35c8163015600a43ef40ab832e02ac32b80c9083207c485b88d501b22d92033c6570a76019a0cbc197043e2d4a0cbc19f0d72067c0148196833f02ac5b580cf1e6d065e3ef816282e745fc6bd416b8c6e18cc579416380522e520a8c029177103663aa8b6a81a7034c62f95a91879034e8b887b11a5a045466a40ab80522bea037c3eb19f900a60088029236a534495d94a100ca55e470991c729321de41179233013e067c7bb4029886619a401494a112fe528403784330cd200a40e3801101b24aec0ae81630a92170c004957903ba01cc06995ef01be381c055864b0b3103660cb80110822528495d885b29a210cc0e381511c2501be01492bb01b21b3c92b819701b2384c008806e81b3065c01485ef03c6194c334843329f217ec95d82d30b9a071c008817301ae03643d381d324ae19340ad9233040642a40249499028a012c27991eb03ea0acc6d6870d0a860a5473a85a5180a262c0b541d3818619ac01485fb0a82072e1699632832f4aec3348029038e192c10b8197018e384c3a38705020607d2037c41100de48ca0a8d5852bde3a02037c433038e0dd4a84406784fe19f2014c1cb2106019c01481d3198a35a403795d902a1074eafc8d808053074c0e590832bf2019c919814529a236046b4822b2bb207ec489886102e61e9c465802883f7)) (q (ReplayFast.packedGroup 6 0x2c3be8d16829f48540098b39029e4f1c0abc0131891053e0098143175251c441390b7051e1a4c27f800b27a6334c00983a90a3208f40a5c30117e5050e009812da9420192095d3e3275e0f6c05541298c664d4c22783ee8183194c0604125acf254ea091c6530a7a175433c4057838e102caa284df00ae166a06ac64d157903062e780f6817b10740a786af22f901be0348174807710742b94027858e0b2437482a1009602fa009c03b004e0c64037840305c219a40098403018e384c38294a12bb21be425c935d0e96456c16586e703ed01be013803b2b7a00eca50802700de4ebc3b5802700de4ebc17b820f153d01be01d94a100de30dc1808bee80df01bc01d8e130f4e009caec80c1017a0bdc54f8c572906209c430831117c502f61f9803b018e1d4401391b52576032405e40c1963e0bcc58540bd8016194c17b8c7f20c631da037c03b2942009caec94d10f26002c329806f165e33040968aaa80df009c01d95d901aa009c3c9800b0ca600eca6882f718fe2a7cb42818a807702f4060803b173e13fc5e8403b817a0c64013803b00de04943d540c1817a0c64013803b00de049488987ab0182565c57640c180ea05ac286882911ae2f2c2c883ef2caa2e543ae8bc4817b009c889803b00de02f4013820f0246030400395971551030609180bd0cae0c640138125080603040ea812909fe50945918b29164e1d44067899f2af904a658e8b2b285e146a060c123017a0c64013812507e6030441390b7025213fca128cb919821d4422d41299a3e55f46bb4123817a009c0918b2f1686377413081c8824702f418c8027024a100c31b90ad0a1a209c85b93d3193e315c68b8d0f08960c1c9b540bd804e444c32b94e3106a20a418c8027024a083c09180bd0645049637c825c8247195ca718835105202f406a80c18c6e143449394712b5211ec0a98c70817b048c06a406f804e00ec107866b0f26030440180e100de2f9c1b786031e5901be01381bb0077009c01d82c5004e01bc01d93c7017a1e4c0058125025204ac61b9471105a226c6669439197104ae1f9841f2a0a04aa094cc7f02523302092d3c701aa2cba05ec7ab173d00ee0378027017a195c01d81251bba13fc3d3800b013e0e1caf58d17157e2d0c096c53503a10496013806f00764f1c05e8657024a538c41a882905ee0354a418a9e81a70ee404f403b817a195c03780270632034c6ee875f09fe4f1c3d39499001604b41d991bd0a320f5411893b72bee08bc0a18d171686315c29a80f70baa00ec6834143861610741b2412d825a4f4c9f78143106904b662b830117f9034e05e865700de009c21380d307664f8c21d812507ce538c41a882901aa37b43d2412b825231da06ac2f7163d034e01380bd00de034c06a800b284a04ac092cc9f19820494abe412b8ea20bdc63f879518ed035618c80d50246327c9e981258e8220d2091c3f3083e04a463f950518ed034e9e38026817b01bc01380bd15064f1c0a58b9500160bdc27f8b9e817b009c04f802707662e1405e94f506022e5205ecb8517662f2c21380e12a4a2e7c068949e80df444c013c12300de52846578319004e048c03780bd0ab61c4205ec0c71c26164405e80c12932078a05ed4a1195e57e406985910b4e02f2069c5912942384c2198669042e10349ae874b030e09a495d86e505dd02f6351812501a602f433c40d391ae20a406982f7162501be03792990246009c060961506c6058c18c812b0ebe08ec225827f081e14a4351867911ae20a417a947116a504ae03792990246009c0609615088e169cb1081f1177101be0ab8123004e01bc223855b09fe30ac5cc8c99194e55f441a8829112e51c4592940f0e6e1c4c9a98ca480df048c39e8d3d004e0c640918157195e14d45dc806f025a048c013831902ae32bc11d8bb91a6614d40378591281e04ac39b85350c6613b40b286788257103c18c823b0e1204ac15b416591aa235c85b8897282e07a2037c23b0b225854b108679099a01ba0abc1570ab6048c3884157824634f42c882d10e7a009c2d3815102ca055c5dc94e3158a20d444b812d281e04ac39b8933015e0bdc9a98c5a82cb16440918027042e0c64206874b26ae090c21f862f2c2a0c3c5dc4157ac42055c16180bd85ee02f20abc2f71715048e1f480270632048ca5095f902ce4a64060844702ca0bf40ab8b2f198a14d431594d1155507ae5b581eb1ae9059e09194a1052a156c0b342958246031c7098705004e52842c887b90ef24d740b341e38e0a19a40e382170c960bc40fa4187a6ba1d2c3bc82430f71048e09184470ab613fc0b3c2fd02cd048e4178027042e0c6409180c105fa055c36a8b9f065a3314a2c86310b9e1d620abc0c102c633046ba875f0476112c2e7827f18fe103c29480f716d5048e013831905fa048c0ab8c9f04760c0c62b4157882a0fa4013831902ae059c6ee87a72ae6061a0b3c303186d055e11d8271173e2cbca828cb882472f2c68b8cc10aa655ca033c12303c5009e01381510ffd009e01394a11c26031c3a9870f0f4e1d4406880672106059ca68815682cf002c159870708ee52ec45287f70fea236cb08860d07dd055e013806729421d4c38780d10caa031c3a88e130e0a0c643dc877f1a9a18d41fa815706261aec11141578caa0fbc46a910f27a2084a033c0272942) (q (ReplayFast.packedGroup 6 0x7148fb940f28e644bc03840e5800e2f4a012c02501ca510464b911301ca009417e944119b9039601280d981820356003932c8183001c67c4025804a00a40038ccb05fa001c01295d91a9101c63bd80fe805348cc95d933300c6068405291b0804b00a43e083190b220304324802524ce4ccc29f85f901c211843cf8bcd09d62f2c06a8bbe804b0304324807100521f0418c865b24ce4ccc29f85f901c21e7c3768f3327fa1e2441c8d591aea35a43fb802481ab1e2423b8f4e818301c405cc007291d01c688980711771022617b8c5a80e31cb4014912106321f043cf8651195e03342394065800e033c0668cbe809b001c6654029805233340268007199600a617e8028809b0c640264059800e35fa02bc0071a9100a68898d4d063209c402680072ac500860038d3a802b001c6c34013a42a04aa008c29f08524564085829f085245648778245037a047c1634007800e004c0108011080a1be400a837300c9005600980210022101404480148043001c09680071752015c03880590052001c01080130cae106405c84470ab605c466f80bb0242586205cc419000e004c05c8635294a2aca05cc00701c901c602c80210052004c27f82570a390166003869305fa00a40038021002601645574029800e015c0148071175100a602b80c1002600a43af93f9019202e42ad8653000e102c07b90e501aa1cdc6b583c90cf6517446b8137175503060038693002600a405c82fd0026001c0108fd51742107c0af8cd68173156c3298007002609c410b93570e964d74206824303b208ec1e4861b0c5e1a4c33d81fb11aa235c85b882901720be4b3340b9800e00841478ba080e3004c35c8b3880af008466e80078026016406c80570042004c00384470ca6039c0148a9f089229c202bc02101b202e40388013000e015c01482df14e1015e0108007088e194cb2b8057002652842d080c726ba19f43a8878511aa4aec0f5910f01920bf43438cb88173004c5628b531a8200a4ad4855b10520f12038c01300e2036405c80c101cf1a7402b40b980ae01c43258021002602e456240c180522a0c35c8a7081734d5c014407180ae0c64010800701b201c4060840d04764d5c3a5935d0c3602e429480f51a9d02e60108007088e194c2de80130cfa235c41482cb015e5564b3380b91e6d01c60098b5317723504b0a807081b3015c06c8271018103660108013158a09c401440c1802600a41818a9e817b041409f40078026001c37c802880af054405e80c10816015c06c80210df22b140738373066d039e0108ac50c6a004c54196a915a9030602b80d90c6a02f4009855b0ca6030453840578026008405e86f9088e036431a819700ae0a7c07385110246050c6b48bcd0a7608acb124143817a015c073840b0a22035407bc29f086203da091c40b0a220a7c218801300421be422381971a82035407bc75f2b21039e02b80d90026008405e86f9088e194c31a80e701ee2d9429d867d11c221ec0b08b4309f60c1458540f78c6a004c11485a10cfa091c20a83051a1e13ec60740e78026036401080bd0df2111c329863501ce2d4a02bc0bd0632048c334843300ae03dc06c8013004202f437c84470ca618d417e8b2f045232e2091c0f70026036401080bd0df2111c0cb8123224204a617e8cc4824703dc17e8013173e1ae459740f78026036401080bd0df2111c0cb8d4101ee44845a940f781b202f437c80210026111c329863501cf08a469940d9817a2ba400980d901ce0bf466685111af62d9c5bb89d311ae20a44938d7280af056c02b8e1281cf03645ea8cab00261a6a06cc0211a9902f60098029004202f41818ac4817b004c0148a9e81732cbc06680d115e90086889892f004202f406c80bd002602e453840d9a942019406c80070015036631b80130ca63a1457480c184522b3a05ec0132b7a00a2010c01500261d7c9e3802909fe109c93282c5013e17b481683d501b2239424682eb1dbe1c9c13d9025261e3f1a00ac01301c213ac79b4013802a004c0a18021017a510c27f861b17522f2c9ab840923162e545e287d32caa02d439b8128817b02f400987a8817b039c0a18015177100860a1801501ce1e7200ac0e70026030410b80150df24d5c9ae874b088e186c317864b28861a4c15d801301ee0f240f240158b42052ca21861b0182048c20487d30e6e377427f8021002a462c3d384f501ce111cb2b814f03de02f20a7c0e7088e053c37785cf033e4dac6ba414facae02f2091c0e70026055c1818cdc81ef004c67340c183ce039c00981ed0182101404480c100261a4c073828f216e23542ad801303da0054109863302460acc12c80e705fa0f0a060c01301ce07b400a814b288613fc30d870f0a6a053c86680e7088e004c0f680150cae088c06080f706020c0c3838c030d0235020a7cc650fc2322a0a5c0130d26039c17b817c817b195c33c80bd11ae2d0c25d8c568243033c67740e7a226004c0a780e7024200549e3959715220bdc3494121a42a050c009814b02424f1c5c441218296053c0098201029e004c090816702ca156c6228c41187e0da4a124167851e42dc46a8657069a0d7c119820282cb0f248768c488297053c009840305ee1a4ca17814a829f053c9e3801502ae053c0a1801500262acc59c8ba90c6e51c441390b7051e264c34984ff058a) (ReplayFast.packedGroup 6 0x3384229845900fe2ce418d939b2bb23bd41b6851301b654ec2ce86ed1c9d02de5599113027a33cc8898b39022206fc67d80ef0f8a1f0c31d87bb049e1a3c093859d2b7a339c62484ed016e075c413882d06d6226c26e83530be23382093c68f0b9a33cc088863b0cba049c7b884dd0be24524670933919cd03be0f4824f029633bc67d820b0b3a033c9ef80ee8297312417b814a841756f46738873189107c62978ce683df0bf432841e98ca2065e12782fd0297269c64b40ab8be606ca032c02b045e005401080650026005401080d500ca0be414f80aa80e301c411a83ed03c501c61f483f303d1019609680d500e2084c1238065163e08ac20192d1045210742b9822280e30c0406a81fb03a20e2c03281d5080607bc10092d103e210742b981a080cb01c404f403b80ca0392010c01504d200540cb80d5275e08ec14785cb0296082c01082f5060608a410982230ae62c7a010c25d04ae008401d81e884774ebc11d828f8172015a11dc0c3002a035411d4269a75e0dd2130c04d05ee03d20cbc0150e3604fe02b812fa94202e2015c01500560c1c14a813f032e0bf4097828f04d25284160412f81aa0984a50812e851f10543a5840d0536083416f828f2942067a14dc30b082a1d2c20686b5058e0a6c0cf41978e96103406a82a703d208d41c6830b056e065c20d82df041a0b1c14dc29b079e155c19342df86160e341f98325286a0c6215bc6b504ae083429b413f826e04fca50825c852b09c40a1420b846a0c0c123414b854e0c0c115412d829604b20f2c66703ca084a015c01501aa0c1c1b2820b26ba42743c2862f005656f41478261037b43ec193402b86ca082c201817f013e0e1c84e862f21da04f49ae878507c6565c3a58307086a09a415982b705760a541608425124e02cc08783f32b3620b4415830911362174aea83290542083416480bf2a1e06f4348802b01a2502478d82fb087a0b7c464884286d308a4aec8b1e86cb0c1c871959705e708a417b82f2860f0c1c4978014860f047c0a3817f06ca0c1c0f380d510220edc5e780651e490d960bf81e709fe05dc06a881086c713b4297850284e70d8c1b2827306d23a5a1e2c393184d0f0e8999134847308e417543bf827a15bc9d843a1818208bc1cc8104872b04446794393983a1e245f9438b8606015a0f2c0b5016207921bfc4c512c2013c85e437daa764c421bdc7210db50de6443868a825f04bc17e823484870444121433d85ee0cf21bac4f502a10cae2ae832a86e734b40598b4c86d30d9424c8e9e86cb0d8c13984af092e3a62139c4b3096209ca1b1c5652c8612d424f908886c3132494d435f8c3a4c720c2c18518050c7e202831e86b70d6c3088e2d0a1d0d765e28d3316ca159c6b4418f87360e4c68141898b5612220c2c39b07222ff20c0c189030a06040c78fa6830b39ac0c28e5c86b718441ad84a7091e3a621adce93093641e20f0c61f255105be0b7860b03c10d3602592aa81a7422c0694347a29219ba1a0c0e52bb2056a18cc10f2b660c6219fc76101622c9a0c6c5d31cba06347af407180e2271c1dc433d85f607ea10cc219045d0cee3018219066f093c1ee43198616043cae3430f866a08bc06a830f00ae0c6407380b8861f0354187433580ae0e5c06c432f8db21b7c3ba432d89ae0114238432b895243f443e4323a02e165c7ff4007800e2db218cc00709e10a76003829c8627001c2ac424f800e093a188c00715010c3e00395ba860f001ca4a42f9800e2fb217ac00729590bce0038b9c85e3001c6b042ef800e35c216fc0070fc50b6600385e28597001c2f342c3800e1f92160c00719390aee0038b40856f001c66842b3800e3432153c0071a010a960038ad8852b001c68c428f800e2be2134c007176109860038ba684bb001c5db4259800e352a12bc0071a61091e0038c46848b001c5584243800e33c211ac00719b508ce0038a6e8463001c573422f800e2b92115c00718a908a60038b928447001c63e4213800e31d2107c00718c5080e0038a888403001c5f841fb800e2f820f8c007170507be0038bfa83db001c60041eb800e30920f4c00716a107960038b6283c7001c59b41d9800e306a0eac007161107460038c0c837b001c68a41a1800e30520cfc0071659065e0038cac8317001c6bc418789ce138c2fb937281471d24ae940538cc21a3c051868c80231cdc3a48053002105f6a878e1e82d71924866815082cf059c57f80b51605059e05880b317b90596218939282c31bf4766415f87a24c220adc00716e9055e324939880471654011800082a3048c08b855f02421994a21813680e343c408b80710abd053e332843117f20bac15382108297001ca5840718cca0cfc0384143800e560a09fc007296504de0038c34825b001cac0412b800e3572090d3c70242048e08b855f0be64cca090c1210a22102c08b855f038a08d433281710ebe2fe4b0293f88243045c2af8271210602e400392992b7619946568cdb1a9634c45db8d01019a1eec1fa81c1083e0c2c69d84ed0a5e51646eb821f106a20dc3d387e910c60b6208fc0071a41045e012944101a903de2fe904c804b03dc4d3802481ef001c67c911301ed04160038c2281ef015c01280f7000e52846ee8d2112b62f4a07bc00700ae009407394a281eb001c64440e78ebe10c408b40718c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ce01480a50126023484183dd03664a6c1cd83988367198c21987dd0ece1a3a0a0c46d07310296a508389294232bc17d94a11b3101de03b830305fa30c203bcc5f05ee32a2014c3dd0cc600a4a5081c7014a0b3c11383b100ee0574a3781b32af2216c0f4814080ef0b3c1ee86632796384c07b8433246601dc3ee914d0d1e52643b3846b07310b3e05283dd0cc610cca7c422787ba198c23f80a5279600a4a50914d01ee3bcc30e84c300160ed4aa495bd246a0b3c3cf80c32af20f7c1138325004a24c460e43b58cc6071c5eb83b5080a384c21987d9074102961ee809f07c24f2c33194a1014a384c07b843327d21f74a4c875b0e5254cc6cc43e18be643e2052d4a107ba4f2c331806308664aec48b87dd014a578c14b43df9cd603cc76a41e98c8a15249ee81e90c590f76a5083d3278e0a3a1e9d4a104c10f3e1cc804f0a110f2e1e58ff305a23ffa1e5c31906a63fb21e4ced106323b5a082c105060a0c0405b805686ab02948e185a901bd0c8e350848685c7003423842038d0615d20d4c08100fe080a0d1c79f1cdd05ce0bf809d00fe3902041c245010615fa062c07d1ff5008e95f84390e0a0312009c35501ee0c8c0d483550636068cb5383a9035e43840be838f25360f24345862306c6008c009959702e60b8a011d29b00450f261918355035e068c1c7929b03520ea430e864706c6008e011800a82e7454c27581728787454c1cf402387321ff401143a387462f321e0c61927ad0e8e77785608743136c3ee439987323ffc80b82b71fe50e6e236838d8c8a4fca1b3c04501b50c8e1b38355034606bc1c6929b0d1e111c011866127e619146d3839906464a9c3b389c929310e661cc830906963fb21cccffd05823fc21c6c36706aa068c0d7838d27e50e3e9eb838d8c3a18649d289a886f33cb479482b71e4d0dd6067836b80fa3ca21b3c0f706a90d9605980cf0a5e03ec404880b216e20a41d1945886c70114236835b8c8a3bb20a5c61f02950c8e1918fa886ab0d541d48357820a0c1402b435586aa04149e3804886ab03541da42cb891a0b2a089c4ab02250d4e2568112869712a408940818102044a1a3c53902250cfe2998112865b129c0894329894a044a193c5d902250c962e8811286331284089430b893e044a184c49d02250c1e24d811285eb126408942df892e044a168c49502250b062498112856f124408942a7891e044a152c47902250a6e25a8112852b12cc0894277895e044a064c6f30191053e3af814e83c74e740f14273a6ee0d1a134c17f08a1099636c832c832302b40c84263888e026c005425d8946044a12bd2250a921a7a122c5df0225090e223942d0015008e01190428477197c1bc407f80fe044a11bc33f0cce30b211ac24f1fcd08ce12b8303042506fe3a281be84530c0cb30417580d254ac8ff8174830306cc0c0420d9dca044a0efc943022507362da81f081af0f44780407d88ee044a024c30101e90046008804d09720e9c17d81048023071c1ff842101b2043c06a81cd02fe0a7cacb95af0d9a0e8400882c700920f94106807d0612567432181ea80230a7c3a4801101ae276a024c29f07fe43fc16382652a3a572402483670272396a0c7c42f22660f0c0ef83492aa506160c2818f06ae2b120c2c1851515020e0418112843f139c13981128417119c08941f189c60d6c08941ef84ee044a0f6c459022507a6056858e83c7440c0a841d9883a54120ebc661071d04aeabc94ec8227044c636812b134e0bdc659411382264f1c694401b8052006a0dfc667166906363338b5f016231c20c0c1810539060e2e981830319065e10081d513d207620b9ceaf1d46165c758414b8c4a1a2a08ac11507360e6411a411583da0e5c1004007800e08cc12281150549001e003824303c5049e2a384e082270bf465989a702550446276821e81df4ea41b140db88de49bc23640c9a4a2098c43240b7a78e03d201bc34b05a212341288727047a3b5c76586f3046e038c4739395246e3b248f28ece804b00742ce80b72bb200940bf813d006e03245b74037abb2044c093401d816e093c0888025003a1e248898b7707e6555441390b702e600da00ec111004a05fc0f3824f1b0203bc0648b6f003a1372012c0db004a2b6a06dc0b70f12036c57441118ca2093c0888651016e093c3c482fd006f269c666401d8c922b6c18d939b1dea038427580370a2654ec00e8d58824f56f406191531d79032612780b71b0203bc26e80c915b604443288643262e209c85b89a7198a35d48bf82f70b3a56f464040ef816e36041fa824f1ad2269c66280ef16de049c328850b1aea1d44094c6590a61049e1278111934e04a2077d11303dd032606490830b3903266b480250ca210640a88b6f016e36041fa95051ae9009605b8d8107ea093c064859d004a137432f85f310b235d46b48b6f2892116a012c02501de2dba064c0f71ab246d4ade92351afa32040648d69078235d2077c0ef106a20a44938d6881df4f4caf38d1a81b7093c05b878901de036c5bb40ef8c9200949eb8d8481b7093c07b80b70f12357cad4882d11361e240e98d7b01660d4a05bc24f19f633cc31d80ef0f8633bc06d8b39032e194405b81f101ee3384673845909da0d54aa640db849e192467d81970ca202dc9eb811709b902de5598cf3049e33bc05b853f19ce) (ReplayFast.packedGroup 6 0x39e15b83091e8d02a673382b71cc90286050811306160a6c7a091391e8d02867a2835305a23d5c89c8f4a80534ebc05080210052027c0098123278e0182050c09f278e0084001838d01520ecc0098423222243a43cf80a1000600a4737860901e653ec8e18eda81530ecc0098ef50846444487480a901961e7c737860901e647b476d40cb804202e6001838c815300842118003071a028688890e90052007600e859c8043041404293c701ea0214050804d08460ecc9c4815b0142008403287c1009a02a49e28827216e13fc00593d3023d00860508021009902de58f830103a902a601480e481430bdc05b808580ae02e406a8029004213fc223805700bb377406080e512b6047a010c0e70209000e00185fd0bea00cc0ad80030bfa035406080030bfa17ec2fa805d088e0a3c2e6810500b2511c16e802080bb000c2fe93c704c2021400185fd278e017407a4085800617f42fa93c700160c4c1d981c880bb0c0400185f5006617f406a85fb0b9a0174a2389c703d60e4c0cb405d8602056c03280b10f82093c3af81971d061c9cad84039867a0132001c03900064f1c02e83b3067a109c02692651bba1d7c11f405d813e000a01cc003013e17cc01980030bf200a41d481af0766142c9e692650cc2017438294992b0a0f5c34292a703ea45acb1d95f724ea11c41054033822e157a001c0a1007205ac2f98033000600a405487250e42021434286830ed21d9c36489a713ea1f74030958503ea43140af40858052269c04240a9814200e42f984470bf200cc00180a9034e118406540e3a01a0d4c7f740cb8416032c07993770791032e1058e671cba167c000949908d5028601c85f30bf200cc00183ab014202a614b8299230616bc10540a18072000c0198029134e1c94042868300e50216070964880e70cc43ab89c880c3030c070963a8073050c01980d504a2000c18780850756069c03287c10142397401c8e6700e639b488e8e6100c21bcc05485ef019639bc361805705fa4972065c6ad090502a612781a28073069c72e81ad1caa03f41d580650f820354128817f015239b41608e65019609ec72f803926ee452416440398aaa15e401c8e6e819739b41608e6522860a4a054c0fd04a20a0c1448e611cbe0d640008a5d1cde032c12740a18066000c01480d502a2050c1878085075601943e081ad034e09440bf80f301f203b405080a905060a2407187690ece38dc07082d70099038eb198fa51ed63fec7e78fbb01fa0b441ac8fef0002012c52e965b2022032e2aa803881530f2405480bf079503263af80e0817f012c8e440a99e520c6479740a181f2000c03985412c9258cc806939106a60b943b740738066000c0148143061e021439282830142592403982532c66053c8ed40a1a6961d9c16b82ed009902161668e6302c203e40768fdf1e4a493c7ed82d106a63f749a58fe28067041401989a71b310176b1985052c9100ce00181050be6111c01983050102017417d80291cc60e940d38e5d134e58fc5bd405d84ea096c1338e6d1cc24d3c72f4033820a05ac2f985f90066000c2e6805d010a0204737408597e601742238c1d13d22c2a02ec0a100ba300c9f6811c80bb0284182830127da3192019c105019217e401993ed0f3d00ce0b585f9000600a402e93ed2c4e485c01983a5061a4fb42028661085a1b2422f80e107ca532cb1d82a12a1e1132019d627049200cc6cc405d880a17cc2fc82050862082473d8164800706ac0d7800300ba17e42f9816b0152021405f80c90df60264a7680172a1e36f48c686850d061e2c2ed879a8193269c5eb40bf868a0ae481a96b1017e36f48c6868301920f4420282be81930ae41a183d907424e4a05fc3450086543c04c40a980ba05ac2fc8003005202143cf80a10152438479940a981d205f476d40a1878a0c14328408580ba000c04293ed17ad02164d3805d820a000e0018085061e0172042c5ef061e021406a80a0810b06bc0d281ab0f82008404287b7011a021c0d88381026e09f4206874b20a60b1a050c1af0f3e08d202ec1af034a3e7c001844700ba0e0c7ee807d03150176000859f2536000c0d7830f1fb9000e0468087035e06940d585f90be605ac223812b03661a1434181890d92017400180e91e4a3cdc21b863c8007094405491ad055e0a2c7e68f691f463f747688fb900c203f405f80a1000502a60548ed11d9a3b5c8c186c51d96032476140a9817e572405480cb091218b2065cfdd201210dc0ee8d3280bb1b24160822701d2017476b8fa9017e57242cf80a909aa000202ec0e904a246b4145805d1d863e747cd80c3055a1f9a02ec2a50ed201747f28fc925123ed202ec0e900ba032c7b892891ec5032e07e80ca80bb3f1c7648fb3086e030c156805c8197000c31380a1019620f4adf80e325de3b2a113c2c104a23c7478c8f251e5e46b41458f231e424b4c47186268313021c09581b30d061a142f9844702d617e404681a50d92369c7938fa101d23b3c05f95c9015218b40c4941b20f506ce0d2812b044e46342f9844702d617e4046808704a206bc0d584851b4e02fc05081b3054a0b3c7ef8f6b1fde03f41608003201a0a2c7dd42cf81e20a9c79342279f4a03c478e41b39ff603c479440c5867e0312095c029134e0382014c02905a600a41ee94a1036648d407b93af0255)) (q (ReplayFast.packedGroup 6 0x134070801f053a01fc0678e4d013a370c330852900b22d24652917f011220d441c93ed1052203469a80fb066644046d780af06e63354086864521ba3c3c34582a30405016603f80cf1c9a13b41b28dd7164a04443a882d713924752011c01f03ce01340708009004611842238375009a007c011844708d2329c6958b4b282220d417b882918ba55349f68d3e8047007c0f3804d01c2002429485f3004611a465385251a562d2c059864105ee31749f68d3f2a9a209c41690b7101a226ca7180fb0c2a01ec281845702260284a878e52804701342f9802304be01342f9802329ee20d441494ff062d008e94c801f00b2008c6528b25193232c420e81350ae63232011c01f009a008c69a93ed0111008e00f804d0cc214a408886170ea21ecc3ee83d11a9a191c0114059819e19740269299003e079c07086610382002429487bb00b22c945a4917f09da18fc17b8111106a20e44078b1f0ea2225c3fb85430fba147c0b480271eb202bc15b850280b34a6400f83fb00b232940ec8c9880b3007c20f95051a65009e33083d107b6057c10387430eca08443eb4023842e017a00fc1e701c2007c04f93c7275e030c009963a803f013400f850b0eae026c0f3802325321b4402c80a70f3e142c3b2876700c20f0c1ff821b004d018628583b909720182053c0090a161d9c3ad925b013a0184139878b03de543c89a406182520e7a02cd299053a142c3ab84270136198434280a7013e4f1c84580d30b720e7c0df8061031a568c33381d304f1008e00f80090c0a013414e82630292002419381e700460c847d34023809a0024230801f0a161d9c0a0401f809a142c3ab81e700121b2405c829d0046098c02c801e804719149e6850b0cc2152436885eb014e1cc401184f301c6003c3cc8138803f0304004852900fe052400f933d107220dc406882301f6025433383870971007e0a480c1009a026c2858009019a007c594954d016620ac1cf882309720e1c04a40c1818232d417b873a818301349d58059819e01340f380e10012015e230836b04c500de14f860105d10056a208120800f001c3e080570042086430180d5066d001e0038065002a09c4060401580b2001c9e38258800f01340328059002a10b40b18057000e085c13f875f01c200ec08780e90eea1d1c07f8193062a1f6c3118783024e180c0dd803681d3120c2ff80e8821f1d8ca0780c1938e01c202cc06500ae10d40388447022e089406a833b0461015e02b929900c9015e06a80570cca510c9e3826080af1f043cf824f000e043c02b807102e205441b7847280af043c117815102b6030402b805905b6047a087c0070f82093c3cf833502fe3f9c1db8171007611ca003c12f000e015a008c115021e0cb47354007886600448458006802357640ad94a10f82100c0328261251a00441174007abb20084003412d8c8a17dc2bd856b0af25942095c09d0352398a044c229011104a60b382fb046d02a6054811306163fb208ec351000100f601e8464822b045483e8e8f061641d208ac11502260b4484341159d2a0adc74d410f9cca0c1c7f640f58ac616043508443002e44d2071c5490cbe0dfc3508443002e44d42e185c10f6e448a05bc0b701c639941948e6c81c70a547f9832d01c503b66fa8de7022602d2068c3a10fb502de0718e68816b39b40768e6a814b3fe480a91671b4e409414a8e7280bb01740528ff3054e3ffa052c32905ea3fb2038c0d500e20a3c0ad94a100ae03940c584192a0a0bba04ac32700fe0662003c79f000e04f41278f7280bb3fec7f782c12019013600485408093354c19f82f0806f0e2c107402b93660b0c46488ec8013002401580490e4e1db401b87430e92085201bc53f01ea012401580090a7e031cad78233026e035405a815528aa535c01b4049805614fc010829d009a04b421090b3028602540f280b7021e0fcc0e7882d11360124888805c809314fc0268048812b013429f812d1dea00e202ec1fb03a20684a1c81ea809b00ac004853f009a160c17c404d81aa0a7c214911b21de008414e93df014a0454ac895f7012a0ef40b0402b8a7e013429f805d0056062a02ec53f023d00ae015853f01b100ae29f802b00ba57640048021053a039432e81b70f4e1dda02ec53f00ad00ae29f802b00ae14fc026c0d5001201943e082fd018e013402e87fa805714fc010800922ea19a433293c7062205dc06181e51d85002629f811d0ebe00249e380388013047429f8021053a00243e0809f074e00aa004c11d02ca14fc3af8751009a0bdc00493fb0f264f1c1f3800b0256088c0948212801314fc0c5814f056614fc08e87510ebe036403283f5009a0bdc0b295d90eae1d9c068814f057608ac83180090555053e29f811d02ca576403294bd0ebe013417b8e130f4e008414e85290ea2053c06c87570ece106c1a080f504da002c004c3ff122e384caec925b084e1b2436880090146086ca8782930122166a0b2c53f023a14a43a8875f029e4f1c179414f809a0bbc088818a828708041808246825757640f3819f05ee0da208ec53f0ebe0a3a082d5db2ab903c60788fde81fb07b473240f99fbe03e473140f39b320c1417d8cae81db0d2c73240e981d203b47a982df1e9903b613b83091e9103a67a88f4b05ea3d5a073c0e71e8a3d2c1608f5681cf039c7a0834b1e99) (q (ReplayFast.packedGroup 6 0x121435082e28127024c17a83291f15024e7ca82a71f1d015e02b89ce8017002c0388242811f026c05c8ed8811b06942d6810902a900de88e8036810f3ca41608f2e80d702f404d914a808702d4021835305363fc2034c6290ada458202fc0910152029c066803a80b715343024057801e514a028d50f090900fe01f8f96808702d480b81131fe500fe7c882c11f1900f68b3846b1b4e11b43508d95043d00b605e809b0d51000601680010126023402c846f08da0c8c02b40359e4e3cb41a58f2e805b0004049802d274a024c04390d3024100b60168001012601641cc402d82f6000405e80590e4a0a2c14681270ed21d9c97b80d502a244347f690031f723f748009009200a1cac3e18a228027016c085802c8003016400980010121004e02c80bd00d201b4814861d0111000601a801300b205fc02f808f008206d4000803d1f063e047c292f706963e1a01ec591007a3f6c1958fe0807b00f42df8fdc807b3f8c97b815080030164009805f008206d40479299008600d42c8817f007a44242df92f7007e014403580010e3a189c42188c3202e157416c4001863a0cac1379191108621a47e88161000101ae0288ff31fe2046408e8fca80a33dbc7b6834b1ecd00fe01f8f791efa0d2c7bd403f9f6e3efc1958fbc807b010c7dc80411ed2016401a8051007e010494c806b14923fb436980cf1f9a3ff476882550aba189c58288450166450401e406b8026023c02c83ce80bf002404c4051817a016404d80cd0a9219d42c3815b00be026201ac0bd00b200d40668675260d00d69b981871f7200d40c380131fb900d613281871ffe00d413280bd00b2061c02280130b2205fc363826f00d6539471981b509a20b2c09a88c500a223bc0c486f32a2501ae1378059030e06748148135260e4a640358fa3267e3f3201ac26500b2061c022817f211a062c7c9819d20523ebc09a84d1260e4ddc863806b1e0a423c01a9058831701640c38265211a09bc0228013021a4644a72913f11d226ca0c4d05b1efe40dc8c888c10595061e022806d097e02620bec0b3167d05ee02c809082eb1b74886414d8a92056a01ac035069e05320b0c351073901be0378ff11ffa0a9c8054057938615240ce8160800f015c0034015802a001a00dc01b000d05c69668006815702ac003412d825a001a0b7c367000d048e091800682d70e3c00340f781ee001a0b3c3c1000d01ce039800682cb4fcc003416186b6001a0afc363000d056e95f800682af07a4003415582ea001a0a5c14b000d054611d8006829f075c00340db81b6001a0a1c37f000d05061df8006827f501c00341399342001a09bc1e1000d04d61af80068267061c003412f86da001a095c24d000d04a619c8006824f11fc003412193ea001a08fc461000d018e031800680f301e40034117a29a001a08ad3cd000d04461cf8006821f0c6c0034105ad4e001a07fd54f000d03ee91a800681f305ec00340f19c4a001a074ce17000d0396a1e800681c7499c00340d9a7da001a06bd39b000d03569d58006819f46c400340cda416001a064c1fd000d03062858006817b197c00340b98d06001a058c5eb000d02a62fc8006814f17dc00340a18be2001a04dc645000d0256331800681231a3c003408b8d1a001a044c68b000d0216342800680f7192400340718c8e001a037c06f1ff60adc7f7406f85be09747f640658cc2001a030c701223a0d2417640538c5a15bc05e404d84d20ac2024c9a7000d00ee0298006807313940f74023884e034a010c721057900460548010800f001c9e383d3000e4f1c010803904c2027c1d3926507aa109c3af8023047100e60039265013e00e416288e4800f021406a813f00920d5c00383b705020a3c214875f2175001e003835700920184045809100120c3c01d8f2506aa572a01dc30f00c200240784007809201340038071010a04fc117830f088e05247cf806f239e0f543e38f2508aa00ea030c30f00c23f7c0248085027e0c3c16a824a80c3007c026c13f01c9012604280d5061e01241de812b001203e2024c13f0092007c0724049810a08bc026807f009239a2026c04d010a035400487272c6601841e3876f027e0322030c29905260edc11e824123b90136026964880bf067408240598be617bc0034057a7025a9a013c66718de02c45ae4023934e01943e0875f00123bd427f8777013e08bc0ad831100161e9c1c380d9064e05ba00fc01f134e013200fc04d003e048c14e9113004e008c69e40278012013400f8123053a4ccc01180272532157c30281492cf649a441b8823012a0e5c6774027803e0134091829d0046444c0f380090cda009c09181e724d24eac2af817702922042013c29d00fe03841b684eb1c9a3c9c792809d051a0edc7978157058204cc2dd8f288047079c02680e10012033c02b80cf001201fc026801f222619242949299004632bc8bf883905ee203407d80af009a007c88986610a5234cc6328111004e54b2011c0cf00fe197420c94f710720bf4181880d01f602bc64f8391028e065408692c5186d007e0f3801f00460a74070800900fe016402f85251a562d2c72680b30ce23a9202fc46900b300240268023053a01fc0f380e10cc214a40678f371c9a027402c94f710720bf421b880d1e4a03ec14380af046e0b243b280d70fb90166004802303ce) (ReplayFast.packedGroup 6 0x4004800f0ece4d548b2943701be1c54abc80ad2556077c0028425020a02540e38009000202142d88605147256bc013400f800a109422083d5211656f407d8105013e071c0048001001e021448180150416027438a95af050201540c885b0802b001407d8105038e0024047805702061db2007c0c3012a071c14e80890296187404d8141001e00340c6824507bd003e38a815f031e0e62006ce491c8e0c241a58e45016a390a005c55100b50016024801f002e001420084410842027c00f800900020a74005809d077249a44fc8bc5014e2f32005c0050802035c087809f09d60024000829d00fe01ec0e280e11c9a0eb422083db008e002400095df051a0a1c2dd86f7132e039c89780b900a5001627580e100020a74004800500fe370c72680b50b764a6c03692f7001e00d480780fe800f369c058802c800b0034057800b00020024002809d008a11bc0518006801b0384000829d001201fc75286711c99002e0708009000a002c0438f2680170004004809d04a219c407087670ed20a14145828d0592001c75b8eb51d763aa47538eab056a10dcb528eae800f007c03a40058012000414e807f01c213ac72640038002000c0038009000a04e400583b7077a1c9c0b1800d00ca01cc36f84e10b9a012407c829d0f4e053c2af807909d62e1c8b980768017002c39380050006001c0068049001200040708015052200bc1e3814f017603aa00ac04900ca002400a80a1253204d40b4401580161c9c00480210ee601242af9117002a55ac9748132802b0014024800b0e4e038400487730ea209440018007001a019403c800100e603e43a386dd0f4e0a7400a84eb003a19447ae802b1eb500761cb8029175100560708014801700140248003000e019403c800b01b22f5a005c0e1000201343cf8014800b003400d8003000e00143a3874908220b82002c0651c2648cc00080c70eae01cc108800a8007003403280790012000400180a1003a031c7098433033600143b18175004601cc36f86e103e200cc1a2837111e100ce219801b000201048c488f0804700cc006801d1c26031c3ab800301420024a4c80228067019400e8003014210cc0e3840501a20a84031401d8006028402480330012000414e803d029e05dc07084eb003a3c7201ec04901c2002400880c3231900ce02480e1000e0034032800117ae1d240398185077613ac792402381ca1d3a00ecda908c5001e0068115125e444c21380c10092002409c93e323be030ca4c800701c24632006c03300ca1c8c039801d018e384c3ab82110019007603280330e4601cc393807900920004027855f02ee008c1c38185125e045414e9567292e03846d484eb003a3c7a011c06500661c8c0398001009e05dc393803d070a0194019872300e600043938022809f002409c403d801204e42af803300ca1c8c03980011b520a72019c0090ee900a632d967b083213ac41c8d9b0fee35a4ae08d74802b13ac00e8f3e802301ec071400d800248cc005d48500c5000e0048090800303dc0018011000200543b4800b0022005401e92ab001e459c08b800d01ba450c3b49363059247c40009689006600a48a9804f00fa087469e404f82363aba01ec0490002004400a96890ece031c07084eb06f1005600080150063131c94d8042802f1a5c5dc4015802a032c6d38398802b00e400a806301960bfa00ac001002a00a422340158022005400f8bca802b004400a801f178900560008033002a4ebc01c8457002e2bec5dc8641016603bca7f4017803e004200ac07d0022005400f8b84802b00e48a180811cf209ac74c4011812200440e580010abe012400a80e109d6031406d8f2a802b0004b4480148023000c00840158002026405b4011802a0834008801523e201ba008c01500220d3410f4015800200cc0284001800203dc00b81c500f6078c00a812f009e45a4035401781aa000407b914300b2369c8b381db22da4ddc8a4817104e6454c00b80310866590400e403184e657d4088803c802f392c788829b1e29000600080f7002e01640214001802e016407b800108ea0e6200bc17b002e03dc02c80bd00624bdc0b5812702a205740ce9497003e0e8a018c05901ee077c02c80f702f6048c3b38769002e44ec9aa80612a1e059c05581b92082582c1d783b105922f5a00bc059029a04c404d85490b0a03dc05e801704ae054c52e401780b203dc05e8031024e005a018c14d138628b401c401780b20534098809b0a92161435680f7017a121c89a80ed002e00c48f5844306ed036e1a38d62819f01ec09f40b786c202da027c04b009e033a054c07d00fe399a053c07f01f9024e013860480bb017401391490ee90176481805c807f024c01f402781b602c401380a9014e027408f820a81b7019405880a70136038c3b3812113921ff2013c0a90162009c14e857b014e027406d80e9084210941dc8177030503a606d80a7228615ec013810f01520a742bc809d27c6030c03f817323f606fa06dc0a72286009c2bd85792c82422a013c57b0af202a4053809d0162111c14e914301b60ef41dd9269063e030c03f84c71cce390403e802681b702a4053809d053a04b4026807f1cc5023e04280b90c5a023c47e86a508d502d626380bd016a036c007800d226a403c350846b0ae2050a05ac0f522d9026602c80a901d2)))) (q (q (ReplayFast.packedGroup 5 0x382005c0090092002c07080090016000c000829d00fe0124002800709d64bdc19f8e5080171c04032800308664d541a481fe8013000c00080050012002c0068159018d0036002800100060a7403f800900160124048800701c213ac901833f02424554728400b801648cc001829d00fe01240489367000e0384275833f1e92394403e816f088d002e0f880490006001c38a833f03ee13ac7a98f4305823d22004c0030012024401d80cd25324844236919503990026709801b001216dc04840098006001c19f848b053a00242af80a900ba01f402a8671029e454c7814009800a0242003c00500022b540038d3d00122dac08780cf0252027c2008091088204346bb8bcb070e173420996068013001402f800b001235d2005c0071a7a0fdc9e38c7e8013001c69e809f070e001404885cd00122f2c0008ad52d5605240a38d771a2e04e41d38083182d00260038d3d000a109487180f12b7a422c6bd809b1aea358c63f83f119dd001e0248468800b0024000829d00fe001400d800b0012004c00380310012000414e800f000e111c1938013001600140068015008a0e6200ac0952d46025c0fc801902a900360028095000200e41ef80bf2b92543c025812b02f207e2003c013001600140e380010012001c88e80b5001a007400a83d107aa03241758016803b001404a81c7001200040fb92c70fde12dc38a957902ae1714b378180802b001c0068009000a071c05a801300160254093800102da44d400a81f30eda25bc01b80178e2a010a00ac007000a05b4a3a80d5000a4ae41ec8009226a071c05a911d0026002c04a8127001e0004b138043013a16ec35e87bd076d0036002809500124e44b3a90d2800f0014009800b038e00240008015000e003404d8164801b09cc9bb9153001900560048398802700143b380c68017001404a81c70012000404280150c5a005c00581f9011a240c04791b3004e00743b3876900250076004820a8017002c3b280c70009002e0078085000a025400481c7002a18b400f801d0002005c005876d00424b1c08381c305ce16c40348220804300240078015003a1db49c88001010a001404a81c70c5a1c54abc80210ad6082a010c46d0415007e0008009002e002c0028095053a027400f401d800200240428005012a071c316801700160a743b38769003a004c00fc0270c0a46cca3a92c7077655e409d81828027000400b80950e421c94009837b0e6a0aa434a40178a9e005a009c095038e0004009401d812a071c000809d0e2a1c843928013a58e004c2d880178a96181200ac005257602b4031400f800a109422083d5012a551407d8105013e) (ReplayFast.packedGroup 3 0x32009c0050002012400180910076040400385b2801f019400280710115002e02480f3000a024404f80010006499408a800b0f6e2392003c33f000d0036001803a8017000404940098012000400280c12226109c001875b001a024400580270c0a1e4c069400d890e4e4424090d28017000c000803b24b6000c88980c100020a7437a80cd065e1c9409e83cd007d002600480490006000414e800500fe002c006801b018e10cc00387630eae0cfc0078e9501e601f4392822d088d003e04e84e92aee19c41be828b028a31da006c00300020a7403f800900920014048800d000e13ac19f8e51241a36c479e400d8092)) (q (ReplayFast.packedGroup 2 0x42005c06500020014009808b053a002c04f800f013616e4310807b075a04dc0a0862f004a00545b78279167100567b981bd0729004e0098001053a001400680cd082a00041c880e30092000c03d809100fe040400a8009068e39a4338953923190056052801503da0d7200acb6f29ba35a2006c0050002) (q (ReplayFast.packedGroup 1 0x9cc3388fef1da6405400481ed02f9004e0058001157e003c0098007001e002c00280671da5004e03f8005000204940038e6880234a64006400f800a) (ReplayFast.packedGroup 0 0x44001800b00022afc006807f000a003c00980071cd2033400580050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32905 : (runProg 6 (evenMask 217) (s32905,get4 s32905 0) p32905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h72 h80 h88 h102 h103 h120 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R (R Z7456 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4519 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5368,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2290,(R (R Z6341 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨(R u8 Z160 8),Z3633,(R Z7747 u128 128),(R u8 Z160 8)⟩,⟨Z1023,Z4932,Z1023,Z1023⟩,⟨Z1800,(R (R Z5491 u60 60) u124 124),Z1800,Z1800⟩,⟨(R Z2461 u16 16),Z6807,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5074,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1945,Z5658,Z1945,Z1945⟩,⟨(R u113 Z2604 113),(R Z7000 u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z567,(R Z4223 u103 103),Z567,Z567⟩,⟨Z1410,Z5202,Z1410,Z1410⟩,⟨Z2180,(R (R Z5850 u60 60) u124 124),Z2180,Z2180⟩,⟨(R u113 Z2934 113),Z7238,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3433,(R (R Z7476 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z925,(R Z4595 u102 102),Z925,Z925⟩,⟨(R u93 Z1580 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2317 109),Z6434,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z194,Z3680,Z194,Z194⟩,⟨(R u93 Z1076 93),Z4964,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z5530,Z1828,Z1828⟩,⟨(R u113 Z2506 113),(R Z6873 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z491,Z3881,Z491,Z491⟩,⟨Z1323,Z5100,Z1323,Z1323⟩,⟨Z2000,(R (R Z5699 u60 60) u124 124),Z2000,Z2000⟩,⟨(R u120 Z2661 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z595,Z4314,Z595,Z595⟩,⟨Z1440,Z5236,Z1440,Z1440⟩,⟨Z2210,Z6034,Z2210,Z2210⟩,⟨(R Z2996 u124 124),(R (R Z7297 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,Z7513,(R u65 Z63 65)⟩,⟨Z970,Z4651,Z970,Z970⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5435 u103 103),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2338 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3726,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1139,Z5000,Z1139,Z1139⟩,⟨Z1849,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1849,Z1849⟩,⟨(R u49 Z2523 49),(R Z6916 u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z510,Z4099,Z510,Z510⟩,⟨Z1355,Z5133,Z1355,Z1355⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R Z5735 u60 60) u124 124),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u120 Z2762 120),Z7128,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4359 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),(R (R Z5277 u102 102) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2236,Z6106,Z2236,Z2236⟩,⟨Z3158,(R (R Z7406 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,Z7614,(R u1 Z102 1)⟩,⟨Z997,(R (R Z4724 u60 60) u124 124),Z997,Z997⟩,⟨Z1735,Z5458,Z1735,Z1735⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6780 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3764,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1190,(R (R Z5044 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1865,(R (R Z5614 u60 60) u124 124),Z1865,Z1865⟩,⟨(R u113 Z2555 113),Z6946,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z547,(R Z4160 u103 103),Z547,Z547⟩,⟨Z1384,(R Z5159 u102 102),Z1384,Z1384⟩,⟨Z2156,(R (R Z5791 u102 102) u103 103),Z2156,Z2156⟩,⟨(R u127 Z2831 127),(R (R Z7188 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4427,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),Z5322,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2260,Z6238,Z2260,Z2260⟩,⟨Z3280,(R (R Z7437 u16 16) u80 80),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3392,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4542 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2294 u124 124),(R (R (R Z6347 u16 16) u80 80) u128 128),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z176,Z3644,Z7770,Z176⟩,⟨Z1030,Z4947,Z1030,Z1030⟩,⟨Z1815,(R (R Z5500 u60 60) u124 124),Z1815,Z1815⟩,⟨(R Z2483 u80 80),Z6833,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z447 65),Z3856,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,Z5083,Z1254,Z1254⟩,⟨Z1949,(R Z5673 u102 102),Z1949,Z1949⟩,⟨(R u113 Z2614 113),Z7006,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z574,Z4235,Z574,Z574⟩,⟨Z1414,Z5209,Z1414,Z1414⟩,⟨Z2185,Z5883,Z2185,Z2185⟩,⟨Z2965,Z7245,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u65 Z34 65)⟩,⟨Z931,(R (R (R Z4610 u60 60) u102 102) u124 124),Z931,Z931⟩,⟨(R u93 Z1590 93),Z5419,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2324 109),Z6542,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),Z4973,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1832,Z5535,Z1832,Z1832⟩,⟨(R u113 Z2510 113),Z6888,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z497,Z4051,Z497,Z497⟩,⟨Z1333,(R Z5107 u103 103),Z1333,Z1333⟩,⟨Z2030,(R (R Z5714 u60 60) u124 124),Z2030,Z2030⟩,⟨(R Z2678 u124 124),(R (R Z7073 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z605,Z4320,Z605,Z605⟩,⟨Z1445,(R (R Z5244 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2215,Z6050,Z2215,Z2215⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R Z7301 u16 16) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,Z7546,(R u65 Z67 65)⟩,⟨Z984,(R (R Z4664 u60 60) u124 124),Z984,Z984⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5440 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2359 109),Z6725,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z300,Z3735,Z300,Z300⟩,⟨(R Z1144 u88 88),(R (R Z5021 u102 102) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1853,(R (R Z5574 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2527 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z519,(R (R Z4112 u60 60) u124 124),Z519,Z519⟩,⟨Z1359,(R Z5139 u102 102),Z1359,Z1359⟩,⟨(R u109 Z2110 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2773 120),Z7137,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4376,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1475 29),(R Z5286 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2240,Z6118,Z2240,Z2240⟩,⟨Z3182,(R (R Z7412 u16 16) u80 80),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,Z7705,(R u65 Z116 65)⟩,⟨(R u24 Z1001 24),Z4909,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1753,(R Z5464 u102 102),Z1753,Z1753⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6785 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3794,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1195 u88 88),(R (R Z5054 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1870,(R Z5623 u102 102),Z1870,Z1870⟩,⟨Z2574,Z6956,Z2574,Z2574⟩⟩,⟨⟨Z554,(R (R Z4178 u60 60) u124 124),Z554,Z554⟩,⟨Z1389,(R Z5166 u103 103),Z1389,Z1389⟩,⟨Z2161,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2161,Z2161⟩,⟨(R u120 Z2878 120),(R (R Z7193 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z741,Z4442,Z741,Z741⟩,⟨(R u29 Z1501 29),(R Z5332 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2268 u60 60),(R (R Z6311 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3317,(R (R Z7442 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R (R Z7465 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z905,(R Z4555 u102 102),Z905,Z905⟩,⟨Z1552,(R Z5388 u102 102),Z1552,Z1552⟩,⟨(R u45 Z2300 45),Z6366,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z183,Z3653,(R Z7781 u128 128),Z183⟩,⟨(R Z1037 u88 88),Z4953,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1820,(R Z5513 u103 103),Z1820,Z1820⟩,⟨(R (R Z2487 u80 80) u128 128),Z6841,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨(R u93 Z1287 93),Z5090,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1987,(R Z5680 u103 103),Z1987,Z1987⟩,⟨Z2628,Z7019,Z2628,Z2628⟩⟩,⟨⟨Z581,Z4247,Z581,Z581⟩,⟨Z1419,Z5216,Z1419,Z1419⟩,⟨Z2189,(R (R Z5970 u16 16) u80 80),Z2189,Z2189⟩,⟨Z2982,Z7257,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u1 Z39 1)⟩,⟨Z936,(R Z4616 u102 102),Z936,Z936⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5424,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2330 45),Z6571,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3712,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u24 Z1106 24),Z4986,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1836,Z5540,Z1836,Z1836⟩,⟨(R u113 Z2514 113),Z6894,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z501,Z4070,Z501,Z501⟩,⟨Z1344,Z5113,Z1344,Z1344⟩,⟨Z2035,(R Z5720 u102 102),Z2035,Z2035⟩,⟨(R u113 Z2719 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4331,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1453,Z5253,Z1453,Z1453⟩,⟨Z2222,Z6070,Z2222,Z2222⟩,⟨(R u127 Z3038 127),(R Z7382 u128 128),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,Z7581,(R u65 Z71 65)⟩,⟨Z989,(R (R Z4684 u60 60) u124 124),Z989,Z989⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5446 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2382,Z6740,Z2382,Z2382⟩⟩,⟨⟨(R u8 Z310 8),Z3741,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1148,(R Z5027 u102 102),Z1148,Z1148⟩,⟨Z1857,Z5593,Z1857,Z1857⟩,⟨(R u49 Z2531 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z533,Z4126,Z533,Z533⟩,⟨Z1369,Z5143,Z1369,Z1369⟩,⟨(R u109 Z2122 109),(R Z5761 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z7145,Z2787,Z2787⟩⟩,⟨⟨(R Z693 u16 16),(R Z4390 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2244,Z6142,Z2244,Z2244⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7416 u16 16) u80 80),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,(R Z7717 u128 128),(R u65 Z126 65)⟩,⟨Z1005,(R (R Z4918 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1762,(R Z5474 u102 102),Z1762,Z1762⟩,⟨Z2447,(R (R Z6791 u16 16) u80 80),Z2447,Z2447⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3800,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1199 u88 88),Z5062,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1917 109),Z5633,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2578 49),Z6964,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z558,Z4196,Z558,Z558⟩,⟨Z1396,Z5176,Z1396,Z1396⟩,⟨Z2170,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2170,Z2170⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z7197 u16 16) u80 80),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4458 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z5347,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2273,(R (R Z6318 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3326,(R (R Z7446 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R (R Z7471 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z920,(R (R Z4580 u60 60) u124 124),Z920,Z920⟩,⟨(R u29 Z1556 29),(R Z5395 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2312 45),Z6414,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3674,Z7823,(R Z190 u72 72)⟩,⟨(R Z1041 u88 88),(R Z4958 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1824,Z5521,Z1824,Z1824⟩,⟨(R u49 Z2496 49),Z6850,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z483,Z3876,Z483,Z483⟩,⟨Z1307,(R Z5094 u103 103),Z1307,Z1307⟩,⟨Z1995,Z5688,Z1995,Z1995⟩,⟨(R Z2652 u60 60),(R (R Z7038 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4262,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1427,Z5224,Z1427,Z1427⟩,⟨Z2199,Z5998,Z2199,Z2199⟩,⟨Z2992,(R Z7277 u128 128),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,Z7494,(R u1 Z43 1)⟩,⟨Z959,(R (R (R Z4638 u60 60) u103 103) u124 124),Z959,Z959⟩,⟨(R Z1629 u16 16),Z5429,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 Z2334 45),(R Z6649 u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z281,Z3719,Z281,Z281⟩,⟨Z1114,(R Z4993 u102 102),Z1114,Z1114⟩,⟨Z1845,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1845,Z1845⟩,⟨(R u113 Z2519 113),Z6898,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z506,(R Z4091 u103 103),Z506,Z506⟩,⟨Z1350,(R (R Z5124 u60 60) u124 124),Z1350,Z1350⟩,⟨(R u8 Z2043 8),(R Z5726 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2754,Z7100,Z2754,Z2754⟩⟩,⟨⟨(R Z616 u80 80),(R Z4340 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1463 u124 124),(R (R Z5265 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2229,Z6082,Z2229,Z2229⟩,⟨(R Z3049 u124 124),(R (R Z7402 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3547,Z7598,(R u1 Z92 1)⟩,⟨Z993,(R (R Z4700 u60 60) u124 124),Z993,Z993⟩,⟨Z1723,Z5454,Z1723,Z1723⟩,⟨(R u45 Z2393 45),Z6751,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z343,Z3760,Z343,Z343⟩,⟨Z1161,Z5037,Z1161,Z1161⟩,⟨Z1861,Z5602,Z1861,Z1861⟩,⟨(R u113 Z2551 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z542,Z4136,Z542,Z542⟩,⟨Z1380,(R (R Z5154 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2144,(R (R Z5771 u60 60) u124 124),Z2144,Z2144⟩,⟨(R u120 Z2817 120),Z7154,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z714,(R (R Z4412 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1489 93),Z5316,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2251,(R (R Z6173 u16 16) u80 80),Z2251,Z2251⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R (R Z7422 u16 16) u80 80) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z7735,(R u65 Z130 65)⟩,⟨Z1009,(R Z4928 u102 102),Z1009,Z1009⟩,⟨Z1774,(R Z5479 u102 102),Z1774,Z1774⟩,⟨(R Z2457 u16 16),Z6797,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3821,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u24 Z1206 24),Z5068,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1936,(R (R Z5644 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u49 Z2588 49),Z6983,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z562,Z4211,Z562,Z562⟩,⟨Z1406,Z5193,Z1406,Z1406⟩,⟨Z2176,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z7205,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4470,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1509 29),Z5357,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2281,(R (R Z6326 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3337,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,(R (R Z7457 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4523 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2291 u124 124),(R (R Z6342 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z161,Z3639,Z7748,Z161⟩,⟨Z1024,(R (R Z4934 u60 60) u124 124),Z1024,Z1024⟩,⟨(R Z1812 u103 103),Z5492,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2466,Z6812,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5079 u102 102),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1946,(R (R Z5660 u60 60) u124 124),Z1946,Z1946⟩,⟨(R u113 Z2605 113),Z7001,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z568,(R Z4224 u103 103),Z568,Z568⟩,⟨Z1411,Z5203,Z1411,Z1411⟩,⟨Z2182,(R (R Z5854 u60 60) u124 124),Z2182,Z2182⟩,⟨(R Z2942 u125 125),Z7239,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,(R (R Z7477 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z926,(R Z4596 u102 102),Z926,Z926⟩,⟨(R u93 Z1581 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2318 109),Z6510,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z218,Z3682,Z218,Z218⟩,⟨(R u93 Z1077 93),Z4967,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1829,Z5532,Z1829,Z1829⟩,⟨(R u113 Z2507 113),Z6885,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z492,Z3889,Z492,Z492⟩,⟨Z1327,Z5103,Z1327,Z1327⟩,⟨Z2001,(R (R Z5705 u60 60) u124 124),Z2001,Z2001⟩,⟨(R u120 Z2666 120),(R (R Z7069 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z599,Z4316,Z599,Z599⟩,⟨Z1441,(R Z5238 u102 102),Z1441,Z1441⟩,⟨Z2211,Z6038,Z2211,Z2211⟩,⟨Z2997,(R (R Z7298 u16 16) u80 80),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,Z7515,(R u65 Z64 65)⟩,⟨Z979,Z4655,Z979,Z979⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5436,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2339 45),Z6721,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3729,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1140,(R Z5003 u102 102),Z1140,Z1140⟩,⟨Z1850,(R Z5564 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2524 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z511,Z4104,Z511,Z511⟩,⟨Z1356,(R (R Z5135 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2083,Z5736,Z2083,Z2083⟩,⟨(R u120 Z2764 120),Z7129,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4360 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1471 29),(R Z5279 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2237,(R (R Z6110 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3169,(R (R Z7408 u16 16) u80 80),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R Z7617 u128 128),(R u1 Z103 1)⟩,⟨Z998,Z4906,Z998,Z998⟩,⟨Z1736,Z5459,Z1736,Z1736⟩,⟨(R u109 Z2412 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3765,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1191,Z5045,Z1191,Z1191⟩,⟨Z1867,(R Z5618 u102 102),Z1867,Z1867⟩,⟨(R u113 Z2556 113),Z6950,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z548,Z4162,Z548,Z548⟩,⟨Z1385,(R Z5160 u102 102),Z1385,Z1385⟩,⟨Z2157,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z2157,Z2157⟩,⟨(R u120 Z2867 120),(R (R Z7189 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z721 u80 80),Z4431,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2265 u60 60),(R (R Z6294 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R (R Z3288 u56 56) u63 63),(R (R Z7438 u16 16) u80 80),(R (R Z3288 u56 56) u63 63),(R (R Z3288 u56 56) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,(R (R Z7461 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4543 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5383 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2297 45),Z6350,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z177,Z3645,(R Z7775 u128 128),Z177⟩,⟨Z1031,(R (R Z4949 u60 60) u124 124),Z1031,Z1031⟩,⟨(R Z1817 u103 103),(R (R Z5506 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6838 u128 128),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z455,Z3857,Z455,Z455⟩,⟨(R u29 Z1255 29),(R (R Z5085 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1950,(R Z5674 u102 102),Z1950,Z1950⟩,⟨(R u113 Z2615 113),(R Z7008 u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z575,(R (R Z4242 u60 60) u124 124),Z575,Z575⟩,⟨Z1415,Z5211,Z1415,Z1415⟩,⟨Z2186,Z5935,Z2186,Z2186⟩,⟨(R Z2970 u60 60),Z7248,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3454,(R (R Z7484 u16 16) u80 80),Z35⟩,⟨Z932,(R (R (R Z4611 u60 60) u102 102) u124 124),Z932,Z932⟩,⟨(R u93 Z1591 93),Z5420,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2326 109),Z6546,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,(R (R Z4976 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1833,Z5536,Z1833,Z1833⟩,⟨(R u113 Z2511 113),Z6890,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z498,Z4058,Z498,Z498⟩,⟨Z1335,Z5109,Z1335,Z1335⟩,⟨Z2031,(R (R Z5717 u102 102) u103 103),Z2031,Z2031⟩,⟨(R u49 Z2682 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z606,Z4326,Z606,Z606⟩,⟨Z1447,Z5245,Z1447,Z1447⟩,⟨Z2217,Z6058,Z2217,Z2217⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7305 u16 16) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z7547,(R u65 Z68 65)⟩,⟨Z985,Z4667,Z985,Z985⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5441,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2361 109),Z6728,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3737,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R Z1145 u88 88),(R Z5022 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1854,(R (R Z5578 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u49 Z2528 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z522,Z4114,Z522,Z522⟩,⟨Z1360,(R Z5140 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2115 109),Z5745,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2775 120),Z7138,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4378,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2241,Z6130,Z2241,Z2241⟩,⟨Z3183,(R (R Z7413 u16 16) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R Z7711 u128 128),(R u65 Z117 65)⟩,⟨(R u24 Z1002 24),(R Z4913 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1759 u102 102),(R Z5465 u103 103),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2435,(R (R Z6786 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z357 8),Z3795,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1196 u88 88),Z5058,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1871,(R Z5625 u103 103),Z1871,Z1871⟩,⟨Z2575,(R Z6958 u128 128),Z2575,Z2575⟩⟩,⟨⟨Z555,(R (R Z4179 u60 60) u124 124),Z555,Z555⟩,⟨Z1391,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1391,Z1391⟩,⟨Z2164,(R Z5800 u102 102),Z2164,Z2164⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7194 u16 16) u80 80),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4447,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1502 29),Z5334,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2269,(R (R Z6313 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3318,(R (R (R Z7443 u16 16) u80 80) u128 128),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R (R Z7466 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z906,(R Z4559 u103 103),Z906,Z906⟩,⟨Z1553,(R Z5391 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2302 45),Z6378,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z187,Z3656,Z7797,Z187⟩,⟨(R Z1038 u88 88),Z4954,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1821,Z5515,Z1821,Z1821⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z475,Z3873,Z475,Z475⟩,⟨(R u93 Z1292 93),Z5091,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1989,(R Z5681 u103 103),Z1989,Z1989⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7021 u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z585,Z4254,Z585,Z585⟩,⟨Z1421,Z5217,Z1421,Z1421⟩,⟨Z2191,Z5986,Z2191,Z2191⟩,⟨Z2989,Z7258,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u1 Z40 1)⟩,⟨Z941,(R Z4624 u103 103),Z941,Z941⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5425,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2331 45),Z6582,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3715,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u24 Z1107 24),(R (R Z4988 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1837,(R (R Z5548 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2515 113),Z6895,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z502,Z4074,Z502,Z502⟩,⟨Z1347,Z5116,Z1347,Z1347⟩,⟨(R u8 Z2037 8),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2720 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4334 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1456,(R (R Z5255 u60 60) u124 124),Z1456,Z1456⟩,⟨Z2223,Z6074,Z2223,Z2223⟩,⟨(R u127 Z3042 127),(R (R Z7398 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,Z7582,(R u1 Z89 1)⟩,⟨(R u24 Z990 24),Z4687,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5447,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2383 45),Z6741,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z316,Z3756,Z316,Z316⟩,⟨(R u24 Z1154 24),(R Z5030 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1858,(R (R Z5595 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z536,Z4130,Z536,Z536⟩,⟨Z1370,(R (R Z5145 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2133,(R Z5763 u103 103),Z2133,Z2133⟩,⟨(R (R Z2809 u56 56) u63 63),Z7146,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4392 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2246,Z6146,Z2246,Z2246⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7417 u16 16) u80 80),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R Z7722 u128 128),(R u65 Z127 65)⟩,⟨(R u24 Z1006 24),Z4919,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1763 u102 102),(R Z5475 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2449,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2449,Z2449⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3811,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u24 Z1202 24),(R Z5064 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5635 u60 60) u124 124),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u49 Z2579 49),Z6966,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z559,Z4198,Z559,Z559⟩,⟨Z1401,(R (R Z5180 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2171,(R (R (R Z5814 u60 60) u102 102) u124 124),Z2171,Z2171⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z7199 u16 16) u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z767,(R (R Z4459 u60 60) u124 124),Z767,Z767⟩,⟨(R u29 Z1506 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2275,(R (R Z6321 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3328,(R (R Z7447 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3428,(R (R Z7472 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z922,Z4582,Z922,Z922⟩,⟨(R u29 Z1564 29),Z5398,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2313 109),Z6418,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z191,Z3675,(R Z7826 u128 128),Z191⟩,⟨Z1042,Z4959,Z1042,Z1042⟩,⟨Z1825,Z5526,Z1825,Z1825⟩,⟨(R u49 Z2497 49),Z6856,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z486,Z3877,Z486,Z486⟩,⟨Z1316,Z5095,Z1316,Z1316⟩,⟨Z1996,(R (R Z5690 u60 60) u124 124),Z1996,Z1996⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7052 u128 128),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4302 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,Z5229,Z1430,Z1430⟩,⟨Z2204,Z6006,Z2204,Z2204⟩,⟨(R Z2993 u124 124),(R (R Z7293 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,Z7495,(R u1 Z44 1)⟩,⟨Z960,(R (R (R Z4639 u60 60) u103 103) u124 124),Z960,Z960⟩,⟨(R (R Z1653 u80 80) u88 88),Z5431,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2335 45),(R Z6651 u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z290,Z3721,Z290,Z290⟩,⟨Z1120,Z4995,Z1120,Z1120⟩,⟨Z1846,(R Z5557 u102 102),Z1846,Z1846⟩,⟨(R u113 Z2520 113),(R Z6900 u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z507,(R Z4092 u103 103),Z507,Z507⟩,⟨Z1351,Z5127,Z1351,Z1351⟩,⟨(R u8 Z2045 8),(R Z5727 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2755 u56 56),Z7104,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z617 u80 80),Z4343,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1464 u124 124),(R Z5269 u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2232,Z6086,Z2232,Z2232⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7403 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,Z7599,(R u1 Z99 1)⟩,⟨(R u24 Z994 24),Z4703,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1729,(R Z5455 u102 102),Z1729,Z1729⟩,⟨(R u45 Z2395 45),Z6753,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3761,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1167,(R (R Z5039 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1862,Z5603,Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z544,Z4138,Z544,Z544⟩,⟨Z1381,Z5155,Z1381,Z1381⟩,⟨Z2150,(R (R Z5776 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7160,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z715,Z4416,Z715,Z715⟩,⟨(R u93 Z1490 93),Z5317,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2253,Z6182,Z2253,Z2253⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7434 u16 16) u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R Z7740 u128 128),Z141⟩,⟨Z1017,(R Z4929 u103 103),Z1017,Z1017⟩,⟨Z1786,(R Z5482 u103 103),Z1786,Z1786⟩,⟨(R Z2458 u16 16),Z6800,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3823,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5070 u60 60) u124 124),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1937,(R (R Z5650 u60 60) u124 124),Z1937,Z1937⟩,⟨(R u49 Z2591 49),Z6992,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z563,(R Z4219 u102 102),Z563,Z563⟩,⟨Z1407,Z5194,Z1407,Z1407⟩,⟨Z2177,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2177,Z2177⟩,⟨(R u113 Z2927 113),Z7208,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4502 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1510 29),Z5358,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2283,(R (R Z6330 u16 16) u80 80),Z2283,Z2283⟩,⟨Z3339,(R (R Z7453 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,(R (R Z7458 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4527,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5373 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2292 u124 124),(R (R Z6343 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z165,Z3641,(R Z7753 u128 128),Z165⟩,⟨Z1025,Z4935,Z1025,Z1025⟩,⟨(R Z1813 u103 103),Z5494,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2472,Z6815,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z441 65),Z3850,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5081,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1947,Z5661,Z1947,Z1947⟩,⟨(R u113 Z2612 113),Z7002,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z569,Z4227,Z569,Z569⟩,⟨Z1412,(R (R Z5205 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2183,(R (R Z5860 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2946,Z7241,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3439,(R (R (R Z7478 u16 16) u80 80) u128 128),(R u65 Z31 65)⟩,⟨Z927,(R Z4599 u102 102),Z927,Z927⟩,⟨(R u93 Z1582 93),Z5410,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2319 109),Z6534,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R Z4971 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R Z5533 u102 102),Z1830,Z1830⟩,⟨(R u113 Z2508 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z495,Z3890,Z495,Z495⟩,⟨Z1328,Z5104,Z1328,Z1328⟩,⟨Z2002,(R Z5708 u102 102),Z2002,Z2002⟩,⟨(R u120 Z2667 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z600,Z4318,Z600,Z600⟩,⟨Z1442,(R Z5239 u103 103),Z1442,Z1442⟩,⟨Z2212,(R (R Z6042 u16 16) u80 80),Z2212,Z2212⟩,⟨(R Z2998 u124 124),(R (R Z7299 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,Z7516,(R u65 Z65 65)⟩,⟨Z980,(R (R Z4662 u60 60) u124 124),Z980,Z980⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5437,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2356 109),Z6722,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z298 u102 102),Z3730,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1142 u88 88),(R (R Z5009 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1851,(R (R Z5569 u60 60) u124 124),Z1851,Z1851⟩,⟨(R u49 Z2525 49),Z6922,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z512,(R (R Z4110 u60 60) u124 124),Z512,Z512⟩,⟨Z1357,Z5136,Z1357,Z1357⟩,⟨(R u45 Z2084 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2769,Z7130,Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4363,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1472 29),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2238,(R (R Z6111 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3171,(R (R Z7409 u16 16) u80 80),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3581,(R Z7622 u128 128),(R u1 Z104 1)⟩,⟨Z999,Z4907,Z999,Z999⟩,⟨Z1737,(R (R Z5461 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z6783 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z352 u103 103),Z3767,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1192,(R (R Z5048 u60 60) u124 124),Z1192,Z1192⟩,⟨Z1868,(R Z5619 u102 102),Z1868,Z1868⟩,⟨(R u113 Z2557 113),Z6952,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z550,Z4163,Z550,Z550⟩,⟨Z1386,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1386,Z1386⟩,⟨Z2158,(R (R Z5794 u102 102) u103 103),Z2158,Z2158⟩,⟨(R u120 Z2869 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z722,(R Z4435 u102 102),Z722,Z722⟩,⟨(R (R u93 Z1499 93) u125 125),Z5325,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2266 u60 60),(R (R Z6309 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R (R Z3289 u56 56) u60 60) u63 63),(R (R Z7439 u16 16) u80 80),(R (R (R Z3289 u56 56) u60 60) u63 63),(R (R (R Z3289 u56 56) u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R (R Z7462 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z883,(R (R Z4544 u60 60) u124 124),Z883,Z883⟩,⟨(R u93 Z1535 93),(R Z5385 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2298 45),Z6358,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z181,Z3649,Z7776,Z181⟩,⟨Z1035,Z4950,Z1035,Z1035⟩,⟨Z1818,Z5510,Z1818,Z1818⟩,⟨(R (R Z2485 u80 80) u128 128),Z6839,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨(R u93 Z1281 93),Z5086,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1983,(R Z5675 u102 102),Z1983,Z1983⟩,⟨(R u113 Z2616 113),Z7011,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z579,(R (R Z4243 u60 60) u124 124),Z579,Z579⟩,⟨Z1416,(R Z5213 u102 102),Z1416,Z1416⟩,⟨Z2187,Z5954,Z2187,Z2187⟩,⟨Z2978,Z7249,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u1 Z37 1)⟩,⟨Z933,(R (R (R Z4612 u60 60) u102 102) u124 124),Z933,Z933⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5422 u102 102),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6550,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z4977,Z1095,Z1095⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨(R u113 Z2512 113),Z6891,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z499,Z4062,Z499,Z499⟩,⟨Z1341,Z5110,Z1341,Z1341⟩,⟨Z2032,(R Z5718 u102 102),Z2032,Z2032⟩,⟨(R u113 Z2708 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z607,Z4327,Z607,Z607⟩,⟨Z1450,Z5247,Z1450,Z1450⟩,⟨Z2219,Z6062,Z2219,Z2219⟩,⟨(R Z3025 u63 63),(R (R (R Z7306 u16 16) u80 80) u128 128),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,Z7548,(R u65 Z69 65)⟩,⟨Z986,(R (R Z4682 u60 60) u124 124),Z986,Z986⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5443,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2362 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3738,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1146,(R Z5023 u102 102),Z1146,Z1146⟩,⟨Z1855,(R (R Z5584 u60 60) u124 124),Z1855,Z1855⟩,⟨(R u49 Z2529 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z528,Z4115,Z528,Z528⟩,⟨Z1362,Z5141,Z1362,Z1362⟩,⟨(R u109 Z2116 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2778,Z7139,Z2778,Z2778⟩⟩,⟨⟨Z671,Z4384,Z671,Z671⟩,⟨(R u29 Z1477 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7414 u16 16) u80 80),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,Z7713,(R u65 Z118 65)⟩,⟨Z1003,Z4915,Z1003,Z1003⟩,⟨(R Z1760 u102 102),(R (R Z5470 u60 60) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2440,(R (R Z6787 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3797,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1197 u88 88),Z5059,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5626 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2576 49),Z6961,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z556,(R (R Z4180 u60 60) u124 124),Z556,Z556⟩,⟨Z1394,Z5173,Z1394,Z1394⟩,⟨Z2165,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2165,Z2165⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z7195 u16 16) u80 80),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4451,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1503 29),Z5335,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2270,(R (R Z6314 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3319,(R (R Z7444 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u65 Z23 65)⟩,⟨Z907,Z4567,Z907,Z907⟩,⟨(R u29 Z1554 29),(R Z5392 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2303 45),Z6382,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3671,(R Z7802 u128 128),(R Z188 u72 72)⟩,⟨Z1039,Z4955,Z1039,Z1039⟩,⟨Z1822,Z5516,Z1822,Z1822⟩,⟨(R u49 Z2493 49),Z6848,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨(R u93 Z1293 93),Z5092,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1990,(R Z5682 u103 103),Z1990,Z1990⟩,⟨(R (R Z2650 u56 56) u60 60),Z7024,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4256,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1424,(R (R Z5219 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2197,Z5990,Z2197,Z2197⟩,⟨Z2990,Z7259,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,Z7490,(R u1 Z41 1)⟩,⟨Z957,(R Z4627 u103 103),Z957,Z957⟩,⟨Z1606,Z5426,Z1606,Z1606⟩,⟨(R u45 Z2332 45),Z6586,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3716,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u24 Z1108 24),Z4989,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1838,(R (R Z5551 u102 102) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2517 113),Z6896,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z503,Z4078,Z503,Z503⟩,⟨Z1348,(R Z5118 u102 102),Z1348,Z1348⟩,⟨(R u8 Z2039 8),(R Z5723 u102 102),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2731 u125 125),(R (R Z7080 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4336 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1461 u124 124),(R Z5260 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2224,Z6078,Z2224,Z2224⟩,⟨(R u127 Z3043 127),(R (R Z7400 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R Z7587 u128 128),(R u1 Z90 1)⟩,⟨Z991,(R (R Z4698 u60 60) u124 124),Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5449,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2384 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z320,Z3758,Z320,Z320⟩,⟨(R u24 Z1155 24),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1859,(R Z5599 u102 102),Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z539,Z4131,Z539,Z539⟩,⟨Z1374,Z5146,Z1374,Z1374⟩,⟨Z2136,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2136,Z2136⟩,⟨(R Z2810 u56 56),Z7149,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4410 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2247,Z6150,Z2247,Z2247⟩,⟨(R Z3209 u125 125),(R (R Z7419 u16 16) u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,Z7733,(R u65 Z128 65)⟩,⟨(R u24 Z1007 24),Z4922,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1765,(R Z5476 u102 102),Z1765,Z1765⟩,⟨Z2452,Z6793,Z2452,Z2452⟩⟩,⟨⟨(R u8 Z366 8),Z3813,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u24 Z1203 24),(R Z5065 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1925,Z5636,Z1925,Z1925⟩,⟨(R u49 Z2586 49),(R Z6970 u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z560,Z4200,Z560,Z560⟩,⟨Z1402,(R (R Z5184 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2174,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2174,Z2174⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z7200 u16 16) u80 80),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z768,(R (R Z4460 u60 60) u124 124),Z768,Z768⟩,⟨(R u29 Z1507 29),Z5353,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2277,(R (R Z6322 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3333,(R (R Z7450 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3430,(R (R (R Z7473 u16 16) u80 80) u128 128),(R u65 Z27 65)⟩,⟨Z923,(R (R Z4591 u102 102) u103 103),Z923,Z923⟩,⟨(R u29 Z1565 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2314 109),Z6426,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3677,(R Z7829 u128 128),(R Z192 u72 72)⟩,⟨(R u29 Z1044 29),Z4960,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,Z5527,Z1826,Z1826⟩,⟨(R u49 Z2502 49),Z6857,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z488,Z3878,Z488,Z488⟩,⟨Z1321,Z5096,Z1321,Z1321⟩,⟨Z1998,Z5693,Z1998,Z1998⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7053 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z593,(R (R Z4303 u60 60) u124 124),Z593,Z593⟩,⟨(R Z1437 u60 60),Z5230,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2207,Z6010,Z2207,Z2207⟩,⟨(R Z2994 u124 124),(R (R Z7294 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,Z7498,(R u1 Z45 1)⟩,⟨Z967,(R (R (R Z4640 u60 60) u103 103) u124 124),Z967,Z967⟩,⟨(R (R Z1654 u88 88) u128 128),Z5432,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2336 45),Z6654,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3724,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1128,Z4997,Z1128,Z1128⟩,⟨Z1847,(R Z5560 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2521 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z508,Z4094,Z508,Z508⟩,⟨Z1353,(R Z5129 u102 102),Z1353,Z1353⟩,⟨(R u8 Z2048 8),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2756 u56 56),Z7120,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z618,Z4351,Z618,Z618⟩,⟨(R Z1465 u124 124),Z5271,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2233,Z6094,Z2233,Z2233⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7404 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,Z7612,(R u1 Z100 1)⟩,⟨(R u24 Z995 24),(R (R Z4722 u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1733,(R Z5456 u103 103),Z1733,Z1733⟩,⟨(R u45 Z2397 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3762,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1186,Z5040,Z1186,Z1186⟩,⟨Z1863,(R (R Z5605 u60 60) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2553 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z545,Z4147,Z545,Z545⟩,⟨Z1382,(R (R Z5157 u102 102) u103 103),Z1382,Z1382⟩,⟨Z2151,(R (R Z5780 u60 60) u124 124),Z2151,Z2151⟩,⟨(R u120 Z2820 120),(R Z7171 u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z718 u80 80),Z4422,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5318 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2255,Z6194,Z2255,Z2255⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7435 u16 16) u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3620,Z7741,(R u8 Z158 8)⟩,⟨Z1018,Z4930,Z1018,Z1018⟩,⟨Z1788,(R Z5483 u103 103),Z1788,Z1788⟩,⟨(R Z2459 u16 16),Z6803,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u1 Z408 1),Z3824,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5071,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1940,(R Z5654 u102 102),Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z6994,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z564,(R Z4220 u102 102),Z564,Z564⟩,⟨Z1408,Z5197,Z1408,Z1408⟩,⟨Z2178,(R (R Z5840 u60 60) u124 124),Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z7209,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4503 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2286,(R (R Z6334 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3341,(R (R Z7454 u16 16) u80 80),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3366,(R (R Z7459 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z5376,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2293 u124 124),(R (R (R Z6346 u16 16) u80 80) u128 128),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z175,Z3642,Z7769,Z175⟩,⟨Z1029,(R Z4943 u102 102),Z1029,Z1029⟩,⟨(R Z1814 u103 103),(R (R Z5496 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2482 u128 128),(R Z6817 u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5082,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z1948,(R (R Z5669 u60 60) u124 124),Z1948,Z1948⟩,⟨(R u113 Z2613 113),Z7004,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z573,Z4231,Z573,Z573⟩,⟨Z1413,Z5208,Z1413,Z1413⟩,⟨Z2184,(R (R Z5866 u60 60) u124 124),Z2184,Z2184⟩,⟨Z2952,Z7242,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R (R Z7481 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z930,(R Z4603 u102 102),Z930,Z930⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5415 u60 60) u124 124),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2321 109),Z6538,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3684,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z4972,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,(R Z5534 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2509 113),Z6887,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z496,Z4050,Z496,Z496⟩,⟨Z1330,(R Z5106 u102 102),Z1330,Z1330⟩,⟨Z2003,(R Z5709 u103 103),Z2003,Z2003⟩,⟨(R u120 Z2673 120),(R (R Z7072 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z601,Z4319,Z601,Z601⟩,⟨Z1444,Z5242,Z1444,Z1444⟩,⟨Z2213,Z6046,Z2213,Z2213⟩,⟨Z2999,(R (R Z7300 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,Z7533,(R u65 Z66 65)⟩,⟨Z983,(R (R Z4663 u60 60) u124 124),Z983,Z983⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5438,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2358 109),Z6724,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3733,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1143 u88 88),(R (R Z5018 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1852,Z5572,Z1852,Z1852⟩,⟨(R u49 Z2526 49),(R Z6931 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z518,(R (R Z4111 u60 60) u124 124),Z518,Z518⟩,⟨Z1358,Z5138,Z1358,Z1358⟩,⟨(R u45 Z2090 45),Z5741,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2771 120),Z7131,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4374,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5283 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2239,Z6114,Z2239,Z2239⟩,⟨Z3181,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,Z7690,(R u65 Z115 65)⟩,⟨(R u24 Z1000 24),Z4908,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1752,Z5462,Z1752,Z1752⟩,⟨(R u109 Z2421 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z354 8),Z3793,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1193,Z5049,Z1193,Z1193⟩,⟨Z1869,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2558 113),Z6954,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z551,Z4167,Z551,Z551⟩,⟨Z1388,(R Z5163 u102 102),Z1388,Z1388⟩,⟨Z2159,(R Z5796 u102 102),Z2159,Z2159⟩,⟨(R u120 Z2872 120),(R (R Z7192 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z724,(R Z4439 u103 103),Z724,Z724⟩,⟨Z1500,Z5329,Z1500,Z1500⟩,⟨(R Z2267 u60 60),(R (R Z6310 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3290 u56 56) u60 60),(R (R Z7441 u16 16) u80 80),(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3410,(R (R Z7464 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z894,Z4547,Z894,Z894⟩,⟨(R u93 Z1536 93),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2299 45),Z6362,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z182,Z3651,Z7779,Z182⟩,⟨(R Z1036 u88 88),Z4952,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1819,(R Z5512 u102 102),Z1819,Z1819⟩,⟨(R (R Z2486 u80 80) u128 128),Z6840,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z471,Z3866,Z471,Z471⟩,⟨(R u93 Z1286 93),Z5088,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1984,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1984,Z1984⟩,⟨(R u113 Z2617 113),Z7017,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z580,(R (R Z4244 u60 60) u124 124),Z580,Z580⟩,⟨Z1418,(R Z5214 u103 103),Z1418,Z1418⟩,⟨Z2188,Z5962,Z2188,Z2188⟩,⟨Z2979,Z7251,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R (R Z7486 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z934,(R Z4615 u102 102),Z934,Z934⟩,⟨(R u93 Z1593 93),(R Z5423 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2329,(R Z6567 u128 128),Z2329,Z2329⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨(R u24 Z1096 24),Z4980,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1835,(R (R Z5539 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2513 113),Z6892,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z500,Z4068,Z500,Z500⟩,⟨Z1343,(R (R Z5112 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u8 Z2034 8),(R Z5719 u102 102),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2713 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z611,Z4329,Z611,Z611⟩,⟨Z1451,(R Z5249 u102 102),Z1451,Z1451⟩,⟨Z2220,Z6066,Z2220,Z2220⟩,⟨(R u127 Z3037 127),Z7363,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,(R Z7551 u128 128),(R u65 Z70 65)⟩,⟨Z988,(R (R Z4683 u60 60) u124 124),Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5445 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2365 109),Z6738,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u8 Z309 8),Z3739,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1147 u88 88),(R (R (R Z5026 u60 60) u102 102) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1856,(R Z5589 u102 102),Z1856,Z1856⟩,⟨(R u49 Z2530 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z531,Z4124,Z531,Z531⟩,⟨Z1368,Z5142,Z1368,Z1368⟩,⟨(R u109 Z2121 109),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2785 u102 102),Z7142,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4388 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1483 29),Z5298,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2243,Z6138,Z2243,Z2243⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7415 u16 16) u80 80),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,Z7714,(R u65 Z125 65)⟩,⟨Z1004,Z4916,Z1004,Z1004⟩,⟨(R Z1761 u102 102),(R (R Z5473 u102 102) u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2441,(R (R Z6790 u16 16) u80 80),Z2441,Z2441⟩⟩,⟨⟨(R u8 Z360 8),Z3799,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1198 u88 88),Z5060,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z1886 45),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2577 49),Z6962,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z557,Z4194,Z557,Z557⟩,⟨Z1395,(R (R Z5175 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2166,(R Z5805 u102 102),Z2166,Z2166⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7196 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4452,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5337 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2272,(R (R Z6315 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3320,(R (R Z7445 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,(R (R Z7468 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z908,(R (R Z4579 u60 60) u124 124),Z908,Z908⟩,⟨(R u29 Z1555 29),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2306 45),Z6410,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3672,(R Z7822 u128 128),(R Z189 u72 72)⟩,⟨(R Z1040 u88 88),(R Z4957 u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1823,(R (R Z5518 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u49 Z2494 49),Z6849,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,⟨Z1304,(R Z5093 u102 102),Z1304,Z1304⟩,⟨Z1994,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1994,Z1994⟩,⟨(R Z2651 u56 56),(R Z7030 u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z588 u16 16),Z4260,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1425,Z5220,Z1425,Z1425⟩,⟨Z2198,Z5994,Z2198,Z2198⟩,⟨Z2991,Z7266,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,Z7492,(R u1 Z42 1)⟩,⟨Z958,(R Z4631 u103 103),Z958,Z958⟩,⟨(R u24 Z1624 24),(R (R Z5428 u60 60) u124 124),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u45 Z2333 45),Z6614,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z267,Z3718,Z267,Z267⟩,⟨(R u24 Z1111 24),Z4991,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1840,(R Z5552 u102 102),Z1840,Z1840⟩,⟨(R u113 Z2518 113),Z6897,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z504,(R Z4088 u102 102),Z504,Z504⟩,⟨Z1349,Z5122,Z1349,Z1349⟩,⟨Z2041,(R Z5725 u103 103),Z2041,Z2041⟩,⟨Z2734,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z615,(R Z4338 u103 103),Z615,Z615⟩,⟨(R Z1462 u124 124),Z5263,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2225,Z6081,Z2225,Z2225⟩,⟨(R u127 Z3044 127),(R (R Z7401 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,Z7590,(R u1 Z91 1)⟩,⟨Z992,(R (R Z4699 u60 60) u124 124),Z992,Z992⟩,⟨Z1712,(R (R Z5451 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u45 Z2386 45),Z6750,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z340,Z3759,Z340,Z340⟩,⟨(R u24 Z1158 24),(R Z5034 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1860,(R Z5600 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2550 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z541,Z4132,Z541,Z541⟩,⟨Z1377,(R Z5149 u103 103),Z1377,Z1377⟩,⟨Z2138,Z5768,Z2138,Z2138⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7152,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z696,(R (R Z4411 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1487 93),Z5313,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2249,Z6154,Z2249,Z2249⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7421 u16 16) u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,Z7734,(R u65 Z129 65)⟩,⟨(R u24 Z1008 24),Z4923,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1770,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1770,Z1770⟩,⟨Z2456,Z6795,Z2456,Z2456⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3816,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5066,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1931,(R (R Z5640 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u49 Z2587 49),Z6982,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z561,Z4203,Z561,Z561⟩,⟨Z1404,(R (R Z5190 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2175,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2175,Z2175⟩,⟨Z2893,(R (R (R Z7201 u16 16) u80 80) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R Z771 u80 80),Z4463,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5355 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2279,(R (R Z6323 u16 16) u80 80),Z2279,Z2279⟩,⟨Z3335,(R (R Z7451 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R (R Z7475 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z924,(R (R Z4592 u102 102) u103 103),Z924,Z924⟩,⟨(R u29 Z1567 29),Z5403,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2315 109),Z6430,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3679,(R Z7832 u128 128),(R Z193 u72 72)⟩,⟨(R u93 Z1070 93),(R (R Z4963 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1827,(R (R Z5529 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2505 49),Z6863,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z489,Z3879,Z489,Z489⟩,⟨Z1322,(R (R Z5099 u60 60) u124 124),Z1322,Z1322⟩,⟨Z1999,(R (R Z5695 u60 60) u124 124),Z1999,Z1999⟩,⟨(R u120 Z2660 120),Z7065,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z594,(R (R Z4304 u60 60) u124 124),Z594,Z594⟩,⟨(R Z1439 u60 60),(R (R Z5232 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2209,Z6030,Z2209,Z2209⟩,⟨(R Z2995 u124 124),(R (R Z7296 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R Z7500 u128 128),(R u65 Z62 65)⟩,⟨Z969,(R Z4643 u103 103),Z969,Z969⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5434 u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2337 45),Z6674,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3725,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1138,(R (R Z4999 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1848,(R Z5561 u103 103),Z1848,Z1848⟩,⟨Z2522,Z6908,Z2522,Z2522⟩⟩,⟨⟨Z509,Z4095,Z509,Z509⟩,⟨Z1354,Z5131,Z1354,Z1354⟩,⟨(R u120 Z2073 120),(R Z5730 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2757 u56 56),Z7125,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4358 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,Z6102,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7405 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3569,Z7613,(R u1 Z101 1)⟩,⟨(R u24 Z996 24),(R (R Z4723 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1734,Z5457,Z1734,Z1734⟩,⟨(R u109 Z2409 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3763,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1187,Z5042,Z1187,Z1187⟩,⟨Z1864,Z5606,Z1864,Z1864⟩,⟨(R u113 Z2554 113),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,⟨Z1383,(R Z5158 u102 102),Z1383,Z1383⟩,⟨Z2152,(R (R Z5786 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7173 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4426,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),Z5321,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2257,Z6210,Z2257,Z2257⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7436 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3632,Z7742,(R u8 Z159 8)⟩,⟨Z1019,Z4931,Z1019,Z1019⟩,⟨Z1789,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1789,Z1789⟩,⟨(R Z2460 u16 16),(R Z6805 u128 128),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z429,Z3830,Z429,Z429⟩,⟨(R u24 Z1212 24),Z5073,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1943,(R Z5655 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6996,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z565,(R Z4222 u103 103),Z565,Z565⟩,⟨Z1409,Z5198,Z1409,Z1409⟩,⟨Z2179,(R (R Z5844 u60 60) u124 124),Z2179,Z2179⟩,⟨(R u113 Z2933 113),Z7218,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z776,Z4507,Z776,Z776⟩,⟨(R u93 Z1528 93),Z5363,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2289 u124 124),(R (R Z6337 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3351,(R (R Z7455 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32905 ok32905)
