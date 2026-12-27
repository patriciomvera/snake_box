import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s29645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 1062950674377408560) (lf 57349)) (node (lf 11745452171) (lf 1080950779503951900) (lf 11745452171) (lf 11745452171)) (node (lf 5302181903) (lf 1144037459110920270) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091597) (lf 891789696731316236) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1006739467) (lf 548892) (lf 9445624786226239815748) (lf 1006739467)) (node (lf 134702322458773) (lf 95668115193886) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 1071941932995690510) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329415221) (lf 9076689875064563744782) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10134659219) (lf 963877535526600768) (lf 10134659219) (lf 10134659219)) (node (lf 12953559221) (lf 123156845821996) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 137999849750566) (lf 16980353229) (lf 16980353229)) (node (lf 70927023841345) (lf 9003074038853966594068) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8191210140077751713934) (lf 711647907975233552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 56630687899719) (lf 9371846809433940754486) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443547845) (lf 1044943975603830854) (lf 16443547845) (lf 16443547845)) (node (lf 3522871) (lf 8781397866791225835556) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3277185) (lf 1153030364848504880) (lf 1597579)) (node (lf 1062952877763625100) (lf 954863182198259740) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7583899665) (lf 137999849668635) (lf 7583899665) (lf 7583899665)) (node (lf 69826438324303) (lf 8560262104693537964044) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017453136398098442) (lf 954870333990141982) (lf 8560262136579375169606) (lf 81000834017453136398098442)) (node (lf 135802505339063) (lf 8265006123018195828766) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 1130531059751780372) (lf 1777753) (lf 1777753)) (node (lf 13798700558169410289718) (lf 7969669061156398088212) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 954862087049461892) (lf 1008918479804039244) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575599) (lf 105564793733166) (lf 12953575599) (lf 12953575599)) (node (lf 794713) (lf 101165472088112) (lf 794713) (lf 794713)) (node (lf 141304224686273) (lf 8707610882799672016918) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 6510092317) (lf 6420241635954756255760) (lf 6510092317) (lf 6510092317)) (node (lf 5973286983) (lf 9371846814931498893376) (lf 5973286983) (lf 5973286983)) (node (lf 16577798375) (lf 1153059507812696152) (lf 16577798375) (lf 16577798375)) (node (lf 3293511) (lf 7305793448880598712356) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 1080971122617221136) (lf 1153052355081388080) (lf 11074117765)) (node (lf 1071961176664227982) (lf 1080976068271767580) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610181) (lf 1130512367516958732) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 6789077437138304417806) (lf 1974385) (lf 1974385))) (node (node (lf 43433863553039) (lf 954870334929666092) (lf 9445831952908610863174) (lf 43433863553039)) (node (lf 4362543157) (lf 8855401012569777553438) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687688) (lf 891797948437413910) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072827) (lf 9002758786880050085908) (lf 2072827) (lf 2072827))) (node (node (lf 118209782210711) (lf 1597518) (lf 118209782210711) (lf 118209782210711)) (node (lf 141300197728441) (lf 8855401021365870575662) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925349) (lf 138005084799024) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 7305793441184017317910) (lf 3195149) (lf 3195149))) (node (node (lf 10773348927598900822020) (lf 95667175669776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012101) (lf 918844280381472840) (lf 15638012101) (lf 15638012101)) (node (lf 1621357445551784008) (lf 1130537662861443182) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3277145) (lf 8781695104366632828964) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 109955995164700) (lf 9076770962947600744504) (lf 1630343)) (node (lf 7717969971) (lf 16107044892) (lf 7717969971) (lf 7717969971)) (node (lf 9003002018649834406036) (lf 738675560569667598) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 7969741115451901263886) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 783713206245908614) (lf 918833290969448500) (lf 9445831971600308535400) (lf 783713206245908614)) (node (lf 2056383) (lf 8855301941074556616748) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 137999715532836) (lf 2056395) (lf 2056395)) (node (lf 9445872513899808129212) (lf 8781532965983954173972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5973155861) (lf 15033172035) (lf 5973155861) (lf 5973155861)) (node (lf 1613893) (lf 9371846808334429126708) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 891820488761327684) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 8707908120375079010326) (lf 3326245) (lf 3326245))) (node (node (lf 100617059360903) (lf 963849490866487312) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886871749) (lf 13690847308) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 9002677717688710758412) (lf 1941613) (lf 1941613)) (node (lf 3309929) (lf 8560181054193896308774) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 972885277557686320) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 1080958476085461020) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231113) (lf 117661971955796) (lf 5302231113) (lf 5302231113)) (node (lf 130307497500845) (lf 7231952416195958210572) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624254603) (lf 138551552344092) (lf 9002983993249698086980) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 98966650126366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 1130485979774369812) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576181) (lf 9445705821332718682126) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 13087801408) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 98967723868206) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 891803996086911014) (lf 8523604055) (lf 8523604055)) (node (lf 70926889525313) (lf 9445831925420820168724) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6509813789) (lf 79170071920656) (lf 6509813789) (lf 6509813789)) (node (lf 98531217821732469624815622) (lf 1008906378532208694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1071965573368102982) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 972867685371478052) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 734173610343907344) (lf 1108004263508508720) (lf 1089541)) (node (lf 34637904994343) (lf 1135007169977434140) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716473472877395984) (lf 1130485979237498892) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 110620845065368920025317422) (lf 9076861010750892507148) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95117487743109) (lf 1080971123556745246) (lf 9445705852119044259910) (lf 95117487743109)) (node (lf 135801968418967) (lf 7896107270340352737310) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401673) (lf 1130538756333289492) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 6125057704176870785044) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 2080563219) (lf 13690830915) (lf 2080563219) (lf 2080563219)) (node (lf 12819292319) (lf 8855337970971087274030) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942040) (lf 108862053597232) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157564759124345024) (lf 882787994900496406) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 10625756967207314882576) (lf 7527046280379342618640) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 7047028805) (lf 12885540928) (lf 7047028805) (lf 7047028805)) (node (lf 16040911047) (lf 1099005862830047336) (lf 16040911047) (lf 16040911047)) (node (lf 3408207) (lf 7969885242734605287460) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221798021) (lf 1144003925214478352) (lf 8707746009480191049784) (lf 13221798021)) (node (lf 62125695688749) (lf 131948912164892) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632900) (lf 1130531059214909452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211049) (lf 6125057700878335901710) (lf 7584211049) (lf 7584211049))) (node (node (lf 81605370723245044590043142) (lf 11543273516) (lf 9003056061838852423768) (lf 81605370723245044590043142)) (node (lf 12953526455) (lf 9298239963929923944478) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 1130531059885998102) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 891794094777827348) (lf 2072701) (lf 2072701))) (node (node (lf 963870386419851410) (lf 1008922877850550356) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 140750441922748) (lf 9371954891426951331886) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925351) (lf 140754333728816) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 9076680872263355498518) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113556504708) (lf 864770298527350800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 1080973869248528456) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 1153059509691744372) (lf 15638241481) (lf 15638241481)) (node (lf 3473755) (lf 9076861023945032040484) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208417415) (lf 10939383836) (lf 9445777902016500924472) (lf 11208417415)) (node (lf 12282388627) (lf 17046683676) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1130494775464869902) (lf 1761367) (lf 1761367)) (node (lf 132507124990184) (lf 1098956382188994574) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 26939175854093) (lf 1080962877555081268) (lf 9076897092324469669996) (lf 26939175854093)) (node (lf 1400987) (lf 7896107278036934131756) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 891802896575283236) (lf 8389402717) (lf 8389402717)) (node (lf 115457138711704186634616894) (lf 7969885233938512265236) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302683) (lf 16107462768) (lf 1302683) (lf 1302683)) (node (lf 97926681115943859833552900) (lf 8265096207105371308084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 1044942872669356059) (lf 7315693637) (lf 7315693637)) (node (lf 3260711) (lf 8781713111068560949270) (lf 3260711) (lf 3260711))) (node (node (lf 1515687) (lf 117657408552976) (lf 1515687) (lf 1515687)) (node (lf 121509793800333) (lf 123158993305676) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 7305586270103599759372) (lf 68727060930605) (lf 68727060930605)) (node (lf 3285391) (lf 8560262118987189125158) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1098986069003108400) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 954858784151683100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510207049) (lf 131955757547606) (lf 6510207049) (lf 6510207049)) (node (lf 8855504637150434525356) (lf 8560172032700990390284) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7453250302387237781643) (lf 810737553727979550) (lf 9003056050843736145988) (lf 7453250302387237781643)) (node (lf 65424767508531) (lf 7527091324072197799966) (lf 65424767508531) (lf 65424767508531)) (node (lf 122609976533143) (lf 85222083657748) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980628) (lf 9076861011850404134926) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5704491029) (lf 13422362691) (lf 5704491029) (lf 5704491029)) (node (lf 8523358271) (lf 7896026214343152943150) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 1130531060959739942) (lf 15101321431) (lf 15101321431)) (node (lf 14167680482237615964224) (lf 6789140491931134230550) (lf 14167680482237615964224) (lf 14167680482237615964224))) (node (node (lf 4362330129) (lf 6420178585559972954128) (lf 4362330129) (lf 4362330129)) (node (lf 963880284776317062) (lf 117659958689846) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 1153059506604736582) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 1098968476816900132) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 864780748316999696) (lf 1099005860212703280) (lf 2483200005)) (node (lf 61026049777679) (lf 1080969471201902620) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 1130494775330652172) (lf 16309199059) (lf 16309199059)) (node (lf 132507192058031) (lf 6051198666989325418510) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918813498284261508) (lf 1134996726899245086) (lf 9076843028238220197958) (lf 918813498284261508)) (node (lf 9076653869361651925142) (lf 112160789856286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438565960) (lf 738675561106538518) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1144050111280365750) (lf 7969732111551181389844) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 5838921751) (lf 1135019269370642508) (lf 5838921751) (lf 5838921751)) (node (lf 17114325151) (lf 963865983540903982) (lf 17114325151) (lf 17114325151)) (node (lf 140752589668568) (lf 127553751547952) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195139) (lf 1107967979624464406) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 6715398548333900709904) (lf 1368227) (lf 1368227)) (node (lf 119310502125765) (lf 117660629778496) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 1153059508886437992) (lf 15503777959) (lf 15503777959)) (node (lf 3293521) (lf 9002902910864219226148) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4764852231) (lf 107213926793244) (lf 7969885253729721565240) (lf 4764852231)) (node (lf 35737416605713) (lf 1008922871206674460) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307530389) (lf 1130534357749841932) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194665) (lf 7305649321597894688782) (lf 7584194665) (lf 7584194665))) (node (node (lf 96216999387271) (lf 900815593925050414) (lf 9076861052532334362712) (lf 96216999387271)) (node (lf 1564861) (lf 7379481350381815316524) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 1130534358420930582) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672658288700) (lf 1098959680723877908) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 188437) (lf 14228676692) (lf 188437) (lf 188437)) (node (lf 565315) (lf 7379517383576880857140) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1130522266074546232) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 8707754997987748134934) (lf 3522845) (lf 3522845))) (node (node (lf 10847144912193109418018) (lf 105562780467216) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1053954476615417994) (lf 117661166649416) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 109412288176133265261412394) (lf 6789041407241773760524) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162467) (lf 1107976775717486630) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13490069639) (lf 116561319460892) (lf 9445831945212029468728) (lf 13490069639)) (node (lf 1482805) (lf 7084324430306089467934) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 882790748645785614) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 7305793436785970806798) (lf 7986913395) (lf 7986913395))) (node (node (lf 3288473615) (lf 1135006073083625524) (lf 3288473615) (lf 3288473615)) (node (lf 1548349) (lf 9371846803936382615596) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1130531060825522212) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 9076689878363098628116) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 85837127663780156267462668) (lf 1135039055815114819) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111747289221) (lf 131953475846196) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 1130533261996294212) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 9445831926520331796502) (lf 3408175) (lf 3408175))) (node (node (lf 15637880997) (lf 139647641436176) (lf 15637880997) (lf 15637880997)) (node (lf 990904631520952460) (lf 1080980466318344270) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091627) (lf 6789140486433576091660) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277173) (lf 9445777892120896274470) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1062958370958917680) (lf 1335431)) (node (lf 1062952877763674276) (lf 819754091852234780) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7583948817) (lf 139653010145376) (lf 7583948817) (lf 7583948817)) (node (lf 1957999) (lf 8560181039900245147660) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 918821190502998046) (lf 9445795923012080205892) (lf 42333143965709)) (node (lf 65424633159703) (lf 100066161770526) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 1130511268542185492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298262528114529304756) (lf 6124994653782087483412) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136283283) (lf 112155421147203) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243487) (lf 7379562416274619760686) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 1130534359494672422) (lf 14967038111) (lf 14967038111)) (node (lf 141304358904033) (lf 8560027923010472411158) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 532509) (lf 7526983229984559317008) (lf 532509) (lf 532509)) (node (lf 1646665) (lf 138550679928886) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1130533263338471512) (lf 7986798663) (lf 7986798663)) (node (lf 3342661) (lf 7305739405685070168100) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1220741) (lf 89619861979152) (lf 1099008059235991600) (lf 1220741)) (node (lf 855780147877691534) (lf 13422362652) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 1130504670935449612) (lf 16309182611) (lf 16309182611)) (node (lf 1080995317913796782) (lf 9445399576558056931342) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918828891648401540) (lf 900814494413422636) (lf 9076861042636729712710) (lf 918828891648401540)) (node (lf 1515577) (lf 1134993975838097438) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 85222217875478) (lf 123709622493385) (lf 123709622493385)) (node (lf 9372058511608756486326) (lf 9076536755975767752724) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171532435) (lf 116553870327875) (lf 118208171532435) (lf 118208171532435)) (node (lf 70922862534705) (lf 1135002771931119662) (lf 70922862534705) (lf 70922862534705)) (node (lf 876647) (lf 130849266073627) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 7969822184643240591382) (lf 3350935) (lf 3350935))) (node (node (lf 29140078338053) (lf 783705505234534416) (lf 29140078338053) (lf 29140078338053)) (node (lf 14564270279) (lf 131954281152576) (lf 14564270279) (lf 14564270279)) (node (lf 1621357445551800420) (lf 1130537662727225452) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359063) (lf 8707836070477622345764) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9666409167489918418951) (lf 105564055535644) (lf 9076689898154307928120) (lf 9666409167489918418951)) (node (lf 11216124826914795126800) (lf 1008923970718318620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 134704738771093) (lf 1153059502712422412) (lf 134704738771093) (lf 134704738771093)) (node (lf 8657969257) (lf 8781388847497343172622) (lf 8657969257) (lf 8657969257))) (node (node (lf 6420178585566483398790) (lf 107214061289518) (lf 9076861061328427384936) (lf 6420178585566483398790)) (node (lf 2056381) (lf 98967589650476) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1153059503383511062) (lf 1826971) (lf 1826971)) (node (lf 141304224653533) (lf 9445561709443177447444) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 729111) (lf 14362001475) (lf 729111) (lf 729111)) (node (lf 1614019) (lf 8265006135112823734324) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1130537659237564472) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 8707836062781040951318) (lf 3195173) (lf 3195173))) (node (node (lf 12282355879) (lf 8855337954478412857360) (lf 12282355879) (lf 12282355879)) (node (lf 5167947789) (lf 123158724870216) (lf 5167947789) (lf 5167947789)) (node (lf 16040943819) (lf 666609713886167052) (lf 16040943819) (lf 16040943819)) (node (lf 3178857) (lf 7969876236634862157862) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1646725) (lf 131952334995484) (lf 8707755023276515573828) (lf 1646725)) (node (lf 64324987297813) (lf 94568603549726) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 1044920335231418382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16309182643) (lf 9445615749340171108366) (lf 16309182643) (lf 16309182643))) (node (node (lf 401425) (lf 900827140743299136) (lf 401425) (lf 401425)) (node (lf 8389107765) (lf 1080958476085739564) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 1130537657895387172) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 8707908119275567382548) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 855771350710796430) (lf 16913031292) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412670170696942895236) (lf 105565330604086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 1130538759554515012) (lf 15638241445) (lf 15638241445)) (node (lf 3244337) (lf 7231871364596804927524) (lf 3244337) (lf 3244337))) (node (node (lf 3154485291) (lf 864777994168942620) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097415308) (lf 14362001486) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307900154029) (lf 9002749775282748817420) (lf 130307900154029) (lf 130307900154029)) (node (lf 3277175) (lf 882806686598234160) (lf 3277175) (lf 3277175)))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 1071957873766367280) (lf 90117)) (node (lf 15772016811) (lf 10603446300) (lf 15772016811) (lf 15772016811)) (node (lf 7449731087) (lf 16107044942) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091565) (lf 972854491231944716) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 80396297311661228071944203) (lf 1597468) (lf 8560262135479863541828) (lf 80396297311661228071944203)) (node (lf 6936804533563976614036) (lf 9371729702649489375262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 1130534357884059662) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 9445624756539425865742) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 1008913531800387648) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 131952938975276) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1130504672680280102) (lf 1826911) (lf 1826911)) (node (lf 70927023743041) (lf 9076861015148939018260) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 253981) (lf 774698303697944592) (lf 253981) (lf 253981)) (node (lf 47834057990151) (lf 7896125297933001785398) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547813) (lf 1130531063107223622) (lf 16443547813) (lf 16443547813)) (node (lf 3277113) (lf 828752495148138532) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 109962102112323) (lf 1044953867785797680) (lf 1335443)) (node (lf 1433647) (lf 963870381587218460) (lf 1433647) (lf 1433647)) (node (lf 12396716473472877428808) (lf 698136016963354636) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 61030076637231) (lf 8707836057283482812428) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 81000834017453136398098436) (lf 963877533244899358) (lf 8707836089169320017990) (lf 81000834017453136398098436)) (node (lf 101717107859607) (lf 8855301933377975222302) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 1062934734143586324) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310421719) (lf 8559964871516177481748) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 954862087049461892) (lf 1080976071694614604) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575583) (lf 9371810776238875213870) (lf 12953575583) (lf 12953575583)) (node (lf 1056865) (lf 138001057775664) (lf 1056865) (lf 1056865)) (node (lf 141304224555201) (lf 8781397859094644441110) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 532497) (lf 6641602564839673528336) (lf 532497) (lf 532497)) (node (lf 7047028807) (lf 112163071557696) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 1062977065811017832) (lf 15638257863) (lf 15638257863)) (node (lf 3342663) (lf 7969876235535350530084) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 10939924496) (lf 7305793459875714990136) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 13690830876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 972862741059141644) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 8707538820807587446798) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43433863667727) (lf 1008900885470511148) (lf 9445840960107865620550) (lf 43433863667727)) (node (lf 1405158271937331252) (lf 117658348077086) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 123159866671304) (lf 1130512368188047382) (lf 123159866671304) (lf 123159866671304)) (node (lf 2089211) (lf 9445480644649884631060) (lf 2089211) (lf 2089211))) (node (node (lf 118209782145159) (lf 138546787237955) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115624304824) (lf 117659421818926) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990885) (lf 135250333057072) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 8560172038198548529174) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044026257412) (lf 7527082309176361648144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638143177) (lf 112163608428616) (lf 15638143177) (lf 15638143177)) (node (lf 16175145191) (lf 1130538762373087342) (lf 16175145191) (lf 16175145191)) (node (lf 3359067) (lf 9076843009546522525732) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134610055) (lf 109964249595932) (lf 8707908139066776682552) (lf 10134610055)) (node (lf 12282405043) (lf 1135039055815114780) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 738668412469018638) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363565) (lf 828740400520232974) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 783713206178758790) (lf 98966985883700) (lf 9445840978799563292776) (lf 783713206178758790)) (node (lf 1466539) (lf 105564659515436) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 1130504672546062372) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 9002893894868871446548) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 729145) (lf 15033983072) (lf 729145) (lf 729145)) (node (lf 97926681115943860034904130) (lf 7822338320538517733428) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 1130512371275055172) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 9003056025554968707094) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707295297670) (lf 9664315408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 1135019264605536332) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 9445399575458545303564) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342697) (lf 8781541983078813581350) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1044942872669356080) (lf 1106053)) (node (lf 59926672416805) (lf 11543085084) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510207053) (lf 123159530176596) (lf 6510207053) (lf 6510207053)) (node (lf 139104127393965) (lf 8707691942095406694412) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476787339) (lf 139651063988252) (lf 9445705851019532632132) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 9371756724247253647390) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 738675560972320788) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461525) (lf 9003056021156922195982) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7748434236364146507923) (lf 918844288233209928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091053) (lf 7084369475098456277038) (lf 16980091053) (lf 16980091053)) (node (lf 8523604047) (lf 1130512369261789222) (lf 8523604047) (lf 8523604047)) (node (lf 70926889394241) (lf 9445840932620074926100) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 253969) (lf 1008885487810871312) (lf 253969) (lf 253969)) (node (lf 98531217821735768159698950) (lf 12214452278) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449944167) (lf 1130534361642156102) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 1044925280483147812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 774708755769425936) (lf 1153040260453302320) (lf 1409392645)) (node (lf 26941189316623) (lf 918839882200645660) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716473472743178256) (lf 738675560435449868) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 140203907735787) (lf 9445795892225754628108) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112709673787525) (lf 10940039198) (lf 8707908146763358076998) (lf 112709673787525)) (node (lf 135801968320663) (lf 109961766567966) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 1153002877057458196) (lf 6510288981) (lf 6510288981)) (node (lf 140204310192311) (lf 738671705970737172) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3691241495) (lf 13691805772) (lf 3691241495) (lf 3691241495)) (node (lf 17114325175) (lf 109962840309806) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095064) (lf 138001997414448) (lf 123709958095064) (lf 123709958095064)) (node (lf 1157564759124213952) (lf 891795194289455126) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 303139) (lf 774698305979777040) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 1144019866924728384) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 1130537662458789992) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 8560181053094384680996) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 89620801110044) (lf 8781532985775163473976) (lf 1105927)) (node (lf 35737416622097) (lf 639004) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762089264516544363790356) (lf 1062934733606715404) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 738668407435853838) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87420906365067) (lf 1135014320024813612) (lf 9076843038133824847960) (lf 87420906365067)) (node (lf 12953526453) (lf 9372026940224896368670) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 1062934734277804054) (lf 1810643) (lf 1810643)) (node (lf 70926889558125) (lf 972858889278455828) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 963870385950048390) (lf 1080980466318344259) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140750441922744) (lf 131953073193006) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990887) (lf 882806692436803640) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 9445615753738217619478) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 7896071233846752313360) (lf 1368103) (lf 1368103)) (node (lf 5167996939) (lf 13422411848) (lf 5167996939) (lf 5167996939)) (node (lf 16175145161) (lf 1153059509825962102) (lf 16175145161) (lf 16175145161)) (node (lf 3490139) (lf 828753594659766310) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355901063) (lf 5235040284) (lf 8781713129760258621496) (lf 13355901063)) (node (lf 16308953267) (lf 6420241643651337650206) (lf 16308953267) (lf 16308953267)) (node (lf 48934106587207) (lf 85221681004558) (lf 48934106587207) (lf 48934106587207)) (node (lf 140753663541484) (lf 7305739393590442262542) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973581) (lf 12080930868) (lf 9445840982098098176110) (lf 1140973581)) (node (lf 2056363) (lf 8265042159511796252716) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 1130512369127571492) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186097745982) (lf 8560181044298291658772) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1269907) (lf 16107044931) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 116560312827956) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1044942876092203076) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 9076861016248450646038) (lf 3309863) (lf 3309863))) (node (node (lf 15637880999) (lf 123154966773776) (lf 15637880999) (lf 15637880999)) (node (lf 130305886822541) (lf 131955086458956) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 9002686724887965515788) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342703) (lf 8781623047872106397734) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1153029265336860720) (lf 1597573)) (node (lf 130303739125901) (lf 1080959575597105180) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583948873) (lf 9372026971011221946454) (lf 7583948873) (lf 7583948873)) (node (lf 9298240007368015970476) (lf 8707745985290935238668) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1155085) (lf 864780749256523806) (lf 9076843027138708570180) (lf 1155085)) (node (lf 31339772698647) (lf 819741998834958366) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 137998641790996) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 9445831922122285285390) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5704687637) (lf 13423370312) (lf 5704687637) (lf 5704687637)) (node (lf 4228309039) (lf 8264961095818015064110) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 1062940781927301158) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002353) (lf 7231862349700968775702) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6509813777) (lf 6715326490739862650896) (lf 6509813777) (lf 6509813777)) (node (lf 1035937878814244998) (lf 9298122883533751631926) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 1044953871208480856) (lf 7986864231) (lf 7986864231)) (node (lf 3227973) (lf 1107975676205858852) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 878307490117713936) (lf 1108013059601662000) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 12885426204) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 85221546786828) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 7231790287708884205582) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046280383705464964) (lf 1134993975838007326) (lf 9445777909713082318918) (lf 7527046280383705464964)) (node (lf 9076626847213796245654) (lf 963857187447881758) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 1130493676490096662) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050111280234678) (lf 8560027921910960783380) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47832446984211) (lf 1144026466477916236) (lf 47832446984211) (lf 47832446984211)) (node (lf 1581121) (lf 1008901980485697582) (lf 1581121) (lf 1581121)) (node (lf 140752589652184) (lf 138004279394352) (lf 140752589652184) (lf 140752589652184)) (node (lf 3219847) (lf 1153003976569258006) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 7084333429808762830864) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 9371909865326282195008) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1071986464089030764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375445) (lf 9076689887159191650340) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617434119) (lf 95668450738204) (lf 8560181064089500958776) (lf 2617434119)) (node (lf 62126769446957) (lf 1080980466318344220) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237781) (lf 1098963530625744908) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129722695729) (lf 7969732108252646506510) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 96217938927759) (lf 918829992434565166) (lf 9445840970003470270552) (lf 96217938927759)) (node (lf 1548467) (lf 783720898397323308) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1130537656955863062) (lf 1827027) (lf 1827027)) (node (lf 114852675792889672121417788) (lf 7305739396888977145876) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3825393685) (lf 1135023662652096579) (lf 3825393685) (lf 3825393685)) (node (lf 581699) (lf 7896026217641687826484) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1130531062167699512) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 9076689879462610255894) (lf 3408159) (lf 3408159))) (node (node (lf 10847144907794593103878) (lf 7527172381168909221904) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 9298122893429356281928) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 9002650696090946486284) (lf 16040960235) (lf 16040960235)) (node (lf 3195235) (lf 7969822193439333613606) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1646727) (lf 117660831105052) (lf 9445840952411284226104) (lf 1646727)) (node (lf 31339638464533) (lf 7527046288075924013086) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 1130511268139532302) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896691) (lf 7969876223440722624526) (lf 16577896691) (lf 16577896691))) (node (node (lf 3288473613) (lf 864791194952532022) (lf 3288473613) (lf 3288473613)) (node (lf 8389140541) (lf 8855355984270085161004) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 1062939682415673380) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106302) (lf 9445624759837960749076) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302559) (lf 1135039060579942512) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 138550545711156) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 1071964473856475204) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 9445840933719586553878) (lf 3457327) (lf 3457327))) (node (node (lf 1908901) (lf 774706000279355420) (lf 1908901) (lf 1908901)) (node (lf 1062962225558880396) (lf 14227767374) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873101) (lf 7231862344203410636812) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342709) (lf 8781713119864653971494) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1071965570347876400) (lf 1597575)) (node (lf 1062944631225090188) (lf 918833285130780700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583932489) (lf 138554572243056) (lf 7583932489) (lf 7583932489)) (node (lf 69826572574799) (lf 8707754992490189996044) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42334217707533) (lf 918841536971112478) (lf 9445804930211334963268) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 7379562407478526738462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 1130512368053829652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041811574325428) (lf 675621311187435540) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 98966046916740) (lf 112163272900684) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341871) (lf 7527136368864564609070) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 1130537658029604902) (lf 17114587295) (lf 17114587295)) (node (lf 141304358904001) (lf 9445471638550141501462) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 794653) (lf 711647911196475408) (lf 794653) (lf 794653)) (node (lf 4899528773) (lf 139650191573046) (lf 4899528773) (lf 4899528773)) (node (lf 7986798631) (lf 1130534362850115672) (lf 7986798631) (lf 7986798631)) (node (lf 3162439) (lf 7969822192339821985828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1351813) (lf 107212048023568) (lf 1108015258624950320) (lf 1351813)) (node (lf 1071961176664260774) (lf 1144024264971190300) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 882790748511567884) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374702) (lf 6051207674188580175886) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1171471) (lf 918828892922937388) (lf 9445795924111591833670) (lf 1171471)) (node (lf 35737953558581) (lf 1144001175227056158) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905638600) (lf 137998776008726) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056315) (lf 6789149498030877360148) (lf 2056315) (lf 2056315))) (node (node (lf 118209782145171) (lf 131954482479182) (lf 118209782145171) (lf 118209782145171)) (node (lf 8657575993) (lf 8855392014166615818286) (lf 8657575993) (lf 8657575993)) (node (lf 843843) (lf 130852286480432) (lf 843843) (lf 843843)) (node (lf 3514795) (lf 8781478923887937257494) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 7895990169053459496976) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 9372026958916594040896) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960349040712) (lf 1108015258624950299) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408215) (lf 8781623046772594769956) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1171591) (lf 105557613084700) (lf 9445624779629170049080) (lf 1171591)) (node (lf 11216124835161333678096) (lf 14362001436) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 134704470204565) (lf 698140415144149006) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084153393) (lf 9002749776382260445198) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 711647915559436422) (lf 11678277678) (lf 9445795942803289505896) (lf 711647915559436422)) (node (lf 1564851) (lf 7379517379178834346028) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 747687708499165220) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 7305793440084505690132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5973155863) (lf 14362894422) (lf 5973155863) (lf 5973155863)) (node (lf 1630403) (lf 105565196386356) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1130538758749208632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 8781623039076013375510) (lf 3227941) (lf 3227941))) (node (node (lf 11745419399) (lf 109960827043856) (lf 11745419399) (lf 11745419399)) (node (lf 7315496973) (lf 131954818023496) (lf 7315496973) (lf 7315496973)) (node (lf 16040943787) (lf 7231790286609372577804) (lf 16040943787) (lf 16040943787)) (node (lf 3211625) (lf 8560172046994641551398) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1646737) (lf 131948912074780) (lf 8781541999571487998020) (lf 1646737)) (node (lf 93091568025198314593337364) (lf 7084333437505344225310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 1130531059349127182) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 7969885230639977381902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956877) (lf 918839882200670272) (lf 9731956877) (lf 9731956877)) (node (lf 4094009373) (lf 11543363628) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 1130538757407031332) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 9003056024455457079316) (lf 2105473) (lf 2105473))) (node (node (lf 999886538786652302) (lf 17046683715) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670172895966150788) (lf 900819986267308086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 1153059506470518852) (lf 16443613413) (lf 16443613413)) (node (lf 3391797) (lf 7305658340891777351716) (lf 3391797) (lf 3391797))) (node (node (lf 11745468587) (lf 918821190502694940) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 1144031961552699470) (lf 5302214727) (lf 5302214727)) (node (lf 139104396091621) (lf 9002758782482003574796) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342711) (lf 891813885987192880) (lf 3342711) (lf 3342711)))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 1107986671322202160) (lf 90119)) (node (lf 8633859947400709554314) (lf 1134993975837704220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197523471) (lf 16912449614) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057627309) (lf 1062926485121531916) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9597722763) (lf 138549404860444) (lf 8707836088069808390212) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 810734799580200990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 1130538755930636302) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724904574675183108148) (lf 8560262105793049591822) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161191059) (lf 12886237248) (lf 14161191059) (lf 14161191059)) (node (lf 16980123837) (lf 138550008840236) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 882796796832153638) (lf 8523620447) (lf 8523620447)) (node (lf 70927023611969) (lf 9445795896623801139220) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 2080612369) (lf 864770297587531792) (lf 2080612369) (lf 2080612369)) (node (lf 98531217821735768226848834) (lf 112162400469046) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15369543845) (lf 1062958374113345606) (lf 15369543845) (lf 15369543845)) (node (lf 3440955) (lf 882795691481890852) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 89619861569552) (lf 1062968266563715120) (lf 1597587)) (node (lf 26941189349415) (lf 1008906378532012060) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716463577138528272) (lf 698139315498287116) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 69826438291535) (lf 9003056020057410568204) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95117487743115) (lf 1008895937332641822) (lf 8781623065464292442182) (lf 95117487743115)) (node (lf 135802102669479) (lf 105563719991326) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 1130533258775068692) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421687) (lf 8707538824106122330132) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 116560313360516) (lf 1080976073842098252) (lf 116560313360516) (lf 116560313360516)) (node (lf 17114341567) (lf 900815588220796974) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490649) (lf 107762541953072) (lf 141302345490649) (lf 141302345490649)) (node (lf 141303419248833) (lf 9445480645749396258838) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 794641) (lf 7084324422609508073488) (lf 794641) (lf 794641)) (node (lf 57730333745223) (lf 963875879145553984) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831)) (node (lf 3375433) (lf 8560172045895129923620) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11074183301) (lf 13087408144) (lf 7969876246530466807864) (lf 11074183301)) (node (lf 35737416622125) (lf 1135019264605519900) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995510293) (lf 1130522263121756172) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584211053) (lf 8781325797102559870990) (lf 7584211053) (lf 7584211053))) (node (node (lf 81604190059559036492267526) (lf 1080971124496269356) (lf 8707908156658962727000) (lf 81604190059559036492267526)) (node (lf 106115288719541) (lf 123155906297886) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 972862741730230294) (lf 778323) (lf 778323)) (node (lf 2056435) (lf 828743699055116308) (lf 2056435) (lf 2056435))) (node (node (lf 819742003734659206) (lf 139651063988302) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1153027620231151800) (lf 9371909855430677545006) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 138005219033136) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 8707745990788493377558) (lf 3162383) (lf 3162383))) (node (node (lf 12148121765) (lf 98965710602256) (lf 12148121765) (lf 12148121765)) (node (lf 1044953874296258756) (lf 963880277192065096) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257865) (lf 1153059509289091182) (lf 15638257865) (lf 15638257865)) (node (lf 3391835) (lf 9445777891021384646692) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208351879) (lf 112155286855708) (lf 8781695115361749106744) (lf 11208351879)) (node (lf 12148170899) (lf 1144046255204073500) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1130493675953225742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363561) (lf 891790796242944014) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1187857) (lf 954862087988478004) (lf 9003083094431732973676) (lf 1187857)) (node (lf 1466523) (lf 7527172396562072010796) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 882795697320525860) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 9076680871163843870740) (lf 2089087) (lf 2089087))) (node (node (lf 237595) (lf 1135030262339436640) (lf 237595) (lf 237595)) (node (lf 97926681079912863791333380) (lf 112162266251316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 972885282054144068) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 9076843001849941131286) (lf 3211559) (lf 3211559))) (node (node (lf 1368229) (lf 1134986279256702992) (lf 1368229) (lf 1368229)) (node (lf 130305886871693) (lf 116561923440716) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478765) (lf 6789077436038792790028) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506539) (lf 9076689888258703278118) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1062957271447273520) (lf 1138821)) (node (lf 59926672416781) (lf 900815587817930780) (lf 59926672416781) (lf 59926672416781)) (node (lf 7583948877) (lf 131955623329876) (lf 7583948877) (lf 7583948877)) (node (lf 9298240007368016167116) (lf 7305793435686459179020) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624270987) (lf 774708756708950046) (lf 8707908145663846449220) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 7084369466302363254814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1130493676355878932) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 9076842997451894620174) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 109962102161480) (lf 1220629) (lf 1220629)) (node (lf 1135012671898681516) (lf 7379517380278345973806) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6375989279) (lf 1130522264866586662) (lf 6375989279) (lf 6375989279)) (node (lf 70926084087873) (lf 6125057705276382412822) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 532511) (lf 9663905808) (lf 532511) (lf 532511)) (node (lf 127008023060679) (lf 8265105215404137693238) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 1130537660177088582) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 1062939679261065252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 783715955024183312) (lf 1062977062656868400) (lf 2483134469)) (node (lf 61026184060967) (lf 105558351282204) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167571) (lf 1130493675819008012) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 9445831921022773657612) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552868493) (lf 10603749406) (lf 8781695123058330501190) (lf 112711552868493)) (node (lf 7010591510958326464662) (lf 7896125284738862252062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 1153002877058244628) (lf 5973385289) (lf 5973385289)) (node (lf 135805189939383) (lf 7231862348601457147924) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5838725143) (lf 1135019267223158860) (lf 5838725143) (lf 5838725143)) (node (lf 12819226783) (lf 112161863598126) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 118757658394672) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157564758318907584) (lf 972859988790083606) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 319523) (lf 8855211853688846254096) (lf 319523) (lf 319523)) (node (lf 7047159881) (lf 116561118134336) (lf 7047159881) (lf 7047159881)) (node (lf 16577781959) (lf 1108013062084804712) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 8707755005684329529380) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1543626759) (lf 107212987154460) (lf 9076680890955053170744) (lf 1543626759)) (node (lf 62126769446959) (lf 138546787237916) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632852) (lf 1130533258238197772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8657969263) (lf 6789140487533087719438) (lf 8657969263) (lf 8657969263))) (node (node (lf 96216999387275) (lf 864786796906020910) (lf 9445777919608686968920) (lf 96216999387275)) (node (lf 105565532897460) (lf 138549069316126) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810635) (lf 1130533258909286422) (lf 1810635) (lf 1810635)) (node (lf 70926889558109) (lf 1044916484390125588) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 963870386419851398) (lf 14228414548) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 140750441906360) (lf 138550143057966) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892547) (lf 1130511270958104632) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 7969885235038023893014) (lf 3375389) (lf 3375389))) (node (node (lf 30239724199943) (lf 8265006115321614434320) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772262603) (lf 116561655005256) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 6051171644292049518604) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3318163) (lf 972868784883105830) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 13086867484) (lf 9003074058645175894072) (lf 13356032135)) (node (lf 16308920467) (lf 6641602572536254922782) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254343) (lf 137998239137806) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753663541480) (lf 8781478919489890746382) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3288473615) (lf 12080144436) (lf 3288473615) (lf 3288473615)) (node (lf 2056347) (lf 8855337969871575646252) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 1130522264732368932) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 8707754996888236507156) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269899) (lf 16107724912) (lf 1269899) (lf 1269899)) (node (lf 112713432342661) (lf 117659824472116) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 1130531062973005892) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 9445795897723312766998) (lf 3326247) (lf 3326247))) (node (node (lf 1908903) (lf 131951059927056) (lf 1908903) (lf 1908903)) (node (lf 130306960629901) (lf 138552156323916) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 9445408582657800060940) (lf 68726792233005) (lf 68726792233005)) (node (lf 3482023) (lf 9076770953051996094502) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 972886377069330480) (lf 1138823)) (node (lf 130303739076749) (lf 11677319196) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302198289) (lf 131956428636256) (lf 5302198289) (lf 5302198289)) (node (lf 9298226494919463764140) (lf 9445615748240659480588) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 24740957888523) (lf 878307491057238046) (lf 9445777908613570691140) (lf 24740957888523)) (node (lf 65424767508519) (lf 8264961087021922041886) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 1130504671472320532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513849524) (lf 9445840929321540042766) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46732801187861) (lf 1144024269602144328) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309023) (lf 8855256906177794457646) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 1130533259983028262) (lf 15101321375) (lf 15101321375)) (node (lf 141304359002337) (lf 7305649325995941199894) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6510092319) (lf 7084261372214724771856) (lf 6510092319) (lf 6510092319)) (node (lf 8486466154191170060422) (lf 123157516910646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 1130531064315183192) (lf 7449927751) (lf 7449927751)) (node (lf 3260741) (lf 1153011673150652452) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 918823943845543952) (lf 1153049056546455600) (lf 4630814725)) (node (lf 131403384971407) (lf 918844280247222300) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 137998104920076) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374758) (lf 7305577264003856629774) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 918828891648401546) (lf 783720904101576748) (lf 8781713137456840015942) (lf 918828891648401546)) (node (lf 9076653869361651826838) (lf 1080950779504345118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764553) (lf 747682760361295894) (lf 119311441764553) (lf 119311441764553)) (node (lf 1112522164304265398) (lf 8707601874500905631764) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832447049751) (lf 1144026463994478659) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738222010417) (lf 1080959575597367342) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 129752774836272) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 7231952421693516349462) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 7379481334988652527632) (lf 1466531) (lf 1466531)) (node (lf 13490512069) (lf 123158187999296) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 1130534364192292972) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 9445624768634053771300) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764917767) (lf 98966985670684) (lf 8707755016679445807160) (lf 4764917767)) (node (lf 11215908654132681342992) (lf 14227767324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134704738771141) (lf 1130537656284774412) (lf 134704738771141) (lf 134704738771141)) (node (lf 8657969261) (lf 8560027918612425900046) (lf 8657969261) (lf 8657969261))) (node (node (lf 96217938911371) (lf 918841538044854318) (lf 8781713156148537688168) (lf 96217938911371)) (node (lf 1548459) (lf 8855220876281263800364) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1107970730551590934) (lf 1827019) (lf 1827019)) (node (lf 114852565098911132447113276) (lf 8707691946493453205524) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5972877333) (lf 1135023667417153620) (lf 5972877333) (lf 5972877333)) (node (lf 614467) (lf 8855256909476329340980) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1130533261190987832) (lf 1925283) (lf 1925283)) (node (lf 3211553) (lf 9445624760937472376854) (lf 3211553) (lf 3211553))) (node (node (lf 10847144912192639614982) (lf 900799095546380304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167996941) (lf 9371909869724328706120) (lf 5167996941) (lf 5167996941)) (node (lf 15906726091) (lf 5534689831825006821388) (lf 15906726091) (lf 15906726091)) (node (lf 3309923) (lf 9445561719338782097446) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1187973) (lf 123156241842204) (lf 7969885260326791331908) (lf 1187973)) (node (lf 64325255864357) (lf 8264916051025648255006) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232641372183) (lf 891797947900542990) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577880275) (lf 8560172033800502018062) (lf 16577880275) (lf 16577880275))) (node (node (lf 139277) (lf 12214362166) (lf 139277) (lf 139277)) (node (lf 4094074925) (lf 112161729380396) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 1130533259848810532) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 8707836061681529323540) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2080563215) (lf 16912769148) (lf 2080563215) (lf 2080563215)) (node (lf 7822338331541218279556) (lf 8265006136212335362102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 1130534361507938372) (lf 16443580645) (lf 16443580645)) (node (lf 3178801) (lf 747687701318516772) (lf 3178801) (lf 3178801))) (node (node (lf 1908921) (lf 810734797835190300) (lf 1908921) (lf 1908921)) (node (lf 1062970472097464460) (lf 1008923970718318670) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873069) (lf 7305649320498383061004) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162487) (lf 9076861025044543668262) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1098987168514752560) (lf 1204363)) (node (lf 1062952877763674252) (lf 1008905279020367900) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5167980561) (lf 139654083887216) (lf 5167980561) (lf 5167980561)) (node (lf 69826572574767) (lf 9002902897670079692812) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 42334217805837) (lf 89620801503262) (lf 9445831951809099235396) (lf 42334217805837)) (node (lf 93696104730988573316399126) (lf 7527136360068471586846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 1130522263658627092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 7231799298206673846292) (lf 2023543) (lf 2023543))) (node (node (lf 116558232961156) (lf 954875276826345539) (lf 116558232961156) (lf 116558232961156)) (node (lf 8523341855) (lf 864786791201767470) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1130538757541249062) (lf 1843297) (lf 1843297)) (node (lf 141304358772929) (lf 747680004737122326) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 4362313745) (lf 8264852992934283558928) (lf 4362313745) (lf 4362313745)) (node (lf 48933166964805) (lf 900825483825446976) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 1130537661385048152) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 8560118002699601379364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1613957) (lf 1008895936393117712) (lf 1153051255569743920) (lf 1613957)) (node (lf 1071952929991475342) (lf 112155421147164) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158341) (lf 1130511268005314572) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144046262788341934) (lf 6124994650483552600078) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 25840603766799) (lf 918841537910636588) (lf 9445804931310846591046) (lf 25840603766799)) (node (lf 3825655861) (lf 116558836432926) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687700) (lf 1130504671606538262) (lf 123159866687700) (lf 123159866687700)) (node (lf 1024123) (lf 7231871355800711905300) (lf 1024123) (lf 1024123))) (node (node (lf 100615985488007) (lf 1335374) (lf 100615985488007) (lf 100615985488007)) (node (lf 8657575985) (lf 116559910174766) (lf 8657575985) (lf 8657575985)) (node (lf 106994141370981130044981282) (lf 138004682096688) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424519) (lf 9076626829067826954262) (lf 3424519) (lf 3424519))) (node (node (lf 10773348927599370608674) (lf 8264925050528321617936) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 128107668906181) (lf 138551351017536) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621353597059760200) (lf 1108015258960576620) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3424599) (lf 9445705833427346587684) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 107215269134364) (lf 8560262128882793775160) (lf 1237127)) (node (lf 11216124835161333661712) (lf 15033171996) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9003002018649834406084) (lf 1130485979371716622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584161841) (lf 9076536752677232869390) (lf 7584161841) (lf 7584161841))) (node (node (lf 783705509597364358) (lf 864790095440904244) (lf 9076870068527682142312) (lf 783705509597364358)) (node (lf 1564843) (lf 7527136367765052981292) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 1130494776941264932) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 8560172037099036901396) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 466965) (lf 1135024762163740739) (lf 466965) (lf 466965)) (node (lf 1663171) (lf 7896107282434980642868) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1153022670079524920) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 9076770944255903072278) (lf 3260709) (lf 3260709))) (node (node (lf 15503581351) (lf 918813494055895056) (lf 15503581351) (lf 15503581351)) (node (lf 59928551661581) (lf 138551887888456) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 7305577262904345001996) (lf 15772246187) (lf 15772246187)) (node (lf 3228009) (lf 9445615762534310641702) (lf 3228009) (lf 3228009)))) (node (node (node (lf 109960827551876) (lf 131954482479132) (lf 9002902928456405270596) (lf 109960827551876)) (node (lf 101716973625493) (lf 783713201815928862) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 1062934733740933134) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 8560181040999756775438) (lf 2007157) (lf 2007157))) (node (node (lf 9731948684) (lf 107215269249088) (lf 9731948684) (lf 9731948684)) (node (lf 8389107757) (lf 8855401020266358947884) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1153059504323035172) (lf 14832804045) (lf 14832804045)) (node (lf 70927023841393) (lf 9076843000750429503508) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 999903581552459926) (lf 17047249022) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 7896107283534492270646) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 972886381565771846) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 7969741127546529169444) (lf 3359031) (lf 3359031))) (node (node (lf 11611234443) (lf 86866653331484) (lf 11611234443) (lf 11611234443)) (node (lf 6375989319) (lf 15033172046) (lf 6375989319) (lf 6375989319)) (node (lf 132507057823949) (lf 828739301008605196) (lf 132507057823949) (lf 132507057823949)) (node (lf 3449251) (lf 972878680487821360) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 891820483057057840) (lf 548871)) (node (lf 1417261) (lf 918828887084204060) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 17046683726) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590573) (lf 1098955282677366796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476770955) (lf 138546787147804) (lf 8781623064364780814404) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 7822230222052832739358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 1153059502846640142) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576213) (lf 8781623034677966864398) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 12885450816) (lf 12013723795) (lf 12013723795)) (node (lf 12685058221) (lf 139649520484396) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 1130511269750145062) (lf 6376054863) (lf 6376054863)) (node (lf 70926889525345) (lf 9445804903823055896596) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 4362330141) (lf 900799095143366672) (lf 4362330141) (lf 4362330141)) (node (lf 98531217785703672605851654) (lf 963870381587415094) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041038983332) (lf 1130533262130511942) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473723) (lf 891802890870849572) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 107212047613968) (lf 1071975465952673840) (lf 7158066364012550996100)) (node (lf 61026184060971) (lf 12214255644) (lf 61026184060971) (lf 61026184060971)) (node (lf 12396716473472877428752) (lf 1130484879725854732) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 69826438094895) (lf 9003074034455920082956) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112709673787531) (lf 1008913529518686238) (lf 9076770970644182138950) (lf 112709673787531)) (node (lf 135802102669463) (lf 900806792127774750) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 1130537656821645332) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 9445408587055846572052) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1237015) (lf 13691543628) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 7896107279136445759534) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474265) (lf 138001863180336) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157564759124345056) (lf 828744798566744086) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 794689) (lf 7379472327789397770256) (lf 794689) (lf 794689)) (node (lf 5973286981) (lf 1080969471202017344) (lf 5973286981) (lf 5973286981)) (node (lf 16577847527) (lf 1130534363923857512) (lf 16577847527) (lf 16577847527)) (node (lf 3457357) (lf 8707745998485074772004) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 1134996725959720976) (lf 8560172056890246201400) (lf 13221666949)) (node (lf 26941189365777) (lf 117653516173340) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 1044920335097200652) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 9445408583757311688718) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81605370723237347941498886) (lf 11544059948) (lf 8781695132953935151192) (lf 81605370723237347941498886)) (node (lf 12416639157) (lf 131951999451166) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608356753915930) (lf 1130522263792844822) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 882786895388868628) (lf 2056427) (lf 2056427))) (node (node (lf 963857191810515078) (lf 963886874261880899) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1153027620231151800) (lf 123156980039726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 140747891277872) (lf 1876131) (lf 1876131)) (node (lf 3211535) (lf 9002893895968383074326) (lf 3211535) (lf 3211535))) (node (node (lf 15369412773) (lf 100065222246416) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 1008916274136858696) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 1153055655428358260) (lf 16175145189) (lf 16175145189)) (node (lf 3440987) (lf 8781713118765142343716) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355835527) (lf 112163272884252) (lf 9076843020541638803512) (lf 13355835527)) (node (lf 16308936883) (lf 16912449564) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834291348) (lf 747682759824424974) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419347177) (lf 972855590743572494) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1140973581) (lf 1008905283517022260) (lf 9076870070726705397868) (lf 1140973581)) (node (lf 2056371) (lf 900814488709169196) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1130511269615927332) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747998) (lf 9445615752638705991700) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 253979) (lf 16107044899) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 12080234548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1130522266879852612) (lf 7852630117) (lf 7852630117)) (node (lf 3227943) (lf 9445777883324803252246) (lf 3227943) (lf 3227943))) (node (node (lf 15637733541) (lf 116557896908816) (lf 15637733541) (lf 15637733541)) (node (lf 130306960629957) (lf 117661435084876) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 7231799293808627335180) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195245) (lf 9445624769733565399078) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1071964470836232240) (lf 1204357)) (node (lf 59926403915789) (lf 95662746484764) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231057) (lf 123159664394326) (lf 5302231057) (lf 5302231057)) (node (lf 9298240007368016167084) (lf 7969876222341210996748) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624500363) (lf 878296495940796446) (lf 8781695121958818873412) (lf 13624500363)) (node (lf 1499191) (lf 7379517371482252951582) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1130494775867523092) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664330421) (lf 9445777878926756741134) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3557007381) (lf 109956397858883) (lf 3557007381) (lf 3557007381)) (node (lf 1564735) (lf 819750794927980590) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 1044926383417786406) (lf 8523603999) (lf 8523603999)) (node (lf 14167680482238421401696) (lf 738672805482364950) (lf 14167680482238421401696) (lf 14167680482238421401696))) (node (node (lf 794655) (lf 6346391609265000529936) (lf 794655) (lf 794655)) (node (lf 1035945575462789314) (lf 8855401025763917086774) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 1130538759688732742) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 1071946878650023972) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 878297594512916496) (lf 1071984262045827120) (lf 4630618117)) (node (lf 61026184060943) (lf 1008911876090232860) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 747682759690207244) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735783) (lf 5534689832924518449166) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 774698310208405636) (lf 13087522846) (lf 9003056051943247773766) (lf 774698310208405636)) (node (lf 9076653869361651925158) (lf 8855355976573503766558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 1153059503249293332) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365782) (lf 7305649324896429572116) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5838659591) (lf 1135019264605519939) (lf 5838659591) (lf 5838659591)) (node (lf 17114325167) (lf 9298077843139431333934) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668572) (lf 138003205521456) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162371) (lf 1071939182068629526) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 94567664025616) (lf 1351843) (lf 1351843)) (node (lf 12101532535098123534404) (lf 8265105220901695832128) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16577781927) (lf 1130538761970434152) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 8781541981979301953572) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617368583) (lf 94568939094044) (lf 9445615772429915291704) (lf 2617368583)) (node (lf 62125695688721) (lf 139646433083420) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311307530437) (lf 1071941932861472780) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584210993) (lf 7231862345302922264590) (lf 7584210993) (lf 7584210993))) (node (node (lf 87420906365063) (lf 878307492130979886) (lf 8781713147352444665944) (lf 87420906365063)) (node (lf 94905178124558540946620442) (lf 139648580960286) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 1071941933532561430) (lf 2056413) (lf 2056413)) (node (lf 70926889558077) (lf 1062930883168043028) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 7896026205551422750854) (lf 14227767363) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1597507) (lf 139649654702126) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1130512370469748792) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 8560181045397803286550) (lf 3490077) (lf 3490077))) (node (node (lf 10846928735012479320070) (lf 8855301925681393827856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758980235) (lf 8265105225299742343240) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 639588116121894924) (lf 7449976939) (lf 7449976939)) (node (lf 3514795) (lf 1098969576328527910) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187975) (lf 116559171977244) (lf 9076861034940148318264) (lf 1187975)) (node (lf 8929043885775664726162) (lf 6715389548831227346974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 1130504671069667342) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753663525096) (lf 9002839848374808018958) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 139279) (lf 13087703092) (lf 139279) (lf 139279)) (node (lf 9224227824150015983770) (lf 109962706092076) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 1044925283906158628) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953199) (lf 9002902902068126203924) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1946329101) (lf 1135039058432458864) (lf 1946329101) (lf 1946329101)) (node (lf 125908377247941) (lf 123157382692916) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 1062957274601717828) (lf 7852564517) (lf 7852564517)) (node (lf 3457325) (lf 9445804904922567524374) (lf 3457325) (lf 3457325))) (node (node (lf 1515685) (lf 138548129792016) (lf 1515685) (lf 1515685)) (node (lf 1062970472097464516) (lf 139651667968076) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016382146554406048989228) (lf 738667307924226060) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3195253) (lf 9076843010646034153510) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1044943972181000240) (lf 1204359)) (node (lf 846771849111306380) (lf 1144009971319816220) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7584096335) (lf 138553498501216) (lf 7584096335) (lf 7584096335)) (node (lf 9298240007367613317292) (lf 7969885229540465754124) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 24740957921293) (lf 900809546275553310) (lf 9076861041537218084932) (lf 24740957921293)) (node (lf 65424767508503) (lf 8855256897381701435422) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 882790749048438804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1103514964915290292) (lf 6051207677487115059220) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 83418980840616371454885892) (lf 112161125417036) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8523341879) (lf 100067235512366) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 1071947981182058534) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002305) (lf 7969732112650693017622) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 237585) (lf 7379409277394614468624) (lf 237585) (lf 237585)) (node (lf 1035945575395639430) (lf 131953610063926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 1062968269717995608) (lf 7449927719) (lf 7449927719)) (node (lf 3293509) (lf 7231952429390097743908) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 918841536031588368) (lf 1071986461069115440) (lf 1155205)) (node (lf 131403384938639) (lf 109956397858844) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 828747552983023628) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 9002677718788222386190) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 918828891447050372) (lf 810742501865848876) (lf 9003074066341757288518) (lf 918828891447050372)) (node (lf 9076653868811560468630) (lf 10603839518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 1130494776001740822) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050110474928310) (lf 9002749779680795328532) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 100615985488019) (lf 1144026468625399884) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543153) (lf 11677581358) (lf 4362543153) (lf 4362543153)) (node (lf 942181) (lf 138004547862576) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 7305739397988488773654) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 7527055287578597376016) (lf 1351717) (lf 1351717)) (node (lf 128107668906183) (lf 9371954901322555981888) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282160193960349040712) (lf 1099008061853302892) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424597) (lf 8560262117887677497380) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4765048839) (lf 107214463729692) (lf 8781541992974418231352) (lf 4765048839)) (node (lf 11216124835161333678124) (lf 1144030862041055260) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 119311307415701) (lf 1153006726154289164) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584194609) (lf 8707601871202370748430) (lf 7584194609) (lf 7584194609))) (node (node (lf 96217938911367) (lf 95668451000366) (lf 9003074085033454960744) (lf 96217938911367)) (node (lf 1548443) (lf 95669054717996) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 1130538756467507222) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 8781478922788425629716) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 466967) (lf 1144030862041055299) (lf 466967) (lf 466967)) (node (lf 680003) (lf 100067638165556) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1130534360702631992) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 8560262110191096102934) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952352403462) (lf 7896107262643771342864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315497029) (lf 8855446071655795523656) (lf 7315497029) (lf 7315497029)) (node (lf 15906726059) (lf 6124985642184786214924) (lf 15906726059) (lf 15906726059)) (node (lf 3342691) (lf 7305793449980110340134) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13490069637) (lf 123158389325852) (lf 8560181070686570725444) (lf 13490069637)) (node (lf 64325255864341) (lf 8855211861385427648542) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 1130512367651176462) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 8781532962685419290638) (lf 16577880243) (lf 16577880243))) (node (node (lf 3288473613) (lf 13087719478) (lf 3288473613) (lf 3288473613)) (node (lf 4094074909) (lf 1008900880974069804) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 1130534359360454692) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099197104318) (lf 9002983966861419020308) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 86441664369572064459407374) (lf 16912449603) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412634141899923931268) (lf 8855301946572114755638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1130537660042870852) (lf 15638241477) (lf 15638241477)) (node (lf 3211569) (lf 6789149506826970382372) (lf 3211569) (lf 3211569))) (node (node (lf 127555698213028) (lf 819741997224149020) (lf 127555698213028) (lf 127555698213028)) (node (lf 8707854107422429315212) (lf 1080981565829988430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 7969732107153134878732) (lf 139104127639725) (lf 139104127639725)) (node (lf 3252619) (lf 9445840942515679576102) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335435) (lf 3244417) (lf 1107994367903711280) (lf 1335435)) (node (lf 8707709974640019669132) (lf 12080021532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583932433) (lf 139654889193596) (lf 7583932433) (lf 7583932433)) (node (lf 62129856700463) (lf 9076689873965052117004) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 81000834017446539126980612) (lf 107212987547678) (lf 9445840959008353992772) (lf 81000834017446539126980612)) (node (lf 135802102669491) (lf 864777995108745246) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 1044920335634071572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 7305586274501646270484) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 116560313360530) (lf 954875284275494988) (lf 116560313360530) (lf 116560313360530)) (node (lf 12953575607) (lf 8855301942174068244526) (lf 12953575607) (lf 12953575607)) (node (lf 8657838169) (lf 1153059504457252902) (lf 8657838169) (lf 8657838169)) (node (lf 141304224686305) (lf 7969741119849947774998) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6509797393) (lf 86871082516496) (lf 6509797393) (lf 6509797393)) (node (lf 57729259987013) (lf 109964048269376) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1130538760896692312) (lf 16040927463) (lf 16040927463)) (node (lf 3227975) (lf 8707691955289546227748) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 1080953530431176720) (lf 1108016358136594480) (lf 10000375941)) (node (lf 1071961176664260750) (lf 954875276826345500) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 891797947766325260) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144045712696983726) (lf 675618012652552206) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 43432789811215) (lf 94568939372588) (lf 9076897071433748742214) (lf 43432789811215)) (node (lf 4362543159) (lf 8265105202209998159902) (lf 4362543159) (lf 4362543159)) (node (lf 119311374647496) (lf 1130511268676403222) (lf 119311374647496) (lf 119311374647496)) (node (lf 1040507) (lf 7305658332095684329492) (lf 1040507) (lf 1040507))) (node (node (lf 118208171532423) (lf 639043) (lf 118208171532423) (lf 118208171532423)) (node (lf 141300197744825) (lf 8265105211006091182126) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 134150821412912) (lf 1892581) (lf 1892581)) (node (lf 3457291) (lf 9445561710542689075222) (lf 3457291) (lf 3457291))) (node (node (lf 10773348923200854310916) (lf 8855220860888101011472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564270277) (lf 139650862661696) (lf 14564270277) (lf 14564270277)) (node (lf 1621357445551800392) (lf 1153059509154873452) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3490135) (lf 8707908128071660404772) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1368199) (lf 109962102112284) (lf 8781623057767711047736) (lf 1368199)) (node (lf 3691421747) (lf 1144037459110920220) (lf 3691421747) (lf 3691421747)) (node (lf 8117540287063797563540) (lf 738668406630473742) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8657969201) (lf 9445471634152094990350) (lf 8657969201) (lf 8657969201))) (node (node (lf 783713206245908618) (lf 900818892459933748) (lf 9076897090125446414440) (lf 783713206245908618)) (node (lf 1564827) (lf 7896071249239915102252) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 90170355744804) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345000124) (lf 8707745989688981749780) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 729109) (lf 15033720928) (lf 729109) (lf 729109)) (node (lf 1728707) (lf 109963242962996) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1153059505665212472) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 9445705825730765193238) (lf 3309861) (lf 3309861))) (node (node (lf 15503646887) (lf 112159850332176) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939107644646129676) (lf 139651399532616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 8707529812508821061644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260777) (lf 7969885243834116915238) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1138699) (lf 1335324) (lf 9076689904751377694788) (lf 1138699)) (node (lf 134702591025301) (lf 8855220868584682405918) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511405016791359471638) (lf 1130533258372415502) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329415253) (lf 8707754993589701623822) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1204243) (lf 954870336271843392) (lf 1204243) (lf 1204243)) (node (lf 8389107741) (lf 117659287601196) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 91269867372582) (lf 16980353237) (lf 16980353237)) (node (lf 70927023841377) (lf 9445777882225291624468) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 999903581552459918) (lf 1144052852273938499) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 47834058006599) (lf 109963377180726) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 1130522267014070342) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 8560036937906308562980) (lf 3424567) (lf 3424567))) (node (node (lf 15772000427) (lf 1008893184392282140) (lf 15772000427) (lf 15772000427)) (node (lf 7449731143) (lf 1135030259721961550) (lf 7449731143) (lf 7449731143)) (node (lf 132507057823917) (lf 882782497342357516) (lf 132507057823917) (lf 132507057823917)) (node (lf 3187075) (lf 1044936275599491120) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p29645 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173c2f743b78b460d6c1db9214a4cb10cc27252638a9a49862a78026a4bf088c06e525d86a60a6490d924b247348e43d0525b87d60dda92cc3e907c613921d9c5770765495e3c587fa8fa720043e9853ca4ab187c60e47f58ffe1fd28e4c59b23910ece1d985cca4a7174c31c52518cc2167c31c524986b24922927c6610c7148a6914860c8407080c177524d835a166c14c81d4a493011c924524b835a16740ea5249877a0de2923c4572309491611581d2a487088c07152418f4248e40e9523f86a616642368388a47b0cc428d817ca43b48743b6523b8016006c2c0845506f148e63e6876aa46f13541f752358abe16f2919c5a70d7248c62a8863e8913122424284e4a45f16f4916d1990fb148ae11681d2a453154434851a186a215b42208366893b0d6c1da91a08937126c269849ca44f01b48a752258ce616042ad522388860d9a910c58108aa468a87fc35921fd487e14c9212a43b1e2c3f185b8a437166423b8388856b16b4030839485670acc16d82b4a3db00dc07d91eca31706ac8c55213835a484a90cc1ad0456074c06292178ece1d263fb8748a42b12341ca52138b22014c0ea438f86b60e3a146c06707250a2614682d30511484627b920f8a2214aa906c48b071d053626784c906561bd20a4c14d002e0522905c101023548263418a548d3713dc34ac4b90a55185e34d85430d29184e30b85410c25481e27d871f0a5d1dbe40587ed0edd481629585130e5214c2901c58f0b7920162c281c88ee308cc40288070ee1480604280aea3ff19cc34951fd8ce60a862c0869282ff0b5c168851502fd0a7e150829f05dd47ee19382aca3f304040a351f78d86038240cc2330d7e20628fac57d225506fe0d5802d041e06fa8f9c101024147c62e98614a3df021406e51ed810a02ca8f5c101010a009a35bc6c30d821caa359c6b30a961ada885c169221613920f1c1b10b5e078a8f4cac70c362ada8f3c18b032e280a299c35909ee13e41bd45318a66132429851e58536478e40b877f8ffa1dfa8f0c5a70dde1ac28efc6b10d5e0aac24b51dd832e068c51951db8a2a14aa8ecc1a30316065c4fc51d7834a065c52e5177834a45da8eac0850161474e0b680b0886310c433d47ef90021fba8e8c08501b5373e07780f501f2373a8e7c6ef0c6947360d981fd004d472e878811aa3930a540ea51c786420d0a8e2c0190ab5470e2ce91c186a60e1a8dfc35300ae0e223f8c7e90fe146f60d885ab0ab546ee1e085cca373016c07e51b7845626e28dac44f23451de63fb8778a36716ec8d8c1d3235f18ec3ec47b18f9a1ec28d6c7ff0ee946ae8cc87aaa353005c00e80daa34f07ec11c4d599ab209cc65344498892469640487b78ffa1eda8d1c359077e468601e83788ceb156c362867509c9467e1de85cca33b0d441b2519b805a00d46ed51998ffe1e6a8cbc4d109c60fc28cac1ab037d464e02e807ca32308e431c518f8b3e17328c6c3510ac60ea41b2518b84e6159401881c0a313158c1d585bca30f1a3c36f5185820204728c1c17d06620cb407040b98a360cc437b40b5816a003405c518189fa0dac1f846ab8d86145c35586f4a2ff1a2c343855aa2fb0bf42f686d282fb05a40be46e18d860c94289871d0dea169c18284fb0dc2174c092517b8a261b0c38e9179864a1bda8bbc197034628ba1a6c5010dc1049636086df0dc219cc2bd855a823f047c007812486970d34168834a8e67011c1ba473180121ccc39851758bb20f421cbc06b06b6124c2d68396a2e715dc1b951718c96162c2df516f8aca06fa8b6c32b0de514de35085370b79455e33982a70d69001e003800122ad09ae13582eea2d713f41fa5169803a051a8b3c7ff0fb145968778a430136282a8b1c10102951be636186f88f071fa43c1516186b206bc0248026a2bf07ec10b4c8199063204272515d8eb21f6a8adc58500920dda3cbc7cd0f2d1d664008758a2b319cc35a47618b464552022c101008a0a0409047398e721d82048c16d0121455e2b185bd225e0d9a3e0c7e90f810e461ad8390a2ab0d6c1c951538b5216c411d514f86b6453a8a8c5d30c69453e2d88392a29b06c40f1514b820e05128a4c1010289451e2a88692a28b07ec11f514386b60e5a8a0c35b0b620e5a3a1c7f70e8544fe18283488e971fa43a5513d8ce61a4289dc4f907e1207e3fb881ea27313ec18491378d821b8289ac8010f211ee640987b88f7f1f3c3df51338f2e1f343af513186064452379c6c30de544be3c888010fb544b60b4816d01b544ae2e9860ea25307ec11d51278b421732892c53f0d61448e2a585510c69448629f85410c69447e2d386b0a20b0bec882511d9022200a88dc6bf0a16186c373511986060d0a88bc1b3036a0bba88ac1fb0439444e1e784e4a2230b5411d510f8d820c2c30586e2a21b07141838216a21704240be477b900e1dea884c35d06be1392883c42d08f908462f48210a20b13d42f486d2a20727540618996a20315d42e650ff8b020de231ec7570c771ffc3b140e18c76152431e40df81be005407048198dd620643b9c7ed0ee543f65bf82bb16bd43ee0808026a1f305a40bf50f7885e118287ac807100920464098810a1e70d0c16982aea1e30b2c3e8c30106851d3e29e87d90ffe1f4239dc73b0e9d43be8778af5013226ba877c097013a277a876c3cd07dd) (q (ReplayFast.packedGroup 6 0x4894409927502c605747584813902610040b18e5290272f1c0cd8a3689770fa40f6805d0722201c25d83a307363e94923815d1d6512ee02e8391100e3eac1d48fa1253a12ec22b928087d301741f492cf1026130493a815d1d534b147558e311d524b5e965859d0456477a96acb9d034e2f1a409c16310252e9689186ae8dab44848c743e9857207dc3ff805d232603f496792c50742204c260927507d2190496892d308021b5419b8ba502ba0e04754822b24e14b46392834a87d30e6c96287ff07d24b44969c15d1c614b461cd86d502ba3aa4756859d04561e6c93886571d691b560ae8eaa87d30cec19b86d519c2337c7c28f950a7e0ddc8da83e307d2149427248138ffe0ae440952cf87224894966c4c1253b49d4940c15d1d5d49d608091f90296497619492418a2a43e2912c1631f51204e7c48e53066e10044095223973a066451b521b88020ffc72c5219818e485c0e94807900e3ea41d18fb6a3bf1e8c3b681d2a33f467c7d4839b1f45467e1d383a11f41461e28e84c0a2fb3e247558e4b1f160144328858f23823e343ce879b226a3e142b1803325024aaa8b7cf870cba3eaa36ac3370daa3e12882c173051e0522410ceb307463aba409cf8903ee3df43fe822b009e3ea42ce927103a6195c3b3876b1f721d243d080c7238202041cd8df70f363e8a403c3ad07423eaa400c5b107291ffe07780f91c951ff62d183948ff316bc8ef47f7809e48623c8c5910f211f8e2c887e28fdb165492047e980ae49d2108c2fd04211f961d2929c8fab0d6491247cf80ae49723e6c35324351f2e0d5916e8f931af48be47c78d82461a370c6e122f51b562bb919e86d31af436a41bd835606f20e1c1ab038507060d581c082e305940b8436386a20d8a0bbc35106d1059e0b3817683af06b40eb41cf835a073a1c4c3530711074e0d681d283a306b40e846ed8d7e1bb2374c6bf0dd11b9e35f86e68f1b1af488246d18d7a1b421c5c35307151b4e35e86d28dd71afc375478b8756488a3c0c78d0f011d463c687508f0b1f3c3c247378f161cda39ac7cd0e691e863e687a081071fb404147a78fda1e9a02cc7fd00b11cfe403873e8f0f204c3c3477d90261df23e2c7e910411f0e3f487f88f5f1fdc3d7474190021d02004c7ff001117463f285d08a7b1f5429e44c78f8e131a3c4c7c9098d1e1e3e184c68f0b1f2c263473f8f8a131a167c789059d1cf63c282ce8e5f1e1c16740838e7e020a02cc73d00b1002639780088e6b1cd400447378e6e0022965c59d00ae10048e052c98b520e3a908c4b32421492e02b924a856b0d6c15a428d86b60a32402c1af100910c63628430837f15ac0df51c380ae470a8cdc031233545d61ae9174869b1b041a6473386b21cca963c321223145e63619178a2e70d648b9410b82d6042a33dc6c50cf508160d982048de31b0c37846f58d861bd237bc6c30ded0f461ae83d0839306bc0e4437586b20dd21bdc35906f5177e36385de8dbf1b0436f46dd8d821b7236dc6c10db50e561ad839484df06d4137417b82d205ea0c0c169030105e60b481788dc71b04371437786b20dda1b9c35906e54a562d692948d570cac35540b98d8602e28adc35922b5443e280910ea58b014402b8e48870b163c1a9922f07094b0e2178494a56b190431a43678196009a110c3ab06cd07562c881ad256a075210dc21b05aa0882960c3b522a94afe0309142a44700cc91152b780c24a0e2d49154a4b7163495a921ea41b0ee41ad920ca2cf163c95b916724051e6e2be925a8ec706b42c7835324061f643ff87630f364a0c0ea52bd8a2a130295dc27102411db63c5876ca5731bbc35952b7835a0d4c3b1879b03aa0e248d9c28f08d2052a8d8c039230945c61e783f48fc706b48b8822d23611ef62d387e28f2306b4116864b236510fe8d785ba870f023406e436780664624897922286cb00cc1a987db0fb220043ff87910f360d941b38389070e111421f85070792131c3de847ca56b46bc2de52b3a45a16ea906c5ad24191ed640387b4a4470d442b19222a56311b45e852a586a64a92957c06d228114de2c68536a55b06b411881d2a5570d441b352a98ac216f293ec1ad03a949ae0d6859124d549060d6927d046249023f1c6ef0d5d14de3f187fb0a6d4a9e1f5860ca54b11bc1c4522b835a48aa951c457097d1ef63de87fd0f8d4a862c89244a53f019c8a1529d8ac2480a8e7c5d3239d4a6e89792028faf1db429e878b0fad4a662d1839922a90ede03583b6a52f1144272529586b601ac2498394a52713f423052918b460e4e1ad806107251f9e40087e68e8b1ffc3a2528fa35a0962938c1ad24e11fae22a84be8c5318a43b6878b0fd549262bb9248a51b080411c47f38eda1a143c587f2a5171c64944c5130a5d4a1e19b825aa493115c92443b38b460eca942c3250e360d22922c1ad24894a0e0988388a50310ec25f527588de49d293fc5730ba61984308527d8b2a10148e0527b8aa218e293ac3530b3a49d4149924aa4f300e403e525786b6168c1dd839288cf1a8492b876c88c7118c2658466a4cf015c93352778606085a1bcc35906f149d691c8388a4e7470406387490f3d49c60e9825b235b46b43b1526f8a861aba936c31f055a0b4c1a1526b8526075292dc3590086496a934c48f054e0522933d23f247247260d691c8a42b) (ReplayFast.packedGroup 6 0x47042b1922e9d630cc428d90f8955313e41f74a8f8806450c2d48f808f63100c8a185a91f811e7e147814a856b10a43d88534818f031c3cf82b51c7607a475842b58f3e07b406382b50f3e2aa402f880103d22a3c7884f778232042a78cc02f24493c3633987bc9553017c4008f1500a2100478c479f818e1e7c55481f51c763ac60ab8e4c951f10045474bc58ada4aaa554c0c7056a1e7c0fa8aa908023c345e281f51eed2f160288eb125ba3e0a554c1f5230e3e640ab8f14951f2f14098812d16f64b7c553479f8f3e2a3c7244a9ba4fa48e41c44a8f9caa392c32e8591018e38ec02982b5233e39440a881591c62394c9518e4f25ce1f6431d9199242604c41c447f788ae0de23cfd19f056a031c6e680ef151e10047d58f7b0f3e3e1c2c881751bea02043fb4a8f81de373402689d501fa05d43cf8a8f02f24a0419192d4951f07dc5548131253a2a3c7bf8f750592163c32e8a9b2382069c9674dcd9e2a100497748218cb23e52403cf8908e23e4a15ac821056a392402f880103da4b8215ac0c7104238ec40382b5230e37349248e3103ea054c72642b5a5c2395496c8061056a4b942c892211cba396472d82990c92158490e9212904320840f6882100be031c0f488011f624b8a789c03d1d2f15dc1bb4821818e467c410880701de3a5c0fa8f131eef055c7bb4f139d2e07d478984011e213c4e74b81f51e2216740ab8f831f3a485a788c1571f313a5e0fa8f111e2649240ae8e96a5e713542974fb182ae3ec2410d19f100e031c7d881952546054441051058b2216747d54f1781e2485a403cf17233e07d44034f17818e467c88281571e2d4bb619181789e1b01449768f0c9e333c64787858f0cba4bc68e0922d0a694bbe786804f1e2a4bb67588f0ea5bf0ca40bc52dd85264a72587c6650b9904d65988135161d3c4e78a839b1e252f1e5e39281154d4b6e27c83f1257b135429547938f5e1e4a2e0c37706ea160423045bf8fb214d62e085350b7d4a0628a817aa4eb116c87f519f80c20e428c3c0610ff945f620089e2a2df146c0c051059f320e847cd4f179e2e0e8478a4fbf99d233ac2724fb19e320e8c78a4f9d82ea3c4239ad27d0e6a1daa29dc3d923390fa68ce85352381031e02e80c7001e052c147814702e63efc1f487fd007200dc0f681f50a763e742008ea902ba39327cece511bea3e1c7bd80f11f3914ee1f481ed018e01d402e800f02960a3c7df87fd007200dc29d929d1f62392229dce511bea03ac29d4fbf80ba0fa43fe80c7007a003c8cf814702960ca495e90f89f3b0204027822b25013736728839b1c9d0fa60638037007a00a402e83e910263e7472a8e511b9a393c2c79225226a1f6c973865d1c953e76409805d018e00f401b83e900ea3e742008fb193aa03c40758dee9f3b37d407589da902701741c847eba25e4b9a3d1d1af25cd0fa61c881959f7e3eac1d48fa0818f01741f48391032a07b40fa8f831eee39347cc80f10b3a013c115840103a63ac490b876707361d243d78f97018e15dc04083771be20f4c1f58f9f0cae1e8c938419580ba0fa41c887eb00fa03f40ca881303d239342008f9890270e443cf84012436392c72a865d0b1e204c26084bf08763e7493a8e4f179e3aa27cec4bf09ee392c72a865d18ca31843cd844f1d661394292866f17b53ace04483e322e92f3e973856300661f6c89a92aa902707dc729852102be3aa48b19275054e204c5e7479f9f5639447bd8f8722de1644950863b0fb216ec973855f1f421e6c7d6419580ba0e4403e80e5032a07a47268f9d1f323e0c028865d0b1e47043cf91990f5e1f6421285bb25ce0f4c2ae83771f2d06561c881951f623acc8be9187220945f67598f75253a0a3c8b1918722f93ec6290815f178e49d475441959f5639447bd8f8722de1644027822b220a485c0ca92708fd701741c883e900fa4b8c0f480e5072203f496e839125b64b8440392df08023eac7bd83a9254216447d0863b0fd61f647d885610b714b7e1c892db25c24b7c1d180511efe1674975c22b242e063493852df9f563dec96f92a10b22013c11583d30ece485c93887af0f47065421347379eea1cdc94e8ea9051e458a39bd2c506a6392c7ba8def035a470c94e808100561e8c147873701fe052a882d1051caa3944724865d259e470a882d10508521eac31d919925d63eac8e18f7ea5d74a847bd92c525d3163c8e052a1809e4a82882d16f0cba3dfc2ce9217220a4a728becf751f0e470c8be92ce8f631ec43f052e78ac616ea972c5a907294b8e7ce83a31f314b8672a83a31ca14b7e7d58f7b07521644027822b1f42074c1bb863b0aba1f642dc52dda5b645bc32e8a3707361e6c7d252db9f0e0e8c7c552d99caa0ea472752d38b1e19748e092cfa35610a290bc04f0456074c90b80c8a59b19743278fc0a53b470c91c924aa503031490b81cea44b0f648c651df9f5205847574fbf87460e6c7d24eb3a58a394c7c48f7d1d6316741158bc9a3be470a5cec57d06ed28de32e86571f7d204e2368e5c8e8f0ddc232453b9f0e39447bd8eaf1bea06b4115804f0056020406387470e921d9c0e781d3051e14ec0a580ff0e6112ee90d8e5108063eba1f4c05d07d207b425d8813146e130493a8b9d08024b4a5cec2b902ba3aac75983370cba2e749688bc8946f0e4496648138722))) (q (q (ReplayFast.packedGroup 6 0x4847814f7d80ba397e1e0807c9cbb3f2402e903b0b6a163c1d285651cba397c83785bd03ee1f6c3ec81b1226a1d648cc918b1e0604041fc909706b2009c7be827104ea048422d90e89efb06f40e08209000238a48e080851e2b10047484e5da07600a401e8039006e425c7818e290886082472e4e5f83d2397c7fa4ea98f3e42e472490d103e6436472f81e51fe9397e1d280570b1e017481d865d059e14d474887d9174b4664099846907111e7e724805d21a240ec3cf8029007a00ec01c8037212e3f247818e29088608245d282091cbe39761d58e4c974b0e64726479f9c9243443cf8e9106b6017481d8ba51fea39741cc83b50776425c86c85630b2219742dd84530fb638a489a808517921e2c7e48f03035e43ea72ec05d1cba397e3b090d89cbb40ec1d680f913b52e9602e85b122aa06c41ad805d20760e641da83bb212e436432e85350fb644d43c58f191e0647ac714479f9c92434481d80bb23260e641da83bb212e43642b18ba50cba3fd429a87db226a1d643c58f03020207943cf4e5b809e08ac2c892709cb3192c6e64ba587322e9272bd2272171395601b807c9ca7455485c4b0f8b3e2c3a728c1ed1fe939362b8919522664aaa724cf6b02b243424cbc9d7025a265a71dc1f520dd38c6181834305ba08725d2c3b51749373694190e698c74a4485c4c5f8eb207025e7c06124ad2f2601a85650b761f6c89a8759233a46541e9820723d92e9684b8e91044a40ea3cfcfc907f300d495581c108764aea112c59104490fce1f984cd07f104ce31d89e1249600743cf40098b3a015c0d683530c7646644f0924b071201fc0998008951f167402b822d07fe2f224f0c59d00ae1fae31d87b1a4be074a3c1c56325363c622ebc23708d716ac8a6436782020d9c8fc44538fd63c62161c4390cee042a077c453252d020e3ff8082818f01549524083810603bc06381e91c99084e32e85b6818f03bc06381571c75031e0778a8f1ca2020c02f80c7073207b40f4807900f639547268e4b0cba0cdc29a87dd0fbe1de43c1825b0446084c2d5914d051e0b0c0ae8271241638c2109d21b13c5021e10985d7010d0fa601783d9084a1eb43d5913523320fa2130c65d0c923e3a077c0ef018e0984200807b13c510a62a4860c84c3031c3d88261174a2784214808303d21974078805f07323e6429a83370fb61f743ef91350ef21e0c78c825b1bea088c11780371f5e16ac8a6828f0586055c0ae82711e2a482c7574087810e0812214c08300be031c1dc846b077210a40f48f9a885319740788399066e14d43ee87790f5e096c2128429045e0f5c2918fbb1f723ef403d866313d91ec60418a8f03d21ec2064c04d01912e965d28fab07863ea25d2c3b907763eda4f0c9e101052e1e89785b6951f4abc04149e180be45047c3482186460d2240fc5a717491f8e22e81208f63058c7cc47a382b23c3a3c4c15f1d5503260ba80c88e6f0f5c8c642618e6e0ee413047379f520ed47d1470f88de278236dc4f90a511b3619582ee8d972acc0958b868ba313ec36d45c580ba47e22dfc05324d511ae20191430b523eea222c27f08b908a62d491428107031c1cc807900f601cc04183c30776172c2e281f5045239247ba8f7b01e245f2114c2291c9a394c728844502b638ea222ce5324ce39747258445051e4a7490d846b0ffe27b2235c6570cbe395c8e78e5e888b394c0a5810102c238c2114c22901e208ac1678845108627047cc8fa923be056c78a810123f2052c0138329251908a67c38f891f0610047ce929d1e1e0a3c0a5810102c23aa2041c0c701060e6472a8f7f1f160b3c1148faa859f013c96b422980e601ec72a87b11f1603c44f14083818e08a40414261877e3e82114c39904c208a47248e4b1ca2014c2c8865d0a6a1f648cc8f810ec508a602682291eea3dec32e84011f6108a602685bf1f0e10043e792cb0fda4a7411491991f1e0a3c3ec92b9104214d2130c07307320ee41da82cf1c92392c7298e4f00a616443f185632312396492d81d50fbe16a472e828f0f82456495c8e5b1cbe110413042cf951e01342c885bf1f123e142b1918924b607543ec87df1f260a3c31d87c10b5a074c8ac82311f223e3c22092b91f2a098628f81310961020e04180c68453013c7d992d71f250896950865d0f45020e0fb807307323df439b8c6318be38ec7248e4b1ca206b42c8865d06a64b1429a87e30fb61f643ee91350c76466440f924b03a6470c1c4828f0446089411483fb07fa458c0a58e3101fe098472983bf1c9e3c640198bcf0e62111421680830f11098614783891cb20d4c62f8c63247e11ac72e85a72466456437286ef1cb6397c2b0851f0e1e1b2c36786cd0f0a0b3c2e882610fa51cde6e687371eea3dec32e840100a23ec62c792f08e6f013c2c885bf1f0e100496587ed0e6e46647c787d90a6a16f491a86410cb215742b085631f1a3e547c88f850ba61b5c9534f7d80e601e41cc83b9076a3df471d8e491ca6393c2c88563044238c40809163051e0b1c0ea81210876001a7becfb1151f3dd45478f7d01e2197429a87dd0f5e14842144fb18b7e3e247d88f848b7f4a8432e85be9f6316440278563231208840ea87d9051e18ec9508f0f22c63aaa7cec40125b93e061cc85610ac6396c7279221076a394c9528e508b7f18ec2df4f118b1e) (ReplayFast.packedGroup 6 0x3c462a5927a9ca7161472943f98ae20fe2781c51921f111e63dd84789d53197429a47f787621fda248c49122853a462b287ea9cbf1614024837a9cbb02248ba45db8bb6081272cc5650b16192c72487ea9ca701241bc4487890e120c2724dcd88ae1cca62fc58b0c920ffc62f4dbb808e49d23cfc46922851d262cb922a819309d406444c780d61d821b2c571233903262b781c0809b098c1584009801200dc02684c7217201841dc807d01f63a4472f804d0012131c85c8061006e0d9483783b900fa07d486c903b03d23fd407d8e9125421d9c3a4822b01ca03246e644c786ca41bc263858f0f3d131e1b2906f0f3e40ec6dd84c700be016c7fa8e91254218ec3ec8e56898f002401b836520de40ec263807d03d203ec7fa8e9107460b3a263cdbb0012013481d8399077e425c72b84c70fb23fd431d8057059e074c74882231c5303ec8f7400986ca41bc026903b1c52394c7b581ef03ea07a47e490d91fea0824016859100a61f2c3ab863b248a3a4402d8e5907320ee403d8009217139661b2906f03d23fd481d8e531ed6014c0fa90d90b2207bc7e48e29005a08243e587570c764914748805b03a608b487387590fb636ec94190b91caf19741d185ba9ca738a41b2906f009a40ec0f781f503d23f2486c8ff50aca08242c887eb0eb61d643bc87db0cba03dc2dd825907320e8c11690b921ce12349644e5187360b3a631c04f0c7a4912546c1751519317e95991c0970f2e1c8ce473180b603ec04289e0898f0ea4263903a8797016c1dbc0fb00f90d9602683cb1fea0d9486c83c3076e167463143b78e620eda3f5c02d04124652398c04d0e623f242b7857118bd1cc61b281f321b10ede1db81571ed50ede1b290d920760f2c7fa804d076e42e402b87311d2249143b287590fd6425c0f98fc91c7600d478181c1007204041388275024211648744e3b806609cc0e047eb86ca43640269221249243a478181f304ee3f2401881c08e630d9486c804d076e42e41e183cb1fea1fac71d92490e611fae02b805d207601f40068029007600dc7e48e29041246543f587569c77425c02683c301f638a41f983d907362f0a5e3c053052649f21b2d03b07963fd4026859106ca42e403083b91cb236ec2dc87d90c762f1c0298dcd9ed636f6246919e9b7701342b1856118bf425c91090e8978f16440e9822d1b990d961d1804d06ca425c91090e90ac20f2c7fa805703aa0a4c7b5805d22ce0404398c15d1e050d961e58ff500ae164402684a11b7636f42b1839f240607541498f6b06ca01748b381011e050f2e026903b03da43641e5839907720efc85c90970b1e131e32e87831c521cc47888051098d1cc681d865d0b1e1004263ce91179238ea1e5c1ed21b22f1c02684a11b7636f40f28fc90356159462f827504e643a478192210072116484b8121006a03fc0808f6b1cae0d442c7839f00aa480c78887db0fb244d43989199233a4aac1e5838909d610b4283844d0f6e131a62fc1ed21b207947e4856500be394462f8f029ca307947e4903b03da43642b2805f23161d643ed8e510cba16e42c78e529ca316242d585b90c96439a5e3cbc703da43625e3c04d1ca2488484b8271178e38ee0f28fc8978f158c02f82b5178e38ea728c27100be0ae487481e51f920a242b781ed21b22f1c62fcc5f1c77453c85c4c5f80be3f240f690d9178e49e41d1858f24061f6c3ec875923320704000802d238238a407d8f14856b00d41cf82b503812f1e026839907720efc85c9097240600d462f87da95d71de49434443a2aa16a43344225815a0fca026c04d1f9243440f78e3a836f0c84878404d8886434481d81b7044a013407d8e29043600b41048bc721720e8457583c121b2159432e87cb0b1e39263ac87db0b752bae8688443009a089407d81b7043640ec7148209178e42e41d0852100b600f41ac8e4911722bac7b5815f1e060d9c90891b0978f016c1da92830ec240ec873864f21b219a41d68aec856b1d643ed9202809b01347b58e91044a4344290805d056a013c0288ff5217216c496042b580ba110c0728e5d056a10042018dcd21710ad622180e51cba0174868903b056a43643b090b907420b3c72842b588860394868903b075a197415a404d9d22089422180e521a201342908e5d1d5243647be8bc70742318a5e3c52102ea049c5e34f7d8802318a754c44301ca0894748804d21a2148472e8175024e40ec1d68e4d217201845e38e5f8806373272ed03b07320ed41e090b921b2393620092d29c93049c86890b9093611bc1d08ae88a77134c2954225a12e110c868853b1c5203ec74882251c77058c8374ba5806a15c47c082730f321ce40e04225a12e43441d3822503d23fd2112d03b044a1e7e0fa90d88a7740ec01a8571041246543af87970a760e9c8684443a1a240ec3cf90b91d523f245d28029007a00e401b90971e0638a41ce8443041239325d2d0d10f3e42e41d090d11c921e7c85c8ea91cba43647e4805d174a15c472f4ba59cba43647e48ba51efa3dfc84b8101006a3c0c7c087990e7207041398e3a974b397486c8fc904e22e927c0c44325552e9602e903b00fa07b41e08ff5212e015c2ce82cf006a3a440e08ba50ead3dfe02e8f7f0eca1e740f68ff500ae167492591b307113dfe02e91351efe397e72f90969eff00d4955843b0886)) (q (ReplayFast.packedGroup 6 0x115469f828b04f205bc42a5331835e0b5c17482170aaa270c93180e90ae64cc42e586110782465a998c5730b9a128426c84d10cce351c997c5290a3e257a996c28f2495498e0b5816d24c54ca617482df02da05a42cf85a50476038a983c39b15554c162a48614938700f4074857309c60ba416b84d1138619842e9803b042e4c124e1c03d1a4a00e401d89c2a60b0fc430849c39866465c1ec8cdf19220ba416b82df05ca05b40b4807503da07d411d8d21050603641398c6b01d6270a074d30701d24c14985c03d1a494c160748c331a6a4c1c982820f0076337a982c4d109c60d841fb80e9186634d41ee82d705d2087457a40e9a60e0b5c174821d09c613449858c4b007a0fdc6b7803b260a03a4994932b80ee26a607b89a8a65336141ec839b15c94a660b48aaa81d34c2c16b82e9043a4c1c01e8d6f00764c1426884e307ee312c94c932918fa03a4941807713530f644d4532982da05a47b5807701b54a669859307007633cc01e8d6f189636cc99492990752368a94cd30b260e00ec6798c4b1b664a64994c1691cb2368c1dd8aaaa64f1de412e5325810203a404f530b85ae0ba410e930709c6134401e803b07ee4c149855323873214d2985d30b15e94c86503818314e54c7e3ac8776a60b4c7c9828c4aa63f08241068cf2a63b4c74117822b1a2d4c7627184d909a2137c633931b845a320298bc16d02d2038a983c2d705d2087427184d1260e34d4619931707ea337c10783db26214c5e6198d3505ae0ba410e84e302d613440b681af22c2009c1fb8d2506b60f7469488bd10ce025c41b9317263301ec4855317873e07cc698530d9a0a08ac6385307a60e138c0b584d102da4c34105820d185606bc8b0802707ee30ec1ad8c3f2616246c200839b1846242c98ac07b22594c3698382d705d2087427184d1261a0fdc985931182d605b445d88bd004d223e0b5816d02d24c44013888f03062142988c169111a060c427530d85ae0ba410e84e302d613440b68359004e22fc98683f5117601ec207882aa61b05b40b58359004e151c27184d12629230e0c488c2a60f138c0b584d102da312c9838027035e151c6798209261a35bc988931587ea0dda988cc4b05ae0ba410e84e309a24c441fa88baa623213c04c807b10554c3616b82e9043a06bc6798c4b0412138c268836107ee0f6445d530785ae0ba410e93071a26312c0b6816906b20d6c6b78d85005e167402b930d19e608242b8919526221d5a986d30d262707cc6d153118c7649140e9924318f94c36689835b1b0a0d646b78563261a1e5c78c530d8b3a1f8472b530789c605ac268816d0362009c1ac83f7260e312c98681e519e54c361ac8d6f04120f6445e530789a2138c1ac83f7261a4c1a987ce490f954c3626884e306b20fdc10588bd26170f6c1eb8c3aa6131d643ed85b8a60f4c1c10683db11794c1e0f28c2aa60b082c61551e7a3ce267c0c1898c8f8f13fc18487c68be717cc2fe855aa60715f42bd845ca6031b1c2ec84e4a5ff06cc0d88238a5fb04e409f8026a5f70d641ae83eea5f317ec2f8855aa5ef1a24346855a82830ca428c814102f94bd62a5853f0d2d4bc618d862710314bbe194813d02f146968d28985031226528d2c19f032627e2226c859033e20c21b4c4ed0d060da48d2844ca5c717541e8444d885a129422652259cba13920edc2d505a2076c91242418b06072211ec24105ba08f2970c60107dd4b7e2168786a5b31c6431992d8a5bb11045e652d9865e1bda96bc4fb0a261c5429752a589f64b5a407c6fb0695202621b810a8f6f0c1439183488ea31edc40444eb863a143c37542fb85f613ac3418751101e4a9296bc723226d4b5627886d2868f0c041a352d38e3a4a2295dc4f9251541be27b906ea567076411d46ef85aa0b4416981d904761bbc15752a78e7605c2952c5ed09e20da23e4c4f10f914a76288852ea537144c37c47b78f6e11322fac6a50d5217fc2fa855a8a1b142c286517585f21a0c3684aaba2ea2aaa94bc7bf08f94a361648342a2fb0c2c8be527b89f214aa052c0a9014949d62d285cca4d7187437540a5814a009a92fc0ad0c16477a92dc4d507e9495e2be83788f0b1e14406523589b60fd28f1d1e30dd148be38c8530a2fb13ec8be522b8866042a912c0d1047145f638f917c8a1b186c37541678a1a030c0b35217860643a2909c32506061c5c1a451f9838a47e436b8218a3f3071414251ef8606439a8f5c42f092d2dee3138b7aa3bf4af41fa51b380ca009a7dbc5431f6d46c602d80e2a2fb180c89b5175830628e28acc605015a08728a7c30521cd42e619690b8a2831c8c60d4c118c4e1baa2eec69f1821023e10e808f0bba0f4287dc34305ba0862874c3250e3a0d22531c5ed14c5206e3c2881aa1cf0c841a450d98d3e1ba2868c4d308b941be288906e89d70bd4275809d022b04540b850b981a6490284bc4f70a5941be259852ca077034c11f47bf8f7e206a7fac5ad07253f2674281751ead3f061e884e49f7b29847ddc183158d3ede2a8860c9f630c7c16287d09f5f116430b4fa383b208e27cec5ed1c553e6e2b887ea9f030eec8c34f7f806a032489991a09efb018c87d47738b3a074a2ebc0650bad1cbe28c817c846708cc3b9872e842716442b282129ed7019c9414bc5888e2f1254dc469051e2a6a78ac5912311) (ReplayFast.packedGroup 6 0x8e444b844d263a22d4469802d04122434748875b0ebe1d0c3cb882b1e324c32415c0f70afa00f446c882b00f60ddc1e9932518ea00f493192c0921b31e41158d0e91a7336c1158c60916b174c928444d8052225c16f82e90472020416b889b042e11342a788b510a6082404e8ce911a64b048cb444d8052225c07b82df05d208e404084e302d613440b688d907e226b4226802691b305ac0b68359007a009a44bc2df05d208e40408029187e30bc61180f104560d6c0b5816d089a498c013915500f620b2226c4e309a200f41f88075136e26e420480791369020601482e902d60b7c0b688d9112e08e40408c2f184603c4200822b11ae26e403a802681030b7c17488970472138c46c82d71136085c01480e909a228d422683f1189e0f64486808104124cac572408181ee336c9628c610b3a1004040822b24e524360b5816d004e4c4462b8916889b0b7c1748239146a03dc0b5816d007a498c013855518a64c7431c863f0cc6113445c8c571219113626c82d709a20efc294807b105620f412292850899315e104840118c1314e416807b11a128d60b5816d0736313c01e9263004e155451a924f263a22d446b82092435313e6728c711a0a08244e1c40104562b4a44bc8d905ae0ba444d8217005203a444b87631386314c62783a313a70e6c6b549a780f22aaa4c3c9d3130e02744d34c5382d605b401e8027146a313e98a9298946b0b5c172839907460e8492b8cef1b26115422b82091b52327c1458279116d270e07482d705d2226c10b8573265249fc33091bb232d1d8e17482df0ec5225e1be816b05ae0b940b68c2f185628d48cb803d004e270c62383c125320e8462192492442242c6128c530516225c13c88e29387167402b816d02d20e8c4e18212946b05ac26c84d102da28d461d857d007a0ddc0138399077e15545478c430c22313c331932f18ad28d62ce805702da05a41cd8a8f189e49fc623865d25ce270e3ec863b2486074a46cc2d705d2226c10b802901d2138c26c82df09a20d642a2855307e2184432088d9187630bc615839b00ae167401a8a8f189e49fc3318c4725ce1f6c3ec91350eb218ec8cc918d0f96074c8e1824508160d24297890291b3236416b82e91136085c27184d106b20fc4009802902da05a406d888f1386273e1048ce493870f641cd931891b3154c16b82e91136085c074854509c613441ac83f10c22190401482df0472270c46c931d24fe273c6878d050b1e0e8c229489b805203a427182e902d60b7c268816d035e458401d83f124c6009c4d6889b0472270c07b88d9263a494c3208661139e343c6338d050746100402883e8939f16741158c710736114c63c48d991aa23641ec840118e1270e6178c23137f100411588d8913705b40b5916109c613441f881af0076009c4d6802902d2226c61d839b225a26ce03d8aaa914f21dc0c188a6913705b40b581af0076009c8b0889b03de0b5c16f81690686352c19b88950306217244dc169113526b61ad8169187e358444dc3d910ce060c44d49a5835e00ec0134897912e30fa499c741013d242e2b98661231d225e1ff8c4e884b193c1ff84249047085c309479184122b423b1c23b262d0cf619b833d1ab91cd616b82df068514de29b8735134a09244e74735848a09344d64537934214dc4df4551a28e183a29bc253136511164418189115d0ef69848e9083ab154430a415580ae1e42094c6630b4e473a04ac5d3237900a6014809502c6348204ac029077a34c40b58169012a051c0a2828f05460a9c67f8d43025228d449989210fb644d4485412989be128426c849506b6350c2c8846902d605b40b483ad004e06bc66f856503aa14dc027876d18d6490c0e84095805205ac0b68cb9138604a41ac8095004e06c467f4129894205540b584d109be0474222811a812b32e402983bd1a62164401489c3075a30cc174816b05ae05b41ac9161004e085c66f802d0aca02541da87631a51025602981ad02d2208c42f88b9112e0254094812b0e69270e4e18028946b0eac98549c3997200e40aac1551921242e01e80391a4a1e2c6484029877a34c44858029007a0ea46924029877a34c44858933005230cc27184d1007a00ec01c8d2519be32441f88f1907b21e6439c81c1021e01e451a49338ac61594692804919bd24862c685bc921734b41de8d31186603a4174816b05ae05b44858027035e06c42a38555042e337c67f802d0aca16444908933138616ec3ed87590382468c22b8455192209e469f49c3835e337c2a382d705ca0e641bc845708aa324414589c31a7d24ce07483bd1a6205b40b5890b004e151c2aa82d705d206bc10b81b119fe164466f892105ca190432c860f1a8e1b5c69f893307320de422b8c910516270e13c88ea926705a41df8aaa924330cc27184d11a4a0fc41d484530c821842485cc3309c613441ac8d2507e2147e1ec892a877b30cc07484e302d613440b689c3077a009c1ac835b1a4a34a41f883d90736242c28f83c31a59147e1ac8d250aa615cc26884df0942147c333860d0dae34fc22e8441123d147e25084d909a2351c294851f12410ef69988d2d05ae0ba40d782170aaa06c44e180e90ae630cc27184d905be13441de8d2507e20f6430886670cc234ec11d86f711a624cc3138916877b06bc66f82d705ca49241de8c9106f2)))) (q (q (q (ReplayFast.packedGroup 6 0x5b44d6453780e205b429b89ad842a02ba48bc537073201c417484d905be137c0b6807b015e02c410383d30bf222743b1804b00be016c02e84e30472245c24f80830aca235c420cd611a0a0b3c638476382da02c41e980af040e05ac9318763004e26b42b188d70cba210489688a4935b1974420912d119d1d8e896876291af00d45e0489d99be349401a8c328ec706c416f816925fe311c4d688d71072227498e80bd18d51016202853780e600a2202c071006e01ec45f41a1878601c42b981a124ea06840388573231e0684038857305d20b7c11d8763080a016c98e89b70a6e01bc625c0e705d20b5c4d081f3042d14de07382d705be081c03781f50a6d26de202800b02da26dc103806f015d26de0388405001615cc0d0876300961e6c02d806f09c7138c038816d015e08544db44e389c6136426884df1a2e35cc6c48e51190126de98e82e905be08ec62588a5119e1fb43ab863b0e9203c463348cf81e231c2452c0f118c11fb601a857123291016014803700e206842b984048ec70ba416f823b1a5233fc61d833d005200dc202d2630b990cf669480571a7605a402d805d18d6229465c840504621dac53e87a1025a0e2a0d0c5c300e2198433381a100521e6c0f68763067a34a469d8cff1a4a31ac02b839b0fd90cf63b182e905be08ec014816b05ae05b498e8037069207d419e88cd119e009a0d0c0710016068403788bf82da02bc226c60501610686038866105be138c17484d101ce016c02f8239034222fc1f8931d237226d44db84091371068616f805f00ba0064005801b0cc2136433386f70ae60b5c17284df2442468c5ce85f30cf601bc0fa82ad068a1acc259844d067a0682625c16901be26b44dc4c4785d20b7c8c84c3f8036471261dc5950b3a345a619c07102da02c405783d3040e085466f8571178346748999194950b15c471d49dd801644b24e9c563233922962cb874903a608c463547f18fe21a1243ac875030a22924dfd12d116b03ec01441358462101409a8a7c8487136417482df0486137c24b8cc518b632d46608ccf19aa11b411888b49357060c50749a593a636024c4c00b006e00a248dc4d9024e137c24f82df05d208e46358d2919fe34ec6a189ab046211dc59849178b4e18e245fc4e309a20fc4014805b00c2039c6358c331a4a34a420088be81d30ba416b816d016202d4020821880e303a4625807105d20b5c0b482190e1e26cc48b8c7d13123614200891b00e233cc16b82e502d20e8c1d08da31b2e48849248db70516328c13c8a8511c605d446c805d1995262648d80e91896010c1da8061185d246e03884d109c60fbc0748c4b05d20b5c0b68037043202da48bc07101d2312c17482d7043203ec387c4e309a205b405a80af00860fba038c0e91896138c0b584d102da0104038916107de474c07d80e9189605b4020816b00e234d40d7802706b636140f28d1305d20b7c63e8239137d01c60308d850e1e079468982e905be016c63e84011a6a08e407891b705d20b7c05d8401045608e40388b248e1f1c3c0308d8507464c4a387c0e9189601040d7816b02da4584013835b1ade0e6c6c240e98e1e31f404980e890d3165c32484538752114a41ac16b02da2692387c4e309a2024c1fa816b02da03ac3878403080236cc6c2835b0b52018443491551ade0f6403c802700f620d2434c061007a23641da854706ed1c3e07584e309a2024c1fa82e905ae136426f886900c201746c28ccb117e35bc48b8989043e456c1df84970e1e365a48bc0611b0a05a40388aab1e260e8c6d148bf87b20e6c4ee8071178121a627184d101260fd40b5816d10d235bc1ec8917123521a604982e902d60b5c0b688d922c221a448b821f013a22fa48dc91b147a009c01c816f194530de118859708064862617d26322a930ae54f89fd945a06344fe4a9f8332060c54f40e980b603a2612c00b01c526764ce81831315308e27a82ff0da528d663c83a318e926b64d689ab880610046c44989931226ac04e89dc939f43bc4c649ad89c6136426884df19020ffc63a41a182d211340d085231a8d26a6254812d198906860d0898a934f0e8c72641a18342061c4ce444d82d211321dec5910779268e7488987a63e09624c1c22d251e1d2245ac4051661039e01488b51866039c02d8c6a916b03cc076805b1845226e01a8571116a3e6a29bc3430a6d11368d289cc81031134040839f075635f2226cd611ad60e946b2408181023602091c44112a102061ce8d928053138c2688081036223641f8802905d205ac16b82e502da048c07b81ed03d2079410b889b06b6009c01c807500f20a0c4c389a70752113464b8983021e268a4d3cd6b19de08244d4489b913635ac6778d8107b200bc1048571232a0e6c45ad1332339226e27184d909a2137c32e889711363c6422987990b1e1ce47488fbe91373584672858f1d221594724489787460ea46b04123810206c446c8c3b005205a40f681e903ca311c61b8c2b0752269c01a8563075205ac0b6802706b630fc2c78e570fb644d43ac92ab0382462c21d827102463092226c9cf18750da60898368810311343b1844d010244b2415c3b51ed50206226802911360b5c1748217010220ac447807b1ed5223e27184d909a2137c61f82091f7d20ae03a888e889b020416b82e91136085c01480e905be) (ReplayFast.packedGroup 6 0xd1246bc3231139176e42082e311ad08d611a85da9c770b241a54db783b20c8c8794db3862e1a7c8f288d29b530af45ca4da38e36315a2a8c57b0aa1365e13482ee9b2700e408d4d898a7e1a4a6c2c10704dd36062ba86929afb0c841a24d73803e00440584d6f972a30646b5c69f181d3596190889c9ac3002c08e4d5d808e0a0a032c23f047601948e84d4b802a002c0594d478d6641ca6a1c021002602ba69fc3090d1e13fc3714c45988a2ed255fc13102562afa69dc1b3036208ea69ad0011f06083c6fe4d3180b64742696c57f0c1d1bb634f86ec84071b1c1014d298a92183a09ec13d026e009a619c6c5186527564ea8bb49a4b0c049424d21801603722edc08b0bb5345e60b8c190e022ed2689c42f08ca118425a879a9a1f10dc2724d098a121a7c46984a5085a04c494b4d0583ee017c8a64cff80720472679c32321f11f4619187d099df16b43584ce98a36442237cc59f0df1339602d805f0471336e2a685530c6933560fb8667069511362268216999f05f403190f8999701740a24cc58b86156a37cc5a10df133062d086b0996b003406c4c018c3e3002651c05d0295327e19190f08c87409c81186432049325e362855a83c707dc02f81e288d7017c2354c818a12269213ec27d042d31f6252910698f304ac14d4c7597b212b46054c7189e20f6c3694c6b827e05ea4eac9d5182d319e171828a8b6f0e642db4c618c0a086a62fc30923f10d36300834c98b7181410c4c118a16304262bc6330171314e264925a81af0b6c14140d581ae0352627c06501b9312e87c80851781311e60784a51815311615f8b94988713f451a4c3ba5fa05f261bc2e305aa0a1206ac0d5004d2e360be910b02952a565c6812d1529099e133867a93771aa44dd4c3384ce0bba617c35906b60f125e2c5430a7e1ad25e0c17d21f2018c06e4b25803a052a553d2bf078928d61b583ee93af022c10249d58e1230524dfc51b06621be24ddc6a50ab526de26d83ee8c63179c96a462d8c5a18c42ad43e987360fa2172c3a305c926d60278c36934f03c44d349b389f6497a4d6c3a318bd0ad62b882b48f070e8c3c149a98b1e395a4d2c31b24d510fe0c5843e932f158449044058ade101244bc89713490da617c83688a1f013c922431d8a1e0c72469c31711a50d9601a83648ee7015c3b9498989da45d248dc033178912462d484908fef011c3fb47cd80aa1f3248bc323248101062bf8040921b0c14952480587823c4a400c06d1001012602488049217456c3cd8216863b0c7437448d783b247ea469c50921b1233e289832b0de922fe38d9178916b311462184e4914b0b741688218913b1c8489f488f8a2a1c942974841864e3e8a41fc51b06621bd241dd0f9155520be11d823f010a46ca1f3c33122dd0106020821503910f861f083e709c91d8e2bd809487f344d43ac83f88c130f0494845f980ba458a271c12d02622a6226cc57b245110fe0c1818f1315101613c81c0867b09c430b42e580ae317a121d13513a5068621f81d281cf018c071408180b622d2025c0710342012c040806f0732262401492630f3645540738d7d074e3582073c39b07423592040c04b02d226ca025c98900e205ac0b680810052474c1f5804b0362009c1ad81ed0bf1012e040802902d247440408029131201c44d6804b0732474c1f5889d02da02bc10383d305d205ac16f823901ce090c469882d105e009a121c04b073201c44c48081005226b48e983d307d605b40578207113a039c45f816b080a14dc1ad83bb1ad6009c32e883e81cf233c29b88a4810301cc025c1a109b2137c025802901ce018402e84970102090c6988d29197234b4172846f13ad090e0d0804b0052039c16f805f05d2016c11c82430102018426c84df00ba125c0b4890d05ca265c65a822b18b50b961d183ad1af9090e03084d909be017424b8169136a26ec4d489908103012c014806109b2137c0d0805d092e01c4485824303e60202121c2df00be0ba402d823900c234a467f8c3b06790206014806100b60b7c02f82e90472039c98e8c4b136a26ec4dc837f111d012e4c481a100e2136426f816d015e26b43cd820705ca498c025806100be016c02e849701061014040859f0b42138c48d8242880b05b4057820723a60f4c03889ad113a14dc42042e580e226243cd82e5080a01f22fcd1d300e205b405785f9040e0f4c4d688bf0342020444e876319de35ac29bc57111ad10164c491d300e205b405785f9040e26b445f81a10096018402f805b0102311c271889c85cb01c44c488bf23a605b405786090b9906860d080610772262461742cf815a18320d0c1a1059e01c40b482e500521e6c44b8aaa85cb26240d082cf00e20ba416b82df05ca05a402f805b0472101441d8d0918ea4a84115865d01e21d9c29b8779112e09642be922123461e6c103888f08ae07240f7828690770b3c0d0816907462aaa29bc06f220626d2202c2df00be0ba402d823902d234a463583a308022c94553806f017a27520d0c1a11b0234c4167807105d20b7c202805f00b6245c51a8239121a03c4200806f137110160b480290f36269455542cf834205ac0b68399080a0efc4c485371a62360448b82cf1a1e06c401389bf18f203c4200807b10750b3e48b82cf137e31e248bc05f00b6343c1678c788a6f245c03d8536935b)) (q (ReplayFast.packedGroup 6 0x20ae0e88b0d18d201ec07889b08fab07940f781ad0c761f540e8882a8fab07940f781ad000e1b1c36182230faa34741168dc316f716a431f47d583ca07bc3ea882b9a060a040b18d0c8fab07940f781ad000e08b411182e705c20abc02e87f50faa01ec1ad86c70d8a1b0c0d780dd164a11a41c686a10ab618fc33885831b811f560f281ef05ce0b841578b7e800f18ec17082e71a02348c2c885bf19761f543ed91351e2a0abc6a282952392492c0e8804f1a5631b40038281877236f2003c6c31a5e001c69383b510562e045bd8d3c800f000401d8221000e4684649843b1a820a048f94f158c76348c3ea87db226a16fc65d91990d8e138417684d7099e06bc9548d2f1e2a34ac1ad85ad0cea1e7c2bf85831a4e34dc2b38d409e2b1b0c3b9924b238646fc111828f08d23c52954d1990c761b0c906848f1a561dcc92591c304460a3c78ad23307fe34f23eac5bf19761b0c0d793171a8a1f54697920d091e34ac99686b2835b07bc0f281f30d8206bc3c787d9035a34cc6808d230b224aa46a08583262e35143ea8d2f2442349c89e856308764aac22c803319251f562c892a91a821b1c78a8d270a6a1f542d3931f8c9234f298bc5912552350429a85bd0ac6349c3cf92211a5e499c3248d2b0b5234f20d6c7d90f1e07bc0f281f305c20b9c7548d531a2206b46c18057262e1a743e791c9055e33243b587a1237e11a42fc8ca1994205746a9531783e607943ec8ea91a221e3c0d68d830b3a015c6d7931703a61dac3d091bf08d24c7c992c5a726394c7e6888a8f1b4d4c7636286c30d5d4c6629f86aea62f07cc6d781e51a221b1c3618223045a369c98ac5a70c7d1e7e36386c5035e0d642c2855a8acf159c3cf41ad83e607940f786c709c20bb426b84cf035e0d6c9868d6d035a36bc33a920d0aba15fc2c18d951b4a36ac3cfc44107ae0d8a0d6c1f303ca07bc9868d6d06a20d6c6888d530d8e1b1417086c305ce06bc34e859b052a0abc988855b0aba15fc2c18da51b5619c40d68da70f3e4c4e111863e8f3f344414a859b00c207443b487c30f3e1a820d6c22d0b9e06b2988cd11052a0bac17085a90476369c1168b0d071a0ee45888d9508e2058466485f919414c361ad8d111aa61b1c17584e10d8a0bb426b82e1099e0b9c0d78585076a19d42ad8daf055e16a414a823b1b4e08b4586530b8b1e16446855253860a494a984c05703414c161059194a5ff487495052d5809e08ac0d04df7841637da962d31f04b943de2c090f6a57f158c1cf9202834316440d052a582fa2aaa94cc515251f0c8c0be508ba11642041d390a8a35b015c1168749235a095a845c3a10736422a946c057130549fe02d807ca37f16748df5133806a44ca93ad0b90c71358600b8d60a4e702b410d5133a26605da935c4d30a5929461918a50a4a71c8c36f50f789ee12cc87b4fa384be3e8a8b3c3050e420d323a8c9890d061d426dbc2c91b6d269e02889a697eb14145fa4c1186363042202c031080910e61368438892301ac2484feb85d2012c2f082d7043934ee02b91668267018c099482f9a7620ba1b3c06306cd3f3624692529ccf49ac05b4e618336280a4c8c9911cc23a1c1168e6693233fac4c88fcc8da30bf4368526b803a047292fc2d10561494e0358394a4a3005400580aea49f1234260524589b61334230524386121b8a914c2db05a20a1290dc105023947960d791e4a36f14748db4f7788663dda90cc19b104d473e11691cea3f70d7c2ab854d23f31ac424f51e5836608628f1ce5307e5474e2f0804aa39f165c93851c58aee0de28ddc2cb0e5546e634f8bb0853b478c14e4fd39e72418414c8fd2a36f10fc28e91d7033626020eac54303a946ce04c89f2a34b02ac0134f7784ca3dda813c5470aaa185253dc53f260929c60a4810a93f30b6c0854995831e069c0cd89f8930b15f41b943dd87ba2b92366c09b012e27ea257c6c304c61b32125c51d034e45dc0cd8984848f092c12344ab895612bc5e6424794e229ec12389949fd708bc1158fea932308c481342518a9614fc348424b84a229ac125898e84a3091412889909c07380c1078f88894f129c2558c08964b005459251978aae153435a46978aae151434b5191830629728c7c4ff22fe1b7a88ec9a5223a18c255fd11d0da52a5655f8a94a2df0ddc231426f85920b2c13740d9a2de03642ad4cb580b632d403e42a98afe0722083c2ef0552041a8c6c023029534860068d209a97003400580da81b330fc01080d89a0b09d41398ed0820f041c17bc67704dd045617b84ef022930ee2bd8698868f0b2c1a34a518a3230ea376c3170dd91f5e0878a50835b06b43eb81d085e70bcc3694c799a96395233ac5ad0ce91dee12f82bd18f11d4e29f857f1a0909ee3a9877b04f545e607085b2a0e744ac2e99072a2eb0c2c1774cc58b8e33128b7c01f0032036272bc3251cad458615e829a87c713f427283e308c919e633c843704dd451e0ec912d864e44a221cc4390cf5441e18b86ed0d3e04c48f24d6b865a153c2aa86351a75325e6b58b9484070cb40b48203192e0bba881c54f0aaa18d25fac5090a162fd2879c31f25191bb628486ec94a3044c52850ef835e06c40fb4b338c362cca86cc037016141ce29f86369f4704c46d94f138646395e18183489ca318ec3b94e4d8b9619ba724c31f0592) (ReplayFast.packedGroup 6 0x354c6888d33008a360c02b859d00b2031414782951b5e02cc2d38da70e921dac3d086b308d20ffc1c540b38d8a1b0c3cf80b30d7103166998d5305b20b8406281ad86860cdc5bc40c59a22360c17582e105ce0abc06285a70476369c699822d1aa60b641708343066e2c82062c6c50d861e7c35780b39ada123c1ce8d9480b307cc0f78cc902ae354a022c1f31a6607946888007073207bc0228059045a08ac6d38f6b18f501666888d5319920a4c17382e1055a0e6417580b31ed608ec02c40b39a22354c664829305ce0b8415682eb047201666998d5305b20b8402c4045808a07cc0f28d1103de354c0038399252a36bc14a82e705c20abc69982eb05b22c3411d805986860cdc585404583e634cc0f28d11045a2c346d3400783de07940f982e105ce06b431d80071aa634446998045199202cc6c18059241a0ee46d782af26223f32059c00703e606b431d81ef1aa607946888d33008a33248cc86c300ae16743b9924b237e1d242878223051e02cc23492331b4d01660f981e503de001c699930d06b606b431d8d531a22011466486c705d6138417684d705c2133c0d78b0d0476369c2cb822d03a2016414a86751b5d01666d38d6d1b2a34cc26784dd0afe160c6d28dab08ba110432386691675011636386c300a62f1c14987490b12073c9898da6800f06b48cc863b03de079436382e10d860b9c0038ea90fb644d402282ad00b2164495081c7018a1b1426b86c309ba32f462e8cc700b6073466b81d31986125c02b86b90e92169c66841d38d8e138417684d7099e06bc1ad85ad0cea1e7c2bf8583197e33342b38cd2839b331c26b84dd0d3a0a54933849903a2330c116822919a1071e9508591038e32f462e81cd19ae0a5492581d1198608b41dc8f6b19a10736361920d1986015c3b991bf0e92088c234923319a1071e2c886c70d8603160298bc7243e074c3a48d571ab6088c98a405983ca0b9c17081ef008a0ab40d691990d8a1b0c65b80592616342c02a87cd0712470468e84690d72169c062413382fa037a02cc04503ca32dc0f78d0300b2135c17083b9254901660ad8d0c808b07940f781ad000e3aa43ed9135008a16242c881c7261501160f281ef035a001c31d86c50d86011402c92a124fa0a3c05981330b5a124c35c4133a33218ec3a4927d051e074c11186c30d661b1c36184690712095a059c28f035a18ec3a4919903de0b6417086c30166356c6378d57161a0d0c6a791bf08d21a7c099807b1742066451d40b3835a18ec3a491992392370c5868d8f237e11a42fc815d1951016602281e503de06b40038ea90fb644d48cc86c705d60b6417086c305ce06bc02c8d0b0712470423481cd264a0abc2fc80b3191e1e7c31f8d071236328c0a48d1b004a160c10141cd9a1603161ff8d18816707942fc8c8f1a1607bc68181ad000e3aa43ed87ef226a466401d8d1d247e343459280c500f60efc68380331e321cdc4e98c311a2a0f4c10a80b2818b1b040628d070ac6246c0198d1b255610ec12840c59ca6488421d8d1b0ac219c413b868480b307940f78d03008a06b40038ea90fb644d43a2803b05c20b9c0d78059055e071c0628c8f039a341c1da8813091a058468641cd84420a0468640c58b5234641ad805d0bf2452497e838d02e601fc03e80e5019631a411780c4838f0b9c17081e503de0164157835b00761b1c36284cf09ba06bc3cf855b1a0e160c0e38d1b1236323c2fc8101091a1f8a02cc35b0d8e138417684d7099e06bc2d6920d0cea1e7c686857f0b06341c68a85671a35011602c839700b200040f281ef035a001c75487db226a18ec36386c3044e015c02281cd045a095e98a8d8a839b015c0e681d1051e058c0ae8d7f1936123c2fc404585d61b1417086c3044608ec0e885a7051e1e7c35c8d63091e158c9558d7f08761e2c8d08c9b008a3632113c1e503de073402c8001035a001c75487dd0ef21f6c89a803b0d8e0bac17086c3035e342c0288c69044e088c11d85a70f3e341c4e983d3066e4ad412d825701e6081c8f68c30844f089c685805118d2073402e82d905c20d0c19b8291155623e403e80cb02790a460288c6900f6037c19b814109ae0b846258c3101e6272c1c189c8844f342c0288c69039a0b641708343066e0a4202cc1e503de06b4003863b007606bc02c82270626342c0288c6886274a8402b8c76844f073417382e1055e0b641a18337044e0a4602e816302ba343464785f922920a4447c807d01964bf2148c4b52309089e02b8d8f052a2de20e6cd4f00ae340a02cc2e103ca07bc09381ad000e0b6435d837d0faa20ac05d8281161a14840e683131a06308468e80591a3226c414882270e7a0cd41a18b9e8a430b84175823b0502148459589b19a1a340c16c84d705c2133c4d84b0d85c207bc140835b03e61b1c36282d909ae133c36181af0b5218d42ad857f0cde0d0c4dec52b0d6d14861408b0d1656354426b84cf00f614ac29080f913792c3614082d909ae0b8426782951b3e2cac4d8c07b068614ac290833701f22732415c7d503ca07bc0d680071d521f743bc863b05d60b8411c882b13624a84642829518dd26c66818c690cba03c4943482b839a26c23eac2e705c207940f782af035a001c31d86c705d61b0c3ea8239105626c4950822d16f6320a4d8c6c70d8631a41178b7b1a31))) (q (q (ReplayFast.packedGroup 6 0xd6c6c88359073635ea637c00719fa0094009827104f20484657412386b235ec1af845d02463682634c35d06be371c6e484e498cf25f4380897898bb0d741ac92e0937b26f42988725121206644414c2f833221ca610c845033a220a5e3cba1112a06644264ba1831a2422413c87d083e209a5cdc709121126f65cd89bd0a9a151403d85cc8c5313ec360835d06be18a25bdcb7b10d92e6e4b68845083225025bdc185113d2d560cc88fc8c5305a43144aeb8dfa25f24e9c9d312d9231657589250bda2312575c5e70bd222f24dec595137918463089014892f144424b4a9b86463c0a51dd0191f0e083c70045cf8642469a2cac59514760e9c2e74a3b8b2a0e9c1ad8a3b06b207d482181630b2928ee1d08594937315ac9824833a02e0eac80345cf86b60d641d083ad20ed16561ad835910662a6c0f681f515d62d545bd8fd9137216548458339173516563208a9b0cca199c51d908507fe173c2ca4b9b92120d644198a9b172707d41a54b81860a0c046c049b990660d644dc8a9a96f70e6c4194b55873641125a9c20b0fd918a628a84e48b2b16543144b0d8eb6066499348a7888a229a419c35b06b241d44198fdf03da2c32419c35b06b241d4419905103ea2c32419cb5506b62d4c5c0901505720d6c7d481cb03ee03e415c835b06b241d42b8803516f642a419c834b10652e0615c8b550c820d6c1ac907516a63ea42b880350396009400980e5202a07dc5bd90a906722e043bb875903822a14138811b1dd12e06072825d04b608241158e1701f639ea5bdc6410cca199c85290a3045a082c4c3930496ab0d6c1ac9075073215342a283a90b9a42825a9c35b06b241d40f98b0d87524282585d01520460e7c8044aeb87364022562c30325092a861048e2295370e8c1cd908294770e6c8434a23a4720e2a4e9c5e71255273619690f8939713e497d49bd985e244a314c057045a18a43a449b9873215342a285cc93630c1c0e28c6722192676293852522112656495840b1281262e36185132211246e32589828c2340a423b8f2c8bdf14fc2a486108a73143c29c85ee91370a5411681d0905715942dd47f387b2226a3f8c56f0412261c3f547ef8ade09d419b92c503791f8e3f187ef075a3d3c0ba8e7c8fdf3d340ba8e7a8fc70e841d18fc88fab13dc295479f806a4aaa3c5c4fb24a51dae0638cbc8e9f135c26789bc85db088c1764745a34244bc8c4473d8bce17a457a473787ae24aa2d5c6c705d60b84361863501c216ac11c46bb8b5618fa342c20d15e90fa6028840101d60fa2340c05108024ba22f1c5e30e9d19d622e8585a5ba36aa152c6c50d8616bc15286b08b07135c17092a48acf475c8db899c849745dc12589cd0332262a290c40101e226e224ecd83073635b2249c3ad0742360a220c6710fe10e5e325804f13050e3632e931e85571b1436185af05561ae2189c6c50d860c4a1c1c6c70d8618fa19ac6c50d8633ba189c5ad09161aba176c6c70d862dea148c5a91b05095e87e8b9e844f123c35741d38b3a015c36286c30d5e2a6c35840b38e022e6a02cc2d905c21b0436183430e51011636286c31981001e0f281ef000e0e64022805903a63fd40594203875a0ea46b340b381660b9c17082ad09ae1b0c26e84970d6502ce1cc920d0166394c22b83a31a9e089c66140b385ce0b841568203073e32fc6838d4d0526349c68382eb0d8a0b84361911f047602cc6ba4203a6160b9c17082ad1a9e34ac6858cc31ac616fc2b1863b0fb2080c2dc421588b21a42101c6c50cb6192c6c891e11b15074e02c8045000e0e640f781e503a6080c0e384d709ba127c72992210876115c10a8d5b19ae054c654421585b20b9c14382e1055a08546818cbd1a9e325414c847716a6043c5114215a616085465b8d0b191e346c14b847704ee2d4a10ac295042a334c6448cc30ac209dc33887f3249508562df87690f86085423b822782a6326a10ac2950d82054c5c98b530d421a04653420389ae137424f82e705c20ab41d18d7f1a9e342c6618d8f052611c45c841d380b20114003839903de0b6426b82e1068605f41d482030b0a12740308995072248440e94203997e055c6a641d383a606340c18a2e83a72a840cc89fe839f26540d6d191158903165cb82bf17710166003839900b236f4003839900b24a5402e804503de079406281d30c8206b468685912506073a0d6c2e705c20abc16c83ab1af2341c6a68d27052a06b20e9c39904060eac94181d284070b9c17082af073234346978d511b3e0a545cb864b256e366a0e9c2eb05c208ec17382af1af2341c6a68d271aea0a54325822d1629073e6868d2f1aa2367c6cd8d67052a08b42b1921d03a1031617382e103ca07bc003839900b24a5415782eb0f3e16a411d81cf1a1a34bc6a88d9f018a366a0e7c007075a01120e6cb03169609145dc40c5852a02ce1168b1680b3011400381ef03ca02cc1cc803b00b2071c7299193091e115c0624059873200ec17082e700b20abc2fc80b3232603140e3c3a30752358a062c39900760bac16c82e70b0a0ddc9108287039245641d182d905ce0a1c17082af1a9e34ac6858d8f1936363414a82770cba2d52059c3a3075a35fa02cd30b073200ec361919301ca0e8c6a78d2b1a164c742d38d8b0c9608b4359828f03a22bac3b34045800e07bc0f281f30d86) (ReplayFast.packedGroup 6 0x135c170883a81d3001c26b84cf05460d6c1ae835f19ee0ffc7df40218546154c2a2835b137a04d439287230a4e1494010860f13961c5c03891091b0e36d41ff893b0c9e34da010c14f06060a8c4de81350a4a149c392802101d21784025910905c201642758bc103d244a2275c84d12d903a63ce89cb01d2070c884414f860626f409a85250a4e1c8c39285530a8a1e74056860d038626740b482df029e0d0a0e1c2eb0cfd053e151835b137a04d4292917b004a006c0a782c9106d053e4de81350546149439287230a4e1e74056917b029e0b242ca414f8a9a155c35785530a8a18343198008826b0a8c8bd854d06b6009400d855706be04d426484fb029e0c0c7898349063e1ac40a28697093e1d4442b414f826a13ec2a282a309f245ec2a9801306b2008430a80b70cd61d4438b8e2b0a3e426209ac9bd0a5e144415181c30f1618a48bd854d0a8a009400d85570d5e21440a785950d2e0d2c27587950972173442e914f0269217632c864d21b921460e1831f0f6d1f36151835b21d60ffc86141c38d2e0a8c8bd87510f9a154c2a280250036004c010852f0a2214540a388510c1a215c05b87171c563c147b6816f0385215e2a685570d5e0c0c8f78349063e165409a48518f2a154c2a2835d06b2272c1f8860f015a2136422841916f51d463a8896c8f9b0094009828702351d465758978842b26f42a2855704291a5e1518b930cd904d600d854d229a008407182a306b643ac8618f731d2a04d47fb459591ee25f434f895a88fb13b421681130ea104860908c68869f319c48442a3869e165434b82a312c6272c302835906ba13e41f88d430bc2012c4c587cc869f0a8c4b186970b2a0d3c4e586630c0a0d641ae84f907e2350c2a685530bc2012c4c5863f21ce0c040128013023611f42978511137a209e03d84be88fb15142ab869308f91a5e2ca82a312c61a5c39285530a9a209c8f78e570c7d209e41386970aa6151430a85950546258c392853d069520de0a291fa904f165415189630d2e1c942a9854d060a439c942863e8d2f1a5c48447cd978e0a8c4b185530a9a42e431f479d803600a488482d905d6001c10b46eb926e245420489448d2f308403d892b1282102448942a385462652301cdd507b23a72282c215050513ae1658696888b082c3f743fd8ac600d45c342a38b2a0ff42a9854d06ba0d6415183ef0992180c31f84450623034c4e642a38b2a0d3c1fe819b0546222c37f888885470a8c0cd85950c0a17841a783fd0c32222c4448851109a13a417e8abf09d50a8e0cd85950cc618142f0834f07fa18642a9854d004a180c445888910a218fc28286ff09d20bf4069832d0da6200c40886eb062221740bc8a9b0696439c65182d5054608e239bc8971315165666d85530a9a165496b873713961e7493a87cd032e21123e6c82710cd1e764418183115d1e5643e818311511cde2a985450bc2183427c804b131516562ca860312c516562ca88a68e2f23144b988cb0bd624c22caccdb0aa615342ca46f3973625e233fc007043118ce4e989788b9f173c0f492c68c07069490c45e5864a1c5c89f45958c7212d60698eb087fb069c25a83fd0a3a165403d84c28b2b12d42ca807b12250ff64848445064a1c6c2a9854502d20ff4789834b113a13f430a853d83ea19ba25ac9090e3638ec00d84b50c66008406e8eb1236d12d638d8325117e1bcc28b919688fb0d641af844789fa1192220c32b0a3605f441f82a7069510f60cd888287fb1b0c67443fb8616180c36e434f8a023172143c2cb0695098e1808263058a0a1a091c12109ce15341ad80250036004c2ab8359023a048c7798ee708820d3c21e8883088e13e41cd83fb155612dc0a38ea707fa0c0c87483490d5e0c7c785847711ee04ac45143fd9742066444a43fb896a111c655835b1de632b425085530a9a3c4c85c8b5507f60ff41ff873f1e0e1eec31f883f06621a740be8127091e11f46178900896b0d647738013004202c46f183d901ea20da223c8a70336066478989028883048c441802500260474220819b12c511061ac8ee70aa6151427d84f90c2a1cdc78241238aa615140098021088212d40b78123088e23040cd894909f613e430a8955123e02dc7ce4123896a05bc00983590042385405b84f90336048a25ac5530a8a0d644388851088e0574089904f10ae0b2c42e81a710ee13ec27c88890c2a219c2f690988883220c088834f90e206640c188ff1e262282091c1111291048609081232211070e439812d1099048e0b4852f114d048609184410876048429784bc824311a416c800705ce110421d802500260d646bd8447195e04841428c6f024615b41ad8d910d82320c1cc84b712c625e433f84b51b9616640e1879d237e07a468f41c386b235ec0038cfd006a06ac36085530a8a0d3c89a87590fa60d940e185e507a6081c30a8dbe896b1b0c2a685570d620b140d389088883048c4a883591af6001c67e856d05b21b0c173854d0aae14f413882850f1e0e6425a879f0d5e1e542208dca8f1f244c1ad8d9106b235ec1cf862383ea36c229ec8ef000e33f40d583591af615b41ad8d910d86154c2a6834f004a006c2ab82751abe320c1cc84b50f3e1abc3c787971b9618ec8cc85990ce21f3429e8cd902960a8c1478d1f00ae075c8e182230c4618fc6e24c839226)) (q (ReplayFast.packedGroup 6 0x15a419e83d7000e1b042dd8b870fb600cc89a8c8d06c609fc21d8616867b194c2b4803504164c3a176c0070d8233d46d2865d006a15c41d482ed06ba4b9c3ed91350eb21e7c0e0843b06790d762c6859100120a9468a42ed8026369400386c70d8a161c6dc82ed0b1216442ad81b11a290bb60038cf50ae21b0497387db00d701ac5ee42a1841a30b20e9c20b07ae2bd20aac15503a62d0430d8b4483a7189c30f8c1282ab2fec598861d17ed02560038cf7041636d2022c045012a36c2035c035226a1d643cf8683038101160358d9109ae13740e98da1074a0bb402282a51a3e01ac6c882a11b8a074c6d083a5000e33f42b28154854301ac6c881d31b421b1426b86c309ba0a8468f87f900d636440e98da1074a135c26e82ed9b96125495842a1874a001c67e856500ae0a846e58921245a48fa150c3a506b9074e0358d910746074a10fc22d15a9074e022821f054a347c0038cfd0aca01ac6c881d30b4e37140aac1551a91087e6e58045043e07a40358d911a3e163c6a483f705420bb46bd42a180ba001c67e8565244237244cb8d3b0fb604043ac82a1195d0fde03583a31b21087e6e5806b1b22336410f8d1f07461f3a10fc1e9008901ae0228623043e3fd46e5800719fa15942c6806b195e0a843ac87db0b7219746a4406b843e01ac6d087f707bb14fc1c942a1800e33f401886c50d82070420282710542372210fc21f1af63fd46e580951b6216346a482ed800e33f426b82e10cba1fcc62c82ad979220ea10fcd7b012a0ea46d841e3845a03cc1a7409583ea0112035cff51b96135c17082e709ba12840358d7b012a336424c84711002347c15b829916fa0eac7c08db0812b01ac7fa8dcb012a131c6d84095800e33f46bd8571006a011436286c10b1a0eac3a282212312372465787db04fe040489a83f90f3e00fc21d8c3b043d01ae04a85a31b620eb47fa80950b62168c0f1800719fa36c42b2806b1b95078e6e58d1f0942135c17082e709ba336424c82b708e20a645c8409589423fd46e5800719fa135c26e80951b6215940f189210fb218ec1568cd90932487c4008d1e855b3fd46e580951b62001c67e856503c601ae49087d90c761f6c3ac806b008a001c67e803d03d2347c03e8d4925423a4464380fb18b1078e04a83ad1b61025636386c50aee30fc8aa40459abe0bac26b82e105ce13746a4804500b6017c030805d190e08e468f8d9119b20ab4115829303c6372c24f8477162101166af82ed012a0f7402281ed044f1b1417086c305ce0abc15685a1044d0d1600386c505b21b04173834487bb001c67e86c50d8209c413a8d811b91011604a82ed000e0b6436286c105ce01141a2c5750a0a3602022c0451b96357c00382d905ce0a140f68d1f066b0a545ab4095800e07dc0098db105b20b841a28d490d8a489c6c883350cba0e8c5958bdb173e0914337866d15de17fc04a4335802636c40038d5f1a920b6417083450d8a0b9c32e83a317b62e7c337866d03b243f43b1828485db0bb468f92270d8a135c36184dd066a1fe424a43359b42364419a858305564ac46e54335802606c436386c5074a0e746d88d7b0b4a15dc2ad42ed9b42357c1768cd9066a36441d087e8866b0b8417381cb055a0cd40e5800709ae137424c87fd03ed0bb60e580071abe352416c82e1068a0b9c17687690f860f7494a8dcb055e166c14a81f700261b1c36287fd0b4611a435086711b9215d42ad833711e50f766af8d491b42072c16c82e1068a0bac6c883f707ba371411d822d07420cdc58c41e3800e1b143618cc103c50fde0e58da11abe135c17082e709ba0abc24a85f902c232ba1eec5a70742074a176c6c70d860bb46c880570ee61d248e482231b8a4c546e542eda52a372c2cd8295113607441768dc486bf00e48c9435d8b4e074a10fcd7b1b7e001c67e82eb09c20b642678c59043e0fdc10783dc86b710bc259845c86b30b8c16a8282869f08244d142a38d821b0c39442158026029c8d24123802615fc04a4121802620d208ec11d07b60f5c707411d9c460f648424021831e066c4f940138026211401081a3121103a6196903a804b1464188401b8a261bc2009c07b122610f44b180210c52004c010801b0de625b200dc0130a9a01ec2a285cd087a258c07489bd0aae006c25f86910a220092074c9bd00420d6c1ac85270e6e1ca2012c12109f2009420980e8803710f44b1807b0026008427b860d13161ca434b801a81d31024492401b8c1a13dc2a2855702424424349821505ce0b64003878f0505004e1af807b0026006c01088f90332218a00dc719137a149c151802106ba0d645e381692172267417082d905d6001c92080fb042e0fc4375802501d2102400d88bd1a7a0824628402580422d54436401b8812189c46a4013854619b40fa81ed03e60d3c4de8545004a004c2ab86b10036132427b8691023a048c144867f20e1006e2a680250036155c945852f0a22145435781470a3e1f3415985948d630084314c629178d0d3e010834f0a5e1a5e28a8bc6869f008415184fb069e02e45e3467f8042242416088ee8c67133c26b852e8c1b00840b48bc68a3f008428f88fc8aa70cac37b451f831a227a1a7c021069d13ae17f8170853b097c14e404d863e0132162c32122510136162804c804300841afc43d12c5053e89a8364826b) (ReplayFast.packedGroup 6 0x23447df92fd233d06ae0d58d11189208b43c841ab8aca162c72c85bb18621f7411687af141a066c215402180d600840e98203007a135c170807d21f2004c01e814f0d8e138436284d705c2133c36180d301f6032c1fa81ab02fa0ddc45c8af115a22b9c09e853f25fa189c56d863f15d21ae434f8dc28407008455541d38042135c170818180ba4a92010c1f500d6074c0a782eb09ae0b84010805f00c2017402d828d030208e403780950456080c10585211b0d080e56989a1017e29aa04ac2a118f5008602281f500d6074c01e814f05d60b8410f81e9004201f41468095054a36946c1820b0ad6080c11c89c318f50a9602281f500d6053c0e9821f03d2008401e807d051a025417582e10aca080c11c82a104562b5c10583a31b0d0a861d18c7684070394910803d0d8e138426786c301f60fd40d5837706ea14fc22b82030eb61de41c18223256a0962101c7eb037a315413c8c26812b0bac17086c10d8619a411d872906660a8404a838d01f6080a150cda51b06369c105865723590a3668883a31a1500860e9821f054200f403e80e509c21b1426b84cf0d821b0c26e852b0e9e0ccc16487270c8219a488f849504ba1ddc3ac802122c605241468cf301f60fd2010c4cf09ae14ac150803d029e1384170817d054a0fd41bb80210aba2a543f58c28854b135c170817d099e14ac0a780fb0fc6008453a42a18416124c6cc428d899e13742e04281875a343210fc1d3029e0bac17081e905023694688820b0cae0a347b586691b4e08ec10f428d9b4a195c1058d1105d60b8463d82390456110c56a428183d2074c01e814f09ae0b842b282811a2a082c32b83ad1a1a0c4c03e8d1d01ca16342dc8b030fba19a43bc8f6b04ba43e40c68a788503074c0f4803d029e0bac170828104724a0c04ac669071a0a3456a8b35012a082c2018c7e851b138426b84cf09ba08ac98d428185d60b847b5866904760edc1c6820389c2133c1fa81ab15e62b541168db507b631420e9c14f000e138426b84cf09ba28dc6788cf50abe080c7df81d3075a33b41898cfb03d2163466e85b90fb218ec90f82811965074e26e84e1000e135c2678cf104063efc67a855f146e0bac17081e919ba4b546328f6b03a619a404a823b045a2ca2101c007074633d42af89a90fb246643408c6500b6074c0d580fb010a07a44f08cdc83a7016c0038cf509c2133c15283f5185a0f6c57241ab800e06ac1508cf48357082c1048c4c829f001c17582d9042e1e6c0e1406b83ea01ac6b6814f05d60b640038217040e33c42b8803503d234448ca87570c76074c0d58d8283a746641cd92cb0e6231ea0d5c03709ae0b84030807d01f631ec41d850f074e166c6ca83131b5d053e0fa806b1ada001c67881ab008a138426b82e1099e1b04361814f07360e9c6c18d9500c2074c101828d055a3f340be8cb501f631241f8820907b24c82156c4e1099e1b0453d82a507e10a366d384d705c231ec87c8403045e26ac53e42038cc641ca0e9c2eb05c2080c11f866303a5080e17582e11ed608ec2d8828c829f07d40358d6d000e33c42b880350356011436386c5099e1b0426e814f1b2a080c30a83d306ca1e6439c81c104e21a4c33a420383ea365426784dd0af64c0c2c2414f8d8e1b04361814f0c82193c30791211b4d053e17084d7254a20ec55580f9000e33c43f98c490d821b0c1568da723da080c1e9814f0f590ab6331907306222762101d1ed07a610ac212851d249e360a0e9c203000e0bac27082d9099e1b04156406b8356011400382eb09c20b6426786c103a601ac3318203055b0fc44114203840616ac152c037076d080e02d85aa80d70ea403582a5040501ae035858b075219740038453185a0a9601b84d705c20f2c41d406b8b160ea432e86c709ae0b8436087f307fa20ac1e987db0eb21fb410386150af60ab42b186c100d63152101c00719ee1fcc62841d38cba001c67381d3041230f40f48d07000e339c2b2803704064b541e58c72840700dc6838591000e339c2b281c700c201f407d92ff18e5074e17582d9000e074c10b8ce70aca197401b82031aea07a468382e51ac6018403e80e501f60e5c63942038cc647dc0f48d07000e339c2b282eb05c2088c11c8f6b1ac6071c98441d38cba1b1c17582e10d86074c0e380f9040616a43318f6b0c6e0a460f482388407489c6ba800719ce0bac1708d07047608b41cb89a1069e31cc07d8c3c83a70bac1708aed0cc607a46ba8d07047608b456841ab83ea011400382eb05b208640e98ce71ae2082c57781ab0a7e35b41c981c6835735b40038ce71ae2082c2b5865d099e13841f782eb05b2086436286c10d860a440e38203035635dc03086910d2603e413881bd0eb61de412e83330d6e1ca425992e50cd10a460098d6d000e339c6b8820b0ad6197426784e107de0bac16c82190d8e1b145728aed07b619a461e91bd23da341c96a8c728357001c673856b03561b040e38203062635e42c686710b72232458285e315e9074e26784e107de07d400382ed03a6161c14883d707522f0a148c013000e0bac16c82190d8e1b14678820b07ae195c5728af311760e6c33482910ab5074e0fa82ed099e13841f7800705d60b6410c81d306ba16342c883a907ae2b941058cfb054a33720e9c00705d60b6410c81f503a633c21aec3a90ca6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x363410487ee826700f426b82e1232604ca0d0c03d00be031c334879b01fa01f2063c6c70d861aea04ac0450042011c0e99227000e0b6417082e700be02541a186b7018e49e4141805f00fa076401e803704ae35346a787831871031e85c8aaa812b004c2da9227029e01640d886c70d8a025411b86690afa07742ad4095a44e0b842da814f244201ac02c864105d608fc04a866301da0e8c0038d4f19d636342228d8680d300f41ba40478546489c151828b008e1374270800709ae133c7df8069055a031c34e81a0818f0a8c02384dd000e135c36286c30ff233ea034c00708d211b42378cfb055632ca023c0130042074c15182a1055a06c400386c70d8a0b6426b86c305ce13742b280470b0236ec2ad82830b1216bc2de84950fb61d640348b6116ba07040ef803116a21a7c65440698026074c2b2802105460ab436286c703620a8402385810ab616242de87df0f821f648cc87db0eb21b0400382e705b236ec14186990876137426b85af092a19f414586c300d2031c91f846d00022f545e9838509621f2c0ee84e90da22c9c40188111821031e6a78273193501a60f18d5a808f004c0e9856500420a8c14582a1055a06c40e580070d8e1b1416c84d70d860b9c26e8285008e15f42ad85890b5e16f424a87d917a22f7c5af91990a12077c11380c716fe11b418b829c808f001c17382d900420a1415680471aaa071c6dc40478026001c17382d900420a140e9856505460a2c15082ad0362135c17082b5044e087c2c79203008e1f6c3ec8759233206fc06382b7187232f403481010562009a15bc2752416334a15ac00705ce0b640108285055a2d7a145c2a1055a074c010800709c2135c26784dd19da35442b282b71afe480c3ed8759231632746dd8d9d051603240de802d116a1e6c17242a1855a0a8c0e980210542359c913800719da159436286c11afe0ad4901827105161f6c89a87590f3e1fb421d86990af60b966cc820b1a5d0a8600982ad054606c40e9802109ae0b8415b82e50aca0a846a68d630b1e480c3ed87d90eb246648c580c7193232fc01c80690202009c6938e91187a0ac6042883a85430a846a7858f0aca480c11087db0fb2325417691990ed50a862b286c509ae1b0c26e82a105621f6c49087f91b1d0ac65d2831319350a865d28f7f0aca1b1426786c109ba0ad490182710fb644d43cf843b0626329c15086990af60ac2189c4d705c24a94176c10100720fe2172c00702c6338a15bd22705450ac66528c931952163419e42ad83a60a8c1d69227074635fa151c021000e074c2da81f68543185c8fe845e8517354413a8d9c844f363413a8d4e83a7074c0108045000e0b6417082e70686089c14283450e9d089e00980450042074c15082e105b20d0c36384e10d8a133c36086c305620a2c151872b0cce089c1f782ac844f004c02e86c70d8a15dc01e837903da170c2598227231a156a158c01309ae0b840be86c5008a008415082d906861b1c15182b10aee170c2ad8891031a2372158c04505c2008416c834305460a840098667099e13841f786c50d8e0ab666288df054b238420488e285430b8416c83430d8a1b041388d810546004c138821f00721b1c36285c30b8e156c146c02302350a2e17082d906861d3a140c0071a46338413a8d40843f001c10f8ce319f209dc646421f9ab209d413c8c94842715cc101c6670c1d078e0038cfb04e632a20e9c0211942001c0fb803900be01f40e98d6d1a66354c19b82e105b20d0c0038cf105d6138426781e301f6312410b83f104120f6456e41e39ada354c26b82e105ce31ec41d90f9029e0e9c4008d95091612346d782b119920a5c54641d39aa60b6400382e71b760a1490581571991071e13a8b5e834312545e84181800e3382010c1d3038e01140fa802103d206040f180071a02338469e8c6d071a1594118804f0341078e17084d7254a016c00381e301f634046708d3d186a159443482e51a4e34ac01e8aab0026016c065919f22aa04e493041e380fa340469e803d006e349c4348c3483a707d40108d32838f07d40108d3303d200840fa80450302001c6808ce100d616441c683ad075215942dc8d2f1a4e1f6c3ec831324421d6431d8d451a82101490f8c9319761234951418189ae0b841738d331a02060403583ad1ed616a46978c6d06263f3487c8d45056e32ec0ba829915310606699800719c2159468085910d862f7c2de87d90c7646640c092b71a55060636280570712492c234869f0f7a35120a7c1c7093901ae69983a31a5500860fa80450d8e1b04035814f007a00842be879b24ae2e7430783d30c82198c0c081e9000e0bac27082d909ae0b8426782e709ba08ec0e98c49185a30c4628822d075a22d491084570516315461382791611074e17582e10476001c0e981e319e233741d6822d19da115c646816f1429078e016820903c6344407b822d1306096400289330eed078e104802d1d221d6c3a181e3050203dc22b80a302de323a0e9c0071b4e33dc68c8565077906ae62483a31881060626b82e1030207d403580210f360114363814f0d8215f43078663007a07a40e982eb05c208ec3208b9d07a601f426b82e110762aac06581aa83a7001c6d38cf718a23464748915d042506ae0098aab05c2135c952807d01ca001c27084cf09ba06ac66e822d151e) (ReplayFast.packedGroup 6 0x67c21e86c322050b3e2aa8547036606bc10b82cf23c9133e22184c7892a2412258c0fb042d1116222801e8887110c0574193832621d20cfc3210889064e0cf81931095110e0b486c1088512be38c883e893b07e430f87710f1901662008058892b066443f444d8a2a05f2212c4f923b50fbe28983ee87fb144c96c43f7937e1ca21f7c7190db50f2e25b8530877b1f5427b90d0854b05a415242d983ea0f12158c011003201f2152c6c30662445a151ceab1bb2083c767429787961094472428d891e13020dcc1b9051a0ac4793428d85320a5c7e541b9a00a0a5c798401f803e0c8c057c8ab030621fa022c6fd1349007e00f86c121e2151c2ac8693118e0b641a486c3008a1c9c32080af01b61bec01084e1099e137400880230372409c8c083eb23961192101c0f9108506e600f86c121e2151c2ac8693118e0b641a486c3008a1c9c32080af01b6257c37d802109c2133c51a8927081624f2057c6fb00420e643608555036206bc67c8d1b1a8208241058c551b72409c10983d307d636ac6bb859107f9011600f82d90692231c87885470ab2007c360869309c2133c2aa86fb0e4a008430780af040601144b783ef06d6195c06d8d40815f151c2ac86c10d26135c2678db90d2a036a022c5e912d1007e00f8305008a0b2c1a14045803e06cc0da830505de012c2f0890d02d2011442788c3111901161828343051a06bc152804a803f151c2ac80450372231c226830106821a4c1468333002206bc00f82a3037602bc07d81f50022007c0d781bb015e03942f081b10cde12541de810f07ee21e224ac4951da10a8e2f080db054617a429e89688547221415184f7030622c428a852e889b231c0dc8045036606d417782cb035e0a34152c01902d2008c1648145054a082c645815119610a96648815119710a36008828c837306e446342a3910a066c4b24203840625bc2f5892c840717b42f48922837301144ba85e912d24b440dc41bb8376083c1068f90837737e41058e0681b725d422688ea808b012c88b80db0602080c0fa80448373257c0cd887e808b012c88b830101b6080c1a0884306660044011807b2396011442a88df0306066c44888e706ca0a92022c5470aaa06bc463804510fe06e408786151d6901162aa85470022007c02282790376082443f81b90c2a02dc6ef41bb9d9e409c43f81b98306066c455836512bd01160dc81bb0a8e156434985550a9e06c41518ed120723f3c818860f204e164432083d309264044022879b203a381c1d1816f10bd124e1d48b868547151c2ac86930362082415180fb092612567848efb1d8238dc32d8e5a8927043c43f42a38aaa151c0d88e2d1c4e37846fd8e250c1e196c72d8dd30cda3dac70e83a30545080e1018842876f3e7c80082091c15080e1a585550a8e00440118559035e124c87782031b02046c8368f9f20023b541db8279041221547058183033603ec448891711cd124e877834b0aaa151c2ac82031b02153c2a38011004606bc08d815d072e124c42a83c30336173496888e68927058c77a444d8d0625321cbced51e0209d475a40db81b6257c0cf887e81b7004400f80e5015e036c07c839681b703942aa85470032007c307902709f2223c06d8dce872f004400f80e5015e0e5c7024445836606d418191e523a60bba221c323060a445a21ec303002206cc0d7801f089a4792212c10f10dd0fe627c91de87ef22142f4884e871b1a7c1c643cb8222044c42a419189f61b6c300925a830b06140c381911049061642c818510610ef647885e911d10ede45b810f109d0e5e43f8097118d0e3612f9160870b17c41c286f70992135489b82d50bbd0e1616882dd226e13342ef42e783c645b20e9c6a705cd070e7948ff902b64022003c00705d6070c10b866303a502c600a800b01610e0e19187b686cf13dc1b5913b0972136c22f43658a2a0a2a1b1c32d01a605e21aec32d00250d162ba913c867b1a9c35180948627328c0079192824707ec8a28239222a048c10b42ed8a261c7419286f485cf145c37840138a2a4904009817c85cb0c2436f40c78a2613ec37a80c70ded0ade06486710eae1fd435042b58a26038214bc29705263f42158cf31052a3c72156c3a3084646ac97442ab810a00fc00942a391be043c42f40c78b4e44dc2e980c68543019c1c8429d8a224b0a145c4f90a5d0a162c9889a85031ad425786ae84af175404483d08027004c7be42278026294210fc013231d04f6009813c81ab004c06a41e3802626ea0efc0130be9074e009882e838f004c31641c180264bf20dfc01325f106ae00985f28343004c97b40a5802602920a7c01306cd04d600991cc8267004c8bf412580261b82063c01302490256009855a804f004c013405987464b3c3404047808e3a1c20090a4808f0ffc2018e7a808b018496040218546011404a802103a6011c26b82e1254a031c02f9227000e1b0409a806b00b230d46918ce11a5600b42b292030fb61d648c581c1192609c47d7828080b304d400384e109ae133c26e80590c9614d43ed81331f7e0b64170834307fe488a099c75900d6396461c918b184e00e41769247187901ae01b83ca80b3001c6c58cf70aca480c3ed87591d2238a46284045812a011401081d3008e16d4913814f244201ac02c8641000e068409980e501f606ac1d18d4f19d6)) (q (ReplayFast.packedGroup 6 0x153c16780af122225dc4b58449082623b417382b1067a1114093869d009a23d21a9c531059e10ec14b850c859f0d7448382cf129e25ec1a8c71d09ee4a2219ec35706a611e2167c8810a9e059435f8297015e24444ac85050a12060c45692990706049c4bb84f508c50ac635f850908c50a5e14b84b3129e153c14b82cf2532123c176833d056213cc250835106ae044422587b312f605941ab83550d7e133c3c342cf859e22b2158c33d02ca153c14b84b3094214441a8835706aa0ac4145891d09de044422587b3059e226494c848f12320bb449a86bf0a8d0b3e0c1833c85630a5c259894f067a0a5c259854f0e46125438e816509420d5c1aa82cf056225fc3d986bf0f0e142c4a142cf82ca0d5c1aa86bd059e1ecc3c384cf12f50cf62a78511015e0cf4432886105161c9443d841310d50cf60578861081221aa158c4ef052e1284158430f879a025214bc35d120e0a5c4bd871d0a610a5e1ae8907052e14c4392896a852f14442aa82970aaa02bc48c841b121d0b9e0b2886a852f0b9c21e80af07da0a5a173c4e705ce14b214bc61b0a161afc1a98355052e0cf43d4830f080e02ec209883a85cf0d74173872310b613cc47d42e785ce221c279892e8aab144493d454f86ba241a2a3c50b0f0d118e1ab835308c514de37c85cc8a1b02bc25f450589522562224c35106ae262434184488947128c4ac4479852e11e223dc03d00c201f2222c6bf06ae0d54284881b11a50cf635f835706aa142c19e443d82ca103443240af815e0d760cc8880815f02bc2678881120e11141c18515015e10f4250927b0a621bec392850505fe1a6c24a835c887b02bc2228515120e4a640938383110211ec25b83cb24f61c9421e8505928624bc2068970887b2204483844507064a6409380af08f610f4267c50b127d10f644082ff120e0f2c39286fb088a145425b927b07061a6c24a80af06bb1afc0b2835706aa1e1c21e880306b9125627a84ef12a511ee35f816506ae0d4c4bb893f12b213d42858463852e1eec23d40af920e111494c812711020d5c1a980af092a25ec38e82ed0a620f2c34e84a112b20b3c231847e892b220405784f50d7a111428a89070d364a64093816506ae0d4c4ab89390e3a0bb429883cb0d3a12844a3847f0a0e1252057c907088a0e0c44080af12fd0b3e27a82b186a20d5c16740af85da1a7438e80af0a260ac41a8835706a622cc94c92d30d3614c409384e712a6128425b895d08fe04443dd87b50895125614b87ba88c71ee43d94445856222b21aec35d0c62252a21ec91d10ca0bfc1ae43ed8df614c21aec6bd06ae0d542768787100625ac3188928867b206c28642e789ea13c443242e18e3a14b2167c11108950ac60c188808557345c155870b0e0a307a155cd17177a1bfc5df429786aa0d5c39f4237857a0afc5ad422789f61b8a10fcb6f18161a0c60b42158a2a078e09e817c83c308dc0428c4e83bf11c42368f3682473cdc79e846d1e71001e0038122838f001c0f04185800e06120e1c0070555070600382e6837f001c19e41b3800e0d72009c0070025031e00380c68363001c10a41af800e089a0d5c007043d04f6003813c81ab001c06a41a1800e078a0c9c00703bd062600381c6829f001c46c414b800e07020a2c007037d04ce00381aa824b001c0d040a5800e029206dc007029d03660038132815f001c0924095800e0252013c007004d008e029924c803f05bc6fe401986362062008c0ef097d001e26784950a8e00440d98019004615640d78007120a007c2ab8303040e08646b983ed07a60fac05782c905960ac408d86930732036423184651a2612e4269814b251e159a06cc5470ab21a4c0088023023606bc14b80db1d6e14dc77140af892a001c482801f060606bc0d982190aae35cc1f583d307da081c21e85550a9e151c0d88019004615640fb834b258e0d0c37d831f064602bc06c81890b9a05141cc851f0786070c29b80828313064c41e882903122092003c495120a06c40d981af003e0c0c10c82cf19aa007c18182cf05c2111419f800704462b142aa854f03ea18fc33642e1803e0c0c17083490df614122afc4f7097d156e28a92068aaf06cc0d79277003d15361e185308a8b13dc25c85288a7b14541fe8bc08187030c4f14535865a1382280c5010dc5148633685d30cdd147e25b920e8a2f00ec0fb44d98dae136226bc2691011131e29f8376888726e4105898684d7003c005814a83c305ac0528fea82470c9c0fd823903c21b041858123014a05ac6cb412386161b0419381fb1fd609ac09141918e3e06421c2c2bd1f450d6e3898384853b12cc14e4315860635f2152c4f706b5095e1f28256849f333c5c642038ae61d4a0cfc3150ef5061628b833d0de9031e38a80c6815f133c05788c7030a093c26380078022008c46d90e70642001c0cf4185815e231c12782cf030a135c4298197105906161018185054a35aa127c303098d080e24a88cc836b02b463040af815e231a0c2c185092a224a057c4c7060647942f0804b049e080c0578667036606d4282844305dd141603d8020815f3c4c0574443867e43ba127c30323ca1784025851f08860b3c12785051846200c40881971092304441c451f836606d4361832505dd093e21e8847049e25ba282c825087a093c43c44e18d8245d226bc1b1058a) (ReplayFast.packedGroup 6 0xd5626d84fd06aa11922cac6270b2914b60d3819b193e28ca220c69f144d10f630f8baa86df02b430291e303690db6067829703620db218cd255180d09de01b920084833b3c13982771f1a090481c410782d21b0c19880b9107e3ac4083923c862f1bec62b82aa82cf0c640b3430f8e36110200fc01f1d890136310862500990ac619481e2846b0fcc8b5836f061d041e11a810681cf018c8b480e684cb003461241c18562303a00cc1ad062e00640e082651e25081610287bf0dd90996165852d04ca10f2296c2cb18be0b74878443d887a12d603780a4862f00640e083171aca06b40fd816901d2034c29684b506c6448c0038d84862f070418b8b6f0d5207046d4868d0be206b2346c68d0d522d1c5ca8c151832303c12f861d220d1aa600c81c1061643ca346c01924260702047c4e509fe023a2dec1ff09c916b6056821b03de38c2281d0b1260e424a102c5090d190536389814d061202e4092862f04090dc627781b0803300640e0831791ae06b2188c5190b590bd606980af06c6210409b8201053701d401341d38362074a119c329015e08cc0bc426780920fca00ccc150382006464f81ac803306b40e08019229e1bec18291c705721794188802506c6140c09382671832325c5ca83170dd220743c0829b04be2dba133c01906c6034c2de80af046704dc0d880fc80332c040e083050d5206b419185e501c20d2437d8b6f06e230641338a9b01762d1c35f82f5049207e418d8d39003208cc285825f1711099e1b886b3192e2fd481f86e70492205c59f8b130efe099a0cfc19f06391aa60e0830521e516f63568be8833f205c3bf819e86e30dc46008b4886e3187459941c183822ed2158c4a917b1074e1f983f506e20f3c01341c183322972092c71303a604920a6c2b10e2607040a686a90b791ab62068bfc8d4f13ec391852e8d4b42e48bd82ed0e3a169c78884410d690f5663883d50f0909160fc824525e11436257850d245d16ae17f85090ba904fe920817f25020b7409f81390b551a6628392de8b7714642dd46918e4a3c4a195c2c925a1064e19588cf0dee064c35286a90c56160c33741a18342233a344cd4b24fd05163448144871f1a441c74697930a45cc33746958616181c2ba86e28d230a84348426983f60c9c13446918b52489c11e4205840a20fa2e0c131025a2a420e0c7130562170429f81c08b7b1a940d081450b7919fe33b8a1b022628fa33bc10f02222d8a0e0c62f038119ce067805d25d9180646981310cfd102e3be826687f7102c30043e7807e399a102c6b5017218ac62b883f066205a436186730cee0fec177820513ae0f9a346c1310d3e31f21f3cb2507cd1a06098812d13250a062d382808cff1a7c94b46798cf2285233ecfb1161119ee8dc8b788cf33044525467590222c845df8c111751196e5408627156d18b615f89c68bdb29dc2f68ac88c53260404e898e81a3033406880268c472dcc3e48ad883d707ac336460d81fa00dc05b46018336290a0d2c1a5131917c619185190be1102e0cd840b149517d60c78e608be717ac53145f182fa2a6c09c8075052d083e1078af48137026c8d945e385fe0be44fa45df9492284c3138a648bb329f430d8a828bab1bf488e435d8cce0d7229ec3310a79061638d818489cf123427342158652085223ec4a508f9099e18b82668a9f153c4ea447b876a11ea24ec2cb0c2d124e124849c871b158c249426782620e32092c71305620c242e0812509961b742fd8145037e099a2e0c309024a1b7a0ffc1fd03fe0f422dec3090d1a1b722ddc14b02f916be05280fc8b5b052c0bd45ab814a08722cac61d174d030e4cf80c313810dee01e837a8b1b0c0c8794587a2b6242c10c41858c56061205fcc031696189c60e40bd817a2cdc05f8a808b0b04d410b45838b8e02522b4c59d0715061619281848acf447c2d3923089ff1b642fb8fc08993132491b44d78a864492217c5430a7e47e21acc6ad056507160e283592219101e21784d7080e01f226bc03d0072117a203c05d00c247aa06cc4ff080e1b8c2ef80d8827704ec26b4559864614640b4817d035e023424444298a7e10a2060c4df0181155e6e780b18162395226ec66d0a4218fa060c4dd0cf20bba05ec0c1017a2ada2a7c54f0e1a1c2c60d454f97721c1c5de4547899626da29ac50d107d11262248acc89cf122c273452d83f614d2286c48f2479141601e8b9c89df05ac68744e7937e3dac1f344e18bb2133e04683d0846f133c11b8b78899f08dc2674143828604ec01344cf85822d5a251c2bf1715125615f8b9888f32d6c5de86831759118e4f389ef0d06271221ac4350cf5112e00e84371f8109a613484e081ab146419690f902fa04e406a4449957a1a0c54444458d3a36da21ec1c5221a086c36b8c36880f181c2fb809487db304c2ee8b8e86e70dcc5b6436d86da0fca108c78d0ede08421b9c68318110bce27682f2809b01343e9435d862a07ac162435b93d2065c52d43578b5a2a9a1aac36b09824912140cc3305010d4e1948215010a490219ec4f9111d0b9e2c08372809b22040cd804c859f0a5c87c42b18c560d6a0e9c62f03a50a5e06780cb004d02be06792ee809b25842a782cf009a13b41a9872312ed01362a783530e3a25ec2a787250e461bec14b8959059e0a5c057804d09462442026c5090d7e))) (q (q (ReplayFast.packedGroup 6 0x55c7ad47fba0be056479d453b899614ea3fcd25707f11fde7ef8fed08ee3c7a0efc1df20b11fd6910910e8fe711b42378f648fdf06340cc8a028fdb3d3c1cd8f428fab1f5451847e99556106c3ebc6f90fab06640c18aa28f971f2c28347d3a0920f6470546ed8dda456a352c18d0d491f3e2e0812b15591f2e0cc84e88d4b060c51545818b02089a33ecb370c362d3a291ca5b1762061c56145019ca63574280443d8a4610f4591467b852e4a022dec2e90b79140692b837521fe1402266c4cd25e519e687086792139175626692bc8b5b2dc40898a5285c3144c17042e589f60b922d5c0190349156681e86512069142686190d3074a438a18cc61d0631141e33d82251765124e24984a5833228e2249c673008a2e7a0d7c657207d011648b80cb008a01d40d7431b863611f6209841b17c10c6e5e5840d1785011632086a500f6245c05d8383085a01141b28f1308fa129418d840d17dd0c6e18d840d17da290c57a86fd092512966028c07149616ac5f04045808a11f65e8841317f1011637d8383085a01146028c071496142464082ff102a175487a8be10f1a308c57d85e10b59011637d891701760e0c191842d0a0e104c5ee8bdf1472011418d8493102a103457790f517860c0c61183430bc207bc939442da17210b43ea87d7166d10b62168365217211f2216d0b9085a11f63e587ce885b42e459b84f90f861c7485c8b4f085a2d0c28f87d6885b1f0c85c8383085a1bec37e836516721034597442d8fa610b425285590f860e0c85c8b4d162e11f433e47d788262caa3eac5150d351f4e85c8b3c8f871f0c85c87cc8f9f42e459b47cd833228523e5c40d16591f0e85c8b208f831444392828a8f7f2c0c58386fd16091ef662184d50d351eee29f8d288f6b3bfc7b3815320d1179e5638acd0bce2ac235cd1510d711ece50385e9148917b62f68aae8f5328242f98a408f3f05b40b5808113ba016c013470f825a04c454b41218052048417482d70096178410c870e8f3b0c0c62d479598221cba3c8c1a70f1f066435847878aee15f433747858cae193c32e90d48edb02b430283f28d430f0401e8378856f0a5433882b70d4200043fd876d239114ce28985330a5509162858244827b04f43eb41ad827a06b20e0c13d0381006609e8018843f04f410f42ad827a0ab202cc13d00b11e0609e8c448eff04f44d3477d827a2fa2215c13d08551c4609e87108ef704f45124771827a2dd23b7c13d14b11dae09e8bae835304f40d44769827a27fa3b1c13d16d11d4e09e8b588ea304f457b474f827a28ba3a2c13d14bd1cfe09e8a1c884f04f42134423827a108a39bc13d17fd1cc609e8c148e5f04f45fe4717827a2eda389c13d17ad1c3626b91268e17466c8ca4707a20a163c7bd4705819a050c40f47038836104c51e46ff8332060c54f8a9d081a2a8a37cca31031a2802379c19913191b1e37981990d8d1bce519818d140504ee08f813b097d1bbe8ec86ea8ddb12e472f46eb93a206344cf455f8a2614c42af852e8dd3021407d90d88dc3065c4e846d194661b1e0c18aa48d8b2ef40c681991409155625b8554812b1b1436380948d6304f452e43b7876e082c1068df08d5b019c114467987522aaa33ad22703ed19ce09e8bd88cd704f45ca46478c8e19ac3848701183919ae5dc86fd177d191e60d8c1f0e062ef2305c13d1601180609e8b6e8bfb19d440145f5827a2d1a2cac13d1add153e09e89ea834f04f45da41a5827a305a0cdcc19027b069c0cd8a330bea069409e85f114b5148e2ca854e827b148c09e8a4a8bb302b4898454f963e186c58e452d8ec219a228ec2c90dde43ca061c0bd018513fe2d282b289d3110452d4417a4a23952208c05d028d0fee191872e8723171c2fe436b85a6497a112c4ff177d05e61c8881300ce05e2099c1330cd5078e317866c827b105c09e418f8c16089209ec19b14c204f40f1818f03361ac44fa41e38a5a04f61fd813d0c0211f42fa819b08d214742ec854f14a904f60c78e6103360fec0f1813d01a608cc513413d8c02066c0f185d908fa1044513813d14a9078e1c28a68827b0fec1b5832303360be427482330196078c055813d02fa13242f086d31006204433c8a688823292c2088a388c03066c1fd86d10bb3066c0d38a328a9f1c6c1a58673247a0c3c05c883f0c8e18bc8ab41e3a30201dc26a81e289fb1ab42ec8a7e887b165421e41d389fa074a18bc3170a9d1566284860089ff11a433d44a7894e311a1aec66106b912ae2558c7484d305ac134444b8d8213fa06cc30b01b1028e2ac8a9a814305ac22540038146000c05045d98d5a176236ec6dd1c0608346fb46dd9f722a8481242418482400236cd165139d0aee12f82bb1b651b468b38a668883110453446b184e21ac2366c5e100960f8204dc09b0d9a29ca35fc44f07c1024610080cd079e029c04846b9a1da18d235bd153253d194e26592348c972fc40888a488c8f458c12746438c86194c323864b2189194e8678653218d1ad6744840121511ac629685f48bfb17f433746ad8d5a189c30f8aca8d5b2aec30e8ab48d5346c407e434d86120d32346c3031c91189675880cb066201d42dd43558a963622127c51b06621b0c27e8355049d188e3118b648a5b14b40cd8a1e8c431a7c5ab42fd85fa2b6226dcd2124fd0aa60fb85170551) (ReplayFast.packedGroup 6 0x3e85c809109722aac04884b92422467c08587250642003c16a8343012207d4292921103b242e438e86b304020bac17486fb031203f430681e9047a44840ca881b036e046a0cad1b524b106260fa82e3217206bc90881490d663ddc91584570236206a048d21103b242e40a4810b0e3a1acc190800f05aa0d0c37d81b700f607d41c78aab023606240ac803fa1960e8c853400f8122484401f84f702161c7439283210f6e42e40ec8149032a003c7bb843324560b4c136834300f607a411d91210d261d1a0cad21103b20244190810b0e4a1c740ca41af80ea03420cad0b902921acc03d807501a208e411f81ed100244841bb8aab103617041a8841b0e1e0fb2082cc1d0bba2e5a048c1b703b2042c38e9211007e1c9437d83210f6e42e411180e5066605240d7836701fa008404086b7012210cc915810505a60d0c0f481f507e601241b3921102921acc555811b001206240a884e3032a2bfa0d7c0912422076485c8149007e0c8491582d3068603ec14840918122067e037829a832b182c75c86570be506267b283a31ea5046e908811a820b154494984470a4a0f8201fc4f702161c7439286fb06421edc85c81d9007e0244908803919ca009c0b58119020a06243dd8551032a117429284b900420e5407783cd04261acc555881b09d2060c28b8630832b48442e2845723ea08ec0f48195159e060c53441958ff647a40c184e9143e067c513418981220c846728039004e046490890b90b8a0764085871d09ee1c9437d87bd032a062407d8239047e07740f686b908ae2aac3f18ac3159e2a641c28a8883130fcc22b83f8823713a40c18ac30a2e18845454103801219140d7403f8642339403a803f0642076407e80d1020606dc85c914900521edc08587250c261c7437d807b0042065490882ef0682046c11d81ed03ca062422b845b03921b740b1843483932c0c18e8ad883131acc555881b09d206247d7863103060c7456341898e5e055c2e0411b8bae448458781c903ed00fe01f80b7003a06dc08d410b86420d2416990b903b207ac0ed85d9031213e4145929d099a134c0a483f1021606c20c4c07b031106568a9915483130c841a5834905aa076414885d903b607ac16991ef217203940f781f500ea07a407d80d104763dac0c4906f029248aa0c4c32106920b5411d853105a60d2c1a387b704460ccc30b84bf101249a417683271556065415186410312157433b870514aa044c50f4705821e04440c18a868e07282c087818314d919de305825b0be61ddc3ac870a8c173b241d18ecc8be7096c10487751bae39446ee42a3832a184c2f9860b0f7e0a8c104820b1bbd182e77383a91dfd17ce2d68703083619da2ecc07b06420d240ec81db03d60b4c85c80750bb2024427c828b004e4a742698a708bb301d40ec832103d60d2416a82d3069642e41ba906f029248ac06882908b831fb41d483a31e8110c6096813115250d463e785c1170507ae1908347023e41bc27b834905aa0b4c1a591ef0f6e42e40ec83510d6617cc21881eb0a6214bc22b84b9071e182c2ec81890b8e18c63598aab10361cf427445d996e2448489584c90e7a1762305c1e9047517ce1908347023e1164298435186420d1c1a8811e83d70c841a482d506960a440f585308bb3190435984e9141600242f987b283d70c841a3811f20de0d2416a86b705a607643598431069642e422b84b903d63ef42ec84e9155607d440d45d986420d1c08f81d921721edc2ec8183159e1bf456645d9a0de060c28bca9915860e1456741eb8d6e1acc15c81eb0c3206242e38aab103613a40c18ac31532097c8838ace83d707ac11d41d983b21bec71d42f98892060c9048a66855f047c077909683b303340ec871d1c75076615780cd03b242e434e82f90bb2145a2f3c543263117660c181d8863b1e143fe826104ea40c4328903884c309847c542f9819a076485c8fbb065603320ecc0cd03b20cac53041d9819a182c19087b714ce0abc34e90b9140629a418e881521ea0be4320863103b2290a28bcacf0a2e0c8406687b721722b34320878d184629e42f085d90bcd145e85c880310221c9a0ecc0cd09f20abc19081d9059238ec879926d05aa21049598705103e448428b851f161d1c9e88d8ab68c173ec450f80cd21723ec439e451d902a43d43be87c90c15033671d851d0592076400c82af1f620c841a192c724da0b5442092b3019a169c39381f70a2e07240a1926e8e4f19943934825a05a1914817482389f600623d4c18308911cf60c18a8885fb0be417e42af85920aba2f6c725228110d61db8d34864f10d421c8146855f0c9c8e382d303b20aba2f5c5eb0bda060c3d445eb8e7a2c142f58bec8f270f6478c8793085518fe2e98a7b0c7d1c4e3608712903b165c95645ad96e2043c2d6428385960a0a370c1990dc1166e4ef819714850ade2cd82b68b07170c2c1481b90360e8c1cd9092903741fc1d490b08b17162c2c785911fc518b631689d08ec704443b148198032153a397c72f208a0eb4823472f874e0ea482e46ff8e5e1904209807b0dfd205e3848bec8ffb1ff4835865120c91ff6322864920c51c4e361864700411bfe2498712831b11240c684788d4b1a944fd819915391be637f86f913fa10344fd818d14551f561dc919e887b1fec27e818d087a1f523fdc7fb02c6)) (q (ReplayFast.packedGroup 6 0x11bc2368f3083b71fcc7ab84772195071e105856b045609643bb87750fce18ec29c41ab9e561844238901e831f07ec181832105dd051e7a790a108e242c209ac785104a1924328903680db16c40368511228503664e882c1138903460ae81571d45033e02e8ca324ba051a047c61d149d001e06c8019043a48440c780cf25ae45f4411830b00ea01ec171919f0692001c8ed85310a76117c1de85c50dae023c07083c903ea1e140ee408f8032001c29d8823043a0c2c0c7807500f60d2422f83bd0d1e364c34585312422467c17180d925ae0dfc1348b0f059a08dc3974007861600640c7807500f60d2410e9211233e0b8c03781c701b2033c96b917d1046001c09a802501a20dfc13481491eee08dc047913703b645442cf838e811f10cc41180190d821494912808e826b087409a8007061600640c7807500f60d2403792d722fa208c07082150356145429786d708960d9c10cc0a5052e03f210ac019043a4844067830b044e08640f987fd02ba09b20d5c01922fa063c06c86f8826b01bc03a818f1046006418586c103f607f409a84330b7a149428a913701c6021c07e4007861600640c7807500f60d2410e9211233e0b8c06c92d722fa07d400381fd0632085437c400783d201ec03781ef003245f40fa821d2422467c0e380d9031e4b5c411830b0d82086410b85f704ae1ba4052843309ca14943e381ab059a001c14f917881b3006410e921125ae45f404887230f160f843db80e10a62133434381f505ba0c7c25c80d90d66467c0f485b286ff0b8c8a3831903e607b48af86e904790c6635987cb1035087610e80191046476c18c40d1814a034407e421d904e033c00c84b705c6063c23e41ffa0ca193c7ff413f804a1b1a067c43f06fe209c0c7843d003245f4411830b0d82144494e86a70dae1f5c09f80cf01f6086c10e803b03fe04d221ec0190f1645f41b9437f831e0064411830b087a20141bf86e30dbe0ef422581f306ce01d40378385814a16121bfc18f087a2f3c4118695003245f407282070d1e10fc25c845903ea17341f081ed0b3e0dfc1c28ebb1dae3b149468ed2887f00648be882323b614c439187d6831f00644d987f5031d10f600c921122fa208c18586c1087e1c8c22e86e30c0e116c25c852505c6467c2258451236a10cc21e84b5136111462de858708c9112e00c85250bc2012c360845101de112c12b847f811a03f222dc823003245f421f872308b5117600c921110461a3c1bf826d08b7476c3eb426d8972488422c82e3233e09b221fc019242245f4411830b0dbe14c43e3922108b212e4171919f087b0dfc136408f9fd6208c18586c1003a10cc04744238cbe19348014319803214c439186c6817f02fc18c867c8837195c327906a87e313f4096815487db007400b80e283ff0b740ff910a87c30064391834a8793038421e40a98152457c13243a588360b8a1b1c65d06c50e3e32c865f1ffd0e165b882c117710dfe5b8810f14c10dd632b83d717d50dce530819917710d9e219846486c719248014349973a16041bb433d80320c3a193c82309f60c3a18bc19914a90bd6571872316090b562be91a2855b475c2a786ff0359090e1bf82e28003108c15687ad0002090a15dd2830a59046e51d811b1bea082c70d411b841208347d6410b8cd60af430040e98956130c30b811f043e04f477b40d38d92046a066c0f101ee374201fc3e11739009607490b90216033401280d31d621acc2ca836300f60b8c40984c103ea00fa074d0b90216033401280d31d621bfc39886b30b2a0cb487c836306860d2c16a80e90922199403d82e3098200fe0e0803e821742e419382f52172006418b90b901a60d8c09380251d620aec0cc87530ed6042c38b42bb8e7e1d3c3a2877b05761dba193c019062e00940698eb106c642e400c807b05ea0b8c4098327237607d426085950d661422193c72b0f0216546a3431d8fa60f5c704430fa3ae153a17ec481098a11fa175c44f0a8d064e38c851303250ba6302866e85c70b8c2528b9e85c70ba44ed82e315562f6c33987250646235c1b28691111e0d1c51c8bdd17862bbc27b8b5f05f62f32174c19714710a8e28982a285c7124c55542a38e3a0a2a14dc4cb24d5026e04d8629133104f609e87630e7d09b61368eeb07363b72136c3a304d90a4674d8ea31d3e1dfc717426d87523b6a0eec1dd10662c2a11fc6e1131908ee32e90da84730ddc87b83748427196481641cf84961bfc0e74201865e4a6a0f5d21d0b7d07761be8b0b073a0e9480541dba0b60e6c8274165861e1bfc3984111813a04440cb8a5482231a0c0cb8a66813b2dac0ed8b6716d6287c088816516e6077436786fb03d613b435e821f0a62060c224833d0d222d9456c83c9013a05c43a6869906e6102425b8b5e83bb287c3d481dd03d62dcc5b584ed043e0cf43488b6515b20bf43118a1f101a044404e92a683d7077410081eb089107760ee8a1e84032dc410f8045143e065c4e241eb8306287a0eec19908f1076e23c81db0d0607620edc199143d07660cc8a6683932dc460d8683181906be0cc81a680c748f40318eb08237069440c811b22ed06560a5849e831314640678c6a82371cc408d81a5031200642a78305032e20843b441898b5610fa08dc7210349042e1c28770801f003c048d2c703f60c0c2e781ef0961) (ReplayFast.packedGroup 6 0x4c5b881cf022a407413a8ffa839f020c7cc82a502ba047c757411584162d4c049cb0d141501e62e485c70aee15e400c857307e61cc493980710a7e15d41c980ab15520f3c0fa81ed04ee004c5b88b03012601e47fc82752021024e10580831f423e5c7278f7908d20af4200822b03ad01c62b985770b8e00642bc85750b9201c41f980ab24e61cc455483cf0a8e132414581f504ee067c0098b710126047c2d6839681271cc42238101250217b43eb4071a4e61cc455483cf07e6151c03882a5088e07d40f68277033e040494087d7054649b43868105001101c636483f301561cc455483cf03ea0e24009c73105120f0491480130fad00662e4821d004215e42bb85730aea006436483bb063613242a383f324e6024c08a86b109ea0f240388c23101a1cec275810d07c603a414482cb039d0f261d485e90ea1045610e85c9075200641dd85730aee0c6c2bc927307e6024c08a41f98cae19141ca411594962bec3c681f9101a0ab459b873b1856003c19090f117e604545b3431b8b920c6a1e0d22921e10eee2e483a30752278a00cc5c907520e8c2ba83bb0032153c3c589e480330eec02285c9075215d400c878b149a060c55c401980321cda1ddc5c907520ed65d483b18332292a1cad00f06fe406a10ec5770ae615d42e385c90df608742e883b1074a0ea41da839517c50ed61d48709076a2ea21d8c5c7043a15cc2ba86fb0ba217241d883b58df62e4a1d8c21d0df6191c2898c03074e0a2c5f5439589920a2a1c4c11f0b5a07247804357830e308c5de41d3941629e40c38ae2815f0d5c28a927b065202bc0be84bf026e074a18ec7d307b60c721b6c19914d10d5e28a8329248205f409b836c85030a0437a42e58762373411c839484cf099c5d1413d879e1aa2079c617027a047c10f8de101e63b4211dc617027a047c77b42118cae08ea0fcc1f90492084216cc3ff080239b214dcf3308de408214cc89d034909fe99187110f8a1f7a130c4490316118a110c22103b60e6c73e42219cf60e747424145828a0b920e1c1a10c56154a05ac63d150901e602a8f890f1202d401e8079241601543d18f8880f3070c13f8f91053602d41da8f8707823e2c2c7807900aa3e240f48f7500ae0e243d087e10fc9070e02a8f8902c63e0a05ac29b00f6070c6f78079016a1ffc01b805b06b602148e880d501b902d601b8079053601547c4854f13d2155490886e9016a392c1109281230a1e22110c0c30b9e1baa0e1cf8500f20a6c07a83d90386153c4f4855513bd070e03d829a80f30a6c02a8f8908d2020c03c807701f637bc0e18f8502be3aac06d8f0f08de3e1c1dd92af0d5a3e2c7ba82610b22114a0e1c469010601e414d807700aa3e241da8f8708de3c3c06d878880f301e41e48f8303d23dd423480830442070c7c385970d5a3e3a03cc29b07923e0c23480551f120ed401e8f8708da01e47c986b3178a14cc18741c388d2020c14d8f85038637bc1108f8707761ab414c8f8a84430f247c1829b00aa0df416c41c386ae3c3c1e48f8308d2020c02a8f8903863aac0fa82211f150d5e14d80551f1211bc7c383bb076a201c2348356879301540b18f8880f301547c4846d08de01e47c9429b80aa0f2214cc26108a5060614d849680f30a9c787405584620a6422584b7087a3e2c1df83b901063e147c3805b0ac6163c03c84530b6e37bc3ed87d901f6021489a863b03d23dd402a87b080f30a6422584b70106016c1dc8f87077e3e1421e8f8b0302337c13086590ca23e547c685250a4e01ec03c835b0f0637bc042802702523e4c23b8f0f021213941f284e0846310f47c58299077e3e141dc8f87089612dc041807b03ee158c95f87830fb637bc89a8055135a07847c740559e3237bc02a80571e1e3dd40e181e904623aaa225c299087f01ec1874299887e3e0c21e8f8b07420e747c28f87244207a49068f911eea3e4c33887d5087a3e2c2c88469091a3c3c011829908cd10fe21e8f8b05720e7433a8f86887b2f3c7c383c306fe3e149248eab03ea08c60ae8f82845f060c52441df83be08c4117822b1e4508c671e822d1c89077e78e8f2f046238fa091c12303be414423b906083bf11bc0ef442d8a2649ea215c9ef13be26344f382fb135d1086561818314b5107612c8bac85030a0437b4415807a08e2209cedd02de3842204d09104be43221f0c7f925b50f56298927b09a613e496d83f90dae118492b43c99f12076c1cd825f1f163e1c3048f8487330e6421543af873246721c4c39907110b8e1d782e287570eac17143bd883a0b8a1d6c41505c50ea620982e2874f102417143a388420b8a1d0c3a905c50e7e25482e2873b0e8c171439b87420b8a1c7c39f05c50e061ce82e286ff0e6c171436387020b8a0edc3ad05c5051e0ed814683ff0d8c0ff40a98152352a000c3a300010986966826083d716440f54309861214020ebc59d03ad0d261d4879285070c04141433d8b6a1c1a13bc0fb04ed0c7e027881c86331f0c37f430ba40e0062177c5770d41011602286fe85cb0b9419e42ad885a1bfa13dc55b003109c6193924284d313c41ea424184e209020ebc0571446075a133cbef0e022fb212fc3a705c5059e12f82bd0256044c13d816684b312b4171421d855a1cc210acffb0c9e415a103c20704ce10d2069c72d0e56190406941dd8c22)))) (q (q (q (ReplayFast.packedGroup 6 0x18429d807d1caa49e401d8393244e29ec128853d06ae26c426d8dcf08c5068e0d189de893314142a8866708a6107403085090726467c7fa8a7b08ce126410c855398560e9c3524219827201d410c45518a0a0aac292854f872610722a6c7e90d49151e1bf83a101a2414a2a2c075173914f68af82d1225114be70b839d1c41149633382ab0635147e1cf8046880f119c22d8406883b14bc28f42b18562149218bc259062e107229dc491233d0a36225828c8a7313dc0344537950a18f414245338a6641dc2b690ae8a67158c2b0907c85273f4c14982951eb914c632e865721890bfe10d82fe8a5f076c1cd825f20ed14b612f81db211a0f6c70843ad87520eb44f64527861e05b488944098af644f21abc40903b60e8484442bd8a4e0e6c15e42b18736097c8034187887e112c15881870cb62b3a0c3c357030e17f2158c44b14960ac450a452b8a56076c1ce90a48a57431c1cd90ac8337066c811452985560e4a293d05106fe4112292d01506fe402228fc51f20ea0e74841451f86fe0e8485040638a9a018a1dec3bd00c5006600c806285cb0b9403140af815e018a0bfc17f00c5147689c80628a371744031407980f2018a083c10700c5045608a8062882b105403141818302018a0e1c1c300c510b6216806280db01b403145198f82018a067c0cf00c50f561ea80628a2f2aa403142f585ea018a1f0c3e100c506860d0806285470a8c031426d84da018a0c9c19300c508e611c8062855f0abc031400f801e018a1c1c38300c5145637680628a274a7403145118cf6018a286d2db00c50f2e1e58062899b133403145098a76018a280c5d500c51136226806289ff157c0314425884a018a195c32b00c513ee353806289f31434031435386a6018a00dc01b00c5089e113806289ef49ec03144f58a7a018a279c51f00c513b62a2806287f30fe403143fd87fa018a257c4af00c50fbe1f7806285db0bb4031429d853a018a15ac2b500c506460c88062836706cc03140c7818e018a1b2c36500c50a2e145806289d718cc03144c9a42e018a262d29900c5130e48b806289831b6c03144bd919e018a25cc88f00c512de486806289674b4c03144b1a516018a256d24100c512ae95d8062895341bc03144a7a45e018a252d20500c5125e940806289274b440314491a422018a240d1db00c511f6903806288ef1a6c0314471a2f6018a236d13b00c5119e288806288cb149403144618966018a22fc4b900c5117625b806288b713dc03144538e3e018a228c71900c5112e2898062888f1c54031443f8a2a018a21ec72500c510ae391806288171c7403143c98a62018a1e0c52f00c50e3e295806286f714a4031432f8a4e018a187c4f900c50af612f9042855717bc0038428842308442ac42018402018a146c32f037909ae35f925683c7009c2dd814b13f10706031921109f2147c89d83f500ea495a0d6d2d700c505e603180210df618ca085cf43212611dc83b40f380c208a2075c2bd061e277a031c063035903a63249040809b01343d7842681a7170c0f140638f22475c2a785f101e6018c359859523ae206407480d3055610fc26081c121a503a68eb854f00f603cc19190f10216018c3598595098205e40e090a720c20e740fa90ca80c71e4491e806301e6475c2a786ff0e6203a440c8d250c4a0dec5e2807b22c609ac14691ff01d50dee38d883e86b30ffc1ca424f80ea4712075c24f22dd033606680ea868f15f41bd432593820c645a5430f874a0af44f642ff8dba047457a42f1a44e0d648aa42b18c4e29a214cc16709fe1732125d05d073a41420b8c9c5075a2d9a0b3c013224d043e087854f0e4a277c4f889c70a26278c0b38545074d059e08789f113c6153c1fe89c1064a1c9417f8167068e27120b3c9e70a9e10ac34181670d22267a087c299049627b417f81830a9e1c944ef84f3133e271c1918691068e1b644e2810f085605c4837874d081627a214cc54f04960cac4f6424b93be10344f1423b9eaa11c4861421fa0b605740ab8ef306be3d520dec0130a6d06be834904f071e416a0d2c5650379066e12f81db201505967fe81f52045041e38c810681e703cc3c88165061d03ce1878791059203cc35880250bea0ca488c834b0df616ac0d28233019613d41a182f100ea0ac426a80fb22d61784369880310221e540cd41a5833614743ca40f381e61cc437f830e81e706bc0d286c9028203ca0d7c6b11f6206ba0d3d25718a61cca0d2c1a501ca092c1948298834b153c13d81a481e7087c25e84a7047503a63c781a706621c6c079834701d103ce13d830e81d303cc03d80e881e7368c28d83310a9e312c07941dd881a27b2075cdfd01d6398a0d5c1dd03550c7618e8af48347065c0d18a2a877b13e48b843bb81f60fcc27043a38746097c1cd9078874742141bf90a28713167c18dc0130b990b8617083a106fe42aa170d08d073a41e215ec3a3077a2faa152d13316a5032639c80c8843b0d2c32341d7806a05da0e7cb9916f21c245cb417f922e3ac40bf82270e51045636a8729044e0b44888407986420b841a186d5222101c602b856880331c542e840138032171c2e4801317d60e9c60140138b8e00642e4801313da0eb460140138aee171c00c87310ae62aa41e783f30af215d42e4853f01ca49cc0558071072601e41bf81f504ee) (ReplayFast.packedGroup 6 0xe7c28f8991166d048e0f682b304b23e041cf812303561fdc19b864f05262dda0b2c29d02ca097c023880505fe071415e82591f02066a17fc0fb0792199c1fc425f887a0f220e2c04703da2644402842504b20bfa0b2c29d008e0bbc402825f09a64a4c26a8425061e07b412c81f5038a0fd407d81f32202152c06b816513220bfe1cf852282cb011c177880504be134c94981f5038a135418783f5015a07cc880854b01ae0a7415e8259062e0bfc0b240d7896e2e041a180d71b010bfe5a582ff15ad05962da816502ba3b2a0e2c04705de201412f84d3252607d41f581c507910c5e1cf8b4285ff094c59041c5a2021b5c3dd81c506a90af60238805061e00f40f682ef001e08f407d83c907f20f5433384a4853b0a74158c66507910a762cf804705de201412f84d322024a4a12fc04709ee2012024c0071a7e012212cc04708ce124429c41cb81ca39ec80a8fa9038e3f7a0cdcb430a3e2cda08ec16b08664962023c3c903960bfc02380fb0a1a004408e8beb03360ac432b83a283374a440cd40478396066c0238bcf062d072e0cd81cb0b460af20e5c2ff0636066e02382ff083a066c12f81db1cea03ec7b583c90a1a0d5c008852d17d5066e02382ff0336096407d83c90a1a072a12cce85074239ca0e5c0110a620f62023c047083a0f7c8cf8467053a072c05d8047083a16a411e8259033608ac17f84f70556190c5a543df808e153a1ecc11d17d5011e17f831b04b20a740e580bb05fe168c2cf82b1047a26440238b350c9e42941bf908684b309645e782bd83ea058c15e425984b200e40ed825f083a0f7c0ac845b230a3d0a12cc1db04be09640af8edc84b30e6c12f82ff053a072c05d83d90b46167c2d082b1047a41ec115864f04b10f6617f831a853b0a741ec825f03b60e6c7ed8bcf1fad0f660f6922708390a7614e83d9074210449138fe888232f3c14e43d9853a489c7ec429d85fe10741ec829d1fb10f6620e82ff06fe0a747ef43179ce60dfc73d419b83360e8480442ff87b20f24333843d062e116c24884810a460e7c17f43178792199c21e831705fd0f6620e83d907bf0e3c233919e87b30f2420e8061061e004415d42ff8a02145c1e4843d0cca2f3c1ec81f305fd0f6607d82b103da07d411e8991057a0cdc58d83a716390a762d2831a84b309641cf8b3b053a2d021e3c5a306350e1625483c908be0b9421084a90792117c1728385156e0e140c18a4a870b12a41e4845f05ca0e1419684ff233e090c1e3812d03060d2c16486b309d23d4a1e3c3c908be090c25482e5070a0cb427f919f159e0f1c35984e315321a7c7a943c79c760e1625483c908be0e1417286d0876f0dfc7a543a59566060c52343878a46090c615438585ca1fba19fc2430a450cb671d814885cb10fc167c3c90782116c25f4263898e0b92120c075002204d4167851506ee01a420a84550a8614fc2f587d708161abc004810504c60b245b88397048205741db8702859f00442f582e0821707e4045cf5106fe3d1201dc433097d004637d80210bc200ec19784650022022c167804b021604262728489021209a2167c00d01d5022e006807501d50036008803b065e178437d80210096022c244810b23260034971408b8bc2012c008803b08ca0cbc37d8021011601d4134810902161392134c0cf052e1042128c5fd184508962e285f9007204de1948137059d022e21e8067a3ba08fa013c44103320892008c067002210f437d803b065e1194013808b00421b4424b810b019613bc0cf40c181820e841bf90ae818341f41ce9090814b402c1ce90068117066452583a71485009e8cf86fb004200ec23285e10022012c25f843d0cce114c331850500ce022c013817d0196042c16d80ef2456067a013c0fb01ca1a9429186c5004e029406081511bba0dfc6ed40a5865a05441ec80a4804f016c025802101de00e41e3808d004e3ddc1288269065b0f64150cf41073a3d0a134c157025a04bc2f186bd07b209941ce847508e635a41344265a08641dc83d900703de07a47d08fd70412246a128c4f1018204b42f186d310161e9c1ef837f07423862060cde706fe37a2045c17b0aa5019e008843d00761194377849702fa0cb426d401181d600ec232832f0df60084085801109de118467f803b00220cbc23286fb0042042c277806701fa05ec2a6842b096a184a033c03b00220cbc23286fb0042042c277819f0a4a019c01d854501f6004423084d9065e119437d80210216178402584e50196022c2a6842b0c2626c4181858d01820cfc2a38251014b3b741ce8eda802300ec08585e10096119437d802100220292085c25708fe4b8a052c03b0a8a0cbc052861308561b5c2a68497019612fc1b3819e814b001c05284c5247a1ca2054c0a9070902962a6806f0a4a019c01d8465065e1bec010840b0842001c7db82ab0d5e454404883030a8a12fc05280fd07da09941c281ef0b1a151c08583a5073a04143878f52814b1784025825724ca02920efc183025a077c50783a91425019e29486fb004200ec197846500ce01848aa842908561bba033c169092e05f403382a1065a0e1c24343a58c9219748074357a016193c84742518b5a0e9433f403b807610f42158429072600ec21e842b08520c6c128403b893200ec07542518a0a107201dc4990a0a199c2298663083a)) (q (ReplayFast.packedGroup 6 0x6de0db82a081a3057406841f182ba04a20adc6590caa056a0bec329026e05f20f3c3b71ea906de1d0837f1e9d063e30d861f142d0196181807b03e607d487d80110695005600a806501f6037a04ec2f9013902a60828f4880cb06dc3cf8091064200540fd80650b3e004c04a818f2352352c8ea92c703e20b24137879d05ee0bb489140158606005489881fb06ba085c0f381f1058a0c542cf85d3081618d200ac30301be0fb4354801503e602a20f5c46708ba0dea0e9c12d1335072e840839d212907167328403072906ae28383530da1069e230919e834b3974334419b8a8214fc205800f0c6d065622f817083230f6c342418d9f4e0dfc7d640a5814a0dfc1d09016830f384c1bf8e1a82c3061c0b083db041d061e6ff837f1c01006600c837f0742414a0bac1991415058e116927082bf38441ce8e0c81ab01d41bc4019a08e0e74821400981aa006403d800905c24adc09a400981aa0064320807b03ea059c1c4831b03e607b400485a325ea12fc234815f02c340641bf900c82bf193c20d90e51f8e0adc7f9415ba05a197c10840d580320bbc06a82110cbe084a06ac2ef026a01ec01e83790a8214fc00c8641256e448431c840b035a009406a82ef2442063486b40d5873a197480c401982b60bbc09a807b007a0de42a0853f2442190432b86550ca2084406a80190c69035681885410a7e190425f91210c72102c06a818c82b7190403d815b07120c6c2d181f882b7194409a807b00de195c805837f2506405a0acc12d0891010e0218e97238a0bac92c40f58c7a1012045c08b08ae118422f80f5233e0b8207ac08b08ae03d47a2815703ea412207ac4611f02117c1bf8f5102ae07d482a408b81163a940ac8ef508be118407a8ef91f022014776837f1dbd03d61d0839d1dbe05c4776408b81ea117c23080f502a2056c7b08f81100a022a0adc3a1073a3d140b88f5081eb057c0a88f5881a3055c0b18ea101a20ee41e183bf00f6056c6ea860301ea277a0adc6e9052103460ab80d102c23a7a068c16302ae3a840b8815b07422f3c068417180c200f41314161873a0dfc06888051d39056e0ab8e9c82ab0df4766839b022e07d40f98ecb244208c476282891a0a05c20a3c197144d04a6094839d07423b6a094ceeb06fe3b7208bcec706fe3b22023c079008e429c83f92491de205740fa905880f301e407f83a1073a41fa07fc079008e03fc1ce90a681ff00f403c922101fe394c8d192570aba002409490bf1f66194408b905904ea051c072901f04160cdc96281a4828f464c03e8f5300be07ac7f24117807a495c0348e5303d23ecc7f2901f001219441e980f901da3a0493f80fb18a6045c70f4129873a01e208bc653077a0d3c0cf84bf044606541f640ed81da071a07fc07908ae04a4230843b244200f40a8815d073a42fc7a99059232607a40f782691fca3ecc80f80ff04f200c420287570eba18ec3a592a1022e3a040b780fb1c3d04a61ce8ef080f342c46d78dad008e432c03c837f212600f4282925704d6039e232838480f342c41bf9093007a01e47b280e700fa49fc02f8e8d1fde10042ce81751e2e40ca073d0b100f23d941bf9093007a002402390cb01ca40cc32b80e71dfa115c6e68e5307a63f0c0ab906703d23fbc0e38e8d01f6069c329849f2545039e03c81511ec901e602390cb06fe424c91090df007a00248c990330cae491c77e903301ca00240ae906703d207bc7f78fc3041600c420284430eb608ac3bc8e8d04ba03ec0cc821b1415011e023807903b60e6c8584079808e1284013806108f649e40af8efd07563b92023c1f500f22f3c02340798942009c1cf805d00c2126c1ad40478942009c03e9279007a011c1c0905902c23bc2023d04d02b605847a4835f1dc9009e023802700d2116c2408553008e009c034845b071e112c1e484810a0a00f41bb8259233e01e421e800f224214ac09a85df030613f2013c027084a09641cf8420804f10941e98259233e01e4023802701f61e6c07390a3202a14c4094824b03d207bc0e5412982ba055c09440e780f209648cf802701f60884023879b079210941c3843d073a408c2988401045e2ad2013c07904b2467c023803d01fa009c0f4824b07c210940ae81570252051c00780e7073a3d5a0a3c259233e109403c802703d2092c0ae8157070e04a677485c51e99009e07e8047007a0f8421684f70792109412c919f00f204a4013843d001e0ad4073852b02aa0fc40a3839d1e99009e09483f900f209648cf852f079210b421283870a46405485090a70cba1f5c331852b03360a3c013412984b21094023803d07c203f421686b303560a3c8cf807907920fe4094852b0a5e061c89683870da2074c80a82530335061e12c8425008e00f41f080fd085a1acc0d5919f00f20f241fc81290a56178437d84f7017e06440c341ab801e0b24073926c833709648cf807901ca3f7c80a90a1045a16440e8834f0ece3ea43bc81ef04b60cdc12541238bb64c54091416589462ea2091c5db0d760aca03cc07905620e2203cc04703da201403c82ff047a09647c0819b008e201403c825f084a09642914079808e2014212825902ca171417781f5085a1fec03c8155001e148a03cc04703da059c402842504b205942e281f505660c3c7c0839f03561fdc091864f045a0a4c03c8b148337) (ReplayFast.packedGroup 6 0x13e1d08fd70b22013c0e383a725d501de20e8385097d00be043802f013201bc09083d3083a12fc07380a501ca116c21d8641070a12c40bc80fd087a06c421984e5079a095c170866900ee116408c82250a66025c09181e903de020c0e382a51fad01de20e84bf070a00bc07e845b00de04840738179036210cc27282570cd210f42588075010e0d9c786824b03561f2c11987ee805f039403b802b8072107425f8021010e08bc03a814d01f611b41e7819f07e6198c3b683d302ea029421e8641040a00640f481ef005604a4136811901b6030404b81b7030604f42918223025e1fc41328fab067a00bc1c6402b8c8200ac0b78a0b04123e847d5833d07190536040841d08ca116c0088669077603bc04dc109042d01de20e84bf0df60e1201cc039006e005c03b86ee813339f41d08e70812f08dc1668018807301dc377808702ea005c01c812902de47744c64077883a12fc22d835b010e10f412984b90a420cb40db807705d20e4420b81750d12025c0d0814c812f04b4098868114de025c4fb407786b610f420e84bf08b612e419681b7010e01dc63c868d09c501de0968131087a08bc0e2807702ea026c3468681013227da0e2c43d060a392427141759c320e8470640ff82a606da043c03f03aa0d6a038d24b247201c201fc0bd004e039c03a806f010e113c22a8457029e03fc00985c3100a07d40f9809507c6124c14481b5007e033c1218175040e08dc0c181c483770a24103827304ea06ec1cb400d801a08a207fc0bd010e01d422d837d038a12c425c81830d661f2c07f42299d6603f2109c0f52495021e04380ce840b01d40ab8169842606da043c169010e05ae1bf83ff073a423a043c22901f602f403a8205030605ac0b48185087a199c0fa81f307e6021c0ae823702320dfc1ff8ee0845305a40fe4205830a10f419f416984860df40c280bd004e01d422d80e70df610f4332866300420294170852302d205ac00e8433260213941dd83d1092e1db4112812902ea082c04181ef02ba00620bac17515bd07f61bf83ff080239da0eac243019d071605e8385087a0cfc067400d801a20142708668830b0e1405e4183887e05f20b5c2690a2104f609e846c826f0d640e2412182d600a40d8812080ef012c5f581d50df60d2c0fa81fd02b61324309404b809606140ea86fb0b36097c1c2807708ba0f0c129861917ca2fbc5f38183040a10fc26281371709060e52181831561012e0ea86fb0096119c254822900b61ba40148697092607d416584eb099a0abc129867f1ed604a2114c1d50df6012c25486970c820ccc261823b01ca097c24981f5059607a408f867f025212341148ea31d3238bc72d8e9a848f358493c423b8aae277a114c1d505922ac40958b848097075437d823b0cde08a40c28505083a12fc22d84b9065a06dc1a8868d0592012c724423b83ea203c0ea4229a30e4b24129418583aa1bec23880410c5e0e4c02084ff1a4a0104238818509521e1c009811f0cfe04a20eac26703aa1bec02086a509f20b920fecbef0dfa2fb20eacbeb102e2e8a074c1d501d240d20eac64d0cb240ba0e1c4470035031e16982db018d067614d902a831f08ec854401b82ce0e2400d408f8bbe063c0478a0e832710c4365418b861e144a0acc3270a250536164812281bf42a406cc39d2199033e1d88ba9019e292c0cb818313c62adc13d8821070a0d947898c0506022fcc5f08afb05f62d9a067c43d076903360ce8a2d032e272200bc43f24fe01f40bd8017019d00ee21b803a818701a42308406817b12fc01340878436021a05cd0bb06fe4262043c435063901ce53281991775012e1b58a7b03aa1aba020c27d0526053402082cd00e6178422584510096070c2fd819304b20ff4043826e80e705341498451017201ec1e58041059a09f422581c307fa037c12c857f01060a9c2bd85fb03260d6c276807308c626bc05e80c31cd102f61238209025a37aa039c0df017a01cc0c5824680e738fc0ac8e688083172c03d80b9029a0a4c13e8451089613b41fe866d01be03640fb82a9008218140c9834700e60a4411b814904520d6c066827881b3172c228866d07fa11ac03d80b907fa172c22880df029a0a4c13e844b09da1b9432081c30bf615ec0fe80d90186098423c8e9304fe3a2a130c2c103162a220fec0df01860982083c4031cd502e603d827d029a0a4c05c85fb0bfe0c3408340b988a2112c257923d017218ac0e181bf04c5053613e8451089613b414f84af0662053420481fd038615fc1408289054e1132140c3310072461422641fd83fa114413e829f095e02e431584a708ba2f1414e41fd88a2112c14f84a708ba0cc40b48307050207f403d84f484f31904316868104f10a7e14986c6853b12ac0d6861485271144225827d05da179423883c90516132422e91f11c762f1213ec5cb04f90a4622883ca84fb114433742799e6a379479b83e91c8109861308e6e84df1b0c163830d053d098e59284f484b3114425e4253887a19b2125d07f074242c20cec9e3033a292a0a2c1450a3908c612582530462300a129c231083e278a125c9df17d610645f04231881a103c4f6422fa1660e84840422b887e11340bd821705a20b7407d827d023d085e0db81510251084e0f8810104d1083e3ea8157003107ee3878b8f02562b020fcc3a11ecd))) (q (q (ReplayFast.packedGroup 6 0x9c0118385092e12fc233828b00ae0f1c2a6804d804e0e1425f8513064e01341a5405780c24a0c025404d850e127404e867880972f3c3364037830a008c0008037045e055c0fa905a806f119c01180210002144c26684cb09a205440ab849f006e04a40d782af0596012c33685a70d8e48f401284dc8097008c0008467051605440ab8513006e134401084cd02520abc25481af05960104193861304561532020c2110cde0dca01bc37f006707d48274023804600ae0c2846709520a2c0344023806600f423d807d24fe017c01b81f5005601040268023009501366e6818b2545008e019847b007a49fc03e805f006e07d401580410302021c01180ea805700dc0fa803d00fa11ec91d818100560d6a025d0b303b642a2020c0411f6a3bcc7f38e83218242cc025902080830e74020404b81ea4a82020d0e11d1e3fc47e28eff206a10142ce8c62806f00f403e805f006600dc25482ef03ed00de01b803d00fa017c93f847b0066000404183c924420d6c098812d008238e47798ec304860d8c1ce8f1702a901060a9905b20e2084c7ea4037807a11ec01b80c31d2e373410f835b073e036201bc30f006e144c011c02308f60d6c951802b873e037a011c03d24fe11ec1878001249206041bd835b087e06740158022806f00f493f847b0066033c01b924903021ad41cf835a806f01f402f81f6806700f4729915b08b612a40f7803708f649fc22b835b03e600cc1f780870cda148409186b3031d00de0f9847b00021ed41ce8ef302a6416a019d27f00020dec110819d087e00ae07883ad03a5008e744846f1d05002e22a82e6800300047a58023001600047a5802b1ece0e740ed8f5502e23d7a015c00b000220147a5400b80023d2c019802b0aee002c7aa839b1ebe49248d181ed24423a9c2548f25010e07d40f981671e7e0a6478d82891ee609cc19a400b805600cc0008f4b0ec2461c00584a9238900ae01983d300023d2c7b3839d03b63d547af803d2442018490692b700563dc47b9807d1ede15842c9867101ca19242dc866d0fb61f744b3804d183900ce0008f4b00470efc1e440018002018c0008361008100060198023000100ce7b38ded00963cca011cf670cba3cca000c1f91ece000401186e9006d008e0008f670ac607e41e983990f5a44d41d780331d4e3d9c01180379c8e01647aa83b90791008e01b80fb00b6021469881b301b900060fc8057004603947b3856306c2000426083c5154e10fc03680f30b1234c47928f6f1c8e0c7c8d785b68003015c1e980e51ece158c0fc83b91eaa00041ff84011ede391c0f0805b010a03747928f33044626a48d7877280af03940fc83c9077208c40678f5508021ba4723404b8cba03dc1a44041979e079a015c44b241a4adc378401b8df60e1400d807b0179006e37d81590df600ac00d82b9043900ae15c86fb069600ac018c1410d8d00ae03d8031005609ec01cc04b005f0e9c067402b85721bec1a58237006200ac233802f0d820c9c0a285490b8619b405085a919fe332c07f8128805f006c37d82b9069600ba018c2b90df60d2c11b801b06ca0d34017c6d1092a0afc059402b804e1e1c8d1401b8df6006c018804101a61a5c0178787005500c615c86fb0d560d2c11b801b007200c41b283cb00d100e619380c703d60c2200dc6fb0792006c01740318df61aac15c834b039e0afc368402f8df620fc15c834b06761b4200dc45d0df61aac15c834b046e119c351848b091e006c092802f0b060d1431586f703e648a2017c3fd0d5614843378203037d006e91e82b90df60d2c00d80a5036e0ce45bc812b154900ae35181bf0c5604ca011c46708ba130200bc327078100160528003005601dc1d6800524f2085c0f880cd062600641a090f2800b000c01583ad01f20d6c005805d002e074c0db400380ee01d40118269003a081400c81ef00060044170802b014a195c1ba8beb07b6057c07d80b7114a12b400281488047081400c807700060044170802b014a06dc32b837517d60f6c01180fb02bd008e24b81fb000b0b243eb4003800a0dfc002839d083a00e40f78005005a07a4015807500de029407280770df6008423284bf08b63f6c02b859d00460434018821704d2000c3aa87650ee61d242878223211e39d41f680e101f605cc2598413035209341b9400382420f4c05280e50e821d644dc82e1005e384420982090005008e20e803903d23f6c0f78005005a01bc09083d3014a039403b86fb0042119425f812904da089407780c1036e15bc01187650eb21fac70880fb07ca39d4170804f8cae071a011c005007207a47ed8057014a01dc925874900460a3c84792b900f100b61bf839d1f49001601c81ef000a3e841d08faa800b107425f807708ca1bec010806f0242013c017846d079e067c0ba80fd00720ae41e9802b00ea0294072843b041200b4058875b0ebe1d0c3bc87970006027c0cc816f000a0954094826d0446036c29983ed230605dc132404f807207bc0f483d3014a039417083f301f6195c04c8083038e013c7f040b19f363a4483b4039883a01d400c820f02d100be22d81b107ca4992015c02b005e00e2015c077087a021c00882e1005602c40d183db02e900ae03b801105c2107404386410df612fc21d80e5014a08140158019013207a40f780830ad6013c83b83d70549) (ReplayFast.packedGroup 6 0x3c0f2802b001a198c00b858b004e02940f78019066e000c32080e51fae41ec0b1822d00a6096c0db8775091e18ec142907e802f009c00580050056029400781ef00320cdc0f2800d0022000c0e083cf033e198c32080e51fc242b48e7822d00a6096c0db8775091e04e431d82850a05003e0078005001600ac0068663019e005c32080e5005a3eac1a48fa0802f05ac0ba400f800a002c015800d019e198c0b58005001600ac00680110eda029432080e502ea02c41048092801b0014005806f0052009c01580fd0df60084197807500061184019866907e6138408484e52436085a005c00b03ea000433386650c820014072800d01f6010406783a703fa003c2b58137066e082c12e87770fce1d6490a8b5320f5003e73f84032169003600581f30002199c00283f304360584006820b0412061a006c00507e600bc57a400b83e600043338005004e01540c6800b01f600341f9821b15ea06441eb8df2801b0634106811b06fe37ca005c6650976033a002c00d002e002c013800f1b9a001403a806904720ddc2f3819500f10036006800b001e001403a854506ee448409a4017801a002c013800f1b9a00140198017007a1054034817100de1bec1978377020a113c0a7802103061394363819b09f616341208089016d00360078027000a00cc01580690a0a1bec197844f0cd20084037814f001a1392005c00b08a20002005c00b001e1512005c027003e113c22d86c3001e002c0198017007a01bc2058377029e1b1c2a084e5099e05fa00fc069001f00cc013817900ea003c26f803b04d6194c053819e801f009c0bc8033051601d400f8527001e12fc06a8043007e011621e86c6807f00cc0bc801f00ea149c013800f097e035401f8043806605040a5923d085d00fe00281790066007c03a802724421b340078e5301aa1b1c2a0853f004e12fc0198527061e028c25984fb0c6a04d401f849f09ae3ec409d819e807f009c25f805d230a050c8a582830b5a072477d839d1ddd003e01981790d9a149c013801f000a11840cf811d01fa00fc334813506e611c400783ed015e1acc0828078807f00cc0bc8527004e067c08e84610d9a007c002803f004a003c363403f81fa00cc145830f07da02bc01f840b09620ed41d48372807f0384359843d0f9601e2019c02708ce039c05e401f804e069c1ee80d4800b0014127801f0cce0e1200fc005003e20140f981b4803f15dc0028027049e170c04a844f01ce01d474b85270066009c12784611f02001400f803f03e609dc08d401f8aee0014013824f0b86025422780e700ea3a5c293801f0067010c07e401f800a009c03a8e97049e118492485770b86025422780e70a4e00fc22a85b506c212840cf827705c61e943dc8235094210e434e82c3024e0bf457f4005849e009c18d83b324920d8423080e7089e115400f800f02f201d40028e970a4e00cc021c11d033d00ce1c4847102ce1aa40fa81f3008a02bc3e88e3116e204140238033086a05740dd8eb880672be41218afc803f007c03a8e96803f009c18d80e7089e1c4c002845508c216941c481672492149c01980070386146c11382710092045416b80430d5207d40578237086a282c581801f02060ab412685068067009c073803305be06f401cc729000100ce01380e70e26113c293831b000a010c000838902ce1ca407e806f137e0a3407140058d9a0aaa000c005002e01ec000803308ce0a2c01c4041819e00de16c810720ad00ce03d81848057005c336807b256e0f2403d8385097e144c26584670516005c185866f0cda00ac36380250282062429a85670c7e086424f402b802e01ec1e4834b070a12fc2338519061601a403a828703ea127408f801b091a0fec011c09d00560544011402b9ec60e847a3401b823e085c060809d098604e414b4017870a00ac00d807b0792000425f8467002e191c29a87d68057006c03d83c906960e1414381f5097e119c27d828b023e16b424e81c900d2008e77d83a11dc5006e00083c900f6006c0ad802301d20e1416a92b70149008e32f80008037006c0fa838908450016193807b0a260612000c3c900f60614000803300560d841bf822f000a07b47f340058002123c03a803300560dfc1b0822f03e63ed425490c3006e190481080e5000a42f433080b907ae071c0118e82800b0dfc00081f31f6a0d840fa9185000a14dc779403786fe40841b0822f00020c6c0fa83890b1216940028075217a3f9c8c2822d052a074405a8ef28057000401980370056072a01bc02b000200cc01b802301ca42048098e7900a2100402084270f5618ec8cc804b007e11a4247838b0b32427a025c31b03ea059c2d28005213e47247ee40418c82193c1c4909a806f000401983d3074e20148408385097e11a4247909f03ea00140f68fdd052a01c2019c48d0309008e1c2800100660e841bf90b30046057403a91851de500ce1c2800100d612fc26681c100d200cc0ae8075230a3b9a019d081073a00cc84a402386c20f241e181f5000b416c1bf904e800300dc011800102a2055c02081f5000a018493c8058800b085c00284a9048d010676c904f24f20dfc030821e806f00dc02b8f6b0096015c2668027070a12fc07d81c1004200dc0408487064e008c1e3804107f6013202ccee707423bfa020c3c7008210a41c94057806e)) (q (ReplayFast.packedGroup 6 0x453084191495000600089e30012000400181dd13bd000e00086f3000200144e882a30002278c004800113e227b4285861b0006267c0a0838313d2001c4f7898d0b1a26bc3c688031022320437384451381000e0b98002800b00140078001061e12cc4f840078012000400389ec800b002400089ed0006003c1c18005000f1bf44f740058002271c0038001061e0014279847713d234244f34005800a002400083ac80130004003800d00160024009835b002a124c21e832b05960f040088e4d032e116c2f08a2914320da45104015a3ba0032009c013065600c2009c00d0016051a008c007059d0036000800b001a271a007c00113a10036000832b047d002e003800b087a0f04249800908b6127427584d105961334157800d0222065c52a8a1f022603e4768400d800e0004005843d07820c3c147800913de043c4c6400b8002019a004c47d000f000421f91e6800b00044f14003a3ce000603d80010df60084013832f00de01d40018033233e0e4c241926309ca00140cf808d00210016013800100060e4c2a4919f08c201bc9418dbd0df60084197920d006600740508005000e0dbc05680090e52139c10086a8801302b426280910d5100160138001065e1bec0108003233e00cc1c98549014201bc94192271b7a1d8400481f7000a10f427d84c51a5a04d47de4005800601bc013919f1b7a0bc4006800502ca0ea40624005801a000c0378761250607fc00580050fad0036013800100060e4c03a806f0ec2467c37d8021065e00cc931848309ca4a0c33483e501fa02ec019802700020c2c037800325061d8433485e1019e0cbc258800e8013009c000832f0df60084001919f00660e4c2a480a100de01d4931848309ca0024165800b0bc20f9407e80bb001a0c2c25880cf001f04fc00086fb004e000c8cf8461001e004c0ec82f3100620441b68c110f99004e00086fb0332282c52b82451421003e00086fb177a0944519400d804e000419786fb0042000c8cf80330726152405080090596002c3638005804e000400183930a7e152430781ad004a1bec010832f006601bc03a9263233e120c27283e501fa02ec002800d177201cc0cc8a13048a2922002c02500de000c9418761000a0c6405f8013049a003c1d0900e80270ea45d4400f849a0664047902e801701bc0019283004e36f43b0800507e60aec09a80fb092e1f5a004c0270006467c0198393003a120c230806f1b7a1d8403a800502764bd408f82cd03c613ec0114003801e0c9c36080270016000c18d80090a9200cc03a806f24c6004c00a80fd099e0a5c01d84e4802b00cc03a8009001e004c0be8007064e1b0407d80b7002e125a009c0030016003c18d8009055612dc363400f800607d4013800b00060c6c00482ab0a9200140198179001e0d2c39a832f00ea019400a80fd099e1394084803b098a17ac009808b19fe034200ac0090006003c0328075004e0d2c197873502f2002c18d82ab0b4a0e24002803301ca03ec26185eb0c1a004c03f808902ae04247218f21136a3da2009d04906fe4152007c00b0072002c001838902ce26fc005854d001300cc005800300260c6c2a48389000a00241f980fd03ea003c00a80750752006410a837f1ff2193c825400f89f6003c3074019806630ac0be8164802b000c005800903ea00cc14580fd000a0fcc1c4831b02ce00543dd842b06e50056003800f07ee1f5a007d11906460052006c7bb0856282c0cc8ae08013003c0138009001a1bec01080ab014e002c001830f07a60c6c2d28167000a00cc0728019003601bc07d819f24c600ec27283e5003e040424f80bd010610ec22c802906fe15c401a81d7054a42dc3cc80c920a900a60138009001a000c005831b0b4a006c07d81670066029c0cf803b01ca00141e9800f003202ac03792630df6008418784e507ca007c080849f01060acc01490791fae39c432b80ec805300cc0bd800300160e240b3800503fa0e1c0c9840b021602a200fc01f06fe3ab475e8edf009e38ca00fcebf1dda3abc0278e34803707d400140198006009c005831b0b4a0e240b38005006607d407d819f007608f409b81170202127c159817b03720e940ef8a92801f000c002800f02ba07d47fd837f1ff1003e0138009001a1bec01080ab014e0c3c001800b0636152c1c48005006607d403780fb033e498c01d84e507ca0434187815d006e106c524864b03320d9c06b8ba6801b07cc001400980660a2a001c005004e000c230802b00ea1bec1978021001a46140f88019001e0024163801702961b1a00bc0750066009c00e816d199604240658011811203f2004c00f000a009c0018461001a01d48c28129090a00ac37d8021001600cc2d680970012050c2938010801f0014013800308c2003403a918503e2006401984fb0596185c00d400d800a009c0db81570032085c0018461023e0b2c09f80050016009c01581b702ae00640018461042e047c16580a501ca1b1c192923d04561ca40e686c90492093417a400b80160014015800300ea003407d800f014e0c44022400f800a002c00680fb00561bec0108027065e01bc03a800308c200cc00784ef033e16bc0b683e70135003e0058005001a000c015806f034a1bec0108027065e00cc00883e506e1003600580050056003433180cf02d6005c1d080050016) (ReplayFast.packedGroup 0 0x81970012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29645 : (runProg 6 (evenMask 217) (s29645,get4 s29645 0) p29645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h60 h68 h76 h78 h80 h84 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R Z7638 u88 88),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R Z5069 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1984 40),(R Z5831 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2774,(R Z6973 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4179 u60 60) u78 78) u124 124),Z7740,(R u1 Z195 1)⟩,⟨Z1353,(R (R Z5232 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2214,Z6154,Z2214,Z2214⟩,⟨Z2953,Z7143,Z2953,Z2953⟩⟩,⟨⟨(R u65 Z434 65),Z4532,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1527 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),(R Z6404 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3268,Z7284,Z3268,Z3268⟩⟩,⟨⟨Z776,(R Z4751 u78 78),Z776,Z776⟩,⟨Z1773,Z5671,Z1773,Z1773⟩,⟨(R u113 Z2556 113),Z6578,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3579,Z7497,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3890,(R Z7659 u88 88),(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),(R Z5131 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z2049 40),Z5902,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2801,Z7016,Z2801,Z2801⟩⟩,⟨⟨Z271,Z4228,Z7776,Z271⟩,⟨Z1393,Z5263,Z1393,Z1393⟩,⟨Z2242,Z6212,Z2242,Z2242⟩,⟨(R Z3023 u60 60),Z7181,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z509 u76 76),Z4604,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1581 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),(R Z6450 u88 88),(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3305,Z7327,Z3305,Z3305⟩⟩,⟨⟨(R u16 Z793 16),Z4799,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u40 Z1823 40),Z5716,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2603 113),Z6652,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3649,Z7522,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R Z7684 u88 88),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),(R Z5161 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2150,Z6068,Z2150,Z2150⟩,⟨Z2840,Z7057,Z2840,Z2840⟩⟩,⟨⟨Z310,Z4344,Z7795,Z310⟩,⟨(R u12 Z1425 12),Z5299,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6258,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7224,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z557,(R (R (R Z4640 u60 60) u103 103) u124 124),Z557,Z557⟩,⟨Z1645,Z5573,Z1645,Z1645⟩,⟨(R u113 Z2507 113),(R Z6484 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,Z7353,Z3373,Z3373⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4823 u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u68 Z1860 68),(R Z5753 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6692,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3729,Z7553,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4151 u78 78),Z7716,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u29 Z1267 29),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2185,Z6114,Z2185,Z2185⟩,⟨Z2867,Z7100,Z2867,Z2867⟩⟩,⟨⟨(R Z351 u103 103),Z4434,Z7841,(R Z351 u103 103)⟩,⟨(R u93 Z1492 93),Z5460,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),(R Z6356 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3208,Z7253,Z3208,Z3208⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4699 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1712,Z5616,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6534,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,Z7383,Z3496,Z3496⟩⟩,⟨⟨Z979,(R Z4877 u103 103),Z979,Z979⟩,⟨Z1956,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1956,Z1956⟩,⟨Z2734,Z6914,Z2734,Z2734⟩,⟨Z3799,Z7599,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R Z7645 u88 88),(R u1 Z18 1)⟩,⟨Z1107,(R Z5098 u78 78),Z1107,Z1107⟩,⟨(R u40 Z2031 40),(R (R Z5840 u60 60) u124 124),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2779,Z6982,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z227 65),(R Z4184 u78 78),Z7751,(R u65 Z227 65)⟩,⟨Z1357,(R (R Z5244 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2222,Z6172,Z2222,Z2222⟩,⟨Z2979,Z7157,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4544 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1533 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),Z6414,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3279,Z7291,Z3279,Z3279⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4760 u78 78) u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1789,(R Z5682 u103 103),Z1789,Z1789⟩,⟨Z2575,Z6586,Z2575,Z2575⟩,⟨Z3595,(R Z7505 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3982,(R Z7671 u88 88),Z35⟩,⟨Z1153,(R Z5136 u78 78),Z1153,Z1153⟩,⟨(R u40 Z2055 40),Z6040,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2810,Z7029,Z2810,Z2810⟩⟩,⟨⟨Z285,Z4240,Z7781,Z285⟩,⟨Z1402,Z5271,Z1402,Z1402⟩,⟨(R u12 Z2251 12),Z6228,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3043,Z7202,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4611 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1591 93),Z5547,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u104 104),(R Z6458 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R Z3312 u124 124),(R Z7333 u88 88),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u16 Z801 16),Z4804,(R u16 Z801 16),(R u16 Z801 16)⟩,⟨(R u40 Z1830 40),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2613 113),Z6662,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3682,Z7532,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,Z7692,(R u65 Z71 65)⟩,⟨Z1205,(R (R Z5168 u78 78) u103 103),Z1205,Z1205⟩,⟨Z2157,Z6080,Z2157,Z2157⟩,⟨(R u40 Z2846 40),Z7082,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z325,(R (R Z4359 u60 60) u124 124),Z7820,Z325⟩,⟨(R u84 Z1444 84),Z5308,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2313 109),Z6272,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R Z7229 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z561 u76 76),Z4656,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5580,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R Z6492 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,Z7360,Z3385,Z3385⟩⟩,⟨⟨Z934,(R Z4851 u103 103),Z934,Z934⟩,⟨(R u45 Z1873 45),(R Z5764 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2670 84),Z6708,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3738,Z7559,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4158 u78 78) u103 103),Z7722,(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z6120,Z2189,Z2189⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7115 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z356,Z4454,Z7846,Z356⟩,⟨(R u93 Z1496 93),Z5467,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6366,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3234,Z7258,Z3234,Z3234⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4710 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1737,Z5633,Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6545,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3503,Z7388,Z3503,Z3503⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R (R Z4891 u60 60) u124 124),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1968,(R (R Z5808 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2749,Z6923,Z2749,Z2749⟩,⟨Z3823,Z7612,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R Z7649 u88 88),(R u65 Z22 65)⟩,⟨Z1119,(R Z5108 u78 78),Z1119,Z1119⟩,⟨(R u40 Z2035 40),(R (R Z5857 u60 60) u124 124),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2783,Z6995,Z2783,Z2783⟩⟩,⟨⟨Z244,Z4202,Z7756,Z244⟩,⟨Z1364,Z5249,Z1364,Z1364⟩,⟨Z2233,(R Z6186 u88 88),Z2233,Z2233⟩,⟨(R Z2993 u124 124),Z7165,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4579 u60 60) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1557 29),Z5526,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z6428,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3289 u60 60),Z7309,(R Z3289 u60 60),(R Z3289 u60 60)⟩⟩,⟨⟨(R u16 Z785 16),Z4770,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1813 u103 103),(R (R Z5695 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z6600,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,(R Z7509 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R Z7675 u88 88),(R u1 Z43 1)⟩,⟨Z1167,(R Z5144 u78 78),Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z6052,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2820,Z7039,Z2820,Z2820⟩⟩,⟨⟨(R Z295 u78 78),Z4246,Z7785,(R Z295 u78 78)⟩,⟨Z1409,(R (R Z5282 u60 60) u124 124),Z1409,Z1409⟩,⟨(R Z2263 u60 60),Z6238,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3047 u124 124),Z7208,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4616,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1595 93),(R Z5560 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6470 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3319,(R Z7341 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4814,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1846,(R (R Z5740 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2617 113),Z6672,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3694,Z7536,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4132 u78 78),Z7698,(R u1 Z101 1)⟩,⟨Z1215,(R Z5173 u78 78),Z1215,Z1215⟩,⟨Z2166,Z6088,Z2166,Z2166⟩,⟨(R u40 Z2852 40),Z7086,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z332,Z4382,Z7825,Z332⟩,⟨(R u93 Z1484 93),Z5421,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6280,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3181,(R Z7235 u88 88),Z3181,Z3181⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z4664 u60 60) u124 124),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5588,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6508,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3458,Z7365,Z3458,Z3458⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4856 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1920 u103 103),(R (R Z5776 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2705,Z6890,Z2705,Z2705⟩,⟨Z3765,(R Z7576 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4164 u78 78),Z7731,(R u68 Z174 68)⟩,⟨Z1307,Z5211,Z1307,Z1307⟩,⟨Z2199,Z6130,Z2199,Z2199⟩,⟨(R u49 Z2895 49),Z7128,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u40 Z363 40),Z4462,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1500,Z5472,Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z6380,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3258,Z7263,Z3258,Z3258⟩⟩,⟨⟨Z696,Z4715,Z696,Z696⟩,⟨Z1756,(R (R Z5647 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2532 49),Z6552,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3538,Z7396,Z3538,Z3538⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4902 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1972 u104 104),(R Z5819 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2762,Z6948,Z2762,Z2762⟩,⟨Z3847,Z7622,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R Z7655 u88 88),(R u65 Z26 65)⟩,⟨(R Z1143 u88 88),(R Z5115 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2040 40),(R (R Z5867 u60 60) u124 124),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2787,Z7003,Z2787,Z2787⟩⟩,⟨⟨Z262,Z4219,Z7762,Z262⟩,⟨Z1380,(R (R Z5255 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2238,Z6196,Z2238,Z2238⟩,⟨Z2997,Z7175,Z2997,Z2997⟩⟩,⟨⟨Z495,(R Z4591 u103 103),Z495,Z495⟩,⟨(R u29 Z1567 29),Z5532,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),Z6436,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3298,Z7314,Z3298,Z3298⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4775,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1818,(R (R Z5705 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6636,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3641,Z7513,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4018 u103 103),(R Z7679 u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1195 u88 88),(R (R (R Z5154 u60 60) u78 78) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2128 109),Z6060,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2836 u103 103),Z7052,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z299 u78 78),Z4330,Z7789,(R Z299 u78 78)⟩,⟨Z1413,(R Z5290 u103 103),Z1413,Z1413⟩,⟨Z2279,(R Z6246 u88 88),Z2279,Z2279⟩,⟨Z3051,Z7213,Z3051,Z3051⟩⟩,⟨⟨Z551,(R Z4623 u103 103),Z551,Z551⟩,⟨Z1624,(R Z5564 u103 103),Z1624,Z1624⟩,⟨(R u49 Z2495 49),(R Z6477 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3328,Z7346,Z3328,Z3328⟩⟩,⟨⟨Z900,(R Z4818 u103 103),Z900,Z900⟩,⟨(R u68 Z1853 68),(R (R Z5747 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6680,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3716,Z7547,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z4146 u78 78),Z7703,(R Z113 u4 4)⟩,⟨(R Z1224 u20 20),(R Z5178 u78 78),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2178,Z6100,Z2178,Z2178⟩,⟨(R u40 Z2857 40),Z7091,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨Z347,(R Z4392 u103 103),Z7835,Z347⟩,⟨(R u93 Z1488 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6292,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3198,Z7247,Z3198,Z3198⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R (R Z4683 u60 60) u124 124),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5603,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z6524,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,Z7378,Z3489,Z3489⟩⟩,⟨⟨(R u84 Z967 84),Z4864,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u40 Z1937 40),(R (R Z5780 u60 60) u124 124),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2719 113),(R Z6905 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3793,Z7590,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R Z4174 u78 78),Z7736,(R u84 (R u68 Z183 68) 84)⟩,⟨Z1327,(R (R Z5219 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2210,Z6146,Z2210,Z2210⟩,⟨(R u113 Z2939 113),Z7136,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4516,(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨(R u29 Z1507 29),(R Z5484 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z6392,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,Z7278,Z3263,Z3263⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4724 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1762,(R (R Z5660 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2552 113),Z6564,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3547,Z7491,Z3547,Z3547⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5062 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1976 u104 104),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2770,Z6956,Z2770,Z2770⟩,⟨Z3855,(R Z7633 u88 88),Z3855,Z3855⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R Z7639 u88 88),(R u1 Z4 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1987 40),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2775,(R Z6975 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z218,(R (R (R Z4180 u60 60) u78 78) u124 124),Z7748,Z218⟩,⟨Z1354,Z5234,Z1354,Z1354⟩,⟨Z2217,Z6156,Z2217,Z2217⟩,⟨Z2965,Z7144,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z4536,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1528 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z6408,Z2382,Z2382⟩,⟨Z3273,Z7285,Z3273,Z3273⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z4753 u78 78),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1783,Z5674,Z1783,Z1783⟩,⟨(R u113 Z2557 113),Z6580,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3585,(R Z7501 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3935,(R Z7667 u88 88),(R u65 Z31 65)⟩,⟨Z1148,(R Z5132 u78 78),Z1148,Z1148⟩,⟨(R u40 Z2051 40),Z6030,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2803,Z7017,Z2803,Z2803⟩⟩,⟨⟨Z273,Z4232,Z7777,Z273⟩,⟨Z1394,Z5264,Z1394,Z1394⟩,⟨Z2244,Z6214,Z2244,Z2244⟩,⟨Z3037,Z7182,Z3037,Z3037⟩⟩,⟨⟨(R Z510 u78 78),Z4606,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1582 93),Z5541,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u40 (R u16 Z2455 16) 40),(R Z6452 u88 88),(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,⟨Z3306,Z7328,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4800,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u40 Z1824 40),(R (R Z5722 u60 60) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2604 113),Z6654,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3651,Z7524,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4038 u60 60) u124 124),Z7688,(R u65 Z68 65)⟩,⟨Z1200,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1200,Z1200⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,⟨Z2841,Z7063,Z2841,Z2841⟩⟩,⟨⟨Z320,Z4350,Z7796,Z320⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5300 u60 60) u124 124),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6260,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7226,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z558,(R Z4643 u103 103),Z558,Z558⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5574 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R Z6486 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,Z7356,Z3375,Z3375⟩⟩,⟨⟨Z908,Z4829,Z908,Z908⟩,⟨(R u68 Z1864 68),(R (R Z5758 u60 60) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u84 Z2661 84),Z6696,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3733,Z7555,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4152 u78 78),Z7718,(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),(R Z5188 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2186,Z6115,Z2186,Z2186⟩,⟨Z2868,(R Z7107 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z352 u103 103),(R Z4438 u103 103),Z7842,(R Z352 u103 103)⟩,⟨(R u93 Z1493 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6360,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,Z7254,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R (R Z4700 u60 60) u124 124),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨Z1733,Z5618,Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z6536,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3498,Z7385,Z3498,Z3498⟩⟩,⟨⟨Z988,(R (R (R Z4880 u60 60) u103 103) u124 124),Z988,Z988⟩,⟨Z1957,(R Z5794 u103 103),Z1957,Z1957⟩,⟨Z2742,Z6916,Z2742,Z2742⟩,⟨Z3800,Z7601,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R Z7646 u88 88),(R u65 Z19 65)⟩,⟨Z1108,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1108,Z1108⟩,⟨(R u40 Z2032 40),(R (R Z5844 u60 60) u124 124),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2780,Z6987,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z232 65),(R Z4188 u78 78),Z7753,(R u65 Z232 65)⟩,⟨Z1358,Z5246,Z1358,Z1358⟩,⟨Z2223,Z6178,Z2223,Z2223⟩,⟨Z2989,Z7160,Z2989,Z2989⟩⟩,⟨⟨Z455,Z4556,Z455,Z455⟩,⟨(R u93 Z1535 93),Z5521,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2396 45),Z6416,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3280,Z7292,Z3280,Z3280⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R Z4763 u78 78),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1791,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1791,Z1791⟩,⟨(R u49 Z2576 49),Z6588,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3613,(R Z7506 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3990,(R Z7672 u88 88),(R u1 Z40 1)⟩,⟨Z1154,(R Z5139 u78 78),Z1154,Z1154⟩,⟨(R u40 Z2056 40),Z6046,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2815,Z7030,Z2815,Z2815⟩⟩,⟨⟨Z286,(R (R Z4242 u60 60) u124 124),Z7782,Z286⟩,⟨Z1406,(R (R Z5274 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u12 Z2255 12),Z6229,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3044,(R Z7203 u88 88),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4612 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1592 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6460 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨(R Z3313 u124 124),(R Z7334 u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4805 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1832,(R Z5731 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2614 113),Z6664,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3689,Z7533,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,(R Z4122 u78 78),Z7693,Z88⟩,⟨Z1209,(R (R (R (R Z5169 u60 60) u78 78) u103 103) u124 124),Z1209,Z1209⟩,⟨Z2158,Z6082,Z2158,Z2158⟩,⟨Z2847,(R Z7083 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z328,Z4364,Z7821,Z328⟩,⟨(R u84 Z1450 84),Z5309,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2314 109),Z6274,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3169,(R Z7231 u88 88),Z3169,Z3169⟩⟩,⟨⟨(R Z562 u76 76),Z4659,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5581 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6494,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,Z7361,Z3417,Z3417⟩⟩,⟨⟨Z936,Z4853,Z936,Z936⟩,⟨(R u45 Z1880 45),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u84 Z2673 84),Z6712,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3739,(R Z7567 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4159 u78 78) u103 103),Z7723,(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),Z5208,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2191,(R Z6122 u88 88),Z2191,Z2191⟩,⟨(R (R Z2890 u88 88) u104 104),Z7119,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4458 u60 60) u124 124),Z7851,(R u40 Z357 40)⟩,⟨(R u93 Z1497 93),Z5468,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z6368,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3235,Z7259,Z3235,Z3235⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4711 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1749,(R (R Z5635 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2529 49),Z6546,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,Z7390,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4895 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1969,(R (R Z5811 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2750,Z6929,Z2750,Z2750⟩,⟨Z3825,Z7614,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R Z7651 u88 88),(R u65 Z23 65)⟩,⟨Z1131,(R Z5111 u78 78),Z1131,Z1131⟩,⟨(R u40 Z2036 40),Z5859,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2784,Z6996,Z2784,Z2784⟩⟩,⟨⟨Z247,Z4210,Z7757,Z247⟩,⟨Z1368,(R Z5250 u103 103),Z1368,Z1368⟩,⟨Z2235,(R Z6188 u88 88),Z2235,Z2235⟩,⟨(R Z2994 u124 124),Z7171,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4580 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1564 29),Z5527,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z6430,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3292,Z7310,Z3292,Z3292⟩⟩,⟨⟨(R u16 Z786 16),Z4772,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1814 u103 103),Z5696,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),Z6630,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3635,(R Z7510 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4008,(R Z7676 u88 88),(R u1 Z44 1)⟩,⟨Z1172,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1172,Z1172⟩,⟨(R u109 Z2116 109),(R Z6054 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2822,Z7043,Z2822,Z2822⟩⟩,⟨⟨Z296,Z4247,Z7786,Z296⟩,⟨Z1410,(R Z5286 u103 103),Z1410,Z1410⟩,⟨Z2269,Z6240,Z2269,Z2269⟩,⟨(R Z3048 u124 124),Z7209,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z528,Z4618,Z528,Z528⟩,⟨Z1606,(R Z5561 u103 103),Z1606,Z1606⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6472 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3320,(R Z7342 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4815,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1847,Z5742,Z1847,Z1847⟩,⟨Z2626,Z6674,Z2626,Z2626⟩,⟨Z3707,Z7537,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4134 u78 78),Z7699,(R u1 Z102 1)⟩,⟨Z1216,(R Z5174 u78 78),Z1216,Z1216⟩,⟨Z2175,Z6090,Z2175,Z2175⟩,⟨Z2853,Z7088,Z2853,Z2853⟩⟩,⟨⟨Z334,Z4386,Z7832,Z334⟩,⟨(R u93 Z1485 93),(R Z5423 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6284,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3182,Z7239,Z3182,Z3182⟩⟩,⟨⟨(R u12 Z568 12),Z4667,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5592,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6512,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3462,Z7368,Z3462,Z3462⟩⟩,⟨⟨(R Z959 u20 20),Z4859,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z6898,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3767,Z7581,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R Z4168 u78 78),Z7732,(R u84 (R u68 Z177 68) 84)⟩,⟨Z1321,Z5213,Z1321,Z1321⟩,⟨Z2204,Z6132,Z2204,Z2204⟩,⟨(R u113 Z2921 113),Z7130,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z367 16),Z4470,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u29 Z1504 29),Z5477,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),Z6382,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3259,Z7264,Z3259,Z3259⟩⟩,⟨⟨Z724,Z4716,Z724,Z724⟩,⟨Z1759,(R (R Z5650 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u113 Z2549 113),Z6554,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3540,Z7397,Z3540,Z3540⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R Z5058 u78 78),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R Z1973 u104 104),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2763,Z6949,Z2763,Z2763⟩,⟨Z3849,Z7623,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R Z7656 u88 88),(R u65 Z27 65)⟩,⟨(R Z1144 u88 88),(R Z5118 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z2042 40),(R (R Z5869 u60 60) u124 124),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2795,Z7004,Z2795,Z2795⟩⟩,⟨⟨Z263,Z4220,Z7765,Z263⟩,⟨Z1383,Z5258,Z1383,Z1383⟩,⟨Z2239,Z6200,Z2239,Z2239⟩,⟨(R Z2998 u124 124),(R Z7176 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4592 u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1568 29),Z5533,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2424 109),Z6440,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3299,Z7319,Z3299,Z3299⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z4776 u103 103),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u40 Z1819 40),(R (R Z5706 u60 60) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2590 49),Z6640,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3642,Z7515,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4020 u103 103),(R Z7680 u88 88),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1196 u88 88),(R Z5156 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,Z6062,Z2136,Z2136⟩,⟨(R Z2837 u103 103),Z7054,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z300,Z4334,Z7790,Z300⟩,⟨Z1414,(R Z5291 u103 103),Z1414,Z1414⟩,⟨(R Z2290 u76 76),(R Z6248 u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3105,Z7216,Z3105,Z3105⟩⟩,⟨⟨Z554,(R Z4636 u103 103),Z554,Z554⟩,⟨(R u16 Z1625 16),Z5568,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2497 49),(R Z6478 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3337,Z7349,Z3337,Z3337⟩⟩,⟨⟨Z901,Z4820,Z901,Z901⟩,⟨(R u68 Z1854 68),Z5749,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2651 u20 20),Z6681,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3718,Z7548,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4147 u78 78),Z7704,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1226 u20 20),(R (R (R Z5180 u60 60) u78 78) u124 124),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2182,Z6106,Z2182,Z2182⟩,⟨Z2858,Z7092,Z2858,Z2858⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4410 u60 60) u124 124),Z7836,(R Z348 u103 103)⟩,⟨(R u93 Z1489 93),Z5444,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6350,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,Z7248,Z3205,Z3205⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4684 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5605 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6528,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3491,Z7379,Z3491,Z3491⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4865 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u40 Z1940 40),(R (R Z5783 u60 60) u124 124),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2720 113),Z6907,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3794,Z7591,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),(R Z4175 u78 78),Z7737,(R u84 (R u68 Z186 68) 84)⟩,⟨Z1330,Z5224,Z1330,Z1330⟩,⟨Z2211,Z6148,Z2211,Z2211⟩,⟨Z2942,Z7138,Z2942,Z2942⟩⟩,⟨⟨(R u68 Z380 68),Z4519,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u29 Z1508 29),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z6396,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3264,Z7280,Z3264,Z3264⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4727 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1763,(R Z5664 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2553 113),Z6568,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3564,Z7492,Z3564,Z3564⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5064 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1978 40),(R Z5827 u103 103),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2771,Z6968,Z2771,Z2771⟩,⟨Z3857,(R Z7634 u88 88),Z3857,Z3857⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R Z7641 u88 88),(R u1 Z8 1)⟩,⟨Z1091,(R Z5071 u78 78),Z1091,Z1091⟩,⟨Z1996,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1996,Z1996⟩,⟨Z2776,(R Z6977 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z221 65),(R Z4182 u78 78),Z7749,(R u65 Z221 65)⟩,⟨Z1355,(R Z5239 u103 103),Z1355,Z1355⟩,⟨Z2219,Z6164,Z2219,Z2219⟩,⟨(R Z2970 u60 60),Z7152,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4542 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1530 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),Z6410,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3274,Z7286,Z3274,Z3274⟩⟩,⟨⟨(R u16 Z779 16),(R Z4757 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1786,(R (R Z5677 u60 60) u124 124),Z1786,Z1786⟩,⟨(R u113 Z2558 113),Z6582,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3593,(R Z7502 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3978 u78 78),(R Z7668 u88 88),(R u65 Z32 65)⟩,⟨Z1149,(R Z5133 u78 78),Z1149,Z1149⟩,⟨(R u40 Z2053 40),Z6034,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2804,Z7024,Z2804,Z2804⟩⟩,⟨⟨Z276,Z4234,Z7778,Z276⟩,⟨Z1395,(R (R Z5265 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u12 Z2246 12),Z6216,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3038,Z7183,Z3038,Z3038⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4608,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1583 93),(R Z5543 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2467,(R Z6454 u88 88),Z2467,Z2467⟩,⟨Z3310,Z7331,Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4802,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1826,(R Z5726 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3652,Z7525,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4040 u60 60) u124 124),Z7690,(R u65 Z69 65)⟩,⟨Z1203,(R Z5163 u78 78),Z1203,Z1203⟩,⟨Z2154,Z6076,Z2154,Z2154⟩,⟨(R u40 Z2843 40),Z7064,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z321,Z4356,Z7818,Z321⟩,⟨Z1440,(R (R Z5304 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2302 45),Z6266,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7227 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4648 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1654 u88 88),Z5576,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2509 113),(R Z6488 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,Z7357,Z3382,Z3382⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4835 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1865 u104 104),(R Z5762 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u84 Z2664 84),Z6700,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3735,Z7556,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4155 u78 78),Z7719,(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),(R Z5189 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,Z6116,Z2187,Z2187⟩,⟨Z2871,(R Z7109 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z353,Z4442,Z7843,Z353⟩,⟨(R u93 Z1494 93),Z5464,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6362,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,Z7255,Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4702,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1735,(R (R Z5622 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2526 49),Z6542,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3500,Z7386,Z3500,Z3500⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z4881 u103 103),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1960,(R (R Z5799 u60 60) u124 124),Z1960,Z1960⟩,⟨Z2743,Z6921,Z2743,Z2743⟩,⟨Z3808,Z7603,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R Z7647 u88 88),(R u65 Z20 65)⟩,⟨Z1111,(R Z5105 u78 78),Z1111,Z1111⟩,⟨(R u40 Z2033 40),(R (R Z5847 u60 60) u124 124),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2781,Z6992,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z4194,Z7754,(R u65 Z233 65)⟩,⟨Z1359,Z5247,Z1359,Z1359⟩,⟨Z2224,Z6180,Z2224,Z2224⟩,⟨Z2990,Z7161,Z2990,Z2990⟩⟩,⟨⟨Z459,(R Z4558 u103 103),Z459,Z459⟩,⟨(R Z1552 u78 78),Z5522,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2397 45),Z6424,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3284,Z7307,Z3284,Z3284⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1799,Z5693,Z1799,Z1799⟩,⟨(R u49 Z2577 49),Z6592,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,(R Z7507 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3994,(R Z7673 u88 88),(R u1 Z41 1)⟩,⟨Z1155,(R (R Z5140 u78 78) u103 103),Z1155,Z1155⟩,⟨(R u45 Z2084 45),Z6048,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2817,Z7035,Z2817,Z2817⟩⟩,⟨⟨Z289,(R (R Z4243 u60 60) u124 124),Z7783,Z289⟩,⟨Z1407,Z5279,Z1407,Z1407⟩,⟨(R u12 Z2257 12),Z6231,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3045,Z7205,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z519 12),Z4614,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1593 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2484 u80 80),(R Z6466 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R Z3315 u124 124),(R Z7336 u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4809,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u40 Z1835 40),(R (R Z5735 u60 60) u124 124),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2615 113),Z6666,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3690,Z7534,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4124 u78 78),Z7695,(R u1 Z99 1)⟩,⟨Z1210,(R (R Z5170 u78 78) u103 103),Z1210,Z1210⟩,⟨Z2159,Z6084,Z2159,Z2159⟩,⟨(R u40 Z2848 40),Z7084,(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨Z329,Z4378,Z7822,Z329⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5310 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2315 109),Z6276,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3170,(R Z7232 u88 88),Z3170,Z3170⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4662 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5584 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z6496,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3451,Z7363,Z3451,Z3451⟩⟩,⟨⟨Z953,Z4854,Z953,Z953⟩,⟨(R u109 Z1905 109),(R (R Z5771 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2675 u124 124),Z6887,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3756,(R Z7571 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4160 u78 78) u103 103),Z7724,(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),Z5209,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,(R Z6124 u88 88),Z2197,Z2197⟩,⟨(R (R Z2891 u88 88) u104 104),Z7124,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4459 u60 60) u124 124),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1498 93),Z5469,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z6376,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3237,Z7260,Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4712 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1751,(R (R Z5640 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u49 Z2530 49),Z6548,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3506,Z7391,Z3506,Z3506⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R (R Z4898 u60 60) u124 124),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1970,(R (R Z5814 u60 60) u124 124),Z1970,Z1970⟩,⟨Z2754,Z6931,Z2754,Z2754⟩,⟨Z3830,Z7616,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R Z7653 u88 88),(R u65 Z24 65)⟩,⟨Z1140,(R (R (R Z5112 u60 60) u78 78) u124 124),Z1140,Z1140⟩,⟨(R u40 Z2037 40),(R (R Z5863 u60 60) u124 124),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2785,Z7000,Z2785,Z2785⟩⟩,⟨⟨Z255,Z4212,Z7758,Z255⟩,⟨Z1369,Z5253,Z1369,Z1369⟩,⟨Z2236,Z6192,Z2236,Z2236⟩,⟨(R Z2995 u124 124),Z7172,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z478,Z4588,Z478,Z478⟩,⟨(R u29 Z1565 29),Z5528,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z6432,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3293,Z7311,Z3293,Z3293⟩⟩,⟨⟨(R u16 Z787 16),Z4773,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1815,(R (R Z5699 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6632,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3637,(R Z7511 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4014,(R Z7677 u88 88),(R u1 Z45 1)⟩,⟨Z1190,(R Z5148 u78 78),Z1190,Z1190⟩,⟨(R u109 Z2121 109),(R Z6056 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2834 u103 103),Z7044,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z297 u78 78),Z4314,Z7787,(R Z297 u78 78)⟩,⟨Z1411,(R Z5288 u103 103),Z1411,Z1411⟩,⟨Z2270,Z6242,Z2270,Z2270⟩,⟨(R Z3049 u124 124),Z7210,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z531,Z4619,Z531,Z531⟩,⟨Z1617,(R Z5562 u103 103),Z1617,Z1617⟩,⟨(R u49 Z2490 49),(R Z6474 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3325,Z7343,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4816,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u68 Z1848 68),(R (R Z5744 u60 60) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2628,Z6676,Z2628,Z2628⟩,⟨Z3708,Z7538,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4138 u78 78),Z7700,(R u1 Z103 1)⟩,⟨(R Z1222 u20 20),(R (R (R Z5175 u60 60) u78 78) u124 124),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2176,Z6092,Z2176,Z2176⟩,⟨(R u40 Z2854 40),Z7089,(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨Z340,Z4388,Z7833,Z340⟩,⟨(R u93 Z1486 93),Z5427,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6286,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3183,Z7243,Z3183,Z3183⟩⟩,⟨⟨(R u12 Z569 12),Z4668,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5594,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6516,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3470,Z7369,Z3470,Z3470⟩⟩,⟨⟨(R Z960 u20 20),(R Z4860 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u40 Z1928 40),Z5778,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2713 113),Z6901,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3773,Z7587,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R Z4170 u78 78),Z7734,(R u84 (R u68 Z179 68) 84)⟩,⟨Z1322,Z5217,Z1322,Z1322⟩,⟨Z2207,Z6134,Z2207,Z2207⟩,⟨(R u113 Z2933 113),Z7131,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R (R Z4503 u60 60) u124 124),(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨(R u29 Z1505 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),Z6384,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3260,Z7273,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4722 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1760,Z5658,Z1760,Z1760⟩,⟨(R u113 Z2550 113),Z6556,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3545,(R Z7489 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R Z5060 u78 78),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R Z1974 u104 104),(R Z5823 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2764,Z6950,Z2764,Z2764⟩,⟨Z3850,Z7625,Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R Z7657 u88 88),(R u65 Z28 65)⟩,⟨(R Z1145 u88 88),(R Z5122 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2043 40),(R (R Z5870 u60 60) u124 124),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2796,Z7006,Z2796,Z2796⟩⟩,⟨⟨Z267,(R Z4222 u103 103),Z7767,Z267⟩,⟨Z1386,Z5259,Z1386,Z1386⟩,⟨Z2240,Z6208,Z2240,Z2240⟩,⟨Z2999,Z7178,Z2999,Z2999⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4595,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1569 29),(R Z5534 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,Z6444,Z2435,Z2435⟩,⟨Z3300,(R Z7320 u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u16 Z791 16),Z4779,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1820,(R Z5709 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z6644,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3644,Z7516,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4030,(R Z7681 u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1197 u88 88),(R (R Z5157 u78 78) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2144,Z6064,Z2144,Z2144⟩,⟨(R Z2838 u103 103),Z7055,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z308,Z4336,Z7793,Z308⟩,⟨(R u12 Z1416 12),(R (R Z5295 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6252,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7217,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z555,(R (R (R Z4638 u60 60) u103 103) u124 124),Z555,Z555⟩,⟨(R u16 Z1626 16),(R (R Z5569 u60 60) u124 124),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2505 49),(R Z6480 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3343,Z7351,Z3343,Z3343⟩⟩,⟨⟨(R Z905 u20 20),Z4821,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1858,(R (R Z5750 u60 60) u124 124),Z1858,Z1858⟩,⟨(R (R Z2652 u20 20) u60 60),Z6683,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3719,Z7551,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4148 u78 78),Z7712,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1227 u20 20),(R (R (R Z5184 u60 60) u78 78) u124 124),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2183,Z6108,Z2183,Z2183⟩,⟨(R u40 Z2859 40),Z7093,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R Z349 u103 103),Z4426,Z7838,(R Z349 u103 103)⟩,⟨(R u93 Z1490 93),Z5455,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6352,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,Z7251,Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4687,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5611,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6530,Z2522,Z2522⟩,⟨Z3493,Z7381,Z3493,Z3493⟩⟩,⟨⟨(R u84 Z969 84),(R Z4868 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1943,(R (R Z5786 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z6908,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3795,Z7596,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),(R Z4176 u78 78),Z7738,(R (R u68 Z189 68) u76 76)⟩,⟨Z1347,(R Z5227 u103 103),Z1347,Z1347⟩,⟨Z2212,Z6150,Z2212,Z2212⟩,⟨Z2946,Z7139,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4524 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1509 29),Z5495,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6400,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3266,Z7281,Z3266,Z3266⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4728 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1765,Z5666,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6574,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3572,Z7494,Z3572,Z3572⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5065 u78 78) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1982 40),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2772,(R Z6971 u88 88),Z2772,Z2772⟩,⟨Z3861,(R Z7636 u88 88),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R Z7643 u88 88),(R u1 Z11 1)⟩,⟨Z1095,(R Z5093 u78 78),Z1095,Z1095⟩,⟨Z2003,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2003,Z2003⟩,⟨Z2778,(R Z6979 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z226 65),(R Z4183 u78 78),Z7750,(R u65 Z226 65)⟩,⟨Z1356,Z5240,Z1356,Z1356⟩,⟨Z2220,Z6168,Z2220,Z2220⟩,⟨Z2978,Z7154,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4543 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1531 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),Z6412,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3278,Z7289,Z3278,Z3278⟩⟩,⟨⟨(R u16 Z780 16),(R Z4758 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1788,(R Z5681 u103 103),Z1788,Z1788⟩,⟨Z2574,Z6584,Z2574,Z2574⟩,⟨Z3594,(R Z7503 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3980 u78 78),(R Z7669 u88 88),(R u65 Z34 65)⟩,⟨Z1152,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1152,Z1152⟩,⟨(R u40 Z2054 40),Z6036,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2807,Z7028,Z2807,Z2807⟩⟩,⟨⟨Z277,Z4236,Z7780,Z277⟩,⟨Z1396,(R Z5269 u103 103),Z1396,Z1396⟩,⟨(R u12 Z2249 12),Z6224,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3042,Z7187,Z3042,Z3042⟩⟩,⟨⟨Z512,(R (R Z4610 u60 60) u124 124),Z512,Z512⟩,⟨(R u93 Z1590 93),Z5545,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2473,(R Z6456 u88 88),Z2473,Z2473⟩,⟨(R Z3311 u124 124),(R Z7332 u88 88),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4803,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u40 Z1829 40),(R Z5728 u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2612 113),Z6660,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3675,Z7526,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,Z7691,(R u65 Z70 65)⟩,⟨Z1204,(R (R Z5166 u78 78) u103 103),Z1204,Z1204⟩,⟨Z2156,Z6078,Z2156,Z2156⟩,⟨Z2844,Z7067,Z2844,Z2844⟩⟩,⟨⟨Z323,(R (R Z4358 u60 60) u124 124),Z7819,Z323⟩,⟨(R u84 Z1441 84),(R (R Z5307 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2312 45),Z6268,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7228 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z560 u76 76),Z4651,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1655 u80 80),(R (R Z5578 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2510 113),(R Z6490 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3384,Z7359,Z3384,Z3384⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4846 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1871,(R Z5763 u103 103),Z1871,Z1871⟩,⟨(R u84 Z2667 84),Z6706,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3737,Z7557,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4156 u78 78),Z7721,(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2188,Z6118,Z2188,Z2188⟩,⟨Z2877,(R Z7111 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u16 Z355 16),Z4450,Z7844,(R u16 Z355 16)⟩,⟨(R u93 Z1495 93),(R Z5465 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6364,Z2329,Z2329⟩,⟨Z3232,Z7256,Z3232,Z3232⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4709 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z6544,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3501,Z7387,Z3501,Z3501⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4886 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1967,(R (R Z5804 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2748,Z6922,Z2748,Z2748⟩,⟨Z3811,Z7604,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R Z7648 u88 88),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z5107 u78 78) u103 103),Z1114,Z1114⟩,⟨(R u40 Z2034 40),(R (R Z5854 u60 60) u124 124),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2782,Z6994,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z239 65),Z4196,Z7755,(R u65 Z239 65)⟩,⟨Z1360,Z5248,Z1360,Z1360⟩,⟨Z2225,Z6184,Z2225,Z2225⟩,⟨Z2991,Z7162,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z471 12),(R Z4559 u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1553,(R Z5524 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2398 45),Z6426,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3285 u60 60),(R Z7308 u88 88),(R Z3285 u60 60),(R Z3285 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4769,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R Z1812 u103 103),Z5694,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z6596,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,(R Z7508 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3996,(R Z7674 u88 88),(R u1 Z42 1)⟩,⟨Z1158,(R Z5143 u78 78),Z1158,Z1158⟩,⟨(R u109 Z2110 109),Z6050,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2818,Z7037,Z2818,Z2818⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4244 u60 60) u124 124),Z7784,(R Z294 u78 78)⟩,⟨Z1408,Z5281,Z1408,Z1408⟩,⟨(R u12 Z2260 12),Z6232,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3046 u124 124),Z7206,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z521 12),Z4615,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1594 93),Z5557,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6468 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3317,(R Z7339 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4810 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1842 u4 4),Z5738,(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R u113 Z2616 113),Z6668,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3691,Z7535,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4130 u78 78),Z7696,(R u1 Z100 1)⟩,⟨Z1211,(R (R Z5171 u78 78) u103 103),Z1211,Z1211⟩,⟨Z2164,Z6086,Z2164,Z2164⟩,⟨(R u40 Z2850 40),Z7085,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z331,Z4380,Z7823,Z331⟩,⟨(R u29 Z1483 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z6278,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3171,(R Z7233 u88 88),Z3171,Z3171⟩⟩,⟨⟨Z564,(R (R Z4663 u60 60) u124 124),Z564,Z564⟩,⟨Z1659,(R (R Z5585 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2514 113),Z6500,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3456,Z7364,Z3456,Z3456⟩⟩,⟨⟨(R Z957 u20 20),Z4855,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z1906 109),Z5774,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R Z6889 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3763,(R Z7575 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R Z4162 u78 78),Z7725,(R u84 (R u68 Z173 68) 84)⟩,⟨Z1304,Z5210,Z1304,Z1304⟩,⟨Z2198,Z6128,Z2198,Z2198⟩,⟨(R (R Z2892 u88 88) u104 104),Z7125,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),(R (R Z4460 u60 60) u124 124),(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨(R u93 Z1499 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),Z6378,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3242,Z7262,Z3242,Z3242⟩⟩,⟨⟨(R u16 Z682 16),Z4714,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1755,(R (R Z5644 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2531 49),Z6550,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3531,Z7394,Z3531,Z3531⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R (R Z4901 u60 60) u124 124),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R Z1971 u104 104),(R (R Z5815 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2757,(R Z6947 u88 88),Z2757,Z2757⟩,⟨Z3843,Z7621,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R Z7654 u88 88),(R u65 Z25 65)⟩,⟨(R Z1142 u88 88),(R Z5114 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2038 40),(R (R Z5866 u60 60) u124 124),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2786,Z7002,Z2786,Z2786⟩⟩,⟨⟨Z261,Z4214,Z7761,Z261⟩,⟨Z1370,Z5254,Z1370,Z1370⟩,⟨Z2237,Z6194,Z2237,Z2237⟩,⟨(R Z2996 u124 124),Z7174,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z484,(R Z4590 u103 103),Z484,Z484⟩,⟨(R u29 Z1566 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),Z6434,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3294,Z7313,Z3294,Z3294⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4774,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R Z1817 u103 103),(R (R Z5702 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z6634,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3639,Z7512,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4016,(R Z7678 u88 88),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1193,(R (R Z5149 u78 78) u103 103),Z1193,Z1193⟩,⟨(R u109 Z2122 109),Z6058,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,Z7050,Z2835,Z2835⟩⟩,⟨⟨(R Z298 u78 78),Z4318,Z7788,(R Z298 u78 78)⟩,⟨Z1412,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1412,Z1412⟩,⟨Z2273,Z6244,Z2273,Z2273⟩,⟨(R Z3050 u124 124),Z7212,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z550,Z4620,Z550,Z550⟩,⟨(R u16 Z1623 16),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2492 49),(R Z6476 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3327,Z7344,Z3327,Z3327⟩⟩,⟨⟨Z883,Z4817,Z883,Z883⟩,⟨Z1852,Z5746,Z1852,Z1852⟩,⟨(R Z2649 u60 60),Z6678,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3710,Z7546,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4140 u78 78),Z7701,(R u1 Z104 1)⟩,⟨(R Z1223 u20 20),(R Z5177 u78 78),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2177,Z6098,Z2177,Z2177⟩,⟨(R u40 Z2856 40),Z7090,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z343,(R Z4390 u103 103),Z7834,Z343⟩,⟨(R u93 Z1487 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6288,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,Z7244,Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4671,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5595 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6520,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,Z7377,Z3488,Z3488⟩⟩,⟨⟨Z962,Z4862,Z962,Z962⟩,⟨(R u40 Z1936 40),Z5779,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2714 113),Z6904,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3774,Z7588,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z4172 u78 78),Z7735,(R u68 Z180 68)⟩,⟨Z1323,Z5218,Z1323,Z1323⟩,⟨Z2209,Z6136,Z2209,Z2209⟩,⟨(R u113 Z2934 113),Z7133,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u40 Z369 40),(R (R Z4504 u60 60) u124 124),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u29 Z1506 29),(R Z5483 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6388,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3261,Z7275,Z3261,Z3261⟩⟩,⟨⟨Z750,(R (R Z4723 u60 60) u124 124),Z750,Z750⟩,⟨Z1761,Z5659,Z1761,Z1761⟩,⟨(R u113 Z2551 113),Z6560,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3546,Z7490,Z3546,Z3546⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z5061 u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1975,(R Z5824 u103 103),Z1975,Z1975⟩,⟨Z2769,Z6952,Z2769,Z2769⟩,⟨Z3854,Z7632,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3889,(R Z7658 u88 88),(R u65 Z29 65)⟩,⟨Z1146,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1146,Z1146⟩,⟨(R u40 Z2046 40),(R (R Z5872 u60 60) u124 124),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2797,Z7007,Z2797,Z2797⟩⟩,⟨⟨Z270,(R Z4224 u103 103),Z7768,Z270⟩,⟨Z1390,(R Z5260 u103 103),Z1390,Z1390⟩,⟨Z2241,Z6210,Z2241,Z2241⟩,⟨Z3018,Z7179,Z3018,Z3018⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4596,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1580 93),Z5538,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u40 Z2452 40),Z6448,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3304,Z7325,Z3304,Z3304⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4781 u60 60) u124 124),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1821,(R (R Z5714 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6648,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3645,Z7517,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4034,(R Z7683 u88 88),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),(R Z5158 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2145,Z6066,Z2145,Z2145⟩,⟨(R Z2839 u103 103),(R Z7056 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z309,(R Z4338 u103 103),Z7794,Z309⟩,⟨(R u12 Z1419 12),Z5298,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6256,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7218,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z556,(R (R (R Z4639 u60 60) u103 103) u124 124),Z556,Z556⟩,⟨Z1639,Z5572,Z1639,Z1639⟩,⟨(R u113 Z2506 113),(R Z6482 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3366,Z7352,Z3366,Z3366⟩⟩,⟨⟨(R Z906 u20 20),Z4822,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u68 Z1859 68),(R (R Z5751 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6688,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3722,Z7552,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4150 u78 78),Z7714,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u29 Z1255 29),(R Z5186 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2184,Z6113,Z2184,Z2184⟩,⟨(R u40 Z2860 40),Z7094,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨(R Z350 u103 103),Z4430,Z7840,(R Z350 u103 103)⟩,⟨(R u93 Z1491 93),Z5458,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R Z6354 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3207,Z7252,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R (R Z4698 u60 60) u124 124),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5614 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6532,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3495,Z7382,Z3495,Z3495⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4873 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1949,(R (R Z5787 u60 60) u124 124),Z1949,Z1949⟩,⟨Z2731,Z6912,Z2731,Z2731⟩,⟨Z3797,Z7598,Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4178 u60 60) u78 78) u124 124),Z7739,Z194⟩,⟨Z1349,Z5231,Z1349,Z1349⟩,⟨Z2213,Z6152,Z2213,Z2213⟩,⟨Z2952,Z7140,Z2952,Z2952⟩⟩,⟨⟨Z406,Z4528,Z406,Z406⟩,⟨(R u29 Z1510 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),(R Z6402 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3267,Z7282,Z3267,Z3267⟩⟩,⟨⟨(R Z774 u80 80),Z4731,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1770,(R (R Z5669 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2555 113),Z6576,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3575,Z7495,Z3575,Z3575⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5068 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1983 40),(R Z5830 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2773,(R Z6972 u88 88),Z2773,Z2773⟩,⟨Z3866,(R Z7637 u88 88),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29645 ok29645)
