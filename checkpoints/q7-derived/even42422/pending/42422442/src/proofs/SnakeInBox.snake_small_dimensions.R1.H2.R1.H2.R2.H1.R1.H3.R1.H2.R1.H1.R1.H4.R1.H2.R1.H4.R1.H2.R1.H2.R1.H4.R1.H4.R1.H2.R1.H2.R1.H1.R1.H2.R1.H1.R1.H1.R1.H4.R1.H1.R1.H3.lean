import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s35140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 8559964868217642598414) (lf 57349)) (node (lf 29140078370853) (lf 6346391613663047041048) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056371) (lf 8265006128515753967656) (lf 2056371) (lf 2056371)) (node (lf 193520556818524) (lf 1107970729612066824) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 92919001325703) (lf 3260777) (lf 114360350015526) (lf 92919001325703)) (node (lf 128105521160329) (lf 8855392002071987912728) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670172895966150788) (lf 11543363628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 1130511268676403222) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 878296495940796446) (lf 9076689898154307928120) (lf 14161191059)) (node (lf 7583834157) (lf 864776898684125212) (lf 7583834157) (lf 7583834157)) (node (lf 61028331806791) (lf 918833288352202804) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584211025) (lf 1130517868027969592) (lf 7584211025) (lf 7584211025))) (node (node (lf 7896026205551422750854) (lf 13087719478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 8264961087021922041886) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101255893) (lf 116561923440716) (lf 15101255893) (lf 15101255893)) (node (lf 2056427) (lf 82472499068936) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3522881) (lf 7305739393590442262542) (lf 1597587)) (node (lf 30239724216359) (lf 756688308603781144) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559221) (lf 7896161319033439420456) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1130534357749841932) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3506553) (lf 135253084520516) (lf 1155085)) (node (lf 4094009381) (lf 7084261378811794538524) (lf 4094009381) (lf 4094009381)) (node (lf 15638077639) (lf 8264952088618760306734) (lf 15638077639) (lf 15638077639)) (node (lf 7449976939) (lf 13288824902) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 878300894658461736) (lf 1153055660864077932) (lf 99516339626131)) (node (lf 1482805) (lf 8855401011470265925660) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 12080611380) (lf 6510223437) (lf 6510223437)) (node (lf 1153054011731837160) (lf 1130538759554515012) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268893321) (lf 1080976073842098252) (lf 10268893321) (lf 10268893321)) (node (lf 35737953558553) (lf 112160789856286) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 15033172046) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260675) (lf 9076536749378697986056) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 17181081620) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 7822203197156533583896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292335) (lf 7822203208151649861676) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1130512367651176462) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891447050372) (lf 878296495538143256) (lf 17181769832) (lf 918828891447050372)) (node (lf 1062952877763625100) (lf 6715389547731715719196) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302231115) (lf 918829986730311726) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 2097307) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230220957683957892) (lf 1080958479508570156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 7895963155152276619294) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 8855401025763917086774) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 1130534362313244752) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164980977407000588) (lf 1080980471888609364) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107974313) (lf 6715389554328785485864) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 16107143280) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 8781587002582412951560) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 135249997512726) (lf 4765048839)) (node (lf 7046766629) (lf 7822284261949826400280) (lf 7046766629) (lf 7046766629)) (node (lf 614467) (lf 7896026213243641315372) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1130504671472320532) (lf 16443547845) (lf 16443547845))) (node (node (lf 95668115988614) (lf 878288799225069596) (lf 9003056033251550101540) (lf 95668115988614)) (node (lf 1071961176664260750) (lf 7822230220953321111580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724082829) (lf 8855446057362144362542) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143666995246) (lf 1130504672680280102) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615985504407) (lf 819754099167117364) (lf 100615985504407) (lf 100615985504407)) (node (lf 30239992635415) (lf 6715398556030482104350) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 8855392024062220468288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259798) (lf 140754334679156) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 86441664369572064459407374) (lf 16107724912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499739) (lf 7084360464600666636328) (lf 499739) (lf 499739)) (node (lf 14832738461) (lf 1130494775062216712) (lf 14832738461) (lf 14832738461)) (node (lf 3359007) (lf 129751768203276) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 107761669537806) (lf 1138821)) (node (lf 99517413531813) (lf 7895918115857467949080) (lf 99517413531813) (lf 99517413531813)) (node (lf 9224227824150015983770) (lf 918826688195428392) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321425) (lf 1130484879725854732) (lf 15101321425) (lf 15101321425))) (node (node (lf 10268778629) (lf 3309933) (lf 135251071254566) (lf 10268778629)) (node (lf 1044936279962468488) (lf 8855401009271242670104) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12027664488512300269574) (lf 116559775957036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 1130537656955863062) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 89620801503262) (lf 1153035866970128452) (lf 7748434236364146507923)) (node (lf 925761) (lf 918820094212669468) (lf 925761) (lf 925761)) (node (lf 61029271330887) (lf 1008905279020580916) (lf 61029271330887) (lf 61029271330887)) (node (lf 7584161873) (lf 1130534360702631992) (lf 7584161873) (lf 7584161873))) (node (node (lf 31337759301641) (lf 1008911880586788928) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 864777995108745246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255833) (lf 1008918475039309900) (lf 15101255833) (lf 15101255833)) (node (lf 114852565098911132447113276) (lf 90169080578056) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 9002947934765865107470) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 7527046284777389129752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685058205) (lf 116559507521576) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 698140415144149006) (lf 1876131) (lf 1876131))) (node (node (lf 5167620109) (lf 3391869) (lf 134153707094086) (lf 5167620109)) (node (lf 59926403915789) (lf 711654511353249820) (lf 59926403915789) (lf 59926403915789)) (node (lf 15637995657) (lf 7822239238048180518958) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 15570526312) (lf 1941613) (lf 1941613))) (node (node (lf 99516339658901) (lf 92369916493864) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 1008892086760243228) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206733) (lf 864791192335286326) (lf 15101206733) (lf 15101206733)) (node (lf 1153054011597586640) (lf 1044943975603830854) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12416393365) (lf 13690830915) (lf 12416393365) (lf 12416393365)) (node (lf 3825655833) (lf 10603839518) (lf 3825655833) (lf 3825655833)) (node (lf 2056413) (lf 117661971955796) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 8560036922513145774088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 9002839851673342902292) (lf 13221666949)) (node (lf 2751782949) (lf 95667712540696) (lf 2751782949) (lf 2751782949)) (node (lf 1441187619047702584) (lf 783720901484331052) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 1130531059349127182) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 819744752580083736) (lf 135255903092846) (lf 1171471)) (node (lf 3154436111) (lf 774704906136551452) (lf 3154436111) (lf 3154436111)) (node (lf 1053954476615417994) (lf 112161863598126) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057627309) (lf 828752501791981604) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 30238650343447) (lf 11543085091) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859460773) (lf 6420241643651337650206) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 12214829110) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615604) (lf 1130533264412213352) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 103914386137229) (lf 14227767363) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107875993) (lf 8264916056523206393896) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321693) (lf 138005084799003) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 78074720927756) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 9076626829067826954262) (lf 13355786375)) (node (lf 3825541129) (lf 864774699660869656) (lf 3825541129) (lf 3825541129)) (node (lf 1663171) (lf 864785691690139692) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1044920335634071572) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435940877) (lf 878297595318222876) (lf 1153055656032239652) (lf 5435940877)) (node (lf 4362461229) (lf 810733703155580956) (lf 4362461229) (lf 4362461229)) (node (lf 114912724033677) (lf 131953073193006) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436268774) (lf 1130512369261789222) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 100615985488019) (lf 954862087988478004) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 8264925058224903012382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907527) (lf 8855401031261475225664) (lf 65427317907527) (lf 65427317907527)) (node (lf 135805122822326) (lf 5534662808028219293704) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 999903581552459926) (lf 5829873772398985314328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94905178124558540946620442) (lf 810740300225347624) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338127) (lf 1130511267736879112) (lf 6510338127) (lf 6510338127)) (node (lf 3490079) (lf 6789140486433576091660) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 130851414065166) (lf 1138823)) (node (lf 99517413499013) (lf 6346436649659320827928) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575901) (lf 918826691282436136) (lf 4362575901) (lf 4362575901)) (node (lf 17248821469) (lf 16845471756) (lf 17248821469) (lf 17248821469))) (node (node (lf 1006739467) (lf 3285391) (lf 127555697705016) (lf 1006739467)) (node (lf 11745468587) (lf 1008889887736987672) (lf 11745468587) (lf 11745468587)) (node (lf 14430036103) (lf 8855446056262632734764) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960349040680) (lf 11141341222) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 29139004497941) (lf 107212987924510) (lf 8707908152260916215888) (lf 29139004497941)) (node (lf 3557187603) (lf 1008892084881047580) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 116560312827956) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 891820488761327684) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1261038683667218452) (lf 12886237248) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9076653869361651826838) (lf 8855301933377975222302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1745049) (lf 13691224140) (lf 1745049) (lf 1745049)) (node (lf 17248813248) (lf 108860778528776) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 1153003977911222292) (lf 4630618117)) (node (lf 127005338443943) (lf 8264916047727113371672) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592303) (lf 1008898683830009896) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1130493675953225742) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093899) (lf 3506557) (lf 129756331606096) (lf 112710479093899)) (node (lf 103915460010125) (lf 7084306414808068325404) (lf 103915460010125) (lf 103915460010125)) (node (lf 1908933) (lf 7527136368864564609070) (lf 1908933) (lf 1908933)) (node (lf 68727060930637) (lf 15973179502) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339626117) (lf 783720904101576748) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568007182266614972436) (lf 10469998620) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 131956429430988) (lf 112162400469046) (lf 131956429430988) (lf 131956429430988)) (node (lf 16309182643) (lf 1130534361642156102) (lf 16309182643) (lf 16309182643))) (node (node (lf 237595) (lf 117660831105102) (lf 237595) (lf 237595)) (node (lf 31339638497305) (lf 8855401012569777553438) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056415) (lf 131955623329876) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 7305739390291907379208) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 9003056024455457079316) (lf 1543577607)) (node (lf 3825541159) (lf 8264952076524132401176) (lf 3825541159) (lf 3825541159)) (node (lf 1153027620231151800) (lf 810742496161595436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 1130537656418992142) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750407) (lf 1008913529116033048) (lf 17181884534) (lf 25840603750407)) (node (lf 131403384971431) (lf 783712102304301084) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 1080959575597367342) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 1130512369127571492) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47830836371475) (lf 918829992434565166) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 774706002561171486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509764628) (lf 112163071557696) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 134705476960436) (lf 140754334580840) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 990895282651873428) (lf 14362001475) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288604825) (lf 7084333443002902364200) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389369933) (lf 1130484879457419272) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 7231790286609372577804) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 101166076067876) (lf 11208417415)) (node (lf 101716168335525) (lf 8855355973274968883224) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953868503918561476612) (lf 8855301941074556616748) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449927719) (lf 1130537656821645332) (lf 7449927719) (lf 7449927719))) (node (node (lf 106505) (lf 954870333855924252) (lf 1153049059096592422) (lf 106505)) (node (lf 385065) (lf 819740902410338332) (lf 385065) (lf 385065)) (node (lf 130305886822541) (lf 100067638165556) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436235950) (lf 1130531060959739942) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118208171532423) (lf 98966986260532) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957911) (lf 7822230222052832739358) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672278) (lf 131954281152576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986815033) (lf 8559928836122088685576) (lf 7986815033) (lf 7986815033))) (node (node (lf 319523) (lf 6715317487938654404632) (lf 319523) (lf 319523)) (node (lf 1548443) (lf 7896026211044618059816) (lf 1548443) (lf 1548443)) (node (lf 6375989279) (lf 1130517864806744072) (lf 6375989279) (lf 6375989279)) (node (lf 3309861) (lf 8707691942095406694412) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 7305658328797149446158) (lf 1204363)) (node (lf 8412490009117514285188) (lf 756688305516773400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8389107765) (lf 1008898681950814248) (lf 8389107765) (lf 8389107765)) (node (lf 827459) (lf 1130512367516958732) (lf 827459) (lf 827459))) (node (node (lf 13624254603) (lf 3252619) (lf 17181376568) (lf 13624254603)) (node (lf 15772016811) (lf 10201563160) (lf 15772016811) (lf 15772016811)) (node (lf 1630405) (lf 131952938975276) (lf 1630405) (lf 1630405)) (node (lf 132506789388457) (lf 13153894427) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 83418980840614172431630340) (lf 774711505823563816) (lf 1153055658985029712) (lf 83418980840614172431630340)) (node (lf 12282388627) (lf 8855392004271011168284) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 1008905280899776564) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347177) (lf 1130531062973005892) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 84122774184073) (lf 954875284275494988) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813353) (lf 7822338308443889827870) (lf 31339772813353) (lf 31339772813353)) (node (lf 761939) (lf 1008923970718318670) (lf 761939) (lf 761939)) (node (lf 3162371) (lf 135249057988616) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 127553281785876) (lf 9463472261)) (node (lf 127005875364007) (lf 6715398552731947221016) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228243487) (lf 11275305000) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1130504671069667342) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835717) (lf 116561319460899) (lf 17181573200) (lf 112711552835717)) (node (lf 1062952877763674276) (lf 8855193845887406506012) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712265) (lf 8265006131814288850990) (lf 1712265) (lf 1712265)) (node (lf 68726792233005) (lf 16509747227) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6641530511650192507012) (lf 864785697394393132) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 6715371534432717832222) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 8265096208204882935862) (lf 16309199059) (lf 16309199059)) (node (lf 68727329415253) (lf 1044949473161969744) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269907) (lf 639043) (lf 1269907) (lf 1269907)) (node (lf 4362543145) (lf 131951999451166) (lf 4362543145) (lf 4362543145)) (node (lf 1728667) (lf 131955757547606) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 8781478916191355863048) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 1153056754470141972) (lf 2617368583)) (node (lf 57728185999399) (lf 8264961083723387158552) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441906360) (lf 8855247897879028072492) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241445) (lf 10403086356) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206178758790) (lf 10200834072) (lf 1153012775078117412) (lf 783713206178758790)) (node (lf 131403384938639) (lf 8855220867485170778140) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 116559910174766) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1071946881670430756) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279781031942) (lf 95668451377198) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 8855211861385427648542) (lf 1499191) (lf 1499191)) (node (lf 16443416773) (lf 1080969471202017344) (lf 16443416773) (lf 16443416773)) (node (lf 7986667575) (lf 1130537662861443182) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551816850382935736334) (lf 15033172035) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 864792845495894168) (lf 8855220874082240544808) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101305037) (lf 16845438984) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 101164465455116) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3309923) (lf 134151425392676) (lf 1122313)) (node (lf 128105521160359) (lf 1008889885857792024) (lf 128105521160359) (lf 128105521160359)) (node (lf 14295867589) (lf 112161729380396) (lf 14295867589) (lf 14295867589)) (node (lf 16040927463) (lf 16845553686) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080049508360) (lf 10940022812) (lf 7674728341350577111096) (lf 1225023080049508360)) (node (lf 4362444841) (lf 7822284264148849655836) (lf 4362444841) (lf 4362444841)) (node (lf 8707800064226900869260) (lf 864790092823658548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946257) (lf 1130538757541249062) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7895918115861830975622) (lf 13087703092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505339063) (lf 98966650126366) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430036119) (lf 1080976068271784012) (lf 14430036119) (lf 14430036119)) (node (lf 206715971502136) (lf 6051198663690790535176) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1368227) (lf 8264843990133075312664) (lf 1368227) (lf 1368227)) (node (lf 1564827) (lf 100066832859176) (lf 1564827) (lf 1564827)) (node (lf 123160269340830) (lf 1071941932593037320) (lf 123160269340830) (lf 123160269340830)) (node (lf 3309863) (lf 81373390077966) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 90169483231246) (lf 286725)) (node (lf 88255274378863047984037892) (lf 6420178589958019465240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1400987) (lf 8855301938875533361192) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 1130538755527983112) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10268778631) (lf 3309929) (lf 127554489745446) (lf 10268778631)) (node (lf 828755251310133384) (lf 954846692208443416) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630279) (lf 8265096202707324796972) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1130512368188047382) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 783715955963707422) (lf 8707800052675719594040) (lf 12013723795)) (node (lf 925741) (lf 105563585773596) (lf 925741) (lf 925741)) (node (lf 44535523106831) (lf 112162266251316) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722695761) (lf 1044936279022436408) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 105564055650368) (lf 1253401) (lf 1253401)) (node (lf 135801968418967) (lf 8855256897381701435422) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761493) (lf 8265105227498765598796) (lf 1761493) (lf 1761493)) (node (lf 14020088513050675347548) (lf 6789077433839769534472) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7674674275065304383502) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 92369177608216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559213) (lf 8265096200508301541416) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 1130537656284774412) (lf 1925349) (lf 1925349))) (node (node (lf 1946263563) (lf 3187075) (lf 17181474884) (lf 1946263563)) (node (lf 3020201997) (lf 7822131141761518780444) (lf 3020201997) (lf 3020201997)) (node (lf 14027382921) (lf 98967723868206) (lf 14027382921) (lf 14027382921)) (node (lf 16040960235) (lf 16845946950) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670547) (lf 918841537642201128) (lf 9076897093423981297774) (lf 117108525670547)) (node (lf 31339638464533) (lf 963856090486456348) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965261) (lf 7822284278442500816950) (lf 7583965261) (lf 7583965261)) (node (lf 1085498367919587536) (lf 140754334285892) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12416393367) (lf 112161125793868) (lf 12416393367) (lf 12416393367)) (node (lf 4362543159) (lf 963857187447881758) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 131949717749838) (lf 1827037) (lf 1827037)) (node (lf 3285391) (lf 1153011673687425032) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3539277) (lf 9002749779680795328532) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 7895990173451506008088) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292319) (lf 7895990184446622285868) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 936833944174329870) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828892453707914) (lf 810737553325326360) (lf 134156257230956) (lf 918828892453707914)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 5302214667) (lf 7822338317239982850094) (lf 5302214667) (lf 5302214667)) (node (lf 130307900154029) (lf 2097403) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957885309060) (lf 1080971124496269356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025317) (lf 8264898036627138740254) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 117659958689846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706483601589) (lf 1130537660848177232) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164998020038606868) (lf 116559172304980) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101717107974297) (lf 7084324435803647606824) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 85221681618958) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 9076734907762302648328) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3473755) (lf 17181098006) (lf 9597689991)) (node (lf 31338833158153) (lf 7896071238244798824472) (lf 31338833158153) (lf 31338833158153)) (node (lf 680003) (lf 8264961094718503436332) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 882790749048438804) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206178758790) (lf 756694358065217564) (lf 1153049058962374692) (lf 783713206178758790)) (node (lf 1071961176664227982) (lf 7896017197248293535772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871749) (lf 1008901982364893230) (lf 130305886871749) (lf 130305886871749)) (node (lf 110620845065368920025317422) (lf 882796796832153638) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118208171548823) (lf 864790095440904244) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 7084333437505344225310) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 954868682440998976) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 140754334695542) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 122606218043535) (lf 1335420) (lf 122606218043535) (lf 122606218043535)) (node (lf 516147) (lf 7822230227550390878248) (lf 516147) (lf 516147)) (node (lf 1008927826794610844) (lf 828747552714588168) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3408159) (lf 134149814779916) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 108861181181966) (lf 1204357)) (node (lf 95119098552453) (lf 8264852997332330070040) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548349) (lf 7822338313941447966760) (lf 1548349) (lf 1548349)) (node (lf 17248821471) (lf 9395462156) (lf 17248821471) (lf 17248821471))) (node (node (lf 11342520453) (lf 3162479) (lf 17181229094) (lf 11342520453)) (node (lf 1044936279962452104) (lf 963853891463200792) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12027736546106338197510) (lf 8265105209906579554348) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 1130538756467507222) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 107212987547678) (lf 9003074065242245660740) (lf 1220629)) (node (lf 11216124835161132335144) (lf 112160655638556) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 61028197523471) (lf 12080234548) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577312605488510992464) (lf 1130537659237564472) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 31337759285257) (lf 1080969474624847936) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 7822284265248361283614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761433) (lf 123158993305676) (lf 1761433) (lf 1761433)) (node (lf 141303419248833) (lf 91268592222216) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 1153035863346249742) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 774702704026288152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12684992669) (lf 8265105207707556298792) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 10403037198) (lf 1925351) (lf 1925351))) (node (node (lf 5167751181) (lf 3416479) (lf 135253218738246) (lf 5167751181)) (node (lf 95119232770189) (lf 86871887822876) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712325) (lf 8264961095818015064110) (lf 1712325) (lf 1712325)) (node (lf 68727060930667) (lf 16846225512) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117108525703317) (lf 107213659013160) (lf 117108525703317) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 123155772080156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948557) (lf 105565330604086) (lf 16174948557) (lf 16174948557)) (node (lf 16577896691) (lf 1130531063107223622) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416393353) (lf 13691805772) (lf 12416393353) (lf 12416393353)) (node (lf 35737953542185) (lf 954849990743326750) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 1008922873085821012) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 9002758780282980319240) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3539279) (lf 1153022669609173012) (lf 13221798021)) (node (lf 31338833174565) (lf 6715425574329711493144) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744825) (lf 95669054717996) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 1130533258372415502) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154370575) (lf 864780748853870616) (lf 17181818990) (lf 3154370575)) (node (lf 7449468967) (lf 94568469331996) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 954858784151945262) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 882795697320525860) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836387863) (lf 11544059948) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 6715389548831227346974) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879364) (lf 7896125303430559924288) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 134706416484532) (lf 1130534363923857512) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 121506572181645) (lf 14228676692) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288703145) (lf 8855211866882985787432) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820749) (lf 1130480481410842632) (lf 6241820749) (lf 6241820749)) (node (lf 3375385) (lf 6789041407241773760524) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 1153022669743390742) (lf 10134610055)) (node (lf 7046897705) (lf 105563317338136) (lf 7046897705) (lf 7046897705)) (node (lf 1728707) (lf 7822284272944942678060) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1130531059751780372) (lf 7047274567) (lf 7047274567))) (node (node (lf 122889) (lf 864780749122306076) (lf 8560118003799113007142) (lf 122889)) (node (lf 385069) (lf 98966515908636) (lf 385069) (lf 385069)) (node (lf 130306155323533) (lf 11677958190) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080995317913796782) (lf 936839992360697894) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532435) (lf 954870335466537012) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104703966975552176150) (lf 8855220868584682405918) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 117660629778496) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 78074452492296) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459918) (lf 6198808653873847435288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564861) (lf 98967321215016) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 891797947497889800) (lf 6510338079) (lf 6510338079)) (node (lf 3522847) (lf 9002749775282748817420) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 134149948997646) (lf 1204359)) (node (lf 125906229502117) (lf 6641584554839210524696) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389140541) (lf 112161460944936) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474257) (lf 1130494775330652172) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 80396297311661228071944203) (lf 3309935) (lf 129754720993336) (lf 80396297311661228071944203)) (node (lf 11611234443) (lf 123155503644696) (lf 11611234443) (lf 11611234443)) (node (lf 15503777927) (lf 1008900882853265452) (lf 15503777927) (lf 15503777927)) (node (lf 16175145191) (lf 16845684774) (lf 16175145191) (lf 16175145191))) (node (node (lf 46731190542357) (lf 10940039198) (lf 8781695128555888640080) (lf 46731190542357)) (node (lf 12282405043) (lf 1080949679992717340) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 8265105214304626065460) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363561) (lf 1130512371275055172) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10330428896601853558792) (lf 12885450816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653868811560468630) (lf 864777998195752990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843353) (lf 1080980466318344270) (lf 1843353) (lf 1843353)) (node (lf 141303352131776) (lf 114358336749576) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 90169885884436) (lf 2483200005)) (node (lf 100616656707719) (lf 8855211858086892765208) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592287) (lf 123156577386536) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 747682759824424974) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 3539325) (lf 130855843250256) (lf 112711552835723)) (node (lf 130304812884133) (lf 756690504540028956) (lf 130304812884133) (lf 130304812884133)) (node (lf 1613961) (lf 864786791201767470) (lf 1613961) (lf 1613961)) (node (lf 68727060930605) (lf 16846274670) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525670533) (lf 878297596391964716) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593222676) (lf 6346436652957855711262) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 963870381587415094) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1130537660177088582) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 131954482479182) (lf 253979) (lf 253979)) (node (lf 3825639465) (lf 117658348077086) (lf 3825639465) (lf 3825639465)) (node (lf 1826971) (lf 14228095060) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 7674674271766769500168) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 1153049057888632852) (lf 2617319431)) (node (lf 2751782921) (lf 98966247473176) (lf 2751782921) (lf 2751782921)) (node (lf 1153027620231151800) (lf 7822230229749414133804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 1130538755930636302) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863667727) (lf 1080953530968047640) (lf 6789149506826970382372) (lf 43433863667727)) (node (lf 131403384971407) (lf 7822203199355556839452) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 95665833754670) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218401956012) (lf 1044925283906158628) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 47832446984211) (lf 107214061289518) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002839869819446395028) (lf 7822194193255813709854) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916693) (lf 954868679756595264) (lf 14295916693) (lf 14295916693)) (node (lf 2023543) (lf 1130534364192292972) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873420) (lf 14362894422) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864792845495992488) (lf 783718699374067752) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6241755165) (lf 698140414741495816) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 82472767504396) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 114360215797796) (lf 13355901063)) (node (lf 92919941079177) (lf 918817895189413912) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940561512599404548) (lf 864785694777147436) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798663) (lf 1130538756333289492) (lf 7986798663) (lf 7986798663))) (node (node (lf 5435924489) (lf 1080971123422527516) (lf 9003074048749571244070) (lf 5435924489)) (node (lf 532527) (lf 100066027552796) (lf 532527) (lf 532527)) (node (lf 130306960629901) (lf 7822284277342989189172) (lf 130306960629901) (lf 130306960629901)) (node (lf 131407344877742) (lf 1130533259983028262) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782210711) (lf 107214464319540) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669491) (lf 7896017198347805163550) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134423) (lf 12885917760) (lf 14430134423) (lf 14430134423)) (node (lf 7852597305) (lf 9076437670186895654920) (lf 7852597305) (lf 7852597305))) (node (node (lf 352291) (lf 7084252369413516525592) (lf 352291) (lf 352291)) (node (lf 2056381) (lf 8264961092519480180776) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 1044920334828765192) (lf 15101321431) (lf 15101321431)) (node (lf 3326245) (lf 9076626823570268815372) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 7674593210272011567118) (lf 1335435)) (node (lf 8412526037914533249156) (lf 7822176175558769311768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094009373) (lf 1080956277062484008) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 1130517865075179532) (lf 843843) (lf 843843))) (node (node (lf 11476787339) (lf 3277175) (lf 114362363281476) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 6198817663272125448220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15637995717) (lf 11543740460) (lf 15637995717) (lf 15637995717)) (node (lf 15638241449) (lf 13154607172) (lf 15638241449) (lf 15638241449))) (node (node (lf 86321931657363) (lf 878296496611885096) (lf 8781713156148537688168) (lf 86321931657363)) (node (lf 16308953267) (lf 954848891231698972) (lf 16308953267) (lf 16308953267)) (node (lf 6510223439) (lf 123157382692916) (lf 6510223439) (lf 6510223439)) (node (lf 132507057856721) (lf 1130533261996294212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094462613) (lf 963882483530252364) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772813337) (lf 7896125284738862252062) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 1080981565829988430) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 17180983304) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 129752305074196) (lf 10000343173)) (node (lf 127005338427527) (lf 7084333434206809341976) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575607) (lf 6715398563727063498796) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 882790748645785614) (lf 1990819) (lf 1990819))) (node (node (lf 112711552966797) (lf 734173610880778264) (lf 130857453863016) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 756690507627036700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15638077577) (lf 8855301942174068244526) (lf 15638077577) (lf 15638077577)) (node (lf 110016824881924623630630988) (lf 16510050422) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7822122132367603810436) (lf 918841537910636588) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 7084306415907579953182) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 954863184882860086) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 1130531063778312272) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269899) (lf 1597518) (lf 1269899) (lf 1269899)) (node (lf 4362543129) (lf 10604216350) (lf 4362543129) (lf 4362543129)) (node (lf 2056395) (lf 14362312790) (lf 2056395) (lf 2056395)) (node (lf 3457291) (lf 9002839845076273135624) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 101165136543766) (lf 4764852231)) (node (lf 57727112241161) (lf 819738703387082776) (lf 57727112241161) (lf 57727112241161)) (node (lf 1597507) (lf 810742499248603180) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 738675560972320788) (lf 16443613413) (lf 16443613413))) (node (node (lf 86871016292486) (lf 10939990040) (lf 8560118002699601379364) (lf 86871016292486)) (node (lf 855780147877691534) (lf 95667980976156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947140) (lf 8265105211006091182126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856700463) (lf 1130534359360454692) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87421443301523) (lf 107214061666350) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 774706005648179230) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295802005) (lf 105561438404672) (lf 14295802005) (lf 14295802005)) (node (lf 65427854778423) (lf 1130538762373087342) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10551960965571011592206) (lf 15033983072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845361676440) (lf 783718702461075496) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101304989) (lf 738675560167014408) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 107761535320076) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1677795335) (lf 3342691) (lf 135250937036836) (lf 1677795335)) (node (lf 101716168319113) (lf 1080947480969461784) (lf 101716168319113) (lf 101716168319113)) (node (lf 15369609413) (lf 954857684640317484) (lf 15369609413) (lf 15369609413)) (node (lf 16577798375) (lf 738675561106538518) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 10469531676) (lf 8707746009480191049784) (lf 1543675923)) (node (lf 368681) (lf 7896071240443822080028) (lf 368681) (lf 368681)) (node (lf 8707854109071898132620) (lf 105565196386356) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211053) (lf 140754334040102) (lf 7584211053) (lf 7584211053))) (node (node (lf 7896026205551489900690) (lf 864791194952532022) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 7084369466302363254814) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 13690847308) (lf 16577650839) (lf 16577650839)) (node (lf 2056315) (lf 6124985639985762959368) (lf 2056315) (lf 2056315))) (node (node (lf 1400995) (lf 8855139800492854706200) (lf 1400995) (lf 1400995)) (node (lf 2056383) (lf 864783492666884136) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 1130534357481406472) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 9002677718788222386190) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 91268994875406) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 7084261376612771282968) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2056363) (lf 864783495753891880) (lf 2056363) (lf 2056363)) (node (lf 193520556818512) (lf 140747891343368) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 11342520455) (lf 3195245) (lf 130853024677926) (lf 11342520455)) (node (lf 1044936279962468516) (lf 116558433779736) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 56630687948871) (lf 8855392013067104190508) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 1130531059885998102) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 819744752982736926) (lf 8781587028970692018232) (lf 14161207443)) (node (lf 532521) (lf 8265060165114212745244) (lf 532521) (lf 532521)) (node (lf 61028331806735) (lf 954862082686828596) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194665) (lf 1130531062167699512) (lf 7584194665) (lf 7584194665))) (node (node (lf 13745439023113) (lf 954868685058244672) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 100066161770526) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150809) (lf 117661435084876) (lf 14430150809) (lf 14430150809)) (node (lf 14020088513050675216444) (lf 7674521149379438624776) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1089541) (lf 3178821) (lf 8781478919489890746382) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 6420241640352802766872) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559197) (lf 8855392010868080934952) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 1130538755796418572) (lf 1990885) (lf 1990885))) (node (node (lf 1946263557) (lf 3219847) (lf 114362497499206) (lf 1946263557)) (node (lf 7315234853) (lf 7895918118056491204636) (lf 7315234853) (lf 7315234853)) (node (lf 1908935) (lf 7084369475098456277038) (lf 1908935) (lf 1908935)) (node (lf 15906726059) (lf 13959913552) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283283) (lf 954870334661230632) (lf 1153055660998295662) (lf 117110136283283)) (node (lf 64325255864357) (lf 117658213859356) (lf 64325255864357) (lf 64325255864357)) (node (lf 7584096337) (lf 8265006136212335362102) (lf 7584096337) (lf 7584096337)) (node (lf 1153054011731837136) (lf 936857584546742342) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 101715094446217) (lf 112163273277516) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772715033) (lf 1008893184392675358) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810643) (lf 16107044942) (lf 1810643) (lf 1810643)) (node (lf 3293443) (lf 6789149491433807593480) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 9002758786880050085908) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 8855220865286147522584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819226783) (lf 8264925065921484406828) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 1130517865209397262) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046286980775231620) (lf 878300893584719896) (lf 135255768875116) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 7895981168451274506268) (lf 3154468903) (lf 3154468903)) (node (lf 15772262603) (lf 8265060175009817395246) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 747687708499165220) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 94568939749420) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 8855193846986918133790) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 1130538760359821392) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478164998020038606860) (lf 116561319788628) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719529) (lf 7822194198753371848744) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 137998641618964) (lf 6510321741) (lf 6510321741)) (node (lf 3522833) (lf 1153035862943596552) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 7305739397988488773654) (lf 10134560903)) (node (lf 57728185999397) (lf 8265006119719660945432) (lf 57728185999397) (lf 57728185999397)) (node (lf 1614019) (lf 819749698503360556) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1130511268542185492) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739465) (lf 774708756574732316) (lf 9003074047650059616292) (lf 1006739465)) (node (lf 8781505959233624260750) (lf 8264952078723155656732) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 123156980039726) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090799) (lf 1130511269750145062) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615582834823) (lf 918833290969448500) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633159703) (lf 7822203200455068467230) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 116561118134336) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805928128694) (lf 76974940848136) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 855771350710796430) (lf 1015875) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516123) (lf 7896017203845363302440) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 1130504670667014152) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 135249326424076) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 114358739402766) (lf 1335429)) (node (lf 125905692598437) (lf 711652312329994264) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575925) (lf 8265060171711282511912) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490641) (lf 10403020812) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11342651529) (lf 3211631) (lf 108863999754296) (lf 11342651529)) (node (lf 1400875) (lf 117657945423896) (lf 1400875) (lf 1400875)) (node (lf 12027736550504384708614) (lf 8855401020266358947884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 11007123492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944596496403) (lf 1080953531370700830) (lf 1153035867104346182) (lf 15944596496403)) (node (lf 1466419) (lf 954848888547295260) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 8265096207105371308084) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192107241) (lf 1130538758749208632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330428896601853558792) (lf 105564056027200) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651925142) (lf 7896071241543333707806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843413) (lf 1080976069077368908) (lf 1843413) (lf 1843413)) (node (lf 17248944352) (lf 101164197019656) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1153052356020912142) (lf 1409392645)) (node (lf 100617059377319) (lf 7822194189957278826520) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564735) (lf 8855401018067335692328) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 16845488142) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3441021) (lf 17181491270) (lf 42334217805837)) (node (lf 130303739125925) (lf 6346436651858344083484) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638077637) (lf 819750798014988334) (lf 15638077637) (lf 15638077637)) (node (lf 68726792478797) (lf 15838961772) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516071190661) (lf 11275624488) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 1080949680798302236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353741) (lf 7896125297933001785398) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577880275) (lf 1130533262130511942) (lf 16577880275) (lf 16577880275))) (node (node (lf 828746454143238280) (lf 116561319460942) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953542169) (lf 116558836432926) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 123159530176596) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 9076545756577952743432) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3211601) (lf 9002893894868871446548) (lf 1105927)) (node (lf 22542605918217) (lf 7084360455804573614104) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728441) (lf 7084360466799689891884) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 1071941932995690510) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301854223) (lf 918841536568459288) (lf 135256305746036) (lf 5301854223)) (node (lf 7449468943) (lf 6715398554930970476572) (lf 7449468943) (lf 7449468943)) (node (lf 59928551710789) (lf 963865983540903982) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994218402152652) (lf 1130511269615927332) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 47830433718279) (lf 13087637548) (lf 47830433718279) (lf 47830433718279)) (node (lf 6936804533563976614036) (lf 7084324430306089467934) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 8265060184905422045248) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1103514964915290292) (lf 1130537662458789992) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 846763051944411276) (lf 117660831416406) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288703129) (lf 774711503206318120) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369941) (lf 1130481580922486792) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 1152999579327774732) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 9076734915458884042774) (lf 11208351879)) (node (lf 7046766601) (lf 918817892102406168) (lf 7046766601) (lf 7046766601)) (node (lf 1613893) (lf 7896071249239915102252) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1130533258775068692) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435940873) (lf 918841536836894748) (lf 8781587019075087368230) (lf 5435940873)) (node (lf 7583686701) (lf 7084369465202851627036) (lf 7583686701) (lf 7583686701)) (node (lf 130306960629957) (lf 7084369478396991160372) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080995317913796782) (lf 1130517866820010022) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782145171) (lf 1008913530995081268) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407757334) (lf 783713204902936606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248672326) (lf 123158187999296) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986913385) (lf 6124958618387998687240) (lf 7986913385) (lf 7986913385))) (node (node (lf 8191210140077751713934) (lf 6346382606463792283672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548467) (lf 7084369471799921393704) (lf 1548467) (lf 1548467)) (node (lf 6376054863) (lf 1130512367248523272) (lf 6376054863) (lf 6376054863)) (node (lf 3178789) (lf 7231952416195958210572) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 135249460641806) (lf 1335431)) (node (lf 6641602578041397330052) (lf 6715371531134182948888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074925) (lf 954855485617061928) (lf 4094074925) (lf 4094074925)) (node (lf 17248821457) (lf 1130504670935449612) (lf 17248821457) (lf 17248821457))) (node (node (lf 9597722763) (lf 3457393) (lf 134152767569976) (lf 9597722763)) (node (lf 15772000427) (lf 1080947481775046680) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 123156845821996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257833) (lf 12349300792) (lf 15638257833) (lf 15638257833))) (node (node (lf 46732801155093) (lf 10603749406) (lf 1153049061915164752) (lf 46732801155093)) (node (lf 12148170899) (lf 10469621788) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 8855401024664405458996) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 936856485035114564) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261038683667218440) (lf 13087801408) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1515577) (lf 105563719991326) (lf 1515577) (lf 1515577)) (node (lf 123159665344664) (lf 116556554731598) (lf 123159665344664) (lf 123159665344664)) (node (lf 141303352131776) (lf 127552476479496) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 101165002326036) (lf 4630683653)) (node (lf 127005875314855) (lf 774702707113295896) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309039) (lf 1080956277868068904) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1130494775464869902) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 3383707) (lf 134154378182736) (lf 95118293049477)) (node (lf 130303739076749) (lf 7822176177757792567324) (lf 130303739076749) (lf 130303739076749)) (node (lf 15637979273) (lf 7822284274044454305838) (lf 15637979273) (lf 15637979273)) (node (lf 62129722466349) (lf 16375832692) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136348821) (lf 810742501865848876) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 6420223629252828135454) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 1008906378532208694) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 1130538759688732742) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 13087244366) (lf 1286299) (lf 1286299)) (node (lf 3825639449) (lf 123155906297886) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 8855446079352376918102) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 8560117987306438590472) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 9076897043945958047764) (lf 4764803079)) (node (lf 7046766631) (lf 7084369463003828371480) (lf 7046766631) (lf 7046766631)) (node (lf 140750441922748) (lf 7896017206044386557996) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 140754333843470) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 89620399226904) (lf 8560036937906308562980) (lf 96217938911371)) (node (lf 105015105872015) (lf 7895990175650529263644) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 11677581358) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 1130531060825522212) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447049751) (lf 954870335063883822) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 7895981169550786134046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443482325) (lf 963875879145553984) (lf 16443482325) (lf 16443482325)) (node (lf 7986896983) (lf 1130537662727225452) (lf 7986896983) (lf 7986896983))) (node (node (lf 8117414155484147122316) (lf 123156242071648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864792845495992472) (lf 7895990182247599030312) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369885) (lf 1130485978969063432) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 90169349013516) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 127554355527716) (lf 13356032135)) (node (lf 128104447402149) (lf 112160387203096) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940565910645915652) (lf 105564659515436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798631) (lf 140754333892628) (lf 7986798631) (lf 7986798631))) (node (node (lf 663565) (lf 89620667662364) (lf 9076897053841562697766) (lf 663565)) (node (lf 7583834159) (lf 7527136358968959959068) (lf 7583834159) (lf 7583834159)) (node (lf 8707854109071898132676) (lf 7896071253637961613364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 1130534359494672422) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145159) (lf 12080930868) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015777091751) (lf 8264952079822667284510) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038103) (lf 963882476215320652) (lf 14967038103) (lf 14967038103)) (node (lf 206716105818168) (lf 1152999579059339272) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 417827) (lf 7526974227183351070744) (lf 417827) (lf 417827)) (node (lf 1564851) (lf 8855256902879259574312) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 1130531058946473992) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 1153022669072302092) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 8560036925811680657422) (lf 1597579)) (node (lf 8412526040113556504708) (lf 8264898033328603856920) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389107757) (lf 92367298871336) (lf 8389107757) (lf 8389107757)) (node (lf 942147) (lf 1130531059214909452) (lf 942147) (lf 942147))) (node (node (lf 13624270987) (lf 3424633) (lf 129755526299716) (lf 13624270987)) (node (lf 1417261) (lf 6346391615862070296604) (lf 1417261) (lf 1417261)) (node (lf 13356277897) (lf 6715425586424339398702) (lf 13356277897) (lf 13356277897)) (node (lf 16175145129) (lf 16845930564) (lf 16175145129) (lf 16175145129))) (node (node (lf 99516071190675) (lf 783718705078321192) (lf 9003074085033454960744) (lf 99516071190675)) (node (lf 16308920467) (lf 116558702215196) (lf 16308920467) (lf 16308920467)) (node (lf 7583965263) (lf 1080962874937835572) (lf 7583965263) (lf 7583965263)) (node (lf 141303419347153) (lf 1130534361507938372) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893333) (lf 1008918479804039244) (lf 10268893333) (lf 10268893333)) (node (lf 3825655861) (lf 8265060166213724373022) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 14362001486) (lf 778315) (lf 778315)) (node (lf 3195139) (lf 8707601867903835865096) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 134150351650836) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 7527055291976643887128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575599) (lf 7084333445201925619756) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 1130511268139532302) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774704907278172292) (lf 756694357796782104) (lf 134155988795496) (lf 774704907278172292)) (node (lf 1062952877763674252) (lf 92369446043676) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1908873) (lf 864786794288775214) (lf 1908873) (lf 1908873)) (node (lf 110016382146554406048989228) (lf 16509788278) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957885309074) (lf 107213927071788) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 7527028273677414498334) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 116560447045686) (lf 16309215443) (lf 16309215443)) (node (lf 8389566517) (lf 1130533262801600592) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 963886881576763476) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 6420241649148895789096) (lf 3825541145) (lf 3825541145)) (node (lf 1663131) (lf 131956428636256) (lf 1663131) (lf 1663131)) (node (lf 3375377) (lf 9076626821371245559816) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 114359276273686) (lf 2617434119)) (node (lf 3825541157) (lf 100065759117336) (lf 3825541157) (lf 3825541157)) (node (lf 565315) (lf 98967589650476) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 747682760227078164) (lf 15906676933) (lf 15906676933))) (node (node (lf 95667109314694) (lf 10201096216) (lf 8707691955289546227748) (lf 95667109314694)) (node (lf 1071961176664260774) (lf 7084360458003596869660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344237589254090412032012) (lf 8855401021365870575662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 61030076637231) (lf 1130537657895387172) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 100615582834835) (lf 11678277678) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 94568603549726) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416725) (lf 12885540928) (lf 16443416725) (lf 16443416725)) (node (lf 13798700558169410289718) (lf 140754334629998) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10551960982613777399830) (lf 131952335093872) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516157) (lf 95668786282536) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 1130493675550572552) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 114358605185036) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2751668233) (lf 3178857) (lf 17181212708) (lf 2751668233)) (node (lf 128105521160357) (lf 10201186328) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758931077) (lf 963864884029276204) (lf 13758931077) (lf 13758931077)) (node (lf 15638257863) (lf 1130494776001740822) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 13087506460) (lf 7674737348549831868472) (lf 10134659219)) (node (lf 7583670313) (lf 8265006121918684200988) (lf 7583670313) (lf 7583670313)) (node (lf 8707854107422429315212) (lf 8265060178308352278580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 1130511270958104632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026202252887867526) (lf 1080963977066709046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 7527091324072197799966) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 7896161338824648720460) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 9002677715489687502856) (lf 1024123) (lf 1024123))) (node (node (lf 1466531) (lf 702645113075236888) (lf 1466531) (lf 1466531)) (node (lf 1466539) (lf 7822284270745919422504) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 1098963530357309448) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178801) (lf 82472901722126) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 1106053) (lf 3522869) (lf 101164599672846) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 7526983234382605828120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2056347) (lf 105564391079976) (lf 2056347) (lf 2056347)) (node (lf 193520556802128) (lf 140754333794312) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 92919001325701) (lf 3244397) (lf 134151559610406) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 8265105198911463276568) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 47834057990151) (lf 954857687324721196) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 1130534358420930582) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161436819) (lf 918823944785068062) (lf 9076734934150581715000) (lf 14161436819)) (node (lf 925737) (lf 8855355975473992138780) (lf 925737) (lf 925737)) (node (lf 61028197556295) (lf 963869282075787316) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194641) (lf 1130533261190987832) (lf 7584194641) (lf 7584194641))) (node (node (lf 31337759301653) (lf 954870336271843392) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 7527136360068471586846) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843415) (lf 8855446073854818779212) (lf 1843415) (lf 1843415)) (node (lf 14020088513050138345532) (lf 1153003977105915912) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 9076626824669780443150) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 7084324427007554584600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685058221) (lf 954855488301465640) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 698139315632504846) (lf 1876163) (lf 1876163))) (node (node (lf 3020136461) (lf 3375485) (lf 130855172161606) (lf 3020136461)) (node (lf 7315234829) (lf 8855148809891132719132) (lf 7315234829) (lf 7315234829)) (node (lf 1630345) (lf 819750794927980590) (lf 1630345) (lf 1630345)) (node (lf 16040943819) (lf 16846028880) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321931657349) (lf 1080956280485314600) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 8855446047466539712540) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078771788) (lf 8855301946572114755638) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1153054011731804368) (lf 1130517868967493702) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10268876937) (lf 13691543628) (lf 10268876937) (lf 10268876937)) (node (lf 3825655849) (lf 1080950779504345118) (lf 3825655849) (lf 3825655849)) (node (lf 1810635) (lf 1015886) (lf 1810635) (lf 1810635)) (node (lf 3326211) (lf 7674593206973476683784) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3408207) (lf 7674674278363839266836) (lf 11074183301)) (node (lf 1384489) (lf 783709906368053272) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 8855220876281263800364) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1044920335231418382) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828892453707908) (lf 819738698689306648) (lf 17181802604) (lf 918828892453707908)) (node (lf 3154468879) (lf 8855211860285916020764) (lf 3154468879) (lf 3154468879)) (node (lf 13758980235) (lf 8855355985369596788782) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 1130494776941264932) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 17044108140551) (lf 107213927448620) (lf 17044108140551) (lf 17044108140551)) (node (lf 103915996881045) (lf 92369580261406) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158341) (lf 131953610063926) (lf 64327135158341) (lf 64327135158341)) (node (lf 134706416615636) (lf 140754334384208) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 85837127663780156267462668) (lf 14228414548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288719513) (lf 7895981175048344272936) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389402717) (lf 138001057775643) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 1153049057083326472) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 7674674279463350894614) (lf 11208302727)) (node (lf 57727112224777) (lf 8855301930079440338968) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 100067101294636) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1130517865612050452) (lf 1892455) (lf 1892455))) (node (node (lf 122893) (lf 878296495806578716) (lf 9076897052742051069988) (lf 122893)) (node (lf 3154485289) (lf 8855247889082935050268) (lf 3154485289) (lf 3154485289)) (node (lf 130306155323589) (lf 1080959576402952238) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192058031) (lf 891803996086911014) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782161559) (lf 918841538447507508) (lf 118209782161559) (lf 118209782161559)) (node (lf 93694038668630720082395158) (lf 7895990176750040891422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 8265105220901695832128) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 1152998479547695112) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999886538786652302) (lf 1597564) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1007679) (lf 8264952085320225423400) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 882790748243132424) (lf 6510338135) (lf 6510338135)) (node (lf 3473695) (lf 17181016076) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 127552879132686) (lf 1597573)) (node (lf 99517145063557) (lf 86871619387416) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575917) (lf 8855355982071061905448) (lf 4362575917) (lf 4362575917)) (node (lf 15101305041) (lf 9396248588) (lf 15101305041) (lf 15101305041))) (node (node (lf 756688309476966532) (lf 3244399) (lf 114361557975096) (lf 756688309476966532)) (node (lf 3154485291) (lf 8855446045267516456984) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 117659287601196) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 16845668388) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509587) (lf 89620801880094) (lf 9076897071433748742214) (lf 46731190509587)) (node (lf 3691421747) (lf 963856087936253980) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 954862085371232308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363565) (lf 140754334187576) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1261021641035644936) (lf 12885426211) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076626847213796245654) (lf 8265006123018195828766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101239449) (lf 131955086458956) (lf 15101239449) (lf 15101239449)) (node (lf 17248944320) (lf 107761266884616) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 82473304375316) (lf 2483134469)) (node (lf 96218610196615) (lf 7895981166252251250712) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592311) (lf 117659019165736) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 738675560569667598) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 3473789) (lf 127557308317776) (lf 95118293049483)) (node (lf 130303739125901) (lf 6641584557038233780252) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027366537) (lf 100067235512366) (lf 14027366537) (lf 14027366537)) (node (lf 68727060930661) (lf 16846258284) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136316053) (lf 13087604776) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 131951865233436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16175079633) (lf 8265060179407863906358) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 1071965573368102982) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 117653516173379) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 8265105202209998159902) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 1080980467123880020) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 1153012773199069192) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 9002947938064399990804) (lf 1006706695)) (node (lf 57727112241189) (lf 7896017195049270280216) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624304824) (lf 7527082324569524437036) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564517) (lf 1130534357884059662) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301985295) (lf 107212584894488) (lf 17181868148) (lf 5301985295)) (node (lf 96218744414351) (lf 7084333436405832597532) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 1008901980485697582) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218402152620) (lf 891802896575283236) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 47832447000599) (lf 864786796906020910) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 7527046288075924013086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308434414017740820) (lf 918839885421969472) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1103514964915290292) (lf 1130538761970434152) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990878240020267148) (lf 14362632278) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101716973658265) (lf 94569274638376) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241820701) (lf 698139315229851656) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 81373255860236) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 91270471270436) (lf 13355835527)) (node (lf 57728185999369) (lf 7896125281440327368728) (lf 57728185999369) (lf 57728185999369)) (node (lf 11953940565911115702338) (lf 8265006130714777223212) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449927751) (lf 1130534358286712852) (lf 7449927751) (lf 7449927751))) (node (node (lf 663567) (lf 107212853329948) (lf 1153035864956862502) (lf 663567)) (node (lf 4362461225) (lf 7822239228152575868956) (lf 4362461225) (lf 4362461225)) (node (lf 121509793800333) (lf 8264961099116549947444) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436268718) (lf 1044926383417786406) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 100615985488007) (lf 1080962877555081268) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957927) (lf 95668115193886) (lf 101717107957927) (lf 101717107957927)) (node (lf 12617996332616565440534) (lf 1080969472007602240) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986913337) (lf 6789041405042750504968) (lf 7986913337) (lf 7986913337))) (node (node (lf 303139) (lf 6420169582758764707864) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 7527091329569755938856) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 936833943771676680) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 7674674273965792755724) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 17181032462) (lf 1597575)) (node (lf 8412526040113757855906) (lf 7084306412609045069848) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094074909) (lf 963862685006020648) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942032) (lf 1130511268005314572) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476770955) (lf 3482023) (lf 135252279214136) (lf 11476770955)) (node (lf 11745452171) (lf 131951596797976) (lf 11745452171) (lf 11745452171)) (node (lf 14027382981) (lf 1080958476891324460) (lf 14027382981) (lf 14027382981)) (node (lf 16175145189) (lf 16845832248) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801187861) (lf 13087522846) (lf 8781713142954398154832) (lf 46732801187861)) (node (lf 16308936883) (lf 8265096193911231774748) (lf 16308936883) (lf 16308936883)) (node (lf 5436465229) (lf 117659824472116) (lf 5436465229) (lf 5436465229)) (node (lf 141303419363537) (lf 1130517868833275972) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1261038683667202056) (lf 112163272900684) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 35737953558581) (lf 918821190637289502) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 14227767374) (lf 778333) (lf 778333)) (node (lf 141303352131776) (lf 134149546344456) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 114359142055956) (lf 4630814725)) (node (lf 100617059360903) (lf 94568200896536) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309023) (lf 131952670539816) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 828747553117241358) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093893) (lf 112163272884259) (lf 135253889826896) (lf 112710479093893)) (node (lf 846771849111306380) (lf 8264898035527627112476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1908945) (lf 7896071250339426730030) (lf 1908945) (lf 1908945)) (node (lf 68726792429645) (lf 16846323828) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117110136283269) (lf 819749701120606252) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 6641584558137745408030) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 12214452278) (lf 14430150867) (lf 14430150867)) (node (lf 8389566579) (lf 140754334302278) (lf 8389566579) (lf 8389566579))) (node (node (lf 1302683) (lf 1335374) (lf 1302683) (lf 1302683)) (node (lf 35737953443865) (lf 1080950780309930014) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 123159664394326) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 8707691939896383438856) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1153055654958497812) (lf 1543626759)) (node (lf 31338833174537) (lf 7822239225953552613400) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441922744) (lf 8264952087519248678956) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 1130485979774369812) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911367) (lf 107212585271320) (lf 9002758795676143108132) (lf 96217938911367)) (node (lf 131404458746023) (lf 8264925057125391384604) (lf 131404458746023) (lf 131404458746023)) (node (lf 51132458639373) (lf 8265096203806836424750) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080994217999302828) (lf 1130533259848810532) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 47832446984199) (lf 1080959579020197934) (lf 47832446984199) (lf 47832446984199)) (node (lf 9002857885867424645268) (lf 8264916051025648255006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832803989) (lf 1008911876090347584) (lf 14832803989) (lf 14832803989)) (node (lf 7986798679) (lf 140754334613612) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 15033720928) (lf 1302559) (lf 1302559)) (node (lf 833265998702641304) (lf 8264925063722461151272) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101305045) (lf 10402988040) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 91268860657676) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 129753378816036) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 963853888912998424) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115943859833552900) (lf 8265060173910305767468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 10403102742) (lf 6912794663) (lf 6912794663))) (node (node (lf 663561) (lf 107212853706780) (lf 1153055656166457382) (lf 663561)) (node (lf 925743) (lf 864776895597117468) (lf 925743) (lf 925743)) (node (lf 8117504253868195217548) (lf 8265006135112823734324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946281) (lf 1130537658029604902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6715326495144419672198) (lf 12080144436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 810734802667208734) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577650887) (lf 1008918473160114252) (lf 16577650887) (lf 16577650887)) (node (lf 206716105719864) (lf 81372987424776) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1351843) (lf 7895909108658213191704) (lf 1351843) (lf 1351843)) (node (lf 1564843) (lf 819747499480105000) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 1130533257969762312) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 1153035863212032012) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335443) (lf 3506497) (lf 8781397854696597929998) (lf 1335443)) (node (lf 1368103) (lf 8855193843688383250456) (lf 1368103) (lf 1368103)) (node (lf 8389107741) (lf 11274928168) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 1130533258238197772) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 134153572876356) (lf 7453250302387237781643)) (node (lf 3020251173) (lf 6641539521041959993372) (lf 3020251173) (lf 3020251173)) (node (lf 1712327) (lf 7896017207143898185774) (lf 1712327) (lf 1712327)) (node (lf 1080992019110461608) (lf 13288128539) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 117108257235091) (lf 810740302842593320) (lf 1153051262549065832) (lf 117108257235091)) (node (lf 8929043885775664726162) (lf 8265105201110486532124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 131953475846196) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419314385) (lf 1130537660042870852) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101715094462601) (lf 1080976071694614604) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558569) (lf 918821193724297246) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 1080987063388209230) (lf 680011) (lf 680011)) (node (lf 3219847) (lf 9002749773083725561864) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 135249863294996) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 783709903281045528) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575583) (lf 783720898397323308) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 891797947900542990) (lf 1876069) (lf 1876069))) (node (node (lf 918820095354028164) (lf 774708756306296856) (lf 135255500439656) (lf 918820095354028164)) (node (lf 8707709974640019669132) (lf 6420241642551826022428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476048404616) (lf 105564793733166) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 132507057873101) (lf 16846340214) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7822230218758660702340) (lf 954870334929666092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859493557) (lf 756691604051656734) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 8265105215404137693238) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 1071971070926241872) (lf 7852433461) (lf 7852433461))) (node (node (lf 10478020865789331144716) (lf 1008922877850550356) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288719541) (lf 6641602578033813061672) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 15033401440) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408145) (lf 1153022668803866632) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 134150485868566) (lf 4764917767)) (node (lf 2751766537) (lf 864774696573861912) (lf 2751766537) (lf 2751766537)) (node (lf 581699) (lf 7084369473998944649260) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1130494775867523092) (lf 15906676901) (lf 15906676901))) (node (node (lf 95668115988618) (lf 13087473688) (lf 9002893903664964468772) (lf 95668115988618)) (node (lf 1071952929991475342) (lf 7527082315773431414812) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947084) (lf 117659421818926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503521126143666995278) (lf 140748495478820) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 87421443301511) (lf 13087653934) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508503) (lf 6641611579735509680158) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 8265096213702441074752) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805995245751) (lf 1130538762775740532) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960982613777399822) (lf 131954482577520) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499763) (lf 6715425583125804515368) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 747682759421771784) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 127552744914956) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061028098481635332) (lf 3211625) (lf 101166210285606) (lf 9740061028098481635332)) (node (lf 128104447385737) (lf 8265096191712208519192) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295801989) (lf 1008900880974069804) (lf 14295801989) (lf 14295801989)) (node (lf 15638257831) (lf 1130504671606538262) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 774708756708950046) (lf 8781541992974418231352) (lf 12013707411)) (node (lf 532525) (lf 8855301932278463594524) (lf 532525) (lf 532525)) (node (lf 8707854109071898083468) (lf 8855355988668131672116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211049) (lf 1130512370469748792) (lf 7584211049) (lf 7584211049))) (node (node (lf 7896026205551489900678) (lf 12215148598) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 819741998834958366) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 954875279510765644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 1153002877594271752) (lf 2056435) (lf 2056435))) (node (node (lf 1351717) (lf 85772107743256) (lf 1351717) (lf 1351717)) (node (lf 1466523) (lf 7896071247040891846696) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 1130537656016338952) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 6789077437138304417806) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p35140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224a91ac67524694a6e35186d0a5330b2c371529786fa090a8ecc45d005611d20cdc19b23b14a5638691c6a4f349e436652938fae1f8a948c29908114a3e3958760a51b07c433b8228a3d319fc8f4528b8cf21bca944c2c9044d4a1e2ad813aa50b209c419528390ce1fe2940c5af09e915d6340876b0c661bca2b9c5750ae616fa93fc83110f949f61658226a4f71b3c93cc6330e8d49de1b28356a4eb19cc2b5848ca4e7220c3dbc07f0723219c3db438f871e0fd41c8527180721da21abc1f106ad49be005800702ed49b6003817886af19b402e822886a70d5c1f6835282ff00e40478011018105ee0bf801302f50996132926d20ea098c848526d84ce09bc83842659f2a3e341328f88a4d7433c83e8329208149a60fb804304290e661d8839907562952933c3bd077229323a8c0fd02711d2e3a886250e951b5e00c80b122851b4e36b86230da5499629485d909fd498e39e873f1ac549860e780fd2285497e332821ca4bb1a8c3754379812a02f21b9c37906e61022122c443088a091292dc4410711496607e8178908f20f44558846a4af147429285231aed462e32e918a83d306dc21f913303d2495607e813ea4a704d41a85251812a0372923c09501b11da604a80c08ecb1d943168768a2b706dc8ad85be8247048c923524f83f21a24122524d887a46da925c3f70571203644f880ca4931d6452e52478bbe44a2922c2b905820a4c05f41d3836a074a921c095017d49060dd81b5017d48fe29c8732a47b025406d523b83f60a4c0115239a2660f4409c52378cf21ba291ac35d045148ce21e844ea463005431e522f8cee122e22f848aa45b1a0c374522b88be0184246522986261022913c049027548960fc86850c79488e08285730a85488613b868500ce090290fc27b056d1ffe44c87fea43b1a44113921b8dde21f23fec8a30ff9486607a8fe2a42f004c00c80daa42b3d0c909c76d1e89484614882daa41f1cf439d8be2a41b152c905c8ad10a3227c428472d8c7a1dfc39685bea41319e434f420783de465c10352078822112244ec8ad0eea1eae3d5889ca40b171c3c1447388ba11ca7e8c02f006e3f42418c8a31061480e9019083049241d2901c26104aa41ba101c1ef04051e0e3be8782a40311743228472a3ff0a4404d80d8a3fb47f407a80e7201947f67e480ef1fb947ee07e813a818f13042e284dc8187030c00480c690eb110c43a51f98bba11e427b51f7836610dc0a481dca3eb06cc21c80d303bd47ce20e86b90f0d47c64378871103d47be0db81e8a3db17bc0d9814b03b61e7e2b8814390b61f9209ec13d0016050a22cc1f7007a198c1a1827b0435115e22c83eb08ad1e76002879f0f3912560398494a3d721b43e7c89f0f9d1256233857d0d0e12528f4c1f906f609e412151e78c8e080a8f2c67f04851d9e1c38766a3c7026c16780d8a3c3195434f51df863610228eec3130715476e024813ea3b303f40be51d788ca07dc0258022a3ab0a4415b488b9146222a8e9ce4f1c9a16fa8e8c7ef10fd20b6433882c8fdf22943f747678e561d9a8e7c3971425473607f84088fe703f4023834b027d1ea63d487f2813f06ec04f519d813a036a3f0d19d0fc1472e341868b05b9472610580228f631fac30187b110e546ee8dd87e0a38f1a8c37451c58d12090a8e1c1f9048947060818176a37f03f40bb47dd8bb61f728dec42b03a1211642291bb916a21a28dcc1330246008a8dbc29105c107462ef81d0a36b1a1c8d9c467092946c68cf8602a35f119c3458494a33706d48cd51ad83f21a2c12251a18d9246823e3c5d90a5213da3d1c7a30f8e04628ccc1b5233146ae45a8844a35322443e348879132221a8d3c72b0e8d46962ec84f6900f1ec44034827914a209a8d1c887113220a242ac8b510a9468629584f890931f5c43547ad8f5a21228cfc8a910d5467645a88a690b71eac42c480f90b621c4407519b8bc2466621281d2a32f20b443387f0a32b108c8b4512d8bc244b28c9c803113e1f628c8c827114a21fa8c7c1b70376036a8c6c73d08321e128c5c6a30d9d4626401889f1159461e14882dca30b18b431986e8a307188431186e8a3030c34196517f8f5e22c28bec0a10d5245a28bdc6810ec522563d68894a29f106c8a75179915245928bbc423089d459620b9164a2eb0f442275173879a44c28b8c39322df0ff4172516d816e074a8b5c1fb03fa10228b4c291057945063be9140a2cf01ac06d51658efa175439e8784a2c7451c2245161903a1f5e45587d6a2bf109c148820922ba13ac15c515d8412109c15b41eb81ae07aa8adc10503d120064558800a2b311a423585bea2af0c3c19751558a6a15328a9c5350ae1454605c8211057d453e2ea86b30f0d4536189914b8522109c2045149836217540e15147915220728a2c429025244a28a1c1d3039e10a409f51418baa1e1243ac1b702c207a2378c7ed0ddf228c3fa40e18dde18ac37840df81be004407048218f6220823cdc79b10ea187a89fc0fd004544f60db81ea915322ac454513b80c6036a89cc81b226f22d43f047e990e21fa289ac0a1057944ce1e591318842113a897c427057144b60da80bb0fbb10ac0e947af8f5e1f72895c5e90c0507460da812b03a144a60da81d0a24f06c42e484110385181e0d985eb08660772302c4c509e9165e30385970c09) (ReplayFast.packedGroup 6 0xbe323802ea6db19940258480a6d710ec8b95369903a11229b3c02b00fd4d9632386690dfe4cf4017536381fa0d0409f535f8c8a4d7a9b0c65108e6080c265829d0ed14d7e23a84730b9614d49aec4df107e205a93ec67124f94d6e13e865926b30d0410d464f864a193a9abc65108e5193e3278204a6ab0c4c1c653538d16090299ac33b26694d46033808ea69f1c24348534d8aaa15ca9a5c47323221a4298ec063012a4c72017c02f0546080a9a4c035064608129a3c05d06b608a242ec54d10a221729a2c66304354d0e189844107194d062139168a67f196410c533d8fde21fc348533b905e1ea4102533980c219dc93e5337806e191c99b8475104a209c377887f044e0bb4348533784c24cca99ac2b104294cce32882032663465c23a532fa53e090410d82d704314cb6332821aa657199410c419f80ca067c0475329807a0852993c129264b10a4991c5e122514c8601b86470d2221fc41387ef08e6080c265829d24e1486e336921a89ff19b412d822689f313e42d384fea5e71bbc98e928d00324bca98fc67700c20b2c28088b4a63b19dc03086ef2546089a98dc6c90e454c6634291c2a62f0b644515261a5ba49822a9c5570aa51d9e3448766a6170f1c22742af855e1a94985531588761142989c601102621aa988c31306994c3e14c863ca61b157c240530b812e0a6a981d30320054c2621f8454a60f15142ca5305a3064822981c0ef20e54c0633c86530e1a1a7a97fc5e125c94bf62689200a5f7194c34f52f98fae449a1b8c37102f94bde34191b2a43b016490e521ba56e1c2490d52f58bb213d2979c35902f94bc60928108a4c300c493052ef8c9a11d2976c14f09194bae1648226a5d30fac1c952e78b5e185a972c4252251436e21f81e4a1a70c5408448ab9156436c12a90d2a5c74a1424652e18bea079a96fc4c7013d45c62209170a5bb4644950521ba4364a8296dd2a10c8a00d443f882708e94b5e335848aa56f0164164866d044d4a863228690a5134a0c94652758fea088a930c4d3240122d645a922ea43b4b5c33b82c9116947ce8c292c8a3cf1e2c22b518d888645b62fa913ca29f19e48e351438bb6073a45ac8390ff6089a455c26b04a24352451c685048100168d48004913f06d4930489b836a450a44cc66d2439225e320889891231bec95b487b80a64a2243cc061254121c622f927490df07bc8f348678efa47ca063c513018d070e0d881c283b306cc0ec41df8366077a432c5e122d91e263be8788840b07bc10241c5836207120e3c1b1038d06fe0d881be838306c40e0446f88ba11ba238c45d08e111de22e847683c306cc0f041dd836607720edc1b303b508ae0f8822a844707c4111448d88be1232113c1f1044d08960f8822483d711140f548638efa453a411c77d23191e163be87848913117c24447878efa1e1a3f5c8230fd51f7e41187de8fa7208c3e947c590461f12420c87110dd206643888408fa321c43e847a790321e9a3dcc8190f711e9643387a4906f219c41b4093912e024a41fc897107d1f0e44b87c29007227c40148139156204a3d0c8ab0f4120f6455883c902b22d440a4809916a2022430c89111351e6645187988c3f21ec30f485f90f2187a2d0c8650b41217643085a0902f218c2d0481590ba1682409c85f0b410fa640b83e88f7720541f447a190260fa2049c7bb012500163d080048f331e6400247a58f4a00123d3c7a7000949ee32d927aa5b318cc36752d78cee0184281848aa563016c958528d80c24a32122c1f90489497e0fb925ea47f1dfc91f522388d6488a917c061245d3f460198fd0a3eb17c48fa5177887a45da8f1c06d23c51f760da87dc821306e408447338efe1cca14dc1fb053509060fc8240847f07e411f44c988d213220e6c1b50399073e0da81ce83ab06d40ea421d83ee087210dc1f70435085e0fb8216843307dc10c423d83f208f2240c46509010c7e0fe831e8a8711ac2a1421583ee08520f3c1b703cd07b60db81ec83cb06dc0f25141883e45028e2c071238947a603891e8a35b01d48d652d587fa0fdc1c552d382b6008a160c6f50dd10aee15d83ef0581488609c80190179487612a921ca29b1a8c36642d788824532121c27700ce07e4910868505a20b5c12152d180ce09dc94b47fb90321fea44cc26b11314b3e26384fa8487090c966c36f08114b2e31d86310ec14b263408760a43b07c416586ff24394b1e90d869090b3168442c8570a58b023c00480dca38b07e41c391c4a4ff49fc34852c386fa0f62960c1f906fa1a2411f46d78bc21b5a94bc1f9252d4afe435884f9156213a8d7c075235d11d622e8474845307c411452bd8cb6469a93ec1f124f9216642c889f10c1026604c85bea57701bc8d952b98c8a19a437f8690a52f1a2494b48a58d121d8244cc7050d21154e2a985be910b2294442488f9132223a95bc2a70c92136495352b5852e0b6a408c8b510220fa2944c1f104a64a22959c0bb02754ac6337850b091547960fc91e4a55f00ec04752ad8cf61a7a3fec3fd05b51fd63fe87f4a5570fbc16d52a98c4a1d823e4c43b07120fb4227433d91461f2219bc33d066e102291ac1f124694a9e35086bca54b0dc420452a385860372950c45f06ca49d49469283a50620da277c4ef09ca16fa43bc8a510ee187a94fc1f904854a7641b86e310ce)) (q (ReplayFast.packedGroup 6 0x3ac07b8ecf035e474c79f94b31b87001c8c741af8cd63b4c75681b50dfe06bca5d9241018600940228043053a3b2c3239452835f19ac02a80a11da606bc0db802b2572191443f887d104e20c4239848b091a132c284850724824d7c003923d1b853b3e7698ead036a3cbc79284eb296652ac061802500863c4414e8ecf2572474443754bb89d613c478a54b989e212faa5bc6430d2121ee33b887aa96b1a8c38786ea9db338bc9588ed8a90f1a8c34187110dd952168d887869da73ab41238edf290e3b4ca2b9491292601b4a424ed384da097c76954879dbe3a541238e0d1be6515c1308ddaa90b3b7c13680eb1c8d3c0e1368f029dbf3b7c1238e0d28af010ca2b4edf9d2a091c762867f1dbe52147024edf9d2a3b14123825f0cfe3b7ca42c653290d4a1e0249286a8b7066404754578cbe0ad410c4e959d2a3a440339457048e5244a2d94849d2b515c1288e94a8af06aca2b54b389d64902a58c549199552be01c808ea8b70ad4a2d5457a8ae52b600380392921515ea5694af00ce12f4a2b54af848e023aa56c2470cbe086415a8e0ca95701142749240a953100c1f881b5037602fc06180430571529e0dc81bb03f201d401154a5857216f40da85ab0376030c05e804509e9528e2b589b0a94301c41bd823ca93f190412d8690a93b175420f8786a93744e4224535380ea4d4aa4cc5d50f0d525e1368ea8a92b3aa412a8e90a50f06e40da9286a927094c1368eee800b001408c4e2b8e2a0382706d4911c1a039c0788e2b00c6375aa48ce0d01ce463c715548f89a6523601882a30ca2517ea2f8202a91700bc323933ca8b700f4a2d5489854641caa43c7190d3d502608a9408a90b3a3412e8e94a8bb100c1fc945ca907095493054818cf24a52a3fc67f0d3d51f615b86d2a8f71c647024f0384d23c0aa2ec2dd28b951e633f82790d3d51de13a869ea537197494d54758c661b52017c261005d51ce34191c6a537139c94d547180aa1232a37c6a3244951b61be8762a8d7084415b54699232029c47154678c561b52a2fd45f0fe151968c78e269d9306ec0db80e385b2038a73dc1b9036e060c0c581851d9239ec1bd8176a8c717aca12546189b211ca448c67f04812226448888928bf20b4239545d837606dc071545b837206ec10c81f70c4e008aa2cc43308913b16762824904be377a762cec504a6376aa2bd45704c2095476254579da60924777545584c2514e99e886ea8a3018444c544f8296076aa26c0ad0389512e11683c905111b1635f86c50c7951260fd81f905b5511e2ef809d012a16fc1f981d2a88b17249d6417182d605c40115443852e0b82a20c46508d213d2a1fc5c527dd50f622185f702e647baa1dc5e71ad51d3631686210e9950e62e49420a86f110c0b081e482c717dc0b191eea86b110c0b781e4a8671724a1088490c0150c628d85e9285f1724a10942d9092180aa15c0cd0a36077ca14d1bb0b2d1f163e28872a84f02dc0ea542583be508e8dd8600a843106c05381c4a83f17ac5ca529b8e224a6aa0ec22d05bd50262e6874128121e229f9c5d127124fca171c12906a50b7e17183f705bd5016214940490cf17148d88866a83708b41c75419a5aa0b72a0bc5db22894e4e1469392a82b20fc3f353d5861e4f52a09c689047d50462e38822a81f10f48ba540d80da08f2a05c73b281314d49f4d3e91159501e3c68456a80b04a40e653bd82164ef2a01c43d22e550062e88786a7ff22748a053f981424fe29fec65f042d202e3d0880b06cd46268c4832c838f4fcc8bf81c6a7f71cf419953f9821607329fbc22d05b94fd62e185fca7e71ae42e88788a7e3174443353ef8982137a9f6c5f30c2d4fae2cd854ca7d321442a653e7846e496a9f2c6c70d8218f2985c43b26154f8e45993a0a7af1cf49eb53e1878a113a450c84111414f7e104834ca7bb0c4c1a853db8f5a143a9ecc30f0e824f1a9ebc30f278f10649e353d5886e17bc0aa875903c20da49e9c80d0fc94f462ed912890a714ec084480790a6201c19953cf8fbe214a9e6c2bd27970adc9e4c65f04354f1e1978803115a1e129e2c41f0baa4f0e3548786a78308241a753bf88464e729dec73506a14eee0859128a773130428753b7825e0d429dac06d00454ece2e68822868b0d143a553b18bea21d29d7c0a10d520af29d6c11103854eae4548822a7530d549d3c3fd0571492e925844ea74b02840e353a38b9a1cec3c253a18e7645029cfc13522514e7621e8454a73710f417053998bb64b929cbc14f06d14e561e88456a727087c16e53918cfe08fa9c7c83f0fb5206640c88b0a71b22b43d58778a71713242df5389915e20fc26f53878fae1f32898c65b0e9218cc36647bb88760efc898479d8aba1d2a10ac0470429130e11682da86c7196410b43618bb64662150c5db03a50a7e21d83c708a507be0cc9258839719640a9c03d043105060208141036a072c2df409383de117c3da87b30fde1bbc4188203251a122c24682a1053e0d8c1b081530f761e742618092a27f01ac89f53858cee089a9c1c66d0c8e4d3a977c54925dd4e0637a80e0902f1eb440b531780da4c5a9bfc425089d4df60218218a6b7011c9ad537b8bee44f29bcc65924114dde13a821aa6eb1994025932ea6e7090416b929ea6e301c41bd929ea6df011c331834b04352a3e53d8513151d) (q (ReplayFast.packedGroup 6 0x1e1c6d685d5287d4eb69d68d6ca87f2cac794c4291e5150ae1e08d44a81305542f781dca80316d427a53c1884e04d405d81d4a77b1ac4a0053b58baa50829d6c30505e60bfc6198ce5192a08249d3c291225d218e43185d522fe50829cfc3fd057d4e1639c8876a7074cd43905377885244a29b2c08d26bf08241455357884e084c9a4c29105714cd637286e70c794cce336949ea65706d4a23530d8bd250aa977c5c30a994bae1309382a58f19ac9a746d780121b5a95ec5e722a54ade02a848aa52b1064a0452798a2650fa92fc5ef289d48c620b93aca3af109c9e0518f84c24d9280ec03726650dc608183709ee301649754ecf88363b3a6fcc41f1bf13db601b93569e7f1a04a5a4f3980c24e12797c03525dd07be03281ee9e53177c9cf47678af61d9a792c65926ed3c5602193349e23095495b487180be21c2777c43f22d93bae28586fb0cde0b3435086e290cb06d443241eb836e07aa330c42503a1138e32f84e2809319840244ee780964caa0e5c27f03953b8e025925e9db310fc0b14ecf8ba65132765c5c9082e180442494449d9344a40e98095237104ce09981d49d5b107c2ea87d71152070c9de91409cf71734089841f0385398e116925a9cb7173ca1044ed8ba613b2726c06305bd391e71d863d0efe0c5c8a54e3b84621b9c8c3479f8bce172430040918f3e0772016c42903a10016048802d000938de2f7814b03b938ce2fa878b0c2d130e22084c28b4313042e585a09c5f058422183889c530ff41f682090571381616e82e1012a4ed2700c427274e0d3a6fec413274537e62ea81c49bdf17840e944ed81520712271c043056a08721b6c4e309da16fa1b5c36d07c60daa370c6a10dc1091612291ee89ff014c27f4deb8cbe0acc10c404980924c326f3c0370ca211d26edcddb04da094c80e4ddb9eda09547b840e3837206ec0714dd38aee1d9245ac65b24f121be30a878c8f534b1c11344e789ce1b321ffc6530d990ca61e882828283194401b8328809f013c253814087f3052473b414182823b4c02784b3097252b41fc8f291e720ffc8c780ef1c8d0ffe03380631dde487472343f987fe3ab40da81bb07f238321ffce0d1da606d40dd80bd017e0a7426587a900ce018c981864707fe3c4478a8ee3243a38ea3d4c1b5037602fc26580bd053a1ea432283ff231e38ba3d4d18f1c99193e03088b487ff00dca2f404f809e375a194d2ef06524cea0a0c04f1d5a12f4a3d804f097a12dc76981411c6619e47144141809e12f42588de7096e37bc6f58e0d1d5a194c7698e3728f2378c3d481410e560ffc6fc87010a021d1c2c885830aba29ec3b38dcf030e374a1ffc72b2592160c95e41419bc6376c01b8651080e16f40dc83f10b660ffc2dc834f1bfa193c3f8882d08ea4bbc2a281411b9d1ea6756865328f212f402784b11bce3ab47068e371bb6194c7698de31c02381472d882f0f52390c0d7829d1b9e15744374e5b806e19449ab84750996151493c4e019bc638043b78dfc9c9b3c540778e3a9c5f41cc0778e2e9c8700dc32882029c6737ac6f78df9263e377a3d9c6c9017d0fe615a80bc809f1ecc7568e0d2966013c70683f91c6606dc71fc06d247938de13a945687f3100c1fc81b705ba037c719c0f71cc5013e02786791c8538a68e38eac9c4f005c91847b3800e52440218045004a013c769840307f238a4719867f1c9a370c170824104f238fc02a8e371c4e062c73d807f0f6e1ecc4188ed89c4f001ca4880411c4d38de0758e368f6f06bc0c587b70fe138fe0758e3e9c9b013c719867f1c874a547564e339c863ab40279481000e51740758e329c8738a4756804f1da612dca408e42916b19dc45a4e43843e001ca2e80eb1c7e390c98f8e4c9c531294027486f8e3249ea0d7c6512691038e0fb80430045013e7548e0d00f23ab40da81bb01c6119c07b804f004a00ac0148027294e52ec0d780c5092e0ad4839404f81ee038c706804f1c5221bc72d8e2908ce529c76480451cf521be70680e301ee013c714846710de529c0228eca90df383407180f7009e38a40dc81bb1d96475c24b90731e7e3bac323886e9d97463c73dc0eb1c7538a675694bb000e4902027c0f701c63834756804f000e01bca598e62809f013c07b80e31c52396e72d918f1cc5396e756840307f2521c8c782da9c53013c322918f01d638cc714886f80a62262027c0f701c6119c7068075294e010407594651cf6119ca53804300ea191476980eb1c52396c33486ff10fe220c96d87ef072221bc03f918f009d39ee03a8ec9093e398e0758e429c4f03ac7134e5ba57238a2027c04f093e390a714c5bd0b6616ac2dc918f23a521be73d8115040906be7658e630cbe515c15a821d06820a22071ce0d00f23ab40d780e3004a00ac014802710de1444a5c81b50376031415a8ecb1cb619742ad848090df3ab40da81bb2976031415a907309563b2a071ced31d5a06d40dd80e301ee02fca5980bd10de0a7415a882f1d9e41ca437c4cb240252ea071cead1da6001c020886f1e4a132c0718827240203dca5d486f808601040038ed3053a038c3f7886f1d19038e07181b9036e1ed4419807f01d6060c750866b091a158c8c781791c4e061471440e3837606dc02a8053009e3b9c0718e3e9e4b06d40614ecf8f5221ba0d7ce0d1d5a16f42d985ab0b72) (ReplayFast.packedGroup 6 0x4584224524580824912abdc7592aef14d4048c5ef01214e1e9c38196aa83173cabb552ba95e00e4aa054c1aa56530460055778226070aab9c06300ce0b6a0b2c16527cd52d6a5a8c0105e232e2ab4c427066a55caaafc11322a95536240936d008a0adaa9ec427042254d2a9cc62f0c6a1ba2a87c42704225532a62c43f08a553061d383bd14b13c0e05481c0847754f411d8f03087a35b204fc5af015e027aa4bc41f09d951aeabb87e49e0754f47818d6c9f8f107c8a44f039e060f2cab44f03a80e08ec21d8fc7087e0fdc1fa8427053a55a4123820923ae0ae41a686c90cb6012422b87190516019c78191c30c5a53043a390032012151480e4fc784760fdc21394072ad2082415c82850e32115a781c06329892c9e845835d213108eea9e823b1ad91b967e382611f4508ee11d957b2afa07e4aaf8291084e55bc372862f0d0a560c70282b706820732372d57b2abe0a4411d9539036a06f41df83cb2afa07e4a66929f29aa005c03386e50a6247f45938f9301d6403211dd57b07960f34abe955f05223c0c11d867f28d630cc549807d1bae5602781c4272abe3c0cabd8455077e0f2cabe81f9052236fc94f94d5002e019ca87878d0dca1c4ca4b8dd6ab070484a8385a926ed3c0eaaf957d2af60f2c0db83bf079a0a446198f03047619fca35958100fa2a4aac0cdd91f2a452c13083351f1151ae21394af28d53c0e9b894cd03c9378e7818df304d6378aabec42708aa55ec1df83cb2afa557c14882db230e36fc213878d0e1e1c4c9a082b9247a07dc00b86e5036a5254a87cb4317e62adc60c8437083e529ca8787e2aafb44ccabe557f9f5e09547e3546ba8d6023aabed57b079a557c14882db01ae06dc8c3842708aa1e34148870f0e2e4d04a4f94af1bb203dc753557ba2ee557aabcc313071155de3e78194aabf557c9d654dd883e5372a88c41f0baa5442abac8b30f1155ce15684088f671ecc15b5571a3de01ac89e556f884e04c405a81ccaac7023ca57803b0399557e672955f0796558aab6d25103c955ae6f2826b1be955a6ab18ce4aacf1d1c1a75565a3fe491c15e556385e230caab0c3fd056d557ea9e8427089e35b2aaec08d0505556e0658f6aa783177c9e055598d1201b4120555780c6555c04753e3883e45243ef93e2aaaf002406c5555a4de01940475553aaa6098c12b906eaaa73e2c1258f88aaa3554412c82571f295546841826f1f150ce619c8408a58b018c9624fa584420e947d2554f80ca05f29d7c41f275d553601c82b6aa97213c3e6554984720b72aa3c2e105b61a14aa1c067253d1b969ab86e50dce550c99a5545887a44caaa1c77f29c5550600880bea49f019c927531980ce4c62a9fc03b06a554f622393acaa77549416b5539884e537c05d8341056d54de222914aa6af1b1c9ab5535816a0adaa99c0bb24ad51ee2ef947aaa63174426a8786aa5f1104148842704120f0411682b9230e1c34142552d885e0e8422454dda292450408594dcaa5754ac1db83a117e554ae52c839f143954a62098784aa4f1e4484c55258f223b0aa91c12f06a5495e10482ba9b3f1b2415d4b27a4ae2c9c28b8d9ea5274a4c2765521841e0d32445c22d1c5d1b7e44586deaa3f1b2415c551d882213b2a8dc1a323dd546621994a6aa2f1e443945515976a529c6d0551383fa539287cc4d921f154463c3917f1bf1543e45487d70baa37e43c380a10d524d029d7c8a90fae109c2ea8ead1bf21e1c1fe93aeaa1b17048a252d38f020a54204415f82be4b4aa6fc0bb29bd214e0ad8852aa1710e40ef550991521e1aa83c1b9062a452aa82c5d5083e540c0e154eb81ae53aa40cd3f110325192a13c131284d513606584392899540e8bf9140aa0314ac98d54ff8422490aa7ed13d012a52faa7dc071048153e629591f8a3471d1c1a846bda3461af2a7bc1210262008aa7ac74706a54d9634e9364a8f31a74a3c54f388f213e2929c42924a553c689c81dea8cb174435c9464a9df05c48f754ed829e0642959c0412565282e5438155141553ae06a802285330a64a6a4b8194b234fc0a58b80a9d34264860877121a1539e1a78351008e0862a72c3150045538e213914b22d60c5c31e4e4d80ce3932a70c41d0baa4ed48bf8786a9bf17840ea54dd8e6a0d52a6dc22f01ae0b7aa6cc1210045535e18282ff1791535616e94cd05c10a6e26284c70535532e89494cb03a54c3e8b5930f0811534e17982ff18895346021933ea99f010c1bc54cd80da4a7aa65c041018153260e9912900821da2a63d08321121db484354c5a3fe491c8ae54c3862e10229cfd39f06a9527e213949ea983530466780cd16d1530606580cf174952fe8f7913d297b01ac06e54bb808a1202a5cc01902f952d618282f317ad52ce29890b8a95b1d1c8674d8780ce08f2593cd8701762c9a6f7c4291bdd52ae23c84f4a94f03342f881dea93f0ae4a40c335081151ee09a81d49d93177c7645479845a023414454658156517e28b93eea8bb1e1ca29c42f22c5513e4108448a89b17bc0ef5447885602ec15e543f88861022a15c2091c520d329d6cdbf1ada104c4ed89d7275a1aa4a238dbd287e2074a15830505e60bfc0278c3319ca325434e86c10d8e4d947238a93085a0eec224543f8d5235b4209943ea8570e542248305085e50ac6195447861235b2a1fc8a92746)))) (q (q (ReplayFast.packedGroup 6 0x44458b569f8e763432aced59d03b90cf6123833d061236f2b4ec40d065d5a6e08581ff06555a6605b81cead2f104c3c342c5858a0d9a396c6870e595a5608a91548c4718843115693886e3512b48c5d110455a3e2129308a88f1b24a23478988321e223e8c7d1065d5a36400832e9923002400c813e867b35b419e93bf1b7a0bdc672433d867a10949ce8c9119295a2e8c1914ca5274a4ca53568980360054a244e2f845a0f247175633882e58cab43c20d05755a1639e90ceac97177423c84fcac6b0adc35196198cbe1b32afdc4172bf6583ab02c01b002a03623bac7590ee94f4e00c801301b936ae39f8daaa3271aa415d5179a32648c28a4c41702224f4c9184805883e581219ec805067a30cc8a48d6d0476346c59584171b7e45e45da84332c96458cb0c51799b7e35b411d8d1b1656105cb1a8d45072e45e2b41d32d103958d65958dbf0baa35b411d8d1b082e0a44116961911620c243d78dbd1bf213b491880a11b162a4c36483c91c5e0fb415e47318e6214fc18f5149867a2014619823b1a36108c595940f152658d46a2839b22915a06085832aacff0c6c1c5567d861e0cb2b3dc22d2cf311048c356778a821ccab37cfd901ea423a7b3d66f01ea03dc7b3567582c61d92b39c4450c6218dc37495c6ace340ac0758fc4acdf3fdc0788fc4aaeb1cf4aba566da02e59ae0758f9aacd31dfc18e8408accf18c431b86e8accb006400580beacc7006405f563588465912a8ac7410b9a04549e353e188764f8219ec33d165636fc11d95150fc622a4b0c551599ca5604a8a5179ac16451cb0c433d867a339411d96351656346c6b6964b1b7e10448bc4b17822a2c5ab30c4192779597eb07917f276559761d69161246156260fb81f90509188e31186f2867b562461941598fda0cf40ac565b8982145c28755fb822e57eab2cc20b01720aeaac4c23b2b12346ab2bc13d022640d2ac4d5891655581e01c80beab13201421191752cae5624b035175887e45d2b03c417036236fc6a28a930efa175418781110736581ab2bc805087e108c9f05655887e594e2118454a2932a4c0889148ac571754afc5149882e36fcb159193229159462178d44ac9f14acb26c69d0e51592e1d78d6cac93033492f5647822206fab22c43d27c1590e2e9945eac83037c7e44ce188760f142284c9186063244670563f8cfa18f2b1ec3ed071905ce2218172ac6b10c46b65589ab1233929b4d635098545e68bc9368ac771b64b1cc6a90e4158de21b8809226e0d9c0ec821f01920b6ab1ac3fd1cc55696ad287d8ac6745e440e9631875e1122b17d035244301049104327883e0c9ab16c3191cc520164028dbeac3b0f1422b48059656325411d961d27691f260b087c88fa31f44402562b9a8a2a4c187873d02220cbab0dc65f2c3558a611b82daac4f0e0416d5625852245a4b11c2b92c43010cb0fc659043558763ef88b32c31586e01e821aac33459468d56178fbe22cc41156158a5611e435484f8ac271f8441154f38a5653caafcd5f922c90c9e3eb88a922920c9c8a056118cfe5332b03d2310faa1f643ef8811100622cc1469606ac1f105c2e781170385583640e960b885e1122996c41f0baa1f5c454932cac1300ec09c560786561e1c0ff86a905715816a4b917f2779502621b9408ac071cf4a8156018c421d22996cdf922fa1e1a025c04b26594f4e3ec880306550da60aa85ef06d24f4c0ee55ff8caa1d22afec43d08a157ee8c9832eabf322c43d79230abef002c009808eabeb17549e355758baa107caba8df8abe70af415c95f180864d12af7c01b001a02faaf6c04300820d32af5cd452bd31d646db488b879e222aaf3d23d00de018c25f55e5800e04eaaf1c351008e0d3a71fc2e11c7e0b72af0c011000e0302aefc01d001e02f2aeec5dd09fa16d42b055db833e3daaae7c03f09f14eb621493acab0b571401e834ca75b04a49be940484774eb4ac283cb0476573aaecc62d0d3d561611d9585192a0bfc6b65585ab0a575e2109232abab0a5c05892deab9703040ea4c6fab9631baae9c14f02922ebaae8c7cf0fc9573e61982fb1929573632d86ceab970bec60055c980e20b7aae3c1fb03f20b72a24c0db289157161a694d30431570e031923cab83197c36752918f024a42adfc2cf24b556f631586ceab7705bc0b48022ab7356cc03882da91170c4c44555b7886e529aa61c77f298556d6020804306a556ce17082db1f131a1494f424f9f2a3e2c1278f88ab63001c06e55af8012023aad6d4af0072004405e55ab8e6e1e6aa13c5e10852509a9cbc759272d548621481312a4156a63e58190831f042c0c755a78fca56963e78190a9b33ca421481b50bc24c9c43286d729b1568e45487bea9b353649bb55a18e6a042c8aa537da9a64df41a65591914e1e12a69c34d0cc60d42a1fc313287d1fa6a69959087d31fa41f4559f883a4e8aacec7e50f9e0632acdc2850516019c8e1429b85361022accc06b02ed565e1de959580fa065aac9c063011d564665c82eb18dd561667282eb2b09563e8a39140ab1b10fc89e53e382264f8aac5c3bd032905ce2fb817303d9562621a8d448ae31d6429a81550ae1561e344876299230bdc1758c90aa07540c9da558584763252ac1c43f22e555d63ef9574ab0310e45da5551aaa23e3483f825b212155f60a28190a2c3) (ReplayFast.packedGroup 6 0x3cfe3c088972f1a1a0437586f525423c6c79f8f22af1b225c3b88f21218a3cd432292c72f173d1490d8f62af131dc477c5787af0e3cc495c84b31e255e1e33597871e12225c7a9978909663c72bc4c645258e3d0490d8f5caf0f19ac37f92b90d2219042598ee51e364c7c791921b1e2d5e1641886ef1e223bd49588ee8af073a4c7888e2caf0319143218f1e8de319dc1248f710de2390abbfc25500c21ea2bbec2a504055dee02c825505921ea2122c37b04895de628f86b129095dde21281cca0df1344324848b000211ca3d4c66d0f51099e127826704b641bab13c3fd2c4d5dd68f8960aab4b044cad29540aee71b243925771883a1acca42576f8bd6171cb68576d88464cb2bb5c0cd0a365b4abb4c3a32c155d9e0898fc72ecb21243cf57638bea10fc8f757618056192423a42078ca2081abafc273295d57c61a195f0a4e700ac137866b24e64a82baec061059649f43fac7f5061548ae33b922a911313640188888aeb741c483f824d1f195d6621296b8840f081c23b55e580265792babd42d03815d5695f85fea9df10fca775039a06640e412f84bd1eed5d4e0a4843728455d462ed81d4a73f109c104939eae9f17542fe919f22814ede18983c3276d133644e952887c31cec2e8877d0a6a179c9fa886910d6213c454854b0f0a1e0c1f084cd10295d36211930aae9747c42cb5631881a58c2ba4c5e70c014fa69d9874127d15d1e20b81c28f930f1c3e445718bde15c2781c5d31e0551e61e49478a4371c74437485384aa486a36bc1b50dad078621b81e082bb0f240ae411f823e214aa22c417288959de18e9676ae8b100c02786a907e20af2049c06101254cde3369336a5e701ac9795361806e4d82702d5c71c0952162e3948488ff11fc29d8022ae731044b9c5669837259a2ba1d3e317595d06218842f195d5cfe20e8784ae7b006409d573b87d60e32a84c4132a115ce68b081c4ae6f23c439d88f6ae6b17ac2f38bb2ad97032cb655733a2fe4fc2b98c4331c6d5cbe0389258ae5b1f5c6fc80a1084e0af41fe8eaca26b3ab46fc83fd2269481e2199206aa17032ca85572b9936525c565572990d6180ab93c011000e02f28ddd1bb0c055c96345863cae4717ac3ea87d7226e21ac7e4c1df01de180a079c0f31ed603c47e454bb89e252ea7c9cf931ed603dc806572185d631d2b8fc2f32e3b0bfc625571b87ea0fac1a757198032002c06057179d4a5c5607b8dd6ad9f13647ee4fa78492097c7d355b583ee5b3aa7fc427057253fc15e547bab6a490a18ac00b062a0494ae252f1885251ea29dc53b25e15bbe18b96eea87f06dca1f556baad609a41368f04ae2753dc894571188220712b67c1fb05712cceb67830516655c3e2e385c313895c36354804eae174a848c89200ae13059cabc46558caa19641a757078b8e170c6b151ad887610f48d65705a7c63602b81c429026201140e654758c4a51d2b80c4292a260d441a781f729ed5bfe2f084f4add707dcb7556fd8bd61ec40ed56fb929e0bac49c56f985fe0bcc49856f7969a3b3c55052f1862a4bc2b7ac6290c6e1b52b79c65f02a5519e31094669f2703ac0778f92ade3171c2e485c516115bbe3a1923eaddb0d4c1a8842704315afe2e385c90b862c6a87cd0f922055af6b5f96bcadd707e414153a9884e4ea2a5dc65d29755ba61fa83eb06a95b2601d83549ecb0e542244b39ad920ee41d18b3881e703ac0738f6481db10442078413159103a61f5834c81cb03cc0748fdd01ca3e4a074c0e901da3d928ddd1bb03b903ce8068fc901e63daaa11c5eb28460772a78c43329e1520619d948095db317ca198aecadcf28541d18a16adcb15ec8f756e3adc63f740788f92adc703d407b8f64adc30ff41f78354adbf01ac036957896670bfc59956db85d632da5decbbd2db55b7621481b529cb45aca728408a10b0b341649084adb75b6c17882eb17855b6e61e82fb17a15b6631686210e8d559e0fb81fd2acd5b5eb6b82f3060a2cd2b6bcb6305e22ceaab3c63b0c52559ab6acdfd0826458a5a4c2ff05e62d22b69c5eb08665b4630191bb03bd5b3e59d82fb16995b3612a8f38ad9710e4a3156c996760e9c5bd4b4b87462d2ab63c5c70b8a170c6bf54258bd610cca1254d386a21cac8d1d4d323455b164208596977b0bfc179830517795b0e17982ff144915b62f3856cad8330f420e8cbca9730044a5c53f38d7210749f956bf980a10745e156bd97fa4e8c60241e18bde05540f053fd88662ed2934cee727fa49a427c5499883e1f5c4548df9293202848c955fb8e7e57eab5dc14b2b4e38da10ad269042a0732b4fc40906de0b6a5c0d25f029651aa505ca0b1701465e8cb81ae9b57198c3a44d19ad3e36ac68c569f8e7a5a7a3dbc02b0f6d5ae62ef81d2ad6f0f141e5831ead475814b51863cad6b01ac0bc56b39dc6087432f84f4ab97006400595caad6341fc1b2905aaba70364acc4a0baba6282aa9ac20b2a695abe05a812703995ab61bf83d4ab5f018cad780daad570a44a6a55b1801256c2b54c009000e036ab53d5f72a9d5a9601e808e81b3006400980d8ad47389c00e80d8ad331cbc18f4369886e0da2423d45f108e596ab16c5e1024e5a620aec15d2c5953be2fb94ee867b0cf461983071b79537e21594deac6f0524b1b56a1831a57440ec41338bbe10ac05a8132962f)) (q (ReplayFast.packedGroup 6 0x9c42a387731df9151e123835704e215dc02a802b1e56480479785470ff221f4441839126ce19ac02a8831091651c42f685631ba61dcc3bd8dc71e1a168443887d30321374e3bf88a48ff319ac95087730d1b1bd493b45778cd61dfc412883128e21db43b98563114a3c32273c04726c50d763bf857686af3a4c273887d0dde01741ae868d1d16091c9798dff0eda380c3fc835906fe0d5c6ea47f98efe374c8bd8ded267237ea273c05d06ba1a34745866d048e1fe46f4866509ce4bcca5b8dfe89cf1e0437a87090e0a37c42738df68ff301741ae868d1d1619b43fc8dff0eda380c70c8e068aef1a1c2bb87609c33091c3bf92a125721bd46fd878f078a45ea3fcd2f306b91a361ae92f31d163be4377887d048e1a3478480f10cda1e04bc086910dea1fe43b68e231e6a3d523fcce8b1df21bbc43e82471c3219b434886f500a60d7434688991e121fe407888372456158c7998f5b0eca1a041e0978709c638827adc781218a389479ac2b52b813cce3c086e90d2a3d6a346c35d1d163be43fc86ef10fa386497988372456158c0788f091d16091c79996cd09063a2c1ae827d048e0f041048f350eca190c3b6868d258e431494d8f449e6712ac79992c70c86388c2718f549e673cf42718e1a9e5719148ec4e199df21bbc43e8e8b0cda0d7412381f725e6386423286651e6612ac7954f338c8612647994f2ba69e1e042dd84070b6216a47938f430e5a484a70cc35d25e63be4377887d0fee209c74582472f02386433686911e561c2478b4f2b8cda1a4437a8053005648042918f2711323c247a094731e79386677c86ef10fa1fdc4138e8b0f02127c78980f11e1200ac9008e191e5a132c32f82b50da93be61ae877f1e563adc1ae8e8b1df2014cbcb887f104e5e0427f824724fa19b411483590eda4d1c8ec873f0e760bcc9995797af02091c336869105ee13fa9a3c77f1e4245ec78e53339ae60f2c69052f38efe3caa916c56325e53be6029824724fa12ac77c80f71e813be62558e8b2d9a0d743bf868101e248b477c8f090eda3cd499984e31b56388a999c77f1b563d5279ac6650f020d0c1048f551c4613c436a4ef99d16091c1ae866d00a608a425596cd0d023cd4916887d10623be2944d4fd2dc548b607b8f449e6b5b3434086830efe3cd43b68f331e570d0c6d54f098e0a4cca77cc75924553a2e1ae827d1d553a0e7788781080a0fec16d8e490de648743418f2a8d2b1dfc3b087630ac60d64774435d86ba0174144435d8d2a07dc32c963f06ba3c243c0877f0c7a3a0c07b84b71e4d3a0e7418ef908020fec1c58e8b0d3a3a1c77d4ef9880a0fec77c869d2a720b749a38f5a9d07091c3bf83f307f61d843b1856306b23ba434e8e831df53ba6944922a86bb48b4784805d03ee37d432c8ee91bc210141fd84010cf619e41c58e0305ba0d746fd4ee98f021dfc774863ca46b15ec3b04ee99bc21e0491a869d1dd158fe3c0877f08ce58fabcac18b26cd5e4e3bf8746af1b1dcc7a14eff8cca1dfc77f578b8ee637fabc4c7711c055e163b68f0b0ab25b6293bce871e1d3c2602e828903ee196434a8ee10f0210143bf83fb0c7a49dc16e8f09268f0b2c4af5277aa721c4c7875235880a0fec36c82cb05ba257a916c05d0d1e0a227b1c66d00a621f444186ef10620e44946848d029e4d9a79cc76f1e9a3bfe2ac87469dd31ba46fd435d86ba0b2c6574e8b86ba2602743c3f307f63a0e227878e8afb3d143b88f008aeb3c3c3b88f628583198c3a3405d84fe15f402e84a71e5501762be827f048e0b04377827b1e0a09cc778805d1d0a20c403086771e724a34915927d1ee20b0c1ac8eff0ac615d47a5405d8f0201749a3835b24fa199c111922d1e9515f616088310dde09ec139824707f610042be83891dd248d473f8e871d160d7494684a71d053a1e2538e8300c23ce4915927d0586158c2ba8e86a46b19b43c0805d268e49dc113927d1e123c34161978a9dd309cc20083fb04f615f41c482c1106210143bf85b11cfa129cbc68ee900be21c42468ef90ac61dac34082dd2f0a38d48f780de8afb09cc2be84a72f1915f612382c10dde1dfcbc497931e2208a41ac8eff246a1a1c2be876aa46b20c412386ef24fa08a41ac822705861d943c08563091a5e5277fc247058220c413d92351c72129c77f922b0ac606849795235848e0b0437792351ca6129c79a808d106248ac2b1824725e55e4e1398e92af135e2424a9792af2b5e2c798579384e65e52bc4c27304f6129cbc9978900c21dc479a57959d46018474957939dfe018477042c184fe09cc123827b10fa0b0475557918c421d82bc5c6810de55b363c0877f03ee1194332863ca45b0b0c37942c1858212cc3c096cd1dc23bf433692b925423c2437a922cad9b119c3c085bb0efe101c2d885a903ee5b34396863d0d065e2cbc7c7711e415e2e95c87711eb55e1e7a992b91e355b3632f8663270219b43b98ef6a703225c79fc7731ea90b063c0978709665e3479f82c327025b34772978925421a0416056cd912e5b347968f1325421c2479b921b1e4d5b363bf96cd0ff220dc91585632f161dc49648f20af17225c32292a1258e1dc437a91f32f1643129c0d78d0f023bfc77e864525424b1c37a870523063c047878f070f1a14a43664f3faf1a3cfc77e938125415e36335866d1dd1) (q (ReplayFast.packedGroup 6 0x3d246d5805d26de3c642a28e6b006a192423a88290ffe209441883f308023d4430a886f0f221c5c37a84471e9622249588e1d1c924df414e830b05860b2caac8ef0891b486c7a8425984b219143208f1b24363c8a12cc37d09ce1dec246887f10fa220c4138831072209647858dc91e3e09ac02884b91bfd0146335802b23b20144a3892b708e614d42f684c10b96216212cc37d00ba4dbc12c85a11dfa399425c8de900aa009c34ac18b00fd168602e936f0cc61dfc3a3854508ea3cac01a84b91ba11236335837d00ba1dfc2d0866326de096434886f510de1d1c2a28f231e1e39d401a8475105e1ee424684b91c0d123602a979484b301749b786630cd60df4273877f04b23c3477e8e61006a1d1c2a28475104a20c434a87671ba639fc2b1805f09191a56770825b0972379212cc26f04b220e4331877f0972380c3a385831ba51686785826b0d290df627384b725e60df47a68f5f0cd65e043758ef70b4221f412a86958d221bd44378f608b431bac77b80610cd61dfc418848d0ac61d8434094511eb10df62738ebf25e612dc02e837d0dd6168477886dd1cd639cc31084b90d2a094c6fa46dd9e3219343758ef100c219dc0f8845f0b5216dc08585491e5e158441286ef106239c4915922f0d02158c7a5876506b208ac36e95ab1b6520e625c8de08b43168474986eb8efe1a24a3645a1a5e65e0437a805d0b421c5c375825528a21a5478e86211e5e39cc73746eb8cd6209c43f82550d21168697988971d1248ac2b1876506b23a1412a928c86fb4bcc25b87810efe16a42db886f112e15846e2866b1d161d843b185630af60d641be8e5f00c2386491586eb10720b0c2d04e5f9dca397c73e8f2f00be4b8a745c86f0d123bec340868925e612dc43788970b5216dc2b08dc51c320d643b285631d1248aa70cd2f310de3a140308e1925ae3a2674488329d0b3a243fb4e1980c24bccbc0866b10de08ac7428e1910fe3a264138e889d0b1b6c7ae4e19897238626e2cf191cd63cbc2a488250dde20c473886670d121a047788f4b00c248ac91785631b8a1d92738c77f0ec21d8c2b1837d24563bc244bc4b700ba39cc1a081a90c420f5c1be84b91ce237d444b8ef09ce3381c77d825b0d29386670c86909b8b0d6411586db1b611dc601e8575868206942b4d5f7027d139e3b884b725e612e4273868d1be9139e2ba87711d1614bc33984b700ba15a473981a90c7e3714799887f10fa209c41891d910e215142738e789b8b0174739863f03521d4c24185b10b6e37142bf8e8510e220cc413930723b137169798f4d00ba39cc310834103524dc477c8ef1104a0f5c377835904a64a322b4c5750ee23a2c979852f0ce612dc2d485b70ac215a47a68e6b1e5e2094418887128e23a142b181a30b2915a6015805525e60e54339851100ba1dec3228f3310fe21f4441882710620e448ec847310e251c496b85cb098215a42b2826d26ce39c47978dc5102a56a2738c77b1b9239c440a811510d217fc11d8be69e671bd413686909df3193479791d91cd6151427347718ee212dc2bb8f508ee33a2c2ba84b70ee2371e25c956a8ee31bd4339851100ba1dec950887f10fa209c41887711b8e12e46f2802b28e24adc79592010ad215942e584c1102a21a42ff852f18653a2e25b86bb1e3115d643784b70aea3d4270cce0704b63bea2bac7531c324bcc2ba4e899ec23c8c7978e749ce7011c9ac4e5790de3d5a70ccf510eda3d8244bc2530d292216ad588248ff7094c77d47f38c2a1fca3fcc05d0b7616a427b945709e91fce38f878c8fa71c7422a47b5859a33423b5c2cb17b11aee3b8876d1dfa4bcc78f468d8eda37fa2d0c7fb04550d5e0fb86592c7d01761ab805d1d450d5e1ab827104ea07dc2a386630b410146028818926cd16867558eb70ee63a5a2a3c7810efe119cb92434b910a4e1435d405d8a8e01742d08de906ae09d46fa866b04e23794123877f0d1a1dcc6ff8e071b561d1c1a58e870a8a374437a92da8d1b0d5c13a805d0a8e37d41388de50cc65e2a2d0c35704ea01742a38df504e23794b6686892f1115de1f983fb0c2a113c3c8454786ae09d42a387810efe15dc33386730cde3d3c7a58763045a1bca2bbc35704ea09c42a38f0500aa091c2bb86630cca3d3478c876f00561a322bbc35704ea09c42a38f0500aa091c2bb8f19005616847a6876f0d1b3d3c6e9856328e220e43dc807f0af6062474245a180560d5c13a82711e0a091c3c0877f1b561d1c104834b0a8a39ac0c5807f0f6a209cbb084711e92132c36a457786ae09d41388f050efe5b343448f391e9d151e1ab85472d9a1a242bb87730ee23bfc7af457786ae151cb66868904e25e1478645478cd60d5c13882470a8e15dc77e8f0b0b42083c104876b0d1a4a823b5c02b10fe209c90084cb01e203ac70a87691c7115de2a3835704e215dc3b587d303123a243b88f5f0af6374a3e9c05524e61bd47438f608ed701541ab82470efe198c2d0834b0ed64d9c3da88270e8e1514795476b8316062472b87670ee239ca2d0c77f1b5515de2a38f1f0aee060c0c581891cca3a042ae87f28aef151c78f866b00aa091c2d0857728e1168641c88370f72220c03f80f1112e009c70b8f1b1cca0d2c27145778ac60d5c2bb8e812f1e1dfc34483870ed515de2b1877f10e22294790454786ae) (ReplayFast.packedGroup 6 0x17429380ef1c924c5c778825304a237d42468f048a4f017c160852701de0df4136826b1b9a38e496884591ca61db472845278582017498b852704da09ac6f0848d1dc1149e12a82c0891b018c0d596a489171a14379437d9c92095471a405f80ba017c1be8f5328ae03d4710437d80be0df407b8dfa86fb016c26886a906fa017c12c87f90e4600f437a805d0f0210143bf83f303ee19640e5961f0912140c72782bd0723018c01e805d0b52490c8a296a486fb017c12c805b0ff211cc7a984d10e0e363a02fc25900b61fe4280848d06fa0e442398f490dfa35e412c87f900b6120c246850106fa0e442398f49097e0b042698e1f00be09ac0338f0703565d7a239c7812c310df612c87f900b6120c2468501058201743c0877f0b5216dc0fb86f50aee515c32f86d50e4e168423993e5132e12fc269826b1c2a39cc22c856106fa388c2a489ac88e7016c02e94570b420b04317847309a609ac13682551c2a372c70984590d12388c3b68e2488e7016c02e945704b21fe432f85a10c8a0b0424184bf0a4e00f4239821b104e122a2d0c0f51c39149e32f805d28ae00d40188e090b4239cc1358e1489171404337805d07f620cc426848b0a4e01342fd96a522e61e422bbc2590ff2016c246872289cf134c4cb448d8a021e043bf81f70cb212344dd863c891b196428087810cfe1a4c366839100bf10141fd82dd00bd0e4626886f91af1017e77987010596334202dc2590ff21e041c88f190cb2016c78d86cd0e323c8a02dc3911e32096478b878100b61bd437c92371e39016e12c8f1709ce3c7428084e71e3a19bc12c805b07223c6432c8f170ff201743c0877f03ee122424684d51126385c41b8095245e122c772804d00aa017c33f94cd1bd23a04b52816101b5139e02d86a900ba0e4478c865903ee1dfc3c086790c7a003c10d8219262e3b9471382c104b21fe420285a904a637a4b52914529fd12361c88f190cb209643fc805d0f021dfc0fb8489091a199c33c867f1e3a3b943509298891b1e043bf863d1c4e26d44d986ad1e461c4c78e866f0dc60b0c16588911dc912266bc89970d2618f202dc3911e32096478b8e3d0a06016c246883480b7016c3bf848b0912199c33985630ec23c82246c781111e3bac78e86790dd21c4c791439185820174135826d04aa3bf46f48ee500ce4a5c1c842c185823a7223ac05b0a064b5a1c8c6bb1e410b0612c87f900ba0b04375848d0cb20b043248391006a09643fc805d03ee139cbc9854508ea4bcc4178f010f7215dc25e8df08aef015434a44e782161e043bf85a90b6e15847a185490ffe309c49286b10c7a1a4c612448d85820e4401a810b04b21fe402e85a90b6e1234331856109ce19ac2ba8f430a92309c60586b125b515d697e91910ee1139e79d8f4d09a21524605448d858209643fc805d091a1bac79d448d891a0b0412c87f900ba139c2688703181d139e33582c1072209643bf870509cd12361608649072200d412c877f0dea15d4335869125b621fc2a28549104e4bf424645758dea0b0432486a9072200d412c87f9090601743c084050efe0fcc79d84d1124611cc25f8825105200f44438219053a4a9c7a59225057a3a0c98e8ef085830e4412c87f90f021dfc1608f3d0cbe1b3437a85771e7619ac273d2db0a8a1524246c7471e850b061c882590ff2017424682c10aea139c41c8549124a168436e8f488b4301743c0877f03ee515c32f8e1d0c7a1a4c36644e780ba134c60585491eaa139c9808f4c8aeb19ac2ba870924c115d61c8848d058219ac41c85490e124b6a160c77f0581123612c87f900ba304c2c68c330a26307a1c8c2590ff201742ba839109a6304a1c8c57500ba0e4424682590ff21bac2d047718cd61c0c95045a180ba4dbc3b8877b0a8a1684739865f1e924b1c43f887d104e20c423a846f0002145c96b45a180ba4dbc41c87711106515c2d048839e0e1dcc7a4483980ba3d54a2b8e228ef719143268f4c8ee31b7402e86eb89a2304a2bac05d07224dbc246804704b21fe420081f70aea3cec32c935b2c3e220c9298f3d0dd6136470d877b1be203aca3d8e448dd71e043bf89230b1a18f47a386930f1915d61c88259091a1fe42a286eb1e7a19ac02e936f1e86193402387050d2221fc43e88270dde47646f881a70ee112361c8848d0aea20e2441c65910b31e042bb86cc907301749b782591e861e04202877f07f607dc41c865926b62164495863d0cfe19e477682dd1e820b2c5ed48598f021dfc7a38e870d2618f439d89249073120c25f4575891a15d41c847ff98221cec6054575808e01742ba82590ff21dee375805d26de011c0d3877b097a3cea3bdcf010cd64e0443e86ef0ee3023c03180672f051d9e01894608dd701749b78f430f02197c3668e731e0215dc3b98f3a8aef1c647a3448d8722123426884d30aee1b7625e805d0dba515c07b8df68dbb03dc6e5457789a6134402e936f0aee168402e936f28ae3c1c79f8f488b43385471187731c3915de02e825909061dc425f44e79eb21404604448d80ba09643fc8c1287230964733837d0ff20174609437d80ba13442698e6d28ae382212cc48d04b20df4273837d0aed014643f887d1106209c418839100a1139e3b98f0e891b12dc755425986fa12dc6e38259096e0df47a686630efe139c7a78747091a))))) (q (q (q (ReplayFast.packedGroup 6 0x37e48a0949d133200d41c887350d5220942c88583104623344cd89671f8e04346fc80a1021622dc22d93b5014624ec3cc939f01e20534ac589228aab1a34232909b0aaa1a3437587711bf11556050868d0d2a199437c80a9014e155237cc71d0f191556332868d0d2a1bac37c85550bba14ac3cb85578b2e107c43588a9274624fc4e0976d05ee25522aac68d0d2a1bac37c81bd08ca178c49d84b90b22160c2ab88cd1336179c3bd85551d96248c9cf89668ef701f47c746f988d2119427e86f902163f1c3b8c7d70eab21ac2cb46f98df21cb6b6288b08df3107c232846b22824e8c39a856113311bae34686270c721a54396823b0e7a1d24375965f0b2226fa375c1bd0042003c23288d1022204e4826469588ca1a5484d468d8d1a1bac23286f90eaa26fc74e90a31d361846308860b22b11d56375858d13b51be631386390a8a1d1c232873b213d1bae2ea87550a261bac43586f90b16160c4d693e3119d1d562ea875510d61dc43cd47558a2211943eb8df9014222a4a4e86a909f226aa36ec42108a91a3636e85110ef61d5434685d50f3621ac454949d08ca1f5c6fc80a10d5213e428d89968f37180437c85e90b0626b23aac5110b1a1d544cc468d937e26742ee868c8ef71b742a4886b0ee31dc42ea93e30ef6162c46886010bd2233a3bdc5d513b61be637c86008ee314442c9875527c623323b5c8b10f5e03d46fc4767acbe1cb23aac5d90d191cb611d896c8e07135484e46f98bd2179c4d846eb883e1f5c45495311bf11b8e28d8521132d1b7626984d12a211aee8bf949c8a931f5c4548fc70a924502352c73502165412307c6151d821854304860f1d86456234ac6150cc91a362348465288213dc341c6a901425442332c4652145190671380dc80a319140284477806a194412e919708ed0dd61ba92cc8b431a8c35282e08afb04540888ab48aef2f8c5578113142508a6377883125da08a22a3c6470d21149e212939c8913107435985c70f0d120e2128ec888e74ec4b3a43918c921d9a1bec26104ba42420e5c2611d55017602d84ab06fa072c02e8f3a86fb12c402d405d80ba072c780978d1dfe016a02ec1cb00b65b3402e804b06860df43448391242a12ac02d439180b65b341be867f039612ac79d437d8396016c255837d09623cea1bec37d0396017402d84ab1e8a012c1a1876d1e850df602e805b00960d0c02d96cd0d0219ec34381cb09563c9c7a18eed1e763d0432194508397016c25981ca86af107c8b1949c839703dc0e5805d1bee515c07a8dca84b317ec3c641cb8a22016cb66866500ba07dc35480f704b20d5c6fa870306fa072c6f6437d9bea10141fd85470d0637843918dfb05ba09543b541cb80ba016c77386a9080a0fcc15e84650cca5b3407b825906ae37d4381864106fa02543338483072237840e582552efe1a041618e0310f252f46ea439184b203dc1ab8df50e06017402d8ee70d5210141f982bd0a225b3433284650f021dfc91286890e4637ec7018501183655acaf8868c86fb37d42888781080a1dfc1fd8dcd2ef6378434592251bda1c8c6fd82e103e21ed21abc4b300b5096602d80f72d9a199c1ab86790cfe1c1c25a81ca83e3140c2808e4e839737b46fd8de10d421404165929d245d017e035923c80b7016c07b805e80b7017c28887f900b601743c084050efe0fcc0fb81f10cb20d5c7898ded007a072cb0f825906fa3cb415e84d108e63cc4244839106b911ce3c0877f0cf218f44d087131e6d0df602d835700be14443fc84730e323cda12cc05b03e20d5c02f85110ff21bd438384731e5907c612c81f086bb1414720425980be14443fc805d03ee09641ae84a71bee37a4a2b865f08e60df46e585470dea19a4a418de086fb119c02f85110ff201743c0877f03ee515c32f84730a8e18f437a86670d063884a418ef486bb096402f805d1e92515c2d04259894e096423387810efe07dc6fa8dfb0d0618f43318dff0eda0d74701425980be129c6f484d11bea1be436c86a90a221fe402e840507f609643918cc7181e0df416e956b00de4a5c979868d1c050df660786d9080a0fec1709353198e0b341be448d8e3e1a7a203c06528b50b0612d80530f51017e02f849f03e1096616182cb26a637820f8c05b1d45017e02d8f2706ae3cec02f805b1e4e0d5c79d84670f0216ec20385b10b5207dc331872d25e615f202fcf430eda0d747a2405b80be0964160805b1e7607c47a1826d04d609546f88f011dda4b4490941f184da09ac6f884591e01016e12c805f0ff2196442c865900be016c16082590ff201743c084050efe0fec2d485b703ee3cf42468f410cde1a84293863d0cf619fc7a28eed03e2386cb1082dd0596094c1288df11e020e4422c935b1c8a3d0c73385610a1652c20f8c1f10c92117c3b3882510621e6c3aa922a8a4f0174007933f00be096479e848d1e821a84337805b0c920b043fc845f080a0fcc2d485b7057a149c780935b2be2399c2b08f430a923cbc4e288b91109149e02e8659001e086c00b840507f609a41288df11dda0e441708890891b017c12c848d0e263d1a246c781246d017e16082590ff201743c0877f03ee017c24686590cf2389c31e800f267e086c29386e9001e10141f985a90e260af40778e55262e1fec70394af228a490a293c7810e1a1b32246c05f0582) (ReplayFast.packedGroup 6 0xfcc3178639003a19049ce87191b9a3cea0f8c6350c4e16a4232846909ce13d4367850f08ce10141f985b107f618bc00b8639003a26ec0f880db0c8247bc9ce82dd089e1c649b88277097d07c628781f106b9139e287846700b6276c31a8627001e119400e86d5018218447968f531e363cf470f850109cd1846007801d0182017423289970a3641cc78b86111c3526d602e82a520e5265e4da89970d7224f2663c405198d0d7628784671e620d74793490b8a16242c06589529bff3e9c839450f8a1e37ee02d89da9bef173429a811527d137b622191ee9b8b097c12482611f5126f602e82b68f370eecb9c477b878e45da287d5391bee26546f689e7021a23f421289bd135614843cd84650ef6119c38984bf0e1e171436c86350c5e005c37989bb087a17a426088190bfa25344349169181e0a448d584090572143c6e2975f01921aea6fbd5390ef626f44d58ded0e261c3c2e286d908ce119425f8df70b2e21a443991ab10420bcc18282ff12be24bc4a6808d052226ec46f85e90982143cbb580c9122e130c222898105b60e84b05827308160ae26fbc9bd0dc537b64de89ab1bda144c4dd4deda1721dee3bd8de98bd226ea3bdd539137a37a44ca8ded0e2e1c444ce87151bee21ac43987d7115220843bd84271bf610cc218842f122e257c4c081b70522331c16b4dfb932a18bc00b8dfb036a279c209878508921cd41ca8e0100ba0824497937304d609448784dfb91fa10440e2844901420ee492b892e8ef71dec4f34df78a22180a6f4cded084237a26f8c421112937b6a9c87170c4e18e44bc87492d0a279a6f4d5390e2e18d4317939d0de53796871825521b137563b894449b930bc44af49bd9b92132ca9c86f50c6a18bc233846908ca21e44de85e11baa5bfc27b870f2212443488a866b0c8a37348399457048e4d2c0158fc504e61bcc87782c32efd375629595389ba3108c8ba4dcd8c8a00dc130934a9b9709848394dc98a3626ea417c4d309a23f822bac82f0ae9277e31a86270d9d23ce479810d13bd371e4ef894705fa24aa6e2c0210c724c2c8b9831e9b57013c3828ea89af3426cb6790b093a726043ac89d2998f017415c4c1188360a9c0e24c0f80ba10141f982b8919f18d431384652bbe1b3c27c48cda50648aa460c8d7119a233c40c88c098135cc489c945897b7052c8314ab591ce5dc447b49c5829641724dfc3132b8926f623484650e2a1c34b7f49b3aa82044c9c349b18f625cc24d6d1f108912696a1c89469223144c30148e1922223824d0d3ab10d526762e385c51349266e874824921ed266628d89b4930f06d42f0915891df146c47749738bba15824b6c37f08ad2446086891092d704440c84967aea6237a4aac6270c7224ee3a48f290e8d249602e932e92471cfc8aa48f1ac1e4f3c2a647fb88d2119436487fa91db0ebc39e841310464f1c45983e3289d234628a93ee9173189c31c8748916f451ca2c48978796115a44ac3bf2629224e3ac906886a310841a848918f2a0cf21b4c30f073a1d641b4488fa1ae094c7cf4887879a115a442c6750455220e71491d6905f1cec4174879909a23f21a8c313077e0d4242cc4132a59213608689e690730c4c1df843b071120de2898866906b271408688f0905f1cf44b54829acb646ac3ea47ffaaa65d6a3fdc5e1017613f23fcc86b11524eca3dcc1132ead1ed6069902c8f37005c007924129211e663cc850b0a02406a3ccd0ed0a06407a3bdc9ab27e225323b3c05d1dae3d247a9918f1c3d016e02d89e68e17279c38589a10d72250a385c6b10d6624ea37cc0cd202d1bae21f937a8d7b108c92546bb887a4842325c64b2ef91a561528e428d1b11140b1461185521842332c5a32251184626c893a8c1f0a9437d8942840f00dc1034575938a1cfc4b945578bd610dc8dd41c1aeea165a0cdc11308d21194aa081c1083602848d0894680b7043431a86270aae15d402d85d90bb61b3447688f30d6242c428a88ee80b7043430785570aea199431786270042005c007863908ca18442c685930b0e10041f9805b0e8e1d843c78eb71d7e5cdc894813f069e0f2c1df929f0336260474983651cf1199685c8467215a3b0c30786350c5e189c010801708d218e4235858d0b26161c3a390cf2e6e176c2df87610bea434437481792196418c28094a28aeb043431386390cca15d42eb85db2e6e52b22bac66508ce42b42ba810d0c1e18bc3138021002e11a431c846b0b7e17cc2fa858d0b261d843a3817921a2433c831856b0e7626f2332c10d0c1e15d430846138d421af22bac5570c4e119c31c846500b63a747618ea31d1e3a9c2ba8eb30a0216344d687470e763ada2bac0370e261c3c75581cb0aea3aba2abc5291356043430785290c6a189c29786cd0aae1ac44f04557a18e3abc2ab460f836a189c31c858d2e6e1d1c75a455788d211ac30686130b7d155635d8fc68a930c4c21393de88b75ccc76741f587865c220f9c1f303ea1e820a6c8950e150436086845b029a1d9c4df445b8d1a183c7528ea70c2242e20a6c58d13b604363468597029a04342aa868d08ca21ac3eb88a90a923f1c6fc9141293a042c05087350d52577427c852b1382218c2ab8309130d05362aa814d10d61f5c4548df909b252720a6c68d0b2d043634685970aaa1754435886d0fae22a42a487cf1f8e)) (q (ReplayFast.packedGroup 6 0x46f4178810c86bb18bc31a81f10c72189cb5180170482470c287835d210a257a1aec0170c5e07c412091c300421bd414e84470a1e119c805900520223724bae4241803a5d3401041f1803a0084211850f0c5e005c21e918703e24c2c94f41f180420074211940e8337008437a829d088e143c233910f224643d487382492eb90436474810d12b5007643c805b13b6066c6f48017001e07c401084230876113c1e2808f0f76189c10d83952ca6143c317801d0ff62674301886b10da22a43e7835d0c1e50f406d924d048237fc38f92028c1f016c01084230b2a177c894810b0c1e208caca88d68c1f5654462435d9256208c49041f193ce016c4ed802110f21fec4ce8de90336180c43588a90a1e18bc00e8823130225e44b38f29122e165421f85f722665aaca5f419b8042016c4ed89990dc644b408688ee8043008402d89db0b92066c43587d7284225320cdc05b13b6066c28885968043008447e41e9883655020c9c3bf26a9008602d89db0c1e0d74b87842503e2066c288862f0042003c00e84b9096e14ac06094cb118237a4bbb85a30bfa042c09f886d0f9e190421f91ef297e0514aeb81e9072a0d04497937103263714136825321a91906007801d0182005c06d80f28c1f016c320835d00b6276c0cd85110b2e21a443591371152183c4a38901127e4e8c1ee94a71279183e02d89db033614441ae859710d622a4385860f1b8d1c2e244841d2746270236ac73b2e7d183e02d835d0f1a225c31386390e8e18d4367850f001e08742ba912521d2183c89046d18da243741348f9c8da3097412f8fb68c831e34b47435d86ba177c212801d29951846490873d1255136626c968f084a18421aec42506ba5a3c308d39d0c210d760cd805b0a561e32171c3c5280d0a7e455825d04c2092487541f1853e3b64007862703e2086431786390ec20b8c1ae89d320f64224124892e86bb0f1c0b0838e85c710fc3178017253e0f1c0b08612853f003c31381f10432066c14f88790cc225541718575001e189c10c90cf20f20d7438f891b04c242f21aed0cf20f21c7415290c285c70f34171429f8336144402d89db06ba016c317862703e21a7c31a8639084a2554367878d053e1d8c22b86410bc21c2c862911f0eda4482320c1a92251119606d82de86bb238447985eb06ba2ad20f8c46503e2066c02d862f0c4e003c00e86410182501410e86d10a61190623281f1033618bc313800f264e087432086d187a211ac22b871f2b351906232842503e20f4402d878d298a184631786350c72189cb51850f08ce432c856890b202d11960f8846488d346c441144658336144402d89db08d23b64232835d021a179c4e6446991c217ac1ae846591d20bac473435d8b920434a1689a483e307c40cd93950e3e13620f8c43d07a2189c007808d051645cc10e419d8bd650ca0cdc19b06ba07c402d86350c5e189c233863908ca007423488cf0bc210944c391290b1606740d384bf0d3e503c32090db0bf111a602d89db08ca0d7430895df1bd213e4354846909ee17043e9894c8c23066c1ae846908ca178421296ff0b22451489485750c4e18e43a7846708ca433c38c81a7097d066e1ae805b13b611a423286d509ee13e48fc86d10b8217843548de9106a180443587d71152184447b819b11ad1f4e300943310d623dc45486108dab1b544f0805b13b60d742348465001e007405e96ff03e2261c287862f08ce005c31c87d30ec217e421f89552d1e4dfc38c84bf295e09dc12383c5298e274c86490ab263e42da3e9c627002e18e400e85f701b6160c3a389cb13ce26ec48b873b0a36033481447678a16403237bcde90c011b561ae86f503e21b544c388ce8dab0d7437a86350c4e11a423285a30d9e13d2368c46513be13e2309d63d261518463c3949d083a239a235c42526150d76007801d018218d4313835d0da211ac4d584651af1136602d878c86bb0d7426c44e78c92222226cc00f003a0304b71435d897a0d72235c05b0dc6276a1aec50f0c6a189c36a872283e307c425b81f107e60fec31a862706ba11ac26581f109b2132c02e850f08ca139c78e8ecd1e321bdc152852b1285139e02e850f08ce18442738f311da21bdc3348dcc8c23192402e8f4b1daa1bec7b682a50c25139e335864900ba1c146e68611269609b4273461180ba00ac273c4b91bb9136602e850f08ce11947968f531dae3c6c7a486ff04c219bc01b8651269511ae1f983fb089e07c427386350c4e1b5423586110ece143c308805d080a16c41fd862f002e119400e80db01ba47bc16e9371048e3a3c74e8e1109b252323b3c7670e3e3d5a3b3c50f0ecd1846007801d0181139e31a86270daa1c2c72b446b88d618d431386d500ba139c308899710de142c3e98e3090df01742878edb0fa70a944a646118a1e10141fd82e11ea6392c28582cd12a5139e233861088d7119c23584e70c233cb4233805d1da239042878f31080a0fec17082a5059a24ca235c1f10c2211ac4378e5488d711ac28784690b6216a48e9866f08ca38f42658e550dea017471887f31b9a3922308c9bb0a1e142c0f8852b10de3d72273c1f107e60fec31a862706bb1f4c36741f18a1e119c0f88f411e4e0d74722850b13750d760f884e708ce3c9c2878f410cde119478b805d20e618d431385a908d213d436786f50996) (q (ReplayFast.packedGroup 6 0xc8c0d78735006607dcb8d8974864715640d78033049638440fb8321011a23943fb81f9001a007c0fe8583027e0c8c1f5838b0af60e223fbc033003e00542ac824b011a1fdc0bc81fd03f2380a3fbc033035e07dc0fc81fd0712496c22187f691cb3f541928fd88fef58143fb8e1703ee00cc0d781f903fa496cb0287f71212240a3fbd007064a400a2acc24b00665baa191c00d003602f499180c0835f0c8c019824b048e3844314800d0c7607dc00d87f7017a3f547ec87470a8a15742ac8fcf1fb63f443289331035d1fde314863b12750c8e0198e11001a07ec00a81fd03ee006c7f18eb5212a3adc83c80bd1bc2251c3fb8409039240f419188e512691fde0fc90870886110471340338496091c70886290c760d641e083c51c3a386c3a48e29287a110c0fb9079001a006c05e81fb1d6e06d40fe8409039240f401980c10fee5be4b7d47f783f2421c0fb9079099618dc318862903f6005416e91b321524a343fb88270fde192c86184f10d9e1c3484f9201217938a612586290c760f043a48e1b00360f1400a8e2908825122714c1f9210e389eb0290132df20b244a74e1b84960f041e28e1b12893876314863b0e923f8c70e8945926a1cf44a24e1d8c5218ec3a48fe31c37239439e82ff13193726461873d11a9239617f89628f9324d445f811111c9092e006801b1c3a246412580bd0f91092e7088e1d0496246470d83051271092e48c824b1b92003400d80bd018224640fc801503ee554c71394af12724c9c1d589349bc306d46f04e2788764dfa125c1f903ee3f547eb824b1fb138960888fce9c43247c49486290c761d2439e8fe29c3f1cf483c4e1d85f624b270dc1b50c5207e400681fb002a18ec0fe81f7087610941e383bf0812023c7478e931bb21d241268eb71c33247c39e89289213033c4844e1781962572708ce111c2b252c175895c9c2717ac2f88da09c231104b448441129607e40fd81f71bf60b74b39871101ea5222704c14b1ff938160fc81fb2b121c3416e4e0388864b2c1c54e01917e0eec49c4dfb854e0a8c83b4de98d3a56224e1c9710e7e270a4b4c73b12d1378621d842522d51f2612381f9001a07ec00a81f724060c1417883071bc224e4498894108861f2416e808f0e2a5b8a6f0c30505e224e4498843d2d1137260fc81f720e2092483f45158a2a4ee26e3c67d2575371611691dc99ff02ac0548aca94f7149428d8a7a951f17ec67f8a8f14e133fe28c851f14d9331e17088f705b5316617095c71241101602e8405198e0adc3878900969f004400380be83bb526c0ee4ab586264f9a4f3c2732a8527862e980a92e71204e3be85cd1025277e222916c905320a427648ed821623b24edc14b284526d622289b4938310942ed82a1138244a24e9d13d2ae2242a4e6c5e712bd272e05080f893835d8c4bc8eee930345544c08e36937714d42ff92bf0a9918be14882db22d218bc15b43ff877656920e5c05d198e3a3c1ff81ca936b17d48b6800f23dd26ae25c8f9a934b10cc4ced5a703b926661dd84131811265e20883bb22c255024cac73d075e1332478c5cf022e23c24c3c14b2aed260642887e481130ab4159840881070224041802292f30254020800e92cf44f41f581d292bf170c30040059f8e00146fc40b788fa02dc27b495b88264e8c8a3885892ab14d42f3856e801f003c89f4483801e120a4a9c00f29dd11fe007847e929b003cb894947801e5c024a1c00f2a2524fe00794e4927b003cb6e4933801e53da497c00f2b75057e007815e9257003ca6c4921801e53aa48dc00f29c5245e007930e9217003c7644901801e381247ec00f1c8d038e00780e291ef003ca3748f3801e4f92477c00f266923a6007938282e3003c0b846c5801e1b12473c00f23712386007923a8c7b003c31e4023801e008a46fc78d0679156e2ad91da89171e0424548d78b9a4fa2467c8cf11ae313c3588c5891af1ae43598cfe919f340462d86b51a390ffe3c083fe9183194c46048c5973e10745a748c18e321b3a45cc5e91d9522ae02e826104da3772444c02f23a24baa43cc05d1d1e3acc755918f1c2121be4da8f3c909b017420285bb07e616a427b947c906b1c143248037054a51523fdc24904be37823e9cd9d19be1b6c6dc47b78cf61d823b3c77f07f610041c583890cf648d23a7c51b22551c2e21984110b925c8c0e246f7875a3022371c00f057a0ae404a91c88c83003c220829106260b5ca8381bb2e8a57b401196df2c51071e20f80ad038d18e61fe83ef069918d682d8f8d030a40d22bec57d142e0ebc509457d876a0eec5f045778afa15da317c00f0cbe51ba0f8c00f01c652420cdc00b24d9016e02d8f9504a6420a02dc26d04aa3e2a007c05b13b6066c00789e70b8e16440f8919f0ded189e208976889b3110c0b083c326a9003e6fd800f132a213447e88df09b2279a308c4332619183e8598767214915d689b97308a1f1d4c95e44d98a1e0c24179830505fe27844af892f129a59ec3fd898113562164290974a88cf14942cb435da5f221aa120c40d075a11220f8c9cb1bfa279a0cdc00f1329064e13187b6821b16a42d88616801f21e400784d8804310ec0c9401d877e477200bc43d230d003e01084230c5e189c00b800f0c7200740f882410ec6470c1ae843f1db245d48b989d31172086c0cd85750c22) (ReplayFast.packedGroup 6 0x44bc4968de912ea262c22386290c7607dc3c88749035249aa0d2c1f70c5207e40fd863b2bde0aec15b83eb084e0b74b4489750e1e1c34494892d050e06943a4926a9253075c6e448c1860a10ac4608413081a24a44b8844d879e1132460c1fb03ee10ac15b80bb2b6a18dc31486cd03f607dc21582b7017656d435483051182075cb44844112260e5422689609227516440e89a713c622a46fd48c19bc207f4496891313c638bc0e8897f1182271a6fdc5d12d2d37861ca8dc9925a244c2228e0493ab42144ea4dc5849209848784b27872e0c3cb4e4903887a240a4ead005059640424e7c30905ee253a4e1c41709d9268e218895c933f11041c949698e220b7a49cc2a913a923fe4b488ff084224e2154c5870551266e314800d003e18ec0fb813b29e9262e2c482a892c30ebc1d1896092f707ec0fe8eb11d6610224b7d4990fc525a621388fe92cb14d447849418782371247fc1fd03ee1a961a786a506991f362fa91ee855323e43e682a8889b07f40fb844c8f9b18ec318876113c61f340fc81fd03ee0e541dd83af0716236c4a089748f9b17540fd81f705fe252c3e687d7115237e4a4e882301421aa44b289748f9b10440fc81fd0f9a2074a2c8449122610b49d8838b0726236c0a2962b032a25d403e83c112590aa631d86310ec223e420881fd03ee278c4e7897f12d2175421787590c4e5ce41ab88ff103a1cd439e87d712ea3f1c0858355084e252c154907a92d30e8c4bf4965884e0afa4a2cb2721a113362e6873b099925061f5844c916f104c1d788b7104524ee2e38909126f467cba449359bf63f8448fc2a7054a3f52191c32307c6545248cc30f2a2924362f591f69213171ca9448ffab1e112247ac1552af52396454941091c717ac464c5c70c01230621796d48fef1fdc4c58303127106660cc896112f60eb446447c9883a5de2226c34d025e559a192c325087a3852194c5eb2a150c964f18325065218a431d874912960fcc22a844d0f1a1bd43e488bf8e7a25d2437c52b29551f2631b81f903ee3b7477b82a3054a388c7aa96f51182132c2788f4d1e3e12363368dcc889b0c941f9845512960ca431483250c6e1e2c367848d126a113429489dd0e0e21ba246c6290c761d247aa830311c91136314863b0e9207dc35988e5054a3b72194d133125a0bec4a543258c5218ec1928329091a22fc4718421084a113447f8749001a07dc00d87c912761aa46e488f50d66239425e84b90e5123d60fb897111ea044448f48ff865206ac24648e383f607f448448bf891a07ec00a801f03fa238c1e687bb084222fc49b8409036e23fc0bb83f891c7123419481fb03fa238c484c9090811238e314863b084a11343a489451276243448c83d111c524ee006801f034a04e2486c1f903ee266a246c94b0652113c2128421064a07e40fd863b03ee243414f84572bfe24ec38f871305ba12341738958891b07dc0fc829f096a1aa4006801b0d7212344b280bd09f112360fb800d003602f439e848c927707dc0fc829f048e18c4314869e926b24d44ee86b5134524d635c86b3133d24361928421084a278c49686b30c765624aff8de9001a07dc00d88e50f9302f4246c2a7054a3faa194c325091a243422b842508420ca43e4862903f218ec0fb87490f662464498c2a521d11f260fc81f7128a38641528fa304a64362194c629001a007c31d81f7065248e43a487c9128a0a9483e47c983ee43a43e49056923f0a94819490d891a11523e4c2a50f91123619281fb03fa1234204848d089e07dc0fc8ec5036a18a4006801f0c763a34152891922660ca491c89450e92238e3e4903c891b1084212844d2dd625bc006801b017a5b8cb7586310c5207e40fb848d053d223e4e1873d12d11ece3d9888e917b43741518ff0864b013c8b584250842003400f801b017a0c944868139126224d4a3488e3123e389445e4935864a1094006801b017a18dc31481f903ee0a0c143893b2dc61c6c3674931803e003409c81f903ee0bec45f87c900fa3de41248f7a921b003400d80bd03f207ec0fb83291bc20c1c17d82f1128224c416e96e30e2a480a194c1f903ee0ca2192c425084207e40fb890d126a0c9414f8de1a8d2238c48f957512510c96006801b017a18dc1924935801a00540478425084218a431d81f7089a06943a4896f05f649ac49a496f801a006c05e94691c412436212800d003602f4486896f2b1211344d2cfe701ea42e24b7c425001a006c05e84210c6e0a04192c45711820c92486c425001a006c05e8421121a24ecac483258c7607dc7f0909320ee37ecaff8935064a430a49dc4250842003400f81f707a248e47f0903b1bf61f22486c6370c521b3c29596f49213003400a801b036a02f4a48490383f607f421195b52e1a1022472c96f0e7a27723d9c25f04923eaa133c423001a07ec0fb801b0f6656d2127c5f5002a006c97091ef088a0372126c267049e420c126907491975164184890c918718dc314912d08561b34ada47f785fe0c244a04559a9325832191d3b3228e0902125c5ef029626920d7c4172cb906660cc839b072e232a0ccc8c30742258a019c6370c5207e4006801503fa07dc00d8e11049600cc0d787350ab21fdc1c48323069e251c1a98421017a06647ea8fd911ca1b3c7f082a51c01239634e87731fbd0c8e19189748fef)))) (q (q (ReplayFast.packedGroup 6 0x1a1402890c50d4600c437a809305b21bb2049c00101263e62018c229040642fc01790a100023e64322803080a308a410190bf005e42840008f990c8a1c14018c6910cd642ac24f807e800700047cc80f7216e000c014c49f2155000e0008f99040642fc336802f214208a475c8ebd000621f47b180510dde20c483090971e2251c40d1922d2029000e014907b00023e6410190bf01ee42dc78490c501e203ac7f2901500860ad427587688003125c00090c500064224014907b007a07dc10190bf0cda08a401790a10e12498411388531fca42ac80a809509c60ad4034927106f213cc4834001840642fc00190890cda08a401790a10c8a1c14348977b10fe21f480a882700c60e447f2931d012a42ac25190b725fa000495187a88007080c85f80030cd61272001c203217e000c38484968007000c114802f2142080c85f86450d224d2c43e84cb106212e485b84d124c243147f284a7215611d480a932124e20ad483d4003840642fc01790a1006200d401b8fe5207e41ec139936f28ae43348628003069508a612182291f31090e101826d217d08a610190bf0452090c86284a12112091c10190bf1d763afca2b865f007a5bcc7f2821b1bd60ab4135909711a60dd40738d8705aa4052250c20304aa42fa121c247040642fc01790a104da0954130826b1f32422483d909700063f9407384e7202a4c5c86440039d763afc78a82432192000c24ec4a72155000e0018497897242da001c203217e00bc00190a08453098483d4227840642fc336802f21421914963870910fa498437e8fe48407080c25e8f98840712dc03f409381d64052017c4b31f3212ac03f4029805e3e6401490ab0126127485040938406024c85b4203840640540178f99005242ac12484a9291e42fc7f2866d0e124c82101c02f1f3200a48558093216e214c25490be812700bc7cc8029094642aa017c02f217e00a485584a100fd00be04990a10ca2014c01490ab0cda20d4017889901ee431416190c9290e42da049c0292156125c03fc0f7216d00be124866d09fe1bbc3b94029805e00a47cc86df097642da014c0f7216e00a40178249095a4284328807f0fda209432582031eda431414e84cb0d4101fe33b80610dde49f411390c9058638aa017d0bf005e3e6407b80f100fe42da017d0bf0c8e514433b82491d723af436f90b7012600bc4b087ed0fe21bbc418882d1e2248bc91584af0bda4284a468de709ae133c28a8535102d024e85f807f9fca191c33b806104923ae475e871b1f3200a43b986ef10f613fc80a82c3012a037403590610452024c03f47738052191c3f6887d04060c0c348471b8c8e19dc12486fd0fda209443e86910dea1c1486284af214200dc7218de7040a0a742a2873f24f6433237ec6ef263a3c4480a46df8cee092490e90150dfa42fc32392c70dbe21f498e8fe48dfb092490e90150e363f9401c931d0fda20949b086fc8e370924a4786fd896a428236fc70912c11a8638d86d286971dcc84b400389a21a8437e86690c8a117428086df20de4bf47b6846f1066000c01a907b069640fc9b790cc8dbf140435086df104922762e3873d113a208a4bec3c70ec925ee1a1934492e3002c003817c90e321c49428f2e92c30984a45495daeca51124acc2bb009613e24abc3af03f921be2ee886e8113017404440b78bc202da47ac43711e91bde20686f6838f174c0e34951836e54da4a6c3f52c4d252e033975e880f00ec2034929884657f200ec43b0039249e02e8ec6923b01746ee491780ba3b52049c249012523f69ab88fc92271104b4f490f84aa4cda483c429129924161d4939692070ea4a7648d380ba55a2465d6cd26e922ee02e94808f5f0c6c39946cd8a36149460d46378b8e30e21abc51b1839099e148944683fb26b430041a59296069413384232b6a07ec0fb82b706ae02ec31b86290d9a25740fc81fd087e58143d7870f13a91ebe84582c9202d0d5e21195b50d5207ec0fb82b70142278ca8888f884cf06944a581fb03ee1ebcada82bb225e10ac050897504ce0d5c4c6426792ea028417988f904ce25623d7c1a51296264435488bb0d920bcc3d7895091770bcc4e789568f5f268c1798959082617441828787123a22cc34e88211eca5622165c395289d07f6354804f22d607e47498ec305961c3c4bd41a5834a07f44c8435791d6099e2ea96171bf107f64a581f9002e599c4818c0f03f2005c133870f0a4d06964a581a503fa0eec46d41fd83fa06f400681fb03ee006c3d783eb085a56d415b86a9017e0d5c36489288f5f07f40de81f903f607dc16e88bb119624a42ea89050d52527445887af1bf2028415b842712ea48c418488d2920b07ec0de84470552003400f81f7057644bc050813912ea37e43ef88b322821cd43cb926a919706f4154841103ee1b2415d80a113ae17240e287d7136e21ac3a748bb8c6e18a40fb95ef05761b343878711134907f631b86310c5207e40fd863b03fa07dc47c81b5085656d415b80bb0d9a22ec16e89170e1e3b0a45dc8f9085656d40fd81f7056e02ec3548441088a22ec489841313c522ee45d890f120e241442c85d11183542440e41a592960c140fe81f71182069447c84111252526440e8961072a156418488cb124e38bc4be4961861207e40fb955d124d24a618489dc834b07ec0fb81a50d92) (q (ReplayFast.packedGroup 6 0xefcaeb415d82220ed48ab408788665b52006c43f0bee00343754081810e057404080228f6b0524b50475d8bee05c40f646919182090233ac40d2ed1187639e83848c3717ac2e384331f91079e1cb8384813317dc29b85df036a079c89e896702e20fec04c454b9342180222ec45d11f6152c4f2400d801a47ba2a5c54b13a118662f488368a97198c3fb89150bee171c30c899308be10fc4e495710a961ed4427897710d60a8c2cb85211351186633a861913923ca44bb46198b8e187430d86190e7a26541d78823070a1d7418488ad10c21eac4408779060a1a42416c5e91371209e29f816b0242434a3fbc5eb0fed205e2f4850c9027057c3f647f783661184231877d0b8e4c4a3f8c445049e079222ec6630bce279423184610efa171c22e93128fdf171c49b882288bf109421f849c88bb117422f8e9f09323a623f6c43f003e4b92110c22106d5198e33189d88a9f04542a747eb8a5a185a2a5c45d08c6152a2a7c73f0a9d128e21587dd015e44a405a84a28f6b117423193b30e8248323d4c3bb13c11e6e39f88f08cc7198c4f2477387be24123a4c7650941198e2c686630cea272238dc3a32da91b8e9e795408cc7264c4f286630dc6175422e846327421cec90646e38b1a2722331c6630dc62452381c78b2ca51bf62fa85db0c2d1b8e24b88fa8dbf206c1dd86c588265162351c41125251a863f594a68d2b1ac4a4e467588ba118c332c73b0b9a48346fe46638b2623742c3858d0cc627442f789c90366118c230881313c9152e39d85cd0a95198e2c386630be217bc4d7466390ae2744231845f029615ba328c07d0762065a2a8c4212451153e2a785990aa1192e32580cf01962e9a325ccd1019a2daa324c2ab1175190612781ec8c7b0a441f68319057245a402180228c77177c0cc856086470ebc191463194ea2c2cb828d908c530334a1481da8bdb10340889161037d172e20f94848a134ecc46b88b10b3621044af450787460ea41ce8a4c870b104ca29952886970d2c1c244ff8082598c09d40378bea0aa48f74033806e00ca279c3210e7a1d2c84a44eb8bd62eb2273c7711cf5135e3649194899f008c09c813f015e5ae2257c42b03a512b61fa916e829b0534457405985920164111400d801a25e2041c00d0105128e00689b4893b00344e94497801a2702246c00d0c81120e00686e2801f0034007447f801a120a23ac00d12a50c96006847e85f3003448342d5801a24ca154c00d125d057e006815e85470034495424f801a24820fdc00d121507e600688fc83ef003447941a5801a23ba0d1c00d11d105c60068170834300343624199801a239a0c0c00d0c79008e00680228067379c328933a803f168c8f7401b84be3eba00ac2531f450036154800d034a0be44c8400d854600cc0cc82a90bf600340fd801f034a0a743fb847505d6253c222898318b2146c154800d03f6005400d879103023b0c49e4181931a18a431d81f70e92060488c89310e2244820ccc2a9033211d44c4419985460aa40cc852f11861fda0ccc92d054600cc2ed82a9034a0a743fb81a103320fac89481a91bd106862c3892d0552069414e87f70d3a18c449682a300660aa42ed85f50c2e069414e863b0ec21fdc37a862903f200340fd8015003e07dc00d9589050e12cc2c6889b0e8e0304265824f02fa0f04221813f111e52fc62c870f03460b5487290df21c2435c324803503410b5615290c5221643cc88e86751b99068e0fc81f720a2410c822848d20990686336934a833317d40fc81f723de546c0d0828282ef1a741434033925a0a8c154803303463ca44f182d50782264446d897f12b6271a019c2a9006605da0c0c73d12c500ce0d2829d006505de4bf86310c761d8c00089e30c521d240fc8015003e05dc45f90cf03321e442c481808333421c1b2905e82ef07e400a801f033205dc1ea96b085470a8c154c49706490a8e47c8991093a128c154879103ee41f40d282a3054a544449c88d50b921e6a154c2a91321128e25182a911d624b40fb898d083e12b40508df90fbe22cc8b29141274625d439a8985079e548a256c98d03ee12b41e788ff123e5382256c98d0c5218ec0fb89630e921cf483c8fe305460692251c8f903ee1e444f1907d034a0a8c152951089431d64000449d892e00cc24e842f12fd12761928990892f0a740d2447585fe0692226c20106650e4636d87b4870b20bc7ed434b9af220bc38142d58c52003400a863b00361d1c4a3899a856b171c3a742438a4a5dc2114c5c723624eca113c30f0f41080e36d90ca834710a422640ff841a4d22049cd9109da2cc203fc7270d461ca2018c211128500be144803d050900a6033803d0cc62492001c38507021022000c0011f3201fc0019089045200047cc802f214200ac01880eb202a01b410190bf10fe209c90084cb0fde07e475d8ebf00520e4434a8fe520f6025491e804301ba1114490924301820b3c2158409020603fc028c66523dd00a628880011f3200bc850802b0062080c85f887f104e4804795887d10623ae475e90c500a21c440144051a18a1444001908900023e6401790a1005600c40759015040642fc43f882724023cac43e88311d723af40288029a19219a401485cb256e51c428485070a6a03c49ae40518d0a0b6492e4031800642241148203217e00bc85092b92192) (ReplayFast.packedGroup 6 0x355208fc8db060a36dc1488445036e2c94499892f0d9230bcb2c8d9d056a21ac454932d293224241f6820d0e6a1a64717811f0eca316491f81a4925f171c497886b0fae525c6c249338642109c47e893291cf171c58788e7233e1d3a46dcd6715f635542e3874f10d61f5ca4b89a91a9522fe46d88bf18860bcc63648bf93a20bcc1828ad519b62f542ea8ccd0e9e21ac45488bf2931274665b8afb05e22ffc6b38d550b8e1d3c43588a9293208248b28cf491ab23544d7c2ff1ad523560d88931191e027e2228291085626bc02887f1049e057c04f913c80a3056c08d80508f2706c44e888d513a61e4c6b58309060a36d45908c2d13aa0ad46cd49d5882621ac439932d10420fb42138e2f1a2a3504193960a91ab0bfc1818d688f2744b429888910f26235485c49d398da0c2464649d193a232dc1848cdc93a30bcc17b8d68939f105c0e249c98c4a4b624e3cb4f2479270689895f293730faca7e49b78b9a17446be46999a2e1d046d440818d320204a2549b59a6650c463049af88565aba4d6cc8f05d6337a409c6611026367428d85e91a2e08a46d44813824e501409480af102523ee2e3843d22e624bc43587d71152239c9da88fa90bf0a4438b871d29aa0ae4310821a8f4b1e9442f40b18bc2466cb1692e50162046c0af87f09353171c4b18d5519ea26864d0874e934f171c5d98d172c260ca24d1c7d72269266e21f937e917f082445f4995915252648b2820916e5264e610965f17c9264620e882c931b171c5d996cb19bd1ec62f587b10651049e09380b52eed25de1d49068908f03342f88846836336ec54681b1129e0bfc64741b18d0625dc0d8496792ce2eca4bbd12d12ed262e1848305185926262178d4293071dfc8ef41b1929e06c44968bb313061b7a4c2cbb3130744dc4b3d4a71b3924b62198bb28f53366ca538bb0836306c44a78683125a128c1828b250f5210bc6178d432c5654bc68b47a98f523612496c6830362259c251c5db094506c6496894e800b06c400247a783621e9a42fc1b110bd21de0d888768c3f06c430f47a583621e92150c42b0541253e546894f0d0625de592858d12ed25fe1e28ce107da398a4bcc43d08460a44952917692ef4f8c6d4497588424e7213cc6a9009e194c21189290522493400b86c104f219fca6681810efe0dd21a5c34b1af120a62f880cd1051259e5928db9100a36124b1c445036e1b24213829126ae4d04a618c0f01720694a838c58929f1a0c4a78d6b12ce117406f878b1766258c80b496792ce36e48968303191d259e341896717660d8421e80a11b7236146ce85d10d6217c4066881928be323c41d8291235638fc36c851492cf2ecc06f80e10fa640444b1c0cb019a33324b0c0f51f99253e4a7868292a710a4150494f892e35aa48fc5d524611a0e3418db691871b24a794683951a36ec48f88c30d060bfc4968305191e11142e381b708560a44497886b10e622a4410969710b21aa48b48c0f185e350c05a840909860c6412746838d0635aa49cc291085611140db9357298654f40d282e118b2035c06a89392a0d251e12795d49287208c67a493d8176367a49cc5a905f124dea8382d702f9247e6dd8683123e298c4fb82f3148629dca1882b5145e21ac454932d22ca109c527491f9b761a0c48f8b251262367415a886b0fae4cb4a2284271a2d24ce6838c17084e07e410486c1269124c64968d6a925f1d3c6ce492d85e6337a48fc91f16491a0e3418db6925757a400048fda65a21ac15a46838d062a320fdc0d703f5223e2f482428d07223c6dd88c311fa1a0a490c51b0a4235d247ec8fd0b8e165c43588a91046345c3aacf290b291a0e21f81b7164a23f4341892108461d52490cd9d286258ac62a46838842247c14895d711760ae434182b6923f3674a188c8e922b028408587350d5211e4aee490b87964d7a483d4c30ec1223e6dd88c3151a223c479ccdf05ee36e246ac51b11a9223e2e3843f11e6337c447912d1b0a14842cb886b1152208c68b913311ff0bc4617488f911e23f628d8d9c911f171c2cb888f10d64eac68b48fb90463152447c43f2266223a479c5c7164a23cc9f18da9083e21ac3eb88a91bf2525c3c380a12c2a361247cc5e91b3923ce15a8d9c9187230c4798a871ace2ebc11d8d130866090440d9137294e3662479cdbb0b8e2ecc479976b1b3923ce4618d6a91df0ca489b8869056a3552385c70b11d7039c07a96d291b70bfcb6d48c39b6e230c5d98a8d11b636ea474d1651a2d239e4118ae28eab4cb43aa48dda65a21aa461cbb31b76337c461832891b717ac46d8c2f00fa23746a1814923ee0e94a3548dd8b8e238c43588a910461fdc68b48db8b8e5d4c4718d4310d60f1445488232bae345a46ac5251b35230e89b886911c523064118d14917f208c64f48998b8e152a447c88f18860bec5ea488f85d60bc45e34881a81a08f403890da90ff0234a2542a18bb60a84894804110f7110c01b809522d921860fb863c90af10ec1e2937e858b1f8c3f287a1101a0b12352c42704120c4c35248538412526241bc5d90a5a38ca1c0c3810cc7040c331483387b60e3a418c3bb03f920b69d1919f12bd198e038817c8a3310e428c80d32edd118e43488c888c3069471f445d8f16149a0d8c66308ba1724231846113ca1df40d8882d262520be34b87288fef))) (q (ReplayFast.packedGroup 6 0x1dc4b074a778e5a4e82531c099148a298c53b85c7166129de3a7886b1152208c5984a6381322baa527c6d92cb5291604c8b149487369cb2f8d9693cb21ac454892093c750448cf82b493c3172438549dd8b8e172458049d9861236c24ebc0cb19651dae3b5882293ab0c141798bdc93a71cf468849d19a4236ccb078b30936f010c92149b588222cc24d7cd511606525c6b949adaa3a2e7a4d4cbad16f22eec2848a0e92b302e4b2c8958934f0f3c9b2499f886658c24cac71f2aa1264e2159128931317acb68498585e60c2452245078d4e0274264417582ea141c4c241758a0e26220b6c17502da008a322d0b9096e12ac25c849f2182428c7cd90ad0c8a09bc335927f28e126361ea909893170824897498987760ebc525498594aa0ed4676496fa4c633e439d8cf292cf0ea45f64943885606d420492d305221bca365c31307251b0e36586c3030124ce07780e71fed24c68d194d30a7a15fa497c30505e232fa2a6c73b0a9924b6292892c8673017419c4171815e05c2496c5211b1d248667d94111ae524669d98a8491ff33646fe8cea8267146c0994641888a190247ec3a1075a33c2284c1150a1123ee3a78d5c82e302d40b8462b852218aa29fc5f701aa14fc12748eb8a7a1cca3b1c0190a7f14fc9c5462b885654d230dc305183d133e45388b1226e210430d4327815e0c9a04cc1b50bf644b404c85eb2a4a133c2c5862b1e525b1ca128601019621ac43988a910421d8c1dd97530d8a352416b8cea8ec72a146fe8a988c5710cc896862b0b8a4c346bd462b886617acbb58d0b081a255a267c0990bd644b46a885c50a42180c4349137065232fc43588a90bf654940da84cf05ae34acadb8d5c899f44b46a885c519f6208c6b943318b8e17146c841c18856169429f84af225202d409f41338a4235ea04cd12d01322e545d085210b8a165c43588a902662de479488eb175904ce4118bba8133162c1988099026655bc47d41338b160cc4a1e912d026650f41ea85fb0776549a099ca7514ba294c2908397081a070204cd43d0bee44b421581b50a6e177c79481230266026424e932b2252133c00783fb00de16fc2bf84c90c6618ac3b148458a4229b2198c58b0662160c6b2433194d644b46a885210b2e21b43d587cf10d622a44008869235650f469583a90b8a17ec1988cfb2ade23b46ae8cbf0bd2033c422965b1ae21b646b9873b0f221de43c1868f2c710cc65358d2b07520c8418781150e7e0f54acb81970ef20cc460380790d1e07fc14548fba87a44b447696c711f623f41798cea91fb5d0420982f319aa32bc2f483a103f923ee1798a4891e7146c85c48ef87ee55c447048ed8bee111489e91ef02d6093a475cdfd177523a62908596915f07dc60744df8a3e171439d86b1240a22b445788b110a220fc42085fd0b3a166c26f93f925dd239e2f485130451211629085e9036221149fa48db8736246204cc1330131006e00d90d891ab0dd44c181a505b91ed621b87b4918330ac17d8c8a917f004c003813e90bf06148254569807615a2429c29703311ea68f586508d33069439246638472267a2c7c73f0ef115661f195fa8a2b198c16d4327816a008a0d8c5e9019e1b6c28a411f9b7606c408f83270ab2163c8f383d110a5163e1938c8f060636e22acc9af191d11ce22093f6864f047c0d8847308460c9c21e940f0e0636e41838c2e864f047c0d8847311e61e2c9ca832688e71a646b5830508e62c94617892d12ce1f8c4b788a9041223a2239c1b1023e17d4498844523de277c06a815f0ab211cc9d88d6b060a1a640008b250f521b244b196590b1e264a3d4cb251312217c6c246999262047c0d89417094644b48de8699136e35aca9488a7226e24b44b345599262047c0d888bf0ab235ac1848bb10866235459087a90baa1f8c4b788a90412230246ac5db282e10ac89691bd225234544db88ec8ab3277c2fa844523de03540af88bf0416027c9d88d6b08260c246a08b210746156245fc98b17fe0c1c6b4485f8baa54744f087df0ede22cca944127861e0e74afd411f9b6e06c408f8127135a23ec212940f10a7323c17d8c2e9027204c5e383031859204e18382fb1919049e6db8127023e06c440994030846367447e88e69027049c08f81b1064e214c4098bb290a73744193481399be2c9419489a710a61f8a193c8ff19bd049e6db81b1023e44b4490812708d619842118327087a500c9df940f0d321d2c85a879390be14c2193c98d0362204c08fc11f0f260c9c46d82ff158a2d5445f8c8a864f047c3c988d511de23ac58f8baf1b3208ec2198d13294e1f8c89b881b08260c9ca2c48eb860a171c49784332ed623acb918df9161d24be5528b4117460ad44ca886a91df359c57d8d550b8e0ad443588a9265a109c4a148d591aa359c65b88ef171923561798ad519b62d9c45fc5d50e151e4e08f87931ad60bfc5aa8c8b18fa171cbb5488b907a51923c9c9310f26047c1338d6b08260c144458c2b175e360c219823b1a2636642f880cd294e1f9c89b87ad1036596c36c967b1a7e0e5c224488b9ad624c43c98267023e171c49697351242180c4c288688f27047c6b583091b6a2ec42e3976b1b35047e0d8879311aa22fc08f88db05fe0c145628c8b178e31f415a886b10e622a441091650c4e315444589b491b7359c6368afb2862) (q (ReplayFast.packedGroup 6 0x1e3238fc04f1c1a112e35494a886bf0c6c11c8860847f1cfc5d540598b160d7c02c80990846096438e8c0f047e037c9e995b1036e17dc21f8a4311de527c227423f86be096429580990a22016421186eb16aa08fc21d87bb089e112c9a992c10002160c25c84ab0b2e5b1c3a5886910d621b489b88a90f9e23843d78a4915ee01f4acb8f911f1e21c47cb444b8a2224c211fc05906be144404c82590a561bac5aa871d17a608f411f8d870b06001cb6c80f30b2e1c7cb63924110da112c1eb86490f9e4ea4085959715f52f4e02c835f0a220264375893192622d5259ac8bb056d2656b529202926312e425b805a919b18dc5e9471f8a2214acb638afb09721c7c4ca9413047e5b6403e83bd1f6a3ef43b68fba8f7317243dc462393d628849d08a1a86bf016404c835f01be17dc21f8ed9258a4a221afc58b0132233402c8b35084647f47c986eb0a3614945f2852117fe188c227843b07ea00e45ec95f7295e555403484bd225a1b247c991fd0b0612cc959835f184224c2311c42300722f6422584bd0c4530862d192808c47480ca4a931b0c92188c10d4bff85e233025f2c2f119a12f660338d872616023a59ad00d0dd62b8a466c059119a146c60f48cd80b2026437584230ac640348fe8f93119a4c2c6c3908105922cd2466d4af00ce01a425e9081214a42bc4668f1096ab18dc5aa4bd5a046039c7f74bd38d9a2d5259acbd3019a2cd25d8ca7517425d4c6984ac598723ab455e4a43887e3b64a1e83d7089d1bc637f90b286b7408c0758fb280b3026421186f1089e0fdc12c80590e3a262c1ad464382460c9a1adc58b0132108c2278511087e10ec2c1859710d221ac89b88a911c22b1202cc6f50132108c227843f01be10ec1fb83f5048e0a747c9808d010a0d6c104912f069a1b248df813300b10d6e04c8423089e10fc06f8f930d3a1bd421d835b225a540498c858306bf1d2c321851b14850d6e227843f01be04cc5b640598876111c847900d20ba016484091ad2632493c5d890b300020b341af8ca680b30b241ad87f500b12db6571900c8f8b165c3e280f896bf082431c915c935336444e18d2091c30ca45bc941117751ebe5b6941116bd14f629e87ae80ef124403b47af8ebe1eba378c5830132112c1e583c507a21bc428882590e3a14acb6389a9084617dc375957123de05acad888e109052f1e80980eb1f2d1bc604c844b08462f1c1e5829d1f2609dc13d84a709661bc428d8133225a290e6858a4316292f1ead880df27a617dcab894fd11c2487cb7146f1a01a420483990a50de2426a5d8c51b0c1d190e85a90af21024034321977a93532b143d889a8958b2b1452449b7a32a26dc15c4ae39762032c5714bb19752033c5b74baf8032002c9e9875c9747588c15e4b97acaa02625c6c93320551b0e3bf86c3181d2dce0c48f7696d701b4031828896cf10fc2fb81b723de11d404e857296cb0a4421193cb23292d86183864a96ab2d1c3d88bdc96432c7c88886ff222d2c7e37d870522252c3e0dc91cc95f7283c3d88a4894e7171c2e28a72958b165c4349137158a17ac8fb8c9d195214246564ac5958a2d92455c8ab1be914de15e865f056d070629b81c08e63260c36145b78b6e1cc42044af7adfa2b8e0668cd4958b2db45af85091405136e20c84171601031e26085c5018e45f426d4a63a3121e223d4c1150f5217fa0fcc5c9285a550204cc583013207e45318ac495ab17eca594ac59aca2c0c53b8d72954b2124a4b4a638a363572522c92f180d27664af88491cf5275e4ec89d71711276606680cf16c526b621391508b4b1694a0048ff80c65a92478c42704120f0492b9245103f109ca15476ba17203bc80b470b8bf61e420fcc58303f1186e18482f3060a2f62233d76b162907e63b5842711e2172438581f908ce0a4440f861b0d924d0415c80a104125c443eb886b0e9e0c1459f461b88ce1dac21381f90c3623c240fc5fb03f2549423388f10b921c2c208876b0f2a3b0416b89d9103e0c24bb48b82903f207c4208a448c371724385861b10d61f5c99689ac8c371724385874f11d22e5a29fc42f1709119e0fc88f10b921c2c208876b084e119c1798b652ed20c145b08b3506260f0410491d7069a1cd408591270fb21f5c428886b25de166c4af446791e2172440f88410e9e298a0fcc8f10b921dac21380990bf606dc0fc874f10d61f5cb8880a108ce0a4422294c30c36258c9ab916923aa1b0466385e300ba084429f461b91e207e428d85c90e9e21ac233876b084e17ec3ca90b90a62457c1848305265a30d2233c8f10b9207e43a782f310d622a447f41f9836e1dac213809908ce298c148844512c64d5ca6181a505c253fc36081f90c35298e1798cd488cf365c233886b115237f46d3446788ce3692522c467103a22a46fe8dc093a30c241798ce891e3291404c96bf0e9e21ac4548b311bfa2c72286c5e90982144c286476b8b062a943b5809911e2298c2e4874f10d61f5c454960f22ca358a478cd5315ee170cb0787d710d6180439f859b11e11dae04c89d10a362c5455285830b92146c1d7876b158a1f5c40e963107c657ec6ca4ac5ac1e3652552c9d1150f146c68549d18b06298c2e48a870e9e21ac4e887d72c1e22a48b28db293a3298c2e48a870e9e21ac3eb88a9013234449d089d0950f298c68585831b2e) (ReplayFast.packedGroup 6 0x30b621982410bd630b462e4d55881e326a6a5cc491a41350e1ec8b3921312bee57d8b0299cf0f6c84c8cd38afa0ec49334c49a7e2208c62e4c4790d221ac89b87d723ee33325d3c5eb0b8a180228fc51f174d235614891d52e8a14dc02e88d4975f4e344114b67ad1a21aa4d1c6b91b811ea66fc8ecf1935178e62d8a35179a1ea464341b18362178c66447f38b922c2a396c5250e5a12223d8c13506a1178e0d8804505d631e226fc3cb0511127610a92028363148424e81b109be02ac2ce8ce70d6a165c435883d24f2334a2cec5c50b39137e0d8849d008a311c62486b10b2e21ac45492050e76160c62041b19346127417580451936178c21281b10bee117c64c84df191106c62cb8869235617143d88b5903622d422f1c59710d61f5ca4b82f7158d1276022849d19d6312c40c8cd4893b178c02287f30bee268cac695b1087e2ebc21281b5008a1274a7e94bf29925ddc04d85a9027e0cdc9bf47f38b2e21ac4548869226e1fcc8fa887997764fc45ae47f38b8a1ec41758b508bc7350c4d186eb2b621bac02280c30bf6160c2f18b671d4e3b0c3f9871710f1350e022859710d61f5c65b85c50f6135067948a409487082c5214d3f9776208c5bc4d3395325d4c6a44d159a1650446d34d1391521f5c6898b3127e22b2a689cecf1baa3172683c59710d6292456d8d071baa10846514d07915233ac56d93f12822312c3fa8ca299eb28cc9f88a94943727ac50d8117142533365798ecf18cd3306349872692d70ed44b54cb796ba3b3c5554b6d81be2db2656c2eb05ee326258fccaf2ea62dba4ddca4914fa47d4507435d830e0d7213cc71904f117b61d685ec9223171448849ab8bce26ea499c93313550d9628983648c871c1c58f43478856190a0aec41702b90ce61a383388aa310ec2a84037888600da014c2730051136e20684da8a7f10cc29f4ca7808a047a64fc063295d327614884c2928311044a04c8d87961d2a59ad177052210f4ba28423166910161fd84049377170c4dd41dd8866077263ecc0f293d31b61d4877498b3111462c4577830615da246c427091926c62f789b098c310c42198b6e9857171c6154c55877610cc61ac5c7082607f2616c40f10612c262098411161130ae209883097ff10444184be5886233225ecc5c9082207f25e9c6b12d2d2e5e2f48ba8971b1044893818728b12d862e38d908b3b219c9f886b90b3a4e225aac2e914652bee7678c7495ef0bac51b49e7822633ca4dbcc990d62326a4d5c9ab19760c0c61e49ab85ee0bac63849a3808a2656b8f8961ae4232fa4a5c2ff190124e617f8c5c92670c2417982ff188d24c60788f8c86bf0a441af444b809e112cba247f591521fd2470c99500b5233620f9778910f372c857485f827a40f23fad3c513450b3621193e081331d7cb3f4045813201149df82cc8f2709b412990f08dff09b412f90e28b6f38ec1488271045e47549a483272cd207da264c29104721b0c1ba431f8cfe12fa166c2cd008a026421185b72caa13240319557063e5594443961a8993011426485b70dfe1b2429584bd0e511bfe04c8045059a595480b8b61119916de2db80df008a59b2374c85f20d50b3602284c901321b04223829d0b6e037c22b80e1202e0b3486546c18d92593a334c47d097d16de0228b968993011404c842308aa10fc06f8133202e118685c80eb13550b3612382cd01d63e6c14082772182422c37f86690fea3dc21b7cabd187237e460980a915790d962f493b8863f47fc92382b685b310ec4c141ebace203dc0778f7480b324cc4b08b8c808b026402c8291087a011476c81eb04b2135c71f804503d6026402c825909ae108c14886c9057217ec18f94031db210f416c87170e2648f4ab9836507a20a2218fc43d0522108c92686bb0d0a1b0c3c684d70d921c5c05982b9063e0d7e11b835f03e2102218fc68513ce3e4a0f5c05903d602643bd804483d7026402c871f008a500c76c843d0522108c2fd940f03d65aa490b8b651c7e1ba418f8625230a086c38782b883d7108ca079403052210f492686bb2b661a14aa180070f263e4a022c09900b210f414884230bf601143d79195057207ac8bb943d0f760f1471f962500961e3438b95e706dd07ae022809900b217ec3d7919501720a4421182b9087a45dc4768e3f0f1a1c5c1b7923d2ae607acb8b88ba83d7118428d8ea503d511864708ba886df1aec4a58f92808b026402c843d0522108c2fd871f008a45dca1e87bb078a096418596a9242e10145b288d51c7e1b1c38b871305720d9602595e68617493435d836f0dd1011604c80590e3e10f414884230bf645dc02281330f1a07ac45d94c326ae11848ea41eb8dea45dc21e82910586108c223829d07ae091c0f596a9242e101420488612d3200042648271002e1c3c38b848320ba4204026830b06ca49d2264c29123aa4d243878e3e83d70a44211924d0d761c3c13882b8808b016404c91770e3e10f414884230dd623b412c81eb127222eca7f94c32a1e4d5c8ea870f0d821c6438e8181008a005c34584be83d717dc21e91ef02d61bac06a88ed03d645dc14884230bf616dc1eb862b090638ec36081f709921dfc2df85830bc5238653e8da71a6e171cba948718522108c4db46e98dd21b9c3c646e9887a0a44211929108121ba43878c0e90c301ac8e047af8d92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f220fec8a90fae5372063c17306de148408f859710d221cc4048821018e07f41dd82ff18ce10bc3b9960a83fb031c1b78173023e14842cb830510d622a42e289b105de07f41af8879085211040da82ff179e1fb44a080d5052e510c340890687cb0a5c490435f86de17142908597018e21ac45482ff1892326a0fec0c72e3e0dba063c36f02e6047c177835f03fa0d9406343df861237021b2c5fb0ea9031e290859710e6208443588a9107a200443485e711fa031c67888591a41031e21585c5081a19d41208d4907c60f941f3832312121e1c69b8d3d0e6a1aa426080c70bbe4d2440a846d03fe14ccb40856083fb047c290859710d220242e283bb2e82179c0fe82f307be2414657435f86de05cc223811f0a42165c182886b115221a48d585c513620bbc0da85fb0bfe54ec2e2890306ca0c241af4365993a59ec06486d906ca34521afcc3706be1aa4b4b8c3892072d1c64e967b01921b641b28ba88bff0bbc215836f02e6047c2908597060a21ac42785c512063ca41798bdd0bfe3362481c36f02e6047c1798ca311e31fbc67545ff86260f04104834d2b42475a177c36f02e614842cb886b10e61f5c410951d188e0bbc579885916610bbe08f85210b2e21ac3eb951d060a2af42e288692356179c4788adb05de17fa478cc9d2cf62c540648a4e912b109c14889bd12a10bbe18982ef086222546158b30912b180443587d7084e104489381fd02160e541a68209158917fe2e284310bfe179c3008873104209045ff8aea8bff345c0d78b24894308248ea436f82e60dbc08f943b094235c42e285210bfe21ac45487d71ae626bcb308cfb07c23ca46b244a182e60dbc25047ed86260f04a9082a91cc5128629086f50bf61e4425047a986be260c36381f7034a552231ecb0f027d0d7e1488443085606d48b482b9181e02bc1af840905b6035c31e44a1a172165424f84ab097212dc2a290ad21463e6c860866b00fa4b74795436f82e60dbc08f81730a42171425087a90f761d943f6843f2266219e000881f8eb22fe23f6c5c512220f843f683cb2bae2c7c3568f2917591fb65a3975317f11ea625085e70c0221b43e7807d0cde0ef40ca87ed02962e143fb82f116dd19be0a7866e89431ea43b284a11a921fbc67847a98bce180443588a910da1f3c3d4885717d61fbc61c47a980fa0ef43f68195029634fa1b7c17306de33fc29087a9164a2b2c2f3886716611ea63b887a886df207c2e28ca70a42179c2ff886b0fae21a440484230bf61e344a48897112a26a41b78307165d207e2e28ca70a42179c2ff886d0f9e21ac3eb8869101205cc4a488f10eca26a4579814f0eb2240c1d4810b103e19bc1b7481f912e0f2c883871d103d26a6276949707ba0f7c4828d4891e3329c2e285210bce17fc43587d7129222a421183bf0fee0c4c68382f1158a23c410491d70d520d3439a810b0f063c0c598494992922cc43f78aea9293525c4d447ed832e065408581450fd924466998bba91f31d2469b48e78f76342a472c749170922366858df71b2d21de3b284a11a551ec63ac8b848e6f053c0a58b848acb159440a46e187ea3ab235bc5e711f11ab621c89da82e70114356817305fe31e2356c1b102e635421aec4110b9217ac219860103fa0d74a11466f80fa0e940ca459d91c6467c24441b1826606c2289c8e510d506c60d885f7008a05cc63c8d910b8e10742cb886b0fae22a4a1093a31616117c6c0440f945250bc4fa41b182e6011463c8d91174235eca1885c7056a10742f58bb1161621ac41688a91b025044b9f8d030e6a1ec20b9c1730362103c40c8a98881f05cc53e41b1808a28da0b9c1330b3a05cc17f8045061232620b9c6f50b3a011428981b102e61ab4207866e8d5b06c428980450b3a1bd40b98c9b082619be488894a82e7171416181730192252c2f4874f10d221ac8d588a92cb6143433782ff19362524b4b95290d6e1ab4370888d0e6e21da2cec13315aa2bec28981b1008a17dc4738ba71ae602ac2ce4ba7888a171422f937f23de0e540a2859710d621b445487cf27e206446d982fb022a30e4aa28d4a91cf111463a8c671936117c1d491ef191232042cb814511ce21b462e87cf2a8a065403e8bce95ab01145d385e915a92e9e2e2860310d61f5cb9588671d9e2cc2226c3b5082a11325c6c5e91ab92beea1e8512922317a44888cb710e610bc1d0944e95ab320458a845b1b4d191620997788a2719142898a0e91d328cc76789fa8c8b144c02285eb153228dc2f1c52110cd144e32285e3174e144a2f1c645008a1714435883d0bc62d745dc80ab0d6a517c5d445e38c8a17ec29085e30f2a2b52322c8e90c8a21ac454804510f1191629086449243110491446458bf6178c43491370bd647dc37a80450b8a158c3c890b9196e2484322909909720f047cd807d1a26307a490c873104221ac4548c2d1241178e0998afb10d244dc2f591f7008a32dc5c685e29a2730e440c8bce8bc721ac45485c510ae1eec62485e319830bec61c4cb79a92219c6334b8d8bbe171443687cf10d622a442b87bb25ca352c624810b0ca230e257dc8e9008a21ac3eb8cb710e6208443587d710d244dc0228afb0c0e2e34623c2ff15952bee623886b0fae011457d4c478a4217ac4358045188e1eec689451f8dce3302289c5970a26147a6b3c05d06bd) (ReplayFast.packedGroup 6 0x14841f049ab9e522a1439d912d0bc228dc9bb973f0216502a485c43f077e5b7ca1a47c584b62a945d389ab0d9244b428d80cf05e22af492b80a10f8a01e434e890a935717a412d8421135600346a58cac935717a412d811f1a9632b42f092e502160bac64d8c890a361cec4d54d4b9e520bac5654cad995a2b2a5d3c25b174e44b458a4ba784b610845d38b15001b1784972800d03a532b6598899116392e9e08f85e7174e369c6cb899119012e9e7948b14954b17ec3c6968f05ee2cba35cc5dd10de11e4a7985b50d72158252bd3a114ad0a6e2dd829a925f37e47e38787122a1e123dcc7591a911b060fe8d4b0d82096c2e4874f14ea2a9463646c18b920bac3a7886b195a1b0451b8a6b15321b24b9683cb05e2288a360ccad0b921d3c43687cf10d61f5c28d82eb0bd217ec6aa86c90d821e444978d7d1b66044c3dc9597174d35f621f86c910de53cc2d794fc974f028492b8c38925f329c36487d7174d1b066be892f0d82301a6bec6c9194e225c5d38d7985e230e25d3cdf9174e35d605094f29aab17243a7886b11521f5c2f48c9b083e27646fc878719120284b0a4cad8b921d3c43687cf10d622a43eb82eb195a329c17b8d549a9707f46ae8a7d1b4e352c6b4cda714fa17ec341858327c6365a6a5c4210bce1e7ca19886b10da32043e787f5077e0f2c69b866f183d2e9e3cf886b0fae06f473d8d4b174e35941e593ae9aab2a5c6b88c991b82107c6fc8fc70f0a1e1c050810b0e6a1aa41a8939f1a8e19bc61b47718a4a1dc4a1c4d4b883e17243cf886b11521e1439a87d71f8e042c43687cf2ece359461483510cde34f266fc765000232bc3ac8cde9a7f10bc4cb4c4990d61f5c4548c489a673b3c5174d15991e1d646334d138bd22c52683c2e905ea325a65bc1690a7531b612d8a9885270a4c96f41fd85e607f46514c4998221e920fec2f32e3a329c2f3842703fa2b6c6758413105a33649e081d1185b096c52441fd884e1e7c435887310420c143138ceb17ba32bc10481fc9627149428d8b1297ff146c58a4be580720de25d8c56b21592e9e64493b516392df65988c2b13fd2d8628d8c3e90171fd443542c988263552162c6c92a6507660d98149058a076416482c710152d561f692e892570fb408446558b5e47ba1fbc3f707fa0f241c4401d877e0c4c32a869f28fe19ec00e480f8eca24ac6a247fd8776092a1c9c7fd072506be2e981ae828715c40a181e087eb0fd41fe8317198d08863ac83a702aa15c440782208e9b1d348f048d586264eb208ec11d025a008a3cdc5350f3522be4f4815513e11ae608593a48a9b107c20e89ec875714d42a640ad815a2d5453340ad85ea0bb4513408981122a4c1d580ad0d721e2c9df42d988960a4421e842311aa0b644e38e3f12261b9c45746b98d7229d24ddc78b2ca91ae635c84230f165954b2983f713fe26ec54c85d30fc6107c3eb88a9038a02849e182bc949717449eb46b9892e037c5718a7d0a2e14bc80640ad87562a4c0448a75149611743c5939d08422a6451b89ff14a61ae40564a39947e56dc51c4a4b946e28561758a4891070f148f343ab952602245b08b7b14d6220c53a439f87560e7c8e743ab942a0eac52548b7ad061b12441ca990ba229f44418a0f094627fca8e87d70fbe20744598627060a459452e8a232a5e294a441d519116e1f8c89b8a531152206ca9496970d8a1cd43548395110626f25bdcac514912d961f7829729952d864888a6a963f493471f96a916c902b605695749613211c7f34afb8e92047a56ac70121752b161798a6a949f0f6c49083d893e70c2450b49d793e6298408b8a4c937b0ee451149af8afa0ecc9334985930a28ea044ca9314ea26bc54b8a99011226f49cc810b084a174451b82ed149210f4919839505fa288c42b913314ba4f5c52949bd946e116c4ff4847815602a44f6408994ea2a5c044869585ee2922044ca990d2a283c24b80888d2b0a4421e8a990d62174440289ff06c202840eb8e3f14fa1b644234089a2ee0e54148843d0d62013c21189ff083e1a54a8888ad0142200c8ca8b35056e294c0ff80890e7a4602113c419044d26c607d8004935f29ac4d4c309152d244617f8a36913b0c9c3ee44a1884e1282418c4df0b325d4a404c75911391fce0a7814b16f91e962e396968eef5c64af081788c53146c3144485890a121c3d2425b818e2d8412d44df886e1d64048425b84b6031c0b984df1b0a3644ba4886b11521fbc6fe8d031e52360226fc0c71aa236440b980c71b0a5d2443687ab09be340c12d8f291b021cec63687bb1a61137e0b980c70fde361212dc0c70fe605cc063825b16162c241ae8d850bce5d2443588730fae22a44109711246236445d08d032d2e54b46988313014220c45f282a7112a31e212dc0c70fe6096a1b5c9110fa9096e06389a9135e3544585974910da1eac3e7886b11521f5c43488091b223f1c8a0810b0e6a0d44698814f0eb20ea40ca836b0eee01e410f825b0d1e137c60949afae9221ac3eb8b0b2462340a4d4c173018e36124a4c0cf1ff9244642a9152920b0b540ea4903829e052c5bd48fd87160c640bc48598e825a523d4c443085606dc14887a88fdb0c246d14773878255e23aac3c127b907f618981fc8bff0efc988453393ae497a1b7c07d2b150d7e1ee84ec85df17ec2ca427184e2)) (q (ReplayFast.packedGroup 6 0xb2c356835d0b8e0bd459642cb8862187cba482f5154e0b2c5db42ad84b6316c4ee86ad2e922e4c550886b2ece107c3eb88a9125e2e2a056c7a7033a07f40568753055a171c68389dc855b1ab415647538ea602b2121ca67144e090c5344753855a3ca421c8e37226e21a435689cd0b8e5c1c1748c868123042c21c85e70ac61ab40a58599133a02441ca875326aa5cbc8ee47a78f4e047a3facc9b15961fd464447a78f4e21220f4c5eb2d7e180443587d72ea634ec63281e915e1261643587d714fa365c58a81e919011e9e2c1819d0f4e5b2a4becba90db62ee2462c661173e23144168b9889d7540ca19873b09d5242e5ae8aab10c62eea3b8cbb716b61dc455448c9941e5d0c555484983fa2eec022883196ba10745cb882d0b062eb2405c25b14dd015e20f85eb28c6508c300884900ad1fd620f882c8597109c209886b10e60b2c3fa40c797b20e5406347a78b8e1d6e2e18db28e73171c2e482e915911a0e6ad8d53132231a230fc5c70b922aa2303c41d283e20b22b6c25b151114ce12d8a08890b171c2e18baa88c7171c2e18d94855b0ab417a82e916b10ab65c882ed169906760018ca2821f14d40878739090a1e9c2b6875b0c3d031e213880b1191000e063853303fa000c67580c716de0f3421082ad0cc2067455f85eb0b8e1804434886b226e3ab418985850d0506765b782ad033a2dbc2e384632e92178e2c1811e88c7198421085c710d221ac89b88a92e7e1cd49db8acd2b6e2b42156c5eb055a310441683dd261a30fa156c5eb083a20b42f18cc3264e28fc56940c783fa2dbc0638ceb082617ac2198463226e181c0ef882d0b8e06cc3be80030306180461a886b072a0e8c3eb88a903e6015c484873515b610a409493dd005a32a2063c1fd000633ac5b785eb0b8e1804434886b226e1f5c45480c7159e45049d08735196a0ab421393b71061031e0168129018e32d4a6f8ca7154a32c202bc0571362070a418cca728122b344f08ca48dd34c2c66f46838bd650cc62194091875000e0018ca287c305542ab400383fa000c61683e10d0614cc4be468387c22dbc2fd8683144a01149e085948d07291c2f5841d105a290409a85c70bd61804434886b226e22a4b9f873506a228e21f0cb6f0d0614cc1f0468396de33ac4718869226e1a0c6538ae324bd1a0e67588e310d622a42f5868306260efc2e38c4b083a5cfc416873524a63362341cceb0b8e5d4c657466f829620c2299c0450f76337a1f0c5eb1215081e2e38c491191080e39d88ad105a21449f541eb882620b2063cb630bd6081a001c1fd0006080c65381eb018e096c5018a47147a278429083e11a8227ba0f5c1fd0006080c364870b0a561ca425e80df03d50ab661e8cbd276a2b3a103ccb5197a5b0441642038406031c12d96c28407080c10382ff16c1081e28d8cb2840714ac5b640038bf607f4a928933194e109c022829d0f2e0bbc76089850a8a096c26584792146081c83e82092dae052c831817b0626080c28882a300061024845842d06ee276c84c82510c6d0a8e15682ab09f1080e2cb8869226e5cc429941fd83fa080c1518ca32b0632fa151c20319461ba43418203185a292451d82a3225a2a1c43687cf10d6329c21085fb0f1a225c56d8a81195e19bc5ee4a8186260efc7568cea854728ec1518a81150f165c2928ad90f3e3372540c86b0fae2b6ca1c8c4a9477011451d8ce90ee2312a51dc421001a2b6a063ca3b018e32c251fd43119951a0e10186e9194630b467585c70bf628fc34182a32e9221ac54086c915b65cb41df8cde9503179c485cadb2866312a151c2a31216337a51fc421001a011456d8c4b286233524bec9ef144a50c451f46e9840607f465f44e78c5a5802101c6e9008a139c10181fd19f610fc211811f089e4c2c4be80010eb233c2374c203150e139c3748ed9023e179c540820315d650bc62e4a818dd2139c101899b07a20bc41758bbe922b02a40538c4e8dd3080c0fe8cfa89cf080c3748c85194e2a0468f852514a6165c43587d704b62bac2f38d2109ce5d3c2e58fc7122a37e2540cc85194e294c12d8aeb0f3e348443593e31a2214ac5404c8594a6316e896825a8dd31ba41018d1f0e5b31743968d208dd3080c3748c1598ba2baca188d0a96272ba4a198c5a8dd3080c52981fd040633ec21281b1023e10fc12d919b0bc221949728d2129fa171c2d7974910d622a4374886f0d521e1c20e8c5c8dd3495445f956c89cf348457584e71a210626374818b031240c2563cf871f7e061c7bf4a95983a4e8460a4a818bba1f5c4548fc71bf24504a4e810b01421cd435484fb14ef16d45634a33883a1cb49d18b1893f727ec51a89fd0ee22a524fdc9fb15021cec53b95030a4a28ca540ca2d10c62a024fdc9ed0e5a27ea563c5dd08f21582417c52b105d29b628d8b131b264f8c6d148e9958e325c9f18c84858b23a45384203858a07f4ac182029457179ca198d14840717ec51587951ae23574070820294575c8417889a7180d1b0653693f114550b1636081fd05891f1636d8d5c858b1f141628a6a974f171c2e18f291ac50b163e28b0304b635cc5d38d7105e2301c1628960974f171c29285970e5a21ac63a884f29be329c9e0810b075635923e2c7c5135710842fd89ff153226ac34181b1801a06c24d5cf29150a171c4d58a75154b) (q (ReplayFast.packedGroup 6 0x3140de89aa818b02442b18321000a01843b2800101ce096c5399545088a108422781b7018a03240f18a230b2e21a453e80f310e2234c38e8719110d03ce8d585e70186103c42384c10a1a382c7078564818b0c8400280910ac6111489e81e50b62070c4b894b912a203142b196a701e5078e28d8844828309cc1a740e78bf6039c082c7bb0f21039e2fd87910642001407380612a8a111479489630122158c29581052b5a5a9c32a91f8820b01842958321000a039c0a08f2912c604141bc96e2820b039c048856308f201842958321000a551422287652dde177426586f5004a25c409b91ef0b5a30842b086a90e32068439a84bf0cce46bc02d8105215e5c2c84d414181220c84002806112c6111489e81e50b5e158ca5c89711e5202f4a7c41058bce18dc300886b11521e0c1ab40e78122158c177406184b217ec030892d2965018612c80610282039c12380910ac60c8400282ef08f2151429d90a3049e00cc107907c81cf0c84002825900c2050406b80d5048e02442b18445036e078c07382ef1d8611e42a285dd126e428c019907d299e083c127800f020a456c2b084c52b9a0d241a1828909f105060738321000a096403082470122158c1778141055b250411691f305bd05061908005088a44f42d78ec303ca179c2b189712972070c4a882c5017a132c23c964b1fce428c2d095c1291a41f2030c06101cf0ab404840618836096404885630642001422281b70bf6039c06a80d705de151403091ef20c60c9429d85ad0b46428c1278025026e41042b080fb028242640c38a7b023242e48d485311056132c23841419d860c8419f8a4f06860b3c83e908b049200ca030c2590122158c20d8321000a039c17785451d86035c06a85e7088a06dc49b82c5099611e48518061058e0aa409b9041061a426419f833b06f6433c83e908b04920502186c47720fa533c01e82d39fce03c47cd42c787b25a9c4b890991f36003c134904103160c32030c1b71d86035c22289370a8a035416182c706b250fc15482d3059e0094865908b08e219c441286ef0456089403088e11b8e42b2163c3d9062a05f2162c25b058a153463642c584b629cc547860310d61f5c45482c518da1b049de888f1451039e12c80910ac60c840028445036e3b0c80b82ef03ca137c16b851507de0b1c06180e71fcd145616d82e1238a0dec98294e8858f11e48518313036e3b0c16b8445227a16bc2d185ad03ca24849488297055204dc2b082c70e8a1d0c610964b218e060425b80430cce430441a907c89bf5a9cb35441b84b20c8420d800483870ff428a4091823e160c0488321000a10849ce8321000a0244aa28091008a10840d881c30a365afc4c286011ad2344a0e1c321000a024428c8173008a137c2bc84210362070ca1e80d70b321c6434984b1097a13e494f94cf1bfd166606b8421088a06dc91988e1215e098416788bb20e515e628c852b02e5146608f8ca70122160c1908005084206c42cc89fb0af2551428c459994f614945364579860e0bec4744289896e12e414445198b2e21ac45487d70c4614642bc8599287239ec5e64599957628cc55641c38b2e21ac45487d72d7e188c0e18abc8af3309c612888f1789146654a8ab28837108422284548513035c06a8445036e0a2c20d828889bf1bac048441b859e083c49f430d943e0c0c50841c38386044c61441c3957a070c20d8bce858f1684ae64091823e024416385fb02e61e44186852b21710c3628d8a7c8123047c1638321000a05cc048858306190d968a0890916050c362fd8791287a05cc29590b9061a146c69b8d5d12b6365a186cd491b662cc469f8d72858f0c84002811f0bf605cc04888ed004a132c22287970bee47bc02296e5000215e48568673058e0b2e25b84ab097243048518f9b24024a14a3842c7a1720abe2928b2f193250c46d24091888a209ca13824f2baa1d72002c0050f760242068c5c70b9227f2056ccf514e1024604887a7033a07f450784391532171c15680ad0a8a0342156c56306c90346068829b82aa508a0f9d40902aa44dc43497490b32137a068c8c714b627c42e38056815b02b4b5f942310d622bc0aa88a914ae296a056c9cd0bce18042e38a8281231e9c002819d03fa096c2fd80ad0d5a171c2e481f30876024414d8df10f1a2cc49e080d08537170c2e485c125ca2c720f9c0ad03e63ca435685c90cde2bca0f9c6ad0b8619bc69e40ad8f7602b2068c3bf062610ec21081b525e204d414d931100ba1544157886e815b096c05681f32782187cba4886b10da1f5c3e78bbb170a034455541f385d62d72068c14f075237e40788194815b096c242974910d6213c5dd85e711922eb441683ab083a042ca6f8b5c800b06743d380ad055a07f450780d1000a2a62068d6cb0b862a12002c4130b8e1df42a281b30862179c49d9749186a5094a11873510d60e541dc82e9058e03440a887d703e61e84002830d24a627b48eb89ea855b29ac056c0ad0f4e06740fe82f3055a1ab45d389dc855b096c5c985c72e9221ac3eb88a9055a1b241658b8b27822a8420f914105eb1cd435c42cb8bce27648968aa0855b171cba4886b11521f5c12d8b4d2e7e107439a87870d520ab479486b915410ab620e85e7105a2e2a056c7a7033a07f405682ad05e6299c5028a690a32297a156c2ad18b6) (ReplayFast.packedGroup 6 0x58426c83c302ca496c11c816310ea50dc2d680d5023a06b408487f1007a4a3c1a94057888a00940b18057023d03465e18bc10c4e2ab2030c44522e6009202bc76500021d645158af2804b009419080050bf6015ca92806105ae1e447604061804a329c02681c280af0094653804d064200143fb81c2809b096c01284270642001414880610bf601343648ca7008a262c4d69169225e303c02b87911d8224841358d4280af4d5c148843d2bae1fdca8388bb06860cd43b289010b721ccc0d2404d804a109c1908005052201842fd878d277e013465380452a4a09ac7608920809b17ec190800500c200943c693bf084e0a4465385e72a4a3b044908b95009a2eea012c02502e60184b9a80d10a8a096c19080fb14e6180443588a902a20964794825b00ad03ee012806101a23ca407d40d1804a05cc030825b040d00961018223004a090c19085451e52015e0688a9914d623644ff843300ad090e1018223004a090c12cc2590b8e2a6212cc3bf062610842f5860110d622a454c8a372e7e3ab439a925313fd090e056930d14f9080e0128202840f5cd41034223804a018450785eb040f2a6451b89911509080e0308a0e824b319417d8bf6804b04942f5820318aa049410188e310d622a42e38025040e3ca463a86d51ac9081e092820311c621ac45487d7004a171c63a8b0318225272101c1250406081c794932502161d6c2f583bb0c02509443687cf01d6065a103c203024a10cc1ae85eb16f9080e0128d72826b110411b86ca824b01840128135264a042c7948125040e104c2e38bad0406088a103c061033f2d343038b8a826b01840128125026a2aac5ae8b97040d04d60308b4d1542507ca194053828a143a012c7bb033e171c12185eb0c0221ac4548053004a096409a8583023e276c1ee87870f0a1aa439a8a7710dd09662e397530bd6094669e899118cd090e3dd824300c22e145ae83a90b061d9408f817b029e1d6417d906907962d1a121c19f00c22d7420e8bad172e20b2111cbad2b3e2d72029c7bb004a067c11180530bd6171c300886b11521f5cba98af3083e52748a0822b8d520bd2029c5eb0b8e180443588a90842014c18983bf1d5a1fd4acf8b1c80a717ac2e3975300a6276469e40538bd6171c300886b11525d4c577873b00a5088e0cf85c700c2088cb9a81e90c01088e0308831033d07a643587d7155650845ae419f824a1eec6a48437026f4c346d3412580c22eea056c43714b90096030802504b629cc09b85e72e9221ac4548125048602b41808a3517a628a20a8ca07141a4fc4500413784b605cc2998a6f0ada28bc54585eb0f9104963dd802504b605cc08cc1c3151903ee12d82c502e65cd4300825b10d221ac89b87d701f6046453a9409199904660b9880b1a6627da07dca0713d23b3c5004053ad7e07a4ba9973f158100ae8fd93dc804b096401585831e520184190800512ea0094029822d08821dcc1568077a42e5ad2029c11f2e6a070c1358b950ee2013629f8c2a804b0184265802b04b2160c08f847921460c8400289751666009413583592e6a3b047618545058617ec2fc8053208204942ae8553219e131c326802308de013411b882521161bbc11582230ce201dc8654053806a11c4412882b0dde46a4029811902a218a453e405386b2052c83180fb21320dfc0cf837b00023e6c8458053110903ee128818b202e564c7cd40258a8a0c84012819b026e11c48319041105603ec0a587a284d705ec5ed81c280ef4c148c18219061a4d440f2402b85de0c840028077088200ac11689410af61dca015c31500c20c84002807708820bbc2b184cb166609ac06485fb0f2a018476096a92b263e6c1579099005642e4366825304be422c83e91e311750abe13482ca84d717ec3ca82ef0ac6132c80b802b01de42e2128c25104d209ac7cd84bd21810946366846080ef17ec03083150f2a094403b833f21160cec12382ef0ac6132c190800505860abc21485e1264a074c1a0923d00c601bc14390ad096e23cc327433f8bf60c543ca806105de158c2658321000a08bc157923d1bdd0cee2fd8061062a1e54128807705de158c26582af2d52485c36b802300c62dac7cd84b7064b03dc85c4077848e17ec18a879505de158c7608ec309960c840029017055e10a42f0932503a61b5c16a822f010a12448458077215a15cc90e84e1217109462fd83150f2a01846a183d92132094406482cb04d209747cd88ff20f90b2e31b9425180d09462fd83150f2a0f64177856309960c840029017055e509c99286d705aa1244856825126a259aa128d09921160b7c1288ee9230a45ec4a242af855e42e4015c49f096e12ac25c90ad2182428c7cd866b00560b2a18ac321000a10f4210825908a90c366e28de4859f0c4c490805d069d0b1e35888d0858b17242e289f48513327cae7427384d209b4848420f85fe2f2a0f2c6ff0dc9078e01e96c883131e4cabf418783122b1a082c07123c9031604796a52a7d02460c38b7280c3018404885e70ac606dc1908005018a0bbc7618f29020a096c0e182d703c6030c584840e8387158c3b29249000104160828cb708f2177422280e70e8614e4b778561026e1fc412782a9070e4ad2082c5630eca5bbc07340f3a082062c7cd40e78a56147c0d0882f0d31031606285fb0209031638580e704b6)))) (q (q (ReplayFast.packedGroup 6 0x11ac6d98251073a13ca0f9c425000608546d981f31c3d081e0f480b11759080e0f48003040650c46ca96031a09080eb5f8ae11636268458641f39a22080461441e98b1603b4058811f03d207cc20e81f58bce20b20f9cbbb139a21a489b940908d635220f4c11f03e6056c2f381e883e7047c2f39433166107ae4be8b6e83d3000c4c88b1283a31cf439f8db2838715c4678419383e633c2097c5e712ad04963598d9081db164400180b101da279409297070e9e04ba092cb93056a2e22076c59105fe064c05880ed0bd6049440d91372a32257c63d41258bd6267c001812481db2d4c2e180ec83270bfc058886910e620845ae91370866546417f80032c6231420adc7f9139904964af8c5282372c0c6ae943118e903ee0588b5c81a3000c62e40b18b2202c200fc01f166102c606880b119120bac66c40d1816203440288db31912365c40c8d8080a358b4028815b128e057a028c4450fe247bc08d80510b5a24aa058c12501623b6434689608163049405880d1023e179c07d819303f906b62f38d911a92148402988a127e9064e09981ad0452058e1758c9a81f7179c09980fb045235cc64d8425281e330207dc00318ba342c68186191a4102c62e180d10006178409280b10ac63b640b1943d03262e3463a8d5d07d634ac39f84150a3644a4187839d0bfa042c5b340b1824a03442f085c30006047c35b8535016207f407d92e50216235c6d389230a365d52092c447000617ec3a58791024a067c3a090ce816302c467d80fb9ae603ec6ae41ad99aa03ec675419f85fe326a092c0031271014e39f805281a304940688151991250c46cb4125963a03460688151000604943eb886b139a170c08f8ed911f5064e67d8ed91a2d054606885c3000604943eb886b0e9e252a092d60f1cb63172068c0031a26034208ec3c70c2504163ac8af281f7146c11440d195d62cc45ff822880a70e743ba402d9b5236cc69e801f873a2022001c0d1005a03ec190801f03fa014c30f80d10f4e000cba4886b0fae22a4174810517262a84b7b841d09125274b9f8b8704562e42082c321003e07f40298aab064200941e68421003e1e9c0fe80530c3e5d2443591730dc22eea07dc05301f500b6016802480a70094068802d023a014c190801f00061ce44ee4053864200940688661003e1e9c2b1811d0b8e17249b5805281a30c8400f87a70bce07f409280d116920412068c321003e07f401287a70bce03440928151264e1214300886b115221e4462415195462a744c88aa8824b009408e950d2d7d0476190801f2d96000a082c151172503ee190801f03fa2d72068c5c9037a0c8400f87a703fa000c06881e90f3d03462e496ca80a72bc40f98b2280670174988401f81a2007c0298025020a04a42148033079e064c5c2801f020a014c07d80330852009409483cf032610bc17f8b5b16a62d2cb6a40fb80a6007c0129403033e2e4a029c0fb0066551402982ff2e0d014e0298433004a041401983cf0252508c0a2808d0359014e0199545023a047c2f5860110d244dc42a9409004a0f3c69580531ac9047607d82ff0066009408e81052a1a55142f5860110d221ac89b88a90249069e4db8c7883270c4ca69894081f717ac07d8c751912326c164882c82cb0c4c731411d88820472097c5eb0d05041609781050bd650cc656411d845a07d2082c193025d014e189894100a6398a076c74f16a100ce01980d18b220092019c0ed0066009408280d102ca03ec0d3811d1809069e08285eb0b8e180443588a910d244dc012803301a20594076812482cb04a4214831307865612068c0ed020a17ac068816501f710f401283cd084217ec07d845282cb2c04a198c7281a304142f596bf0c0221ac45480ed006605940688025079a10840e181a72b09070e1fe83592d7e10dca3180c9087a551a068c025079a10842f596bf0c0221ac454819328665cfc39a81c306260d441a7805d01a1070e39d8aee832717ac3fa416582ca50ccb9f873b15f1059663593a1158505465c589911699041600f802528062cca076c1051e5203b42f5830505fe2f340f58bc4825f007c5558bbb09d62d72082c0ed13c20c1417f8aac81db111c00f8b32806700cc2c580248067009401983cd07860e5400f811f0bce04147948b3301da27743008869226e502457640ed8bce03b421981dd186a2f640aa8af0825b146c0668988823b04742f5860110d221ac89b88a9060a0496341930d2b6e0f7469193a31a51041608f8b33020a0476b83861108c504162f38b330c0221a44359137115250240828d231a521b5462f4105886630d409240fbabae1e42068c31302ca00f408e406180d6572202bd0fd0ad6441a02ac5eb172d00ce00f95d7006600942fd87911f36426459c8055035a051402b825704de422c08290c080af18dca11843717f101562f58025025e04b409496bf0c0221ac43988a910420154137826321824cfc83e4055ad7a0bfc0684033abae00ca01ec1bb07c900ce01285910bf61e447cd802511aa007cb5f85fb0f22426459982690bd6180443588a9157a30e49d08c28803f01842228321004a00f42149327280a074409491450b46007c89e81450ed249c4021970302c61adc08f96c70bf61e447cd9041214641f4a8d8601213221a413181930066215402a8954807b111401280570626) (ReplayFast.packedGroup 6 0x2cc458183e5188d015609b8055070e1e6c3f78db280ab04dc02a8ca7023602c42f487df116605546d3850902a1055648c8a98826f00b458e8b310a12056c1c389fe8237329c1c385c90c0221ac3eb94452c1e50cc516405592ba015207dc02d023502c6653802d2d7e0cfa02ac79b15090136002877b01a100b60168229000a04dc1338055009a317405882ff19f502c602a80fb005a08a40028137009a342c2f4826718ba348415a841d10da20b43e780b11a2104de02a802d009a08a468f912d0e5903ee02a802d009a2de4002802d01f6015402681370452099c49c413780aa00b40268cfb026e178c02a802d009a34842e3975319e217ac300886d0f9e052c1b7885717d504de0168055009a2de407d85eb000a00b4114826700aa01346888c5d1322348207dc0fb00aa00b4026822916f2347c2ce912d18b903ee02a802d009a348202ac13706ba03ec0168229000a099c0cf8054826f03ec0168229000a0154133819f0a1204be17f8c8881f703ec022805502470c2409140fb823e00b402a80fb1b820cac091c2ff193103ee184805481db0c2461b40b1884a1784972899b10ca048c08583952afa1fc202ac02d030602c407687ef129e03ec2e380550a9503b605889e31ab902c60588d73026e04bc6a480ed177603ec57d412f800a00b4114826719360bec42b8c38816302c46b940ed805a50a448640b1884a00142fd80ec805b00b40128a99083622c442082b514f9014e1e29368806759ec8c3812d1c7e08dc11c800923aa14dc492402d805a0014068809f006644b45d04033805a0e1c2f3800501a2027c14885c50a42180c435886d11521eac0198b9517761e94354805316f2262c1828b4680a709e41c3403381a2027ca01866108d62de45d68053170900b62028331000a03441488387005a00cc09780b102c605542ab8521060a340c4d38c1282c735246788413099e1e1c354830513162fe2058c0b1005904bebb581332da60c140648c9d183d04a61488441130606940964033805a10cc1c385e700660a6c6a48d310c8a351a019c02d000a034421581b5016204bc09482d7078600ca097c3091a3d02c6219812f070d00b6058802d08d63572016c387000a058ca018661005a064a0b1cd511a5614841f0402d81a201141c3802d02b606b2096c2910882260c8c382391ace07dc15c40b183660e1c096851b019a1d3c1f384372dfa21a405884c11aa211ac69840b1a356179c40a8567102d00160b181b1000a03ec08f80b111e207f20d8c1b102c7058c058800503fa2b6c45c8cd4836307cc0b18229016200140fe8cbf19aa10341d6851b0b2e21ac4398801104209041f18995127a5a6ca6f416382c60e1c0588a4882c702c42b18163149202c406884230dd1058e0f98163036202c452480d101622b6c00281fd0b9233543a7886b0fae270c66489cf0142230a0f9c0b119d20c2465f416382c606c605881b1081e29220d8c0b10829058e058800503fa33643cd8ada81f73b640d840b1800a07f405881630a1203ec3f78ca7023e160c0a88b1c81f700140fe8163016208a407d81f30bc600140fe87ef02c507ce00281fd02c602c428482f31ac903ee00680fa82c702c400281fd02c62cc40b9c95d194e05ca0cec3c51579058e114912d02c505ce0f98c9a826f146c6d340b182e604dc05889ff000a07f4b2f8a85058a160c5464173800a07f409b83e501a104de54c82f301a200146b98dd11af102c6058840f026e44b457b40b1800a07f40588137080a2a140ad8a8d036229ac174912d146d04de058800503fa05cc07d40b18162103c54c40b1800a04dc89680b1153104de00281fd02e65b1c08f82ad02e6047c00281fd1ae636cc54c846b03590016002813716dd001609b8329048600140ce8aab0527283c5bc850912ba2eb42c18bb2848706741948137155604dc0688ca70b8e1fbcba4824316f20a4c4354329826e0ca40028a0f16f22eec2848bad06bb1fbc2f1432981a20114653813705e62e5423588e4833b2eec09bc137033a0d746754137865244dc434843911c604da20dca992822294a20ac19d19d6056c66c41579a025474574410f8bd214d4087848702ae15ba195c5c70bce103411483ad2e92537c05d8c3510d6042c1f1880111520cac3c381ff2325103e8de80d0880b44b4068417382e6011406843e58fde329a1e7c29108464654ba2873087570a4458f4387994e034213cc5c704f10d7628988e286af0f5c22b434fab6e54646954349820a2c9219fd4212c1e322219dc06502f10c561f6973a85eb275c16589e685df1d6469542cb8222045457c42c98efa1d0442e42c58fde2a62097c40d025d0ab620682ac855f35cc6b888cd1aa10ab6218812e84f3179c234424396f209e42f3824285270f349d74279972a2eec5bc8c61018d09be1da858e84d71104a0c401d88420072134c5cd0755098e2e693d884b7173caaf41b1884a06c212cc5cd10b1095e3868278801b10940064251833a3282026c18300990016190800484870c843d3422b81660a4a114c18304b5088e21585b6840f06e43b141cb87e6072a101c3f3080907cea188da681f71fbc08f40d18b220342076c78d273903460768c8901da03ec2f580d112be21ac45493b3193507a6290942c81f703ec076c00301da07a410182071a2217ac3a581f307a2)) (q (ReplayFast.packedGroup 6 0x17c0a681a508820c6c0ab801100320354116809924b651e40bc415780be0aec105967b029a069418d8c9d045a061c0ab925a830f017c15d967b04f65b8c38b82d282ef410483181851f35055e1549166829b1b1cb43405f993a02540a681b50856017c15380ff0251017e0a6862b193a02540ab82a900bd055e11684410ee6000c0a6885702ae047c0d48089021e128c0bb81870dee07061848bb8830f32740648d731ae22e546a896610fc2497a0bbccfb1a4226645bc4157888208b40a6862b193a02540b68773085606a4b3d81c12c8a50f43c7815702ee5a2c9a44177800605343158c9d012a05b42158291036a017491e806f16d60dcc2bf85f31121055e001814d08565914220822d0c56327404a816d0ee606a40448291036a59ec1348c0f0572102413f827d0632061c09f8581112105360018c9d2cf60a942118427056208b41568287050605dc0a683c901120e54347840b01420abc0ab83092c56347a0abc247053a055c3ed87d90fae20fc3d5881d08920f8c1848d8d1a3a174c13791490fda130428b901d09b90abe157830916590abe157873d06122c1c2e8938d2a510abe1848ae6829b1a3c36c82af16022bfc57a8add0ba21ac4291814d10450abe087924300820f243c7858d05ea25bc3a59056855b0254b034177854a0ac464e8095045a581c0bb4157ac8e055a152cc9d012a0a4415282a70572010c05f42a78d521b1c0278128854b59ec64e822d052202545a796652486581c241820b05374534329828685270a44b1a916884f317bc0a5898713021dbc4ce42698ca64532127c77f0f020602121c65928ed09064988fd8847f1b24b2c423b8006203a115c8bd054a0a9c7f442298bb64dda0fec06f25ed07e60018b2a83eb07d45b8873b16ed07d639e823e83e71e440018d190e96433a0aac155004907a600194d683c3000c3f441c5800631ba0e1c35b01de03dc7b741b18362309c39e8be283631cec39f8be8835b42d407b8f96835301140c9c58b023d05ce3868ba282c701142c4811e82bf174430e404580060114a0b823a82b71d9400040458b2602940018563008a203a04fc003186501460018bb4808b11ac022810f013e099c028802501f60bfc0018b57075e1b1440d91372a3231fa04fc0fb0e7a009404f815585fe05460018c94813f000c022802501f6106404f93fd075e05442e88d8a82a3458c3c240c78ba21f8c3f388a90f5a1e24b1d965a808b011406394171946031c02281510cc2125ca0b846b16f251343f2885b038634420a8c0c7008a0bcca0b8cfa826f37f4099d20b04d104ae05180a58006346a051c0030475011602280a3018e0294099812b19b1028e17980a5018e125c022813302563592022c0a5018e011405181338bb617d48a189b92251031e00180c719c9046e0018d44818f0bcc063410f8006224207dc0031b7d03460d984190efa0c3c1f481e0814b02946308045075e0bccb6a8cd9237a5c7a052c0d1018e02949cc81a923cd03465ca8995237a359402280c70b9a14d42ed842b2252042c89685ef0366354416484c11ab9031e0128003018d032e00180cd0196333a063c56308d6203a058c0032bd502960588093014a01149cc810b0cc2015466c40b181260294022866105ee36c40519398814b024c0228933237a35942ed842b2252028e08580548127000c46f40558a6a235a026c00319c9011600185931b7d00c60018da0805b000c19e4025800635b200fc0031aad00161488427112a00c415b4003805a007c02a8005000601144b18291004a11140db842729864d5c0d282e129fe5bc435483870bce04cc301886b115202c43d289b50099011600f8025070e179c00180d10146029406380d1003e000c0128005014a171c148804500aa111404983870bce109c09b8d46818f10bc06340a5814600b41848b2e814703442e3801f000600940028291008a01542228093070e179ca018427005a2c0c6b8898f1a560abc29285cb0c061aa435786ab10d221ac4d688550fae22a47e38df906ca028405280a3057e0174a83824f0456057c3208d5d0b5e043cb258d6481a30f7c058c01f0006009400294030522011402a8445012621dc1c34093884e50fc0b083c309b2374cabc4055803e00941c380050006109c02a80fb00aa171c00f8025000a500c0168aab08ce2c0a02ac055003e00940029403177627846b94055805a2cc200fc055003e00b460a405580aa046c058802d0126007c5758cfb14a6172420882291a1617a428d94310e9e07e462e886b1a221b243eb8d75038902c605880d100aa046e00f811b1a4102c602a85c90126034400f8cfb0822342c3a7886b0fae5c44a8e80a11a061b2469080b129e63442058c1f5070d024e0588093003e00b45758d1f10c6046c62e4137a65a1494b9440b1803e347c1848cfa8127007c6904055805a007c575404d805a36440f48092803f013402a801f0b920e1c3cf886b0fae273c050841701a200b400285fb0162046c8ca80930f5e4efa058c01f070e1e7c43988210fde35cc33a8d48803f0e1c016801f15e5013602680558162015208dc005194e108c07dc8dd0f3d02c6058811b194e58acb018a36816305cc54c4055805a2cc40168d131131013602680b100aa046c653811f01f650f44f082931775046e4ae82c480ab164402a40b1805a) (q (ReplayFast.packedGroup 6 0x1cdc92445c5843a0a122e1c14b029e2dfa274c4e90fe634b22dbc7b1176516b639f8b1a8aa7154c09e45a98c4a5e422d3c73d0e7e36ba2d0c37d20e105b6340859d050a00bc10e816d25511676389878c876716741da83b3078516761c383bd08c5166e49382531239006e68f8b4504022d6200ac01b049200522ccd69107c1165e07d878b1b81116e19e836505d2116c169439388820e4a17ac1150ca1029e05580a706550b2e17a82cb15b90ffe68f811107fd163e07b90368aff0e841d684e088630094218804c8afb094417984528af311ac17982be88c3044c23045738efa03ea2a4c3c10a9113ee35384fa8997132c6b8456f87b615ba2b8c3bb12cd15be66986348adb1b2c419435586aa0c4c1ec4567873e0e645264187827a061a2b2c7650002152e40f8c2e89a743ec88184d31fe113a63f981491735132e3e28cbe892f169c973445f876a5aea201c1130ff90ffe68f811516310fe61778d6a87e336744468da686af1b741ab43d1887e108c22781b711a6290a1e6c41107fd092e1d68115049505961e0816484df17cc3c585d90fd506ee39e873b18a5069e2ea8a62831740d47c695f72c11049631095bc813718d47c0818b205d020e0d380830d6a0492041c9a31b1d009e0138e0c809f052c0a78b82804f020c04d8dc3037206d40dd80232e4e013c354840307e20ae41048139169e01b4031806f004d07c62968728804f013c354840307e20ae4123917704fa009c2749716804f132c72c8dd71d223a6c7508dab1d52009c33b970a82e339646eb81851ced026e1f8843d089e013c354808308060fc41e8844b2e8a0ae464f95f103e201ac03681710fee013c354809b09d212c413787290f16016c1e6426f9b56016c61b409b809e1aa42de85ab09ea12dc027809b0d5216f42d584f50a520f320b8d7450172013c354840307e20ae40dc81b50b720b0cb12804b043604e40b889730c7e09bc2bb8a1a84df013c72e8e6904de373a1e8c1bb036e036c0da97271c190f360db83c306ba0fe41ad41719d8a05c400381f0869b52440f8833682872fbc605814316790cde20183f1009e1aa4a52408387e210f422783d1079a06e40dd80830192370c011806d02e20f441e383cd072a06dc2c5859300a2152c08f41719d8a587c04dd4931be609546ef4097880201741a6400d892e0cdc212843f012e17dc8f7817103a616a40e68ed9001a022422f95710dd650f408d80fb0912236c05291330136558c04f807d166a22047d2804c866f025c24b800d05ab09a40a88031103203ea04dc1b505aa026c19b4561807600e4bbb40978ac2047c0228497084a025c86d856503f707ec2ca4565892e215c23fc04d05530bc404f4097823e011421f8425036a05bc23f958d0b4616c48cc92e500820aa404b840906e2113a23fc11f008a05bc24b847f0b29158624b823a87ef108ca8f42a5858a0a941cd8292875f44dc2cd81de8637009405183af01490206220822d02c238bc9b483f7063603549fb8081034915761dd80248aaf195c32e87288a9b190c59087010e12446a2a5c38727aa0d6a157c3ed2ac1007e15791f5003d14fe13b93508a77060c0de96568007000c58b40898006022229cc003118114de0018a0a8a67000c68c453180065a4a292c0032ca1148600194c08a37000ca5a45198006560228ac0031461144e0018c448a1f000c5b4450d8006338a284c0031b11141e0018b2889e7000c6bb44eb800632aa270c00319dd137e0018d2e89b3000c69244cf800629fa25dc0031a7112ae0018d5e893f000c66b4489800636b2243c003191512160018db68907000c5ce447780062dd2238c003171d11be0018a6488d7000c6a644698006315a233c00319f9118e0018a5088c3000c6864453800633da21cc00314b1106e0018a92882b000c4fc440f80062a42202c00318c50fa60018c9287cf000c5ab43e5800631fa1f0c00318ed0f7e0018c828787000c50e438780062f9a1b9c00317ad0d960018bc886bb000c5a1435b80062fca19fc00318010cf60018c308663000c57e432b80062c12194c00315c90c960018c2285d3000c55b42d380063032164c00316210b160018d348583000c60c42bf8006331215ac00315ad0ace0018cda8563000c66742af800632e2152c00314f10a6e0018ba48527000c684427f800636f2134c0031b15097e5558b252e6227fa0c3c3db0afa15dc81a416780e6019425f414d8c2a12fa04cc26104be37d202fc14d10fe3274b3d8187045a017c04c8167052609a45aa85310b0e47ca134c27f04d201da13fc0d5055109a62c38530829b59ec0c3822d00be02640b382930856108c1f6829122ba110413484bb057609f492d838b0f1e0532137c7050581082e1928f9a82cf082c0458166830f017cb3d8099030e0a4a0a6c14d000602243a880f381e642620c3c4230f1e26920b3c29b0575055e06a8036829b46140b392c88133110402f9745052259ec0a681a513060264159870d0e221c3c116907d21823f9c845888921710266220805f2e8a0a44b3d814d034a260c2118e3b049e0c6c4a1915d193a08b415d820b02ae004400c80d50d3a02641e4827b0272000c0448507030e5ab43af92bb04de1ca425f87910b1a4db2137c71702ed061e18d8b55030e05e43a588ea830f0c6c5aa923f269a05e204ccc9d2cf6) (ReplayFast.packedGroup 6 0x207c18282ee8743064c07b83a71f190e7e84780f71f1907b622295b903d90e661cf83a1073e0e645f6839b17c10e661cc83a4893f127c1848305168914e631b8f84897701e47c944ab874e070a20ac5290a5e047411d84ab060a0c1c20a8b9115fe349c6c784372b6e4a4c3f1840b107a45a435485fc8957301c1848d8f17ea2ae45a28c1b085e1a8a076c0ed180d10162558309060a1012255c415019a127e3388b90882b2fec1838d58880b306c0668b4487bf047c66f82f7041d0da618385a684a3028c026825105d62b2c23484050e7a0c3cafa42b395960bec17441938b26162c02281f90b26028c05285930b22162c0228193023e02041ef82b306120c1413f879b064a2eb4a3c836909750f7e051857d05660bcc15a879b093d0ace198879b0955064e2c580450b22164c2a381930566028c02682eb07bd064e0c9858b008a164c05185470b2210541efc3df0a722b2a20ac2fb0b1601142c980a30b22151c30d812728f20cf490784148c3709fc08f830307be2b2c05185398f3611a21f6c0a5078f1cf407d4045808a047a1cec297052202f2197c72f0ec1097690c90b48103164c040423b8c36194a040c081047601341798547004908ee040815105d60132040c1d70102164c13f8303021e151c76c95830bc20cbc08f8469281e0fb471783e9080a1d6439e839d27fd083e3ac8d46823b04740b0c305060e0bec638411d823a0c0c1848bc2823b083c60140818b261a34051823b02c202042c883c703e6151c006811d0a7214cc3a585a9082a425410b825d20f107ce05181f2878f164411d80a3078e07ca33acf810ad63e4211dc68d047519ce1818307179d19c61838b3a88cf33cc1828be287470e8c184830518490e8e6b0830717f9037606f80dd00d65d8a0f3c4df01460e8c217841308ce1cf4224963303ce207419585c1100210ac9dd8b268cdf171c000466d822604ca20ec41d04020ec408a8741100e09622abc557230519ae3a5903c8ccf05ec0cd9259137d197691094f3027904ce09993a288e34d4c9c88d87097d007e00f84708caf1d9466f800105e60fe232ac0a9019a145c07c87bd0f7e44dc3eb835f86be529a329c6530c4e0bdc5e846538c4e300a328c025060a027a327c54702a10f4e05183d28667472c199464d801a0142068c43701a10f3e21e83ce886b0a445b242cb8596275a163c5d1058d055e0ab89de848719fc121409787e6025a0ecc43503b11276123849c8acf060c67343b78882359a08ec44102390eb6127891a87430edc1d683a117bd0e7e1cf8567142d15fe2ed91430076226a1cbc57f072d191689680888c870a44211843d08111906044912d146e19041818a968c8302248968a3708ba285231fc303146d18de0778f6888d711ac17f83e08137245404d46298b8e3e0a313c305060e0bc465d406580ca553c8c681788a9f0e9c16b8cd2889b153c226462388760f5a30cc61916050c7e345831e8c3f07ac0a587d28c3b55e41d34619822635922a7c7090de1135626a90f88a13401c077908e889b2b548574333a35e4aec16d432f86060c1c1b241c7838e04ac20b8111037a029c0df87df11661f64401844d22ca0fa20e3c1c7025606f405380c3076a3f620e3c12b02220f141b282d3038e0cf2188c45b05f60fa20acc6f5087604acb29962b0b2d01ee095811106225d1c3ec87cf00f605640cb43118baa174c2844159876a04aa03dc2cd00fa01ec0eb829d06b204ac20b81110146060c1d982d30ba602a44e187db0fb220fc40188510c320cbc199831102b2407426e82c082b3105c08889230a9e56940ac8e428c331cf419e42a785221b1c15380d5198d184e0b684c28597060c16546118222044c62946078e76274a240c557090115c69188111270d0ee67f980f5220d0e9e2b883bd07720e9c52a45718ae25b9a21ccbd501de03d47e5439788720e5c23143c980e64bda040c3c9010113462698fed09a23fba301c42912091806100833c86d70dacaa045ff8a06429a2fec0a92c8517ee36481f08bf30f0435245f7a0ae41643b69052813733fc56f40918c6a024404d4461829605245f843a5874a33b220ac38705d225941924003827a000c044903506530ca41db83b108a50ca619f83ad070d000e001841508c6045c2674003800611841944585ae3203922a3c1a92e9a049a1b9c01706e5049e09384858f221214051823b0b0a07ca242c31b01462632093c12703f21214095841b091358ac07d44859db208ea093c1f900a2046c05180a5024e12241b4858309090b0e21085fe844b0d6437a82c3048e1a741168fdf1fae19b411286ef10fa151c9508fd51dc63f6a2d3c5a71a3d143628683e905ce0cf22f5c2e905e20ad22f4c40d08a61044194440d881a105c19845e78a561ca2275c025019f0bcc02640cb8196143c067829a890f0f9c175850e85670acc175848684a309441758405073a11a2128c4eb073a094226cc45305fe11a20f4c4d905fe10120e2c1e90389029e67f80a707c105768bc815c8bc30f9c0068aca8157029c055800d090517763f187e5101a0d9c9c987a08b9710dc0d98811051a58da2bdc3fd2b7d05b60b683ed27c105b611683c50882172c1c5806b22ee1eec22b93e107de0b740b6801901aa15ec0bc45cb878a398a2e4c443287e47bc0b488ee89bb130428b84dc8b8f))))) (q (q (q (ReplayFast.packedGroup 6 0x28c063871f032602ac2758033038a11cca0e83ef052e10d4b5480db0ed2177c45f81cc806711042158291006502ae29780c70006064c04084eb287a11cca0e83ef03f5000e29780ab05e6013429780ab088e03ec295800303ce11aa001c0ab03d214bc22380030d3a03ec20980a303260e5c15280c70a561c7c2e8815f09b20a4c21582910c56087c38e960b070a303c8b4881b103a1cd405080af226e20f426e951908da11dc22294db18b21024083863b0a65087e20987210d5251720afc52f0146064c055839703d2057c07d41e98a5e02ac22380a303260e5c15280fb0a56022426f81e904c61744215821f269207fc39e84130f0a22b4459880310420cb41f18448843f098c07d86a90a4a1a42055c52f023614bc05180ab01490766006843d05360eaa055c331054a0b2400681bd0a5e03ec3be80c70a56064c044851108320c3c1cd8273043e076421e82b10906178426080ab27e50ac60d981492b6e10dc2ee41d98efa064c04484872b6e07643f182bf1116144a10fc52f0a56031c07d82a5037a0b24006833104e6087c295852f032602241cd830f01f6106429782a5001a031c14d80fb0a561df40c98089009a0764028429b884a003421e8017052238fc11191950e3a57f210fc19301120e6c187841901461df416581492b6e10dc0ec87e30fca200441e880d2cfa0bd41b3821f04920dcc1b242738a5614bc0c9808907360c3c07d841906620a94164800d01461df4279829b04e60ac42e8843d0b965642198c3310a5e04aa198c52f078d0b2e19882cb087a0eaa165c35d05f61782164c52f00490a96297812684e71df41628293054a0c3c20c81d8818f09cc38b87150a5614bc16482cb08fe0144b0e80a3018e0292198c50f05e20d72165c2730e2e14bc29382ca86570e1c17d8468818f09a407d873d1c2614c401880cd018e529a165c457277e054417d809f078a049a164c2730e2e1c44295852f06620034093800d03ae064c38f82cb02560cfc1ad82c9065620642f0435bac56022219fc00d0a0e064c0448df107da071a198c273001a1c5c295852f0326022409383310256030c05382b5076a3fd4b1583c50a190cc6211815919c217aa15ac00d03ae0ad417585e085eb0bec160946505a50b2e2118c0f12520a44438891284e714ac297827309d6194402f815484e714bc08d852f0a5609cc0c98089014a0e6c1ea952684e714bc051426381461382075c0eb01de3f0a12cc441052255ca0c5c18b05fe0c145e7418b980e0bec63a40818122062c198833f04e60c1417d808118e6098c626943d023e0bd4aa5825884c7254c9f18aca810309cc1828331031615140f68091010206dc25183a106b6098c58082d7027a2b7416587410a8a19aa1d0c33f04e601f4182818b03da06dc04883a30742303c16b8cf90762105c4d943a187460cc40f684a304e60c140db8091074a098c6ad82d70742136c67c43a5874609cc18383051add0e8e0c593e3067f0cc40c581ed010202242c8833f142e0bfc50884a312c627ac510965f14250cfe19881ed01021644044852d01220c1417d8a270d92258c4ac81568663020419883c3060a11ba198c0a3038a062c2a281ed010202441948331067e0c2413f87a905d20f6c29d433181460c1403e810f08a61ea420689b30661062e0f68081012209cc18283a3038a028c237810f0f520ca4229807d066204441ed818a874709cc18281ed012202040db83a507a6128c2c683a314c22be413185d505ae57e4233426388860fcc3bf826287a709cc17d83050b1a31aa1d2c273060a35ca1d0c6a90d92353c27682a7a71e17f2139cc390102288c603808104e6028c2ae83db2a4d09ce17f830903da024461b8443036e2f3c14884a3157a58ac5f582d7084e530c131c2a7181d07b64ea8a44817f109c9ab812881230e84001852f047604741488091017e17d40f640bf83260f641d08003032614bc0488405074e401a048c19307b20e84001852f047604740c98529012202fc1d2844501ae0354002924304c61f3205fc0910742000c297823b023a0a440c985290112128ca9e92172b32127cac980bf096e161c82d8f8d04e6118205fc193074d02461d080030a5e08ec08e8291032602fcb5492172b32564c1d2842b279a0c9c294808901220ee62c688be874b0e8420a8002817f064c1cc83a1000614bc08e823b0946111406a80be86b72ac41838afe817f17d429491ef017e098e2c38970817f564c05f824080070f4c1d281930a42146c00195931f1a098c036806b01ae41fc82d825307860d6c0a4835c84c70e940c985210146000cac98241012a3e340e283a10772022405f807d068e0d6c1c38325022a098c07d43b98a56043a001c0a3074a07140c9852107420ee400184b90481000e2908c9f0172010404480030c6a160c4b843b9800e10ac05a956304810e961e981930a420e8480380eb09723e321d0c193074214841d283d30a110e961d083d303260e9464f8592874b064c1d0852107a659ba1d0c1930742161c1d294af07710e960c983d90742018c2c3811f03260e9c1d243a18b0e064c1ec83a08b23186c182830714cd0e861d0811f03260e9c2c8461b93e6287a2c9c3a70742423a1d2c765074a409c07791068b231d941d291068773064c1d383d9023e1d941d283b8882b14a44e38414874b) (ReplayFast.packedGroup 6 0x2c4001906c82370ed41d484e0813b03640518583013a036403c85330e962f1a04ec0d9001a032404e80a30b06162c1d9811b01b2028c1d9807d081e118c26785cd04da077a08dc3c306ba0e1c19e8325022a54549d988d707c60ebc453409d83260364051809d084a00340da811b0112160c299874b1d6e05440e6903d030a417c93795d310c2190c3b4415181b2028c0068c91117e036a08dc42510ca036405192ff001a160c90b813e813b1094b22809c821f01bc8ce40d981b2058c32040d98b0e043c03e818306c24e640208079001a047c06c811b0eca1634000881f079604fc90b8f9282370364087800d2732042c2128395023e01f403c858d0c2a1d9422a842d087a037c43383cb191a2f1cb5d81f481b305449cc8183001a16341b08041023604fc03c937f1f2610f406c41518c2a115a08dc10f0eca479c00095d707bd043e03e836127320104212800d087616342c3811f089e060c1e283bf0e9606c492a8b470296417a069c0df1f25027600680de812b18ac117802280f7027404a87c680a725b4bb1403185b224a2017c227023500b6a5391f705890096012807b078a064c016816d045a184ca0e8053011a0a5c0b7816919c2008c2ce802e805b034c012810f001a00c40698025021e064c03d802d0146003410480030d3a21bc23c865d03d216d4262897309ce1bca069c025021e064c00680d303f1043e03d82e3004901ee0c98093004a00340fc807b01a70564055407b81a6028c01283b3001a07e409580d5082e01ec07d891f0fb2200c9fd402d804a00340fc86a9021e00b40c980fb02a2034e06983c282a303542aa407b840204acb15860107d100b608786a90146009400681f9053a151c0aa815904fe00b43d7800d060e01ea087c025001a07e4087822502aa05440ac809282a3043c0a84225804a043c3274155811214543648092821f083c09583b5004a003417580d50146060c14e83c5060609fcb178183004a01341e2816d045a25a421c4025804a0552067c0032c99009601280cf041e028c052810f0f52087e24481f8841f064c0554209832650f42ca42018786118c100851483ff52846f6823c83f7003404041f180fa027a06ac0d503f107a6391854d04fd079e2ec80dd013a025427e41df8e7a2eba0edc5050a02402a0ecc35507b5071e24a91af071507162d68ae8835f083c6dc41a789a61354268415f8226045454f415796360444096cd0f02262ba2093c6111595041ea78920681af1f3c4b540d5822204aa069c2fb0a2903463fd859a818f05eca5c843f0bea52fa05cc29108820b5c31e40ad887a0a44211924d002e38fc01396a922d20adc45d8270815702b420d80ab141e029c535808906120bfc04082f3152e28dc524823f02ad02b654c80b9152e02ac50780ad014e29ac04480c714a6258c48840c7818e27fc0538a6b14ba10bcb1940c78112029c535912d122102e6053830914d502b60538b7a8157029c53589a9014e02ac51b8a6b086602243648a99015a2924148826713fe58cc5298427225e08244de88b6815b029c56240ab814e0bfc53540a7953202ac52480a7146e106c0568a97018e297444180b8818f106c0568a970f1602ac5248a7d01aa283c06980a7146e0a3c044826f151a0344529889701730b9c51140ad8156292405382ed146d02ae0538a3714fa106c32089ff153217540558a0f0be20c0ca1080cd152e1f543c5913703be076c056814512fe0bec51140ab8836161c06b40a78172029c05540b994fa035450785f11492029c044841b1532108c32089ff2a161f8c3eb8df901420af414a80c70a5a1e2cbb9928b03e1029e04486c9152e1a5435480b9014e283a05cc2910846022406b88ed01720f4415b40a78112106c54c864113fe527445391370522107c2118a7d0be203340ef951103b60f8c05680a1028a1fdc05383cf04720adc529801703fe1a040d38395071d035e20d8089106e2a5c31f841b153203540448837152e29f428e843f0bea55c4bb181b722ee0dc432183070d86288c294858d2db244cc3038f4281ab106c0448837018f1a5454b40ab8112106c54c864113fe108c8ca8c0f265a028405c80b30fc637e43ef88b32282029c0558a0f036e3bbcbb1847501ae190c1b89176815702b4a538a7c814f2a643fb873d14a502361f592aa80a314042819024806300c404480c3014e014409582b50222023412880fa811b04ac0e3873d009a0bac1f4405181965902018c5470186000c018808d2dc500c60c9805100060224051832907b6423c018851704d1014607d819300a101ee16982c1070e0ba415389c280a3022409380ab01460cac05382b31bf21f6c3ef883f11660bd42cc4033aeee5d6409f40038006031c295852f032602240198051014601ec22080d5038a02041948291230e46dc71f96a926a20f6c12040d58a5e14ac06380030066014403d80a32cf6030c053822480f7064c05180890afa15e421881f9035e0092028c07b00a102ae0ac81f880f74f8421182d480a310ec051805100f60acc1d585ea80f7064c044815908b60bec03e83e707ca19541f0405183261c7c028808900f604ac1ad831080a30acc2f58423249a03540964033818e14ac297803305aa028c00681d9009a032c028851901f6384c0ef87e31152029441185d104d100ce297852b0006)) (q (ReplayFast.packedGroup 6 0x3692134cd8f0a3a35ea131c15f1759095e0958dec84a3042c02742419762418a11fc3ff025a1acc0934157887e05ea096c12d064204540ab4033847e108c21e8027052238fc019824126025892120c291087a575c9808c7c80675514013843d047e0a4471f86790d36093c32192172d5200cc921917704fa5adc1fb9184847f108c06f919505225aa412b82b7166a3c948a7801681b701b406d4233861a15da118c3db135e3e320d3c1a718f108be60e8bfb167e266460b422789f2089a114c74b0b4e3df20eec41103b9071630381c4844f0aec1a5893518f1089628e8d8e844717f441d8843226e1f7c1af407b885e1c6a00fc07b003d014e029801e83cf079c00f40c7818e007a06ec0dd003d087e150801e841b190400f42098afe007a032c065003d081e8d2801e84034bd400f41fd8bf6007a0fcd3ed003d07de4a9801e83e7125c00f41f18452007a0a6c14d003d07a6441801e83c326ec00f41df8946007a0e7c837003d0736381801e839721ec00f41bf88ba007a0d9c6fd003d00de01b801e821b043400f41a3a732007a0ccd763003d0636777801e830b38cc00f417586c2007a0b7d2e1003d05b68f3801e82c7499400f41598f8e007a0aac5f3003d0546305801e8293182400f41478b02007a09fc589003d04e62eb801e825717d400f411b8f16007a07fc529003d03ee30b801e81b3185400f40cb8c1a007a05ac5db003d02be2ec801e814b007c34285d911ee13ec0c040a3a57646bc16f409f803e1854761400f803e176c2159129003e029404f842b0522003c2208b0f1139003e00f80a3035200cc1ed84a3013a027c2159563001e0a4494f8399003e18840d4842b0bb644b40e983470112553404a8003063d029600f80a3035200cc1ed84a3013a027c92c800f08020fec6e9838d07323a5a04fc01f03520ee404f40a3803e003c0d485db0c5608b411780a304ce02942f980af2b0e18cc3bf80b50b02081c09f40b5803e1dfc31985f304ce10ac2ed9751040e0c9a057c01f014a028c007822f0c5606a42158581016a1d2cb3b8327027e5d42052c01f0fba007c00780a3014a128c11681a902f608bc2158327015e02d611881f7269209d407f801f034a068c30a8722815f150418e87330f3a0422052c22d0ec9028e00f84a300660294007822d03520f540ba801f0b0e0252027d3d1003d003e00f80a3035244b4044800f0066128c0ba83d5013a047c297804e8147007c21585db2252007c0d4800f00660f540ba80a30946163445f966f247a070a051c01f035210ac2ed80a30b1a15a489440a3803e003c01981a9094618ac2c380850b1a12f41ea8285041a029404f80a319221192052c1a90c89028e00f874b0946003c0d48033023e0f540ba809f027e1d94b3b81a5009d027e00f842b27a102762c3801e812b047c027c76502f6025483489030612013a04ac3f9061206ba007c01f0856176c007912881270b740fe82da801f027400f800f016a1f72026c58d003d003e0d4803307b6007c21585db03a602bc0da82910882260c0d482dd05b6003c1c78389080202e42c092c88067007c2158291273211748bb912d0066215c02696792306453473982b8809b007c22e842b225a0a44019885713820d840579177273206d411b837503323adc0e581b08067007c251912d2732042c8bb839500662eec5bc8ba114962e12019c01f01b245dc0d483d7072a10f41b080a12732042c896864108ba0a4402686bb0192024c01987b519e100ce0198d311a8e148cb3095a301f1024e69080331a91013600f8361016a02bc8bb843d273206a421582910a7e02546ec8b0e80670524187818d2c6e1f2a017c067114500b614f961b2aa10096394805b2de6480a00fc193003e106c10f812a803f028c00f800d005a032c06f8045009a146401780251c26024c3a585450cc2177c20d811b25ca556c019810b0abe401c22c828104ee56748049003201e40140a3890e812700b400f800d0196037c1f690128067060c08d83d7200d00be00f8857055100b600f800d014600b490b96a9032600cc91e8063005e007c051804501f6029439e8f96805f007c051874b0bbe1e74972402d8326024c00f8527087a028c2129233036a00b418586bb04460f5a016c41b0126007c293843d014610949198573004a06cc70980031f26158429f82df05b61c4c146849d013e215c07d80a50a6200b401787e2804b193400fc139003e0214328401f8ca204e40a882770326028c1ea801f004a07cc0aa8347247a07842ef808d0986214c8944155812607cc012801f0006177c25791fd233a47e416a41398326028c18d809302720f6c001839e827304e40c980a30126000c34e96e302aa138ca8b809282ab0a2c14383d5045a08cc9284139812603560018f92803f064c05181550126106c01280d502a20f6c0ac8139242e024c0c9841b004a03540a880a307b6056400183d5025617a40fc91fd014248840df8c9d0faa10c489b85ed003d0566001903701ee3ddc04280f501de3f3c91e8ff882ab064c051815107b6106c06a809302aa000c045903701ee3dda0aac00300760104b7141518636549a012c025090902c60e79129085605fa023cb0f0272011c02082ae813b44b402f40458162215c06c809d008a07c405540b181b2003404e804501ee05ec29b80930eca) (q (ReplayFast.packedGroup 6 0x4794b088061031a047c39b807d0a71038e110807d1f5a09247d04095848e01343a680e3013a047c04a81930156005c0028043052647a403e86750001038e12380ff0962005c00287ff063e4bec35e824701fe12c400280170ffe0c7c97d8201098e1b440c980ab0d1e038c00680db1f25038e026813d047e40e204ac09d0f6d023e0bd811f077a0a8200bc09501c6091c32c80e92412090c258809528ae03ac07f8207098e3b4c002808f002e037407240eb848e196407481250d3d03a61238068812b1aa4002824700d203a404a4069800612c403440958cb200140c9824709621a7c121920902c603fc04e867b012a5884a68801d002e06bc0f3802501d63dca074c659048e1bd437d87070486482407f8fc104a643b2071c65900ba091c76980ff096201a427c8243255a5884a6890c505560c1c04e81af0aa20252068c0ff097d025607f8043000a12fc048808f811e189a048c5bd1dbe0802047c005048e064c01783db07b21104068831322960472032c247097e232c132402f805e064c012402f832600bc1de80aa805f001402180ff1f663ec40178fb90a021c041828d58805f091c0179317038500be123955126f21ffa012c07d015500160c98247004a57dc00292c5013a01940b74025811e091c0c980ff000a027404892c5004a047cafb833b041e2b8c1238e092dad00961238273023600bc14b8024812303fc25a8068811f023c25e80ff089a0014070408f848e064c00292c5097a03fc021864b23fa00e49a880e1201e0bc412a8cd10f324062034c6930d2e01a202bc56b00ae140c8134067a0ca171c880406380ba012ca838ee6800b12cc0024027a3161b3c0928298800b091c0c980ff009a0274002802d00c6327c01380e309f221340cc96a712f21eec93d83070475018e002802d048e064c07f84bd013a019c031826126065a940a991831c99019e21e8291249a108cab994af0c5d018e12395f7031a0cec055830705f6018c4098b5902964002031c0ef215d00b608d80e6800b091c0c980ff097a027400284f90072327ca57935105be059c04892c9072500161238193097a019c016808f193e018c00f80e3088a001404a83ef05ba058438780e6812b091c0c984bd00ce023c03196a5053e4abc026818103b1023e0c98247097a019c016804d011a02541ec831301d2023c0c081e281d3091c0c980ff097a0274033809507b20b7c0168167259204d204ac06705be02341238193097a027414f96f328ae5a9412c86c90c5e0e9c2228094805b091c1ed802c80cf3a54123819301fe019ca5782070b7604fc0748247032603fc25e806707b65a941be9302812b025408c40e980ce4abcb52818906a618e432d8cc707ea03a20c4c3d904720b5c0d0811c827f091c0c980ff00ce52bc10385af26a2002495796a5097a013406d813f03120f6411c824483130d4c0c0c65b0e8d04fe123819307b626bc2d040e3803e44ea021c04301c501a605781810c0a1afc34f4043894a010c123818900d252bc0d5813f235e0a7a0c4c043013a46bc12640438932010a084c78f0311010e12382a7053a084c1238621091e124c021945701c7129c07f96e2808739cc07f81630402169402180e3098e086c10c819300460cd4324810902af0ddc0ab83d88427091c07f82a5054e0a7402e81810cbe058c1008f150b7a064c04e91b32576084c8d782a905461aec52742a98cbe058c07f82471e2a0aa2109c24701fe0a9c14e82a50302197c0b1809d257646cc2538f1526a6084c154d2690682013cb934213848e03fc32f8193054a084c1ed8297031a376c376854d0c950a9605782a4854f03fc057867d093619640c082a5898a1814a2b8206854318a47de429d894e02748d7955085372b8c6ed4297823607f20f2c78f03c9026604c88ab04da245a14ac5ef019a59248f687e70b3e4f6a149c3690f650a3e09e81b10aee3df407b904e84bb0a3c0c9825d01110a3e0078c1305e23322146cc13079609765858d912c56340a11dc5a704b9088618381ae839b1894aec41918476045e16b811c80ab01546cb8da7022e2c54330800d041a068c7948ba90216342c0a583b50e7a106422f819107c61f4208bc087022e29f403d8da71b4a218cba68c80822f021c6d3962b11cd021e2b188f880ab021c69b87bb1a16369c02a810b022e068c58a40878ac60d643a4407b80f6021c0268d97039a342c6f88d37013a367422b86dd12ea0f2c21f8cd5183e08845d441cd851a0a3c190808700f6064c0e6862308ad07361478c1f009a365c0c980ab010e0734640841d1b4d0a3e0268d97032602ac03d809d019e367435492951b4d0a3604e8d9c810f357403d8003032602ac04381b3162a051e6d393e3028d021e0c980ab0776369c14685e3010d051e0268d9680f7369c0a3811b03260a3c1498147032602ac0268d9d0826365c1f8807b0cda34dc0fb8b14828f0a4c0c981471b4e02ac6cb83bb00f6021ca1e8d368527046c6ae428f9b3a357453e828d9b4e26645d440879b2e021c5d4422ba26e1b7a0d3c2bb0456069a145d46728ea1d82142c50520410a06280850b204509fe7ff902309d2145c2e1427d813a46ba13bc4bb0a7109d65928b31163a4a54575427382361c9a102d33d040909c63b286810ec21cbc1c442258a2e0892137c1af000109a613485170a46) (ReplayFast.packedGroup 6 0x24a005c19307b20f6c2148053000e02440fd809d0882015c03240078122014c0c9809d0016004c003804100220f6c214956300e210a4001851f016a180c9788009007a0124033824e80e3064c00883db0852002c029809d0026010405a80072ac607ec91e82f90006147ca21803d049e155c033c697097d015e05a8077033605e492c837b05b600640ea829101810046029800b0006147c04e80410026001c04881fb032601c403380a5001e004418a8077013205e2008c0530326004c02081fb00ce0294007811f012202d4ab1805700a6003c00840a583f606d4214935524b2199c04b937280e3014c00580030a3e027402085a9251e0cbc127807108521234a7340718016014c04e80030a3e0cbc3b085a90082004c0038193012202240da800f135e085c14587250e5201c492d82d1130602940bf81c90c69029625881a68133000c0c995f70b0901c60fd80b500a6064c03b817924b2471404695ca80cf23f42b6405782f24964ae54041823e064c048808903f601ec00183d9074e05ec3b28067009a010406495af00e2207c0a18517220d010602b827f0a06419a009c05308820252008c193012202240fd807b0006418c036814b00fa2e8428b8fc4800f014c04e8095046e0244020800b0006147c05a81b503260134003856d04e20f6c21a8429120d001e048800b000e0124029809d012a08dc009801103f606d4001819300ee0cec0b3808d0d2e04a4af080e48093000c240404180a6002c001851f000e064c048804907b20e9ca6a80412cde0a443b44049816a08dc21a82dc8017002c04e809103f602d402980030326013404a80a50132066c44f8049001e1dda024c0b5086a06d421481f1059e248492c972f00921d9c0b340a58122014c05a8435036a01ec001819307b610a40f881310242293c0e982031d463a9c3b485031c59026602980950882024405a8435036a064c04c89af08524d0cabc8dd3124102660c98091011207ec08f905b1f1a052c03e8b46812b047c0c98091011207ec1ec83a702f61cdc82d400b813a047c0c98091011207ec05a81b500a657dc19d804d086a082400580b102fe0724101854f01721cdc527905a80db01b40c98a1705fe2842048c05304ce062a020c00303260f641d3804080df043c0378499247a13da042c11f032601c42b24053810a07ec0958003032607b40f081cf030a046c22b843f0186022409c957103fe0d5c36e8053027a1d2cb71808f897a4ca411985f6810b021404e820f0236115c06f807b0326047c047842508aa10ec0ab8cdf0e6e2522047c11b0006064c7c991fd097a54ac0fe95ac810b064c05596d700f6037c0018193019a403404784bd013a0212047c0f71ed50216b6b80df023e01b40a583bd15c6403c7fe900704da066caed401d803a061a038c3d9074e1d940bd807d054101b65a38c391332301a011c08b010a008a00bc0ff002d01a62f7814b0226173c13c83dd005e56943b7836a80cb11048d991b506660ff4331406180f6369202dc22f143101463b2826e8087588432494d0808301ec02090fd05024412020c051050a43fa01cc647040900de020973d0179002e0058039041100be371825a805b2e545bc8137004b042c0f8401d848e01f411840178326091c00281cd002e0074012849908fa3b9c02580d3000a0c5c213877f0c5a091c0168de300ca123403684aa805b0f644bd92c30992009e2dc8732804b09f425f401d848e00140e681e4802f001412381cd021100160028043002e034407f801d002e001401281cf005a046c06f85e709e20392012c005002e02640c9809d003a02ac0218669048e0134017803700b600940138061023e1b5c06d873704ed018691395e5242e3e2411e939b073a0392013c43b0f764a1c057813d0ab610940ba810108aa13940a885be804b0014123802f004a4c5c7c94025803a013403080270586001400b81a3032602ac01280690a9a0ffc1144069800a13c4b714027800a064c00e81a3048e013400b802f013200dc030826507ae11ec057874701a65ba4b708069015a4e6c71f8027259e036a034c8f7014a3e24897972680c300740c98005048e013400b809d005e026401b805b015611ec773804b0e8e0d44030833501a610f40b8914a80c302743b281930156001403e808e80b7091c0bd807107020dec92c82651dce012c21191a2806f01340db812b0332488c27796e2805f001400b805a803b005c002805b000a005c00e80990326091c01783db07b200dc12381170c4d00de1a682370c4d007600b8005003a093400e8017048e00140c9803726361c8c13281a107b208e45de4037803a11ec04e8017048e01340d288f7014a228c24580130a861ca419b815109dd007600e847b013a005c123804d000a064c02e8ee7006e01840d280a5114602ec00980712bca07f42a18151041e05c427740618d92005c39140378d92005c3918017000a069406f829a803b04ac05780fb0f1e04ac0db847b000a005c0218669048e01340c9801d0d923b9c132809907b20db4221922323dd007600b8005032602bc1238723034a0074aa883d903964b3c01b401da62e1a14a7d816e802f091c0348193004a091c00b8193005e0f6c07f84b101220f64002878f1c0e064200bc247013a03fc2588017000a064c0558095003a1d9498280e308e2)))) (q (q (ReplayFast.packedGroup 6 0x345442b8bce8067005c0aa820f0606323c68a803100263172018d6490296035c3f24017802e0076005812b084610944854017825605540058bb30eb22e1421d80170033113c00540158016083c1da843b0256068c5558111002a005e1e28307168d005600584510196411a009c7bb0017064c00581550256005c00380190026037c03b80150882007411682708027005c03d8013019a054480b4027809a359200cc0130156055408f814b001604ac0134017802602ac0aa811f0296002c09580170032009e0bd8765004e0eec82d40279a560bbc4bb40178156002c09580df01c22b8c00b84cb2021005e1dd80168033006405583bb003202ac2d985b11ae20ed467d82d7006100660aa8027003247ccb3d81231ae200c61818c74804f1104005815502560064116941b12824b541c5819b00ee0b9418c8c9d23060cec10e82828033055408f80130156052c076807d1702065406687cb0aea3572009c00b02aa047c0958b9501560eec00b8019038211040aa812b0006001c00a822d0dce00742d48271251e066c03b8c9d011a070c0f7801327ba171200ec007045a11040aa812b28360e2c03b894c803302ac095815502f61d945c2814f1125005e09580df15c6401a00ac00702aa04aca0e847300ee15ea005c04d025600545d6800b02aa047c5558b9501561044017873b17750056095800b009a0e540aa811f0156052c00a8b1d1606097c12588f50fca2bac57987cf07820dbc55e401582aa047c0a585e500d207746b2400b82a20054001804d0016001c34e876b0256168c90b96a9113652ecaf3401582a2052400a818b001601340a88149002a04948e385af0da602dc0aa812b002e05ec03b83770782495402783ef05c224ca00bc00b02a2052400a812502aa27243b091c70da6047c09590632196005c30f80aa802f054483181490256168c00085c7048208b40379170802b44b413490b88017005c095815502f60dec03b815100160f040f88341002200545a386f900b5002e02680170b460554095819b113e05ec1bd85af07b649544c9800b01fe13d4b5984b109660a1a00bc151003203fc2d185af09ea12c439485a30b5e03fc27a84b3009a055408f812b002e418c055817702960d145a38737078207d486740198292006400382690f1e42e200cc089009a00641e0815102aa047c09580cf20c609a43a5814b03ea446200cc08902aa047c095873702a2418a009c69d000d002e0aa812b0eed001e0018053000e046c21e800b015e073c0098423052e135c14889292ee600cc05982db07ee05cc07381f9076e0d0c19a80430eca009a009c0070326046c0098053087a0d5a009c007023637c40098019000e013402981bf032615dc0534019800e046c6f88013009a014c0df820f05f6049a009c007023637c4026800b0e96014c0df8193027a073c00981f5038a06c4002853d05f6083c08f81bb00d2321a009c0070016073c0018193209e03bc07b8ffb2b5e3df2005c00b00a6001c21e811b037e030c5a782911252078401880ad1f1248f416d400b80a6001c08d804d001625d43a5400b800e046c0018f670016001c08d8003032656bc02c400b800e014c0df811b009a064c044843d000606640f0845712ea0d5cb71837b06fe04f404740078032064c00383db07b2014c2208013007a000c07d85ab0016062a00cc193000e0f6c1ec831300a611042d885b32296062a003c081000d002e00193570a3e01fc1d640078026083c2b380070326004c107804d013a002c0cd91fb01e60046afb833a8017000c0c9809d00f6002cad784a700320e9c847908d0a06401a005c01d0326000c107809d007a014c04286350882002c9a18ab5002212fc344928f00cd007600381930026000c107804d021a027401e80532bca4abc042800b097e4a1c91382d7242e00dc0724013813a01040098193010200f40298003023e0074024800b097e01341078057046e08e403193430b52374c8d38067250e0b5c465806480cf05c4465835280c701240298057046e000c020803d0102004c005804d097e110400e811f000e064c0cd91fb02f2025ca83806300cb099403640578102004c024804d003a0c4c0298441000e064c92d838b033647ec2d491a72dd9012602081930102021408c401d8082001c0c9804d003a083a020c0130326020400195f72b5e027419d8041003226bc28440418102064cafb809d0676047c00983a70eca19bc82d401980a6064c2209343156a55e4452872b0189004e009805303260f6422083db0006062c14886c918fa0d3475295732e29004e009819307b60f64029844b00820b5c00480190405004e0c980070102000c0618013000e030c00191fc8083014c0c983d9017e0f6a01ec03d008202746e34041807a12a406a403d80f6000c25e8041007a1c4c10540418102064c25e8007041e027404284b1009a1a5c349824f00a65aa490b8077027615bc0b882d704320de40bb80030e32089a01ec60f03b617fc8084013ab5e5b8a008c3950c3a26ba005c0530882064c8d7800b00ee0f2425681c6801746bc0298441032615b492d8687065d001e003809d0129001e02980070022002c04e91af236a4bdc13540118016001c029819300e6124c03a84910146025422082710ad9002e0038091016a014c0c983d90882002c03a8491086a) (q (ReplayFast.packedGroup 6 0x20141838aae80170134007800b002a0c240294015803a002e005801500b201cc01890c6802b005407f80310365005600580151596005c1808024802f005417f804e8017002c05780ff006200f2005c09d004e005c3a58067001600ac2a48080805700bc0c184ff0575005e12b802f030600d4213802b0782005a005c42700ba0844005402b8626578c0154035805e00540e28031219d009e013802f83be087c04e8656804f00541a4815a804b0054581401d801e2e5200bc00f0102009200ac015061235cc9f18026802b019402683bb002e014400a805a802f013402d83cd132e0c140a2842f006e015c0b2801c802b15644cb400f801e00bc00b8064801f083c00a800f019a17c41dd8106805f00bc00b820f002a165c02693e300b500be00a81bd03ae00d407f802f138e005c02080a91fcd00d600780cd0072403401a8084807300d40eb800f002e00540de80890082271c0548fdc806b02bc01e4017801e14741078183019a075c00b80ff013a403408f80771389005e00a8017041e060c0de804d0c6100be37c800e802f005400782230df6005400780cd0be220a4b2d83dd0d42212a00ac20f013a047c0c18015001e052c01780170a3a0122017c00f029603340c181d720c601dc80b4017801e03340eb801700ee0364806401781b2417200ac00f002e027400a811e802f003c00b851d035200d40554017835202ac00b800f006200d418383091ae6301c021806118ea00bc01c80a11aa2017c1639415069d01860d480ab001e0184453809d226e592408f4043801e075c06f8043072232fa030d59f004d00d6007806300ca08aca8c4017801e033402281a3084a05d400b810b014203e43de87c1226e1f3ca53842d089e0e540cb400f80c2003c1818c80801f00d4030800f05ee3352007c1b50522003c04781a302ea10f4896956f02420ce49d380831201023e1848d5c806b2c540a3820e802b083c0a596492ba200d2001c0030029004e0018012811b000c149408980060892042c00304d1020e001968a80ff000c0d7407b8006169a005c00b0b9101e600183fe80eb000c09240738006020a038c003139101be00588ee80db000c4674069801655c2033c003116901960018d7080c7000c6e0405b800636c202cc0030da5015e0018d4680ab000c5db405380062ee2028c0031a3d013e0018afe8093000c597404780062a9a021c00301c101060018d8e807b002c07d4039817600ba01bc00313a100d6022818f034500ce00191c68063000c3c7402f8942003a00dc41f0cd9001e003801a805b03fc1444025800e127a00ec007186d006604f8ea6802f064c1064003809a009400180191a5600940018d73041e005c0128003013a047c00e8d65172a37dc0fb8cfa803b35942e6873b1bee33ec0f8810b02660f744c04017804a000c0c98a6b004a000c5818003004a35cc0128003009a18640268fc70fbe22cc012800327423592001c0170016064c001811b01f602bc044810d0b5607cc003816d079602d42a985c1072a07a400c85630eca0004082801d19e10096026820f013a047c0178025005a00c45d68b1d043e04ba018c9991b6500b6005811f0a6a0eec0178007048e000c0c986f50062104c6fe873b0646266426696d50cca04cc45388ad0eae10b401a91370f9e1eac3bc802d23de05140ca803900f203dc0d6839f20e60d0c3a5402d888e00b412f4031877600bc5988031177630243fe840b04a100c6012802f1662087c0cf402f801600940038411041e013404e811f006200bc20183cd0e7605146f68bba806336ccb1582ff1a2217e4644402580320094579820f009a006469e93e31a91009602680190326297400c8d490032027408f8d3d1bee04dc0128cf0803b04442c7857080330d6404e8afa802f027408f4015802e0c8400a812d0e96064c09e873f2079005e1908015025a1d2c0c9813d1afe36bc58d83b50ba60c1c61381d102ba41241e28d3a802b58ac58e8741022a0c843a5819310bd004e093830307fd002e0aa800b041e04ac009806102a2010c00a8bb900a2052cb248df10fca347c3e783b5006206540228b2e802b0524021800b03260554095800703d205ec0ad85c720ba03bc07b80f51ffa3e04ae18fd280270554005801300aa3672009c043060e002c00e8423002a033400b8013001605540ad843b00820064022819c802705540058015002e0c1c00e84230026056a00ec015002e14740aa820f02b600741f7811f052a1b6436d83030ce611cc625401d8016055400b815b087600641e28672802b005c28e815502b60074095801516ba002c37a8033087a00641e282fd168d005600586f5006610f40c9812b0b6616c432182910fee2de40078047002900ce09580df01c207ac5719010802f083c00b80432c921f9c3e183070016005c0198423006e010c009820f2c921f8c3eb803d0f7203c46fc40138016083c21d801300320f140188bea8087055408f403d806e00cc00b80cd0a3a055417b80f90142047c0058423019a055410796490fc61f5c020854b0f723f1c48f810b007a00645af843d194500f601e820e8083002c107843b003200f61ca8b80806f002c0198423002e033428e8155041e047cb2487e70f860c1c01b8175008a272a01bc00b02aa0d2455e843b078a0062019c033060e0c0c00581551596) (ReplayFast.packedGroup 5 0xa3a006c3bd0019003e3a5800b000a068c84a81c500f640d43088863025900363a5800b000a068c2bb81b1207900263dd800a800f002c3dd800f000e2eb4005800d078a0024007800b000a068c0238307153500260078009000a000c7bb807d013a2cdc3cd8b40801b003c5d68009000a40d2004c00f001600140d1815e800f002c3dd800f076a2eb4005800503462a7c9f18d20800b0014003800b0f76005a003c09d001e002c0028015000e0b345a3807d009a003c00280030e9607d47cb4007801e00140058003030601343a581f5027a01142128009042a3e7c5a38307000d00160058183001a00140058199030603f40c6806b013a1eec0be4005809a04f2001c09d001e000c02680050016004400c801d03ea40f4007800b000600440028019003a00240268262803b10843aa80148033002c001800500120134008818303de007409e84210032005200ec04d000a000c00581830796002409e40198626050441c4005809a003c0018bad001600640d18005060e003c0018b468033000c0c1800b0ad2101c01d93511072005e04e801480230274026800b00221d94395874b002e229441c4017801600443a584210eca1cac001838303de0dfc8d140118006002c0c1809d002a10ec0268017067600440f781b906320f141c5823500520b0c3a54017809a002c001809d002a00843a5401582b6003c2db4009801e215c472811e800b003c001804727c60152001c005001610fc0348199036e060c0048019009a027400a817d0206000c00b8643018d005e190874b03a23ada001c019002e002c00680050006002c0cc800d000a0c840c1800901161d44026809d002a1d2c03c807b0eca01fc82a4009800a0c840058199001a101c004804d0e9601e403d903c8033002c0068003000900260058005001a0024001c04d000500260c1800b031a4b14ac9803f193e06640db809d02b25a9c2dd8979002d00160058199031a06dc0c180090032564c64f809d08fa00b40ac96a7258a16ec3dd897900e200145f5401980160664004801503060274aa781032972047c0c681b701ba551402880170c86006428e8086802f002c25984bd01fe06340068be509f201d4019844c802b002c0cc818d02d2008c259801e80130134004800b087e022c8998009048e002c0c6800d055a10fc6908051002a108c227828d100a09ec00584230332003415d82b70d5201bc0b58274802b002c0068059002d0026005818d001a0ab40c195930012016400a801780da026c7f04015801606340c18199080e564c21f80692d4a0b0c04e897080130024005818d002a2cd406e401580160034690805104ba))) (q (ReplayFast.packedGroup 2 0x66400281a30006060c1e2837b06fe004c04680110aee0a3c25b85f680271d2c00580050346000c025821706c6188400b80130bed005e8d9814c802b00240058007287a10ec034819902d206340db818308460b34984844f06f60dc4008805d081225e4ad8806e80231d2c00580050346000c0c1808d01b2) (q (ReplayFast.packedGroup 1 0x6c69e4003809a002c00281a30006001c0c68009002a004422b80d92dc6072ca67800f001a0a0c11695b080230054005800700121d2ca1e843b00d2) (ReplayFast.packedGroup 0 0x41e002c04e811f009a000c00281a30eca00041a487b90eb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35140 : (runProg 6 (evenMask 217) (s35140,get4 s35140 0) p35140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h63 h64 h80 h88 h100 h103 h108 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,Z7062,(R u1 Z3 1)⟩,⟨Z894,Z4922,Z894,Z894⟩,⟨(R u93 Z1495 93),Z5368,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6022,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z175,Z3797,(R (R Z7415 u16 16) u80 80),Z175⟩,⟨Z1035,Z5038,Z1035,Z1035⟩,⟨Z1763,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z6256,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4196,Z7703,(R u65 Z441 65)⟩,⟨(R u24 Z1216 24),(R Z5146 u126 126),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1983,(R Z5623 u126 126),Z1983,Z1983⟩,⟨(R u24 Z2850 24),Z6504,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z564,(R (R Z4512 u63 63) u127 127),Z564,Z564⟩,⟨Z1400,Z5253,Z1400,Z1400⟩,⟨(R u108 Z2269 108),(R (R Z5801 u63 63) u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z7119,(R u65 Z32 65)⟩,⟨Z941,(R Z4950 u126 126),Z941,Z941⟩,⟨(R u93 Z1527 93),Z5397,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6088,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3863,(R (R Z7451 u16 16) u80 80),Z247⟩,⟨(R u24 Z1106 24),Z5062,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u100 Z1850 100),Z5516,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2682 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,Z4264,(R Z7847 u64 64),Z491⟩,⟨Z1307,Z5179,Z1307,Z1307⟩,⟨(R u8 Z2045 8),(R (R (R Z5652 u63 63) u126 126) u127 127),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2888 u88 88),Z6564,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u108 Z600 108),Z4608,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1419,(R (R Z5284 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u45 Z2312 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3323,Z6804,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z985,Z4972,Z985,Z985⟩,⟨(R u93 Z1590 93),Z5424,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6136,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z296 u72 72),Z4064,(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z296 u72 72)⟩,⟨(R Z1147 u88 88),Z5090,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5551 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2764,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z510,Z4354,Z510,Z510⟩,⟨Z1347,Z5202,Z1347,Z1347⟩,⟨(R u109 Z2128 109),Z5694,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,Z6616,Z2965,Z2965⟩⟩,⟨⟨(R Z693 u16 16),Z4660,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1441,Z5315,Z1441,Z1441⟩,⟨Z2329,(R (R (R Z5871 u63 63) u126 126) u127 127),Z2329,Z2329⟩,⟨Z3394,Z6859,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,(R (R Z7305 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u24 Z1002 24),Z5005,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5448,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6192,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4124,Z7554,(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1198 u88 88),Z5120,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1954,Z5577,Z1954,Z1954⟩,⟨(R Z2809 u63 63),Z6408,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z544,Z4422,Z544,Z544⟩,⟨Z1374,Z5223,Z1374,Z1374⟩,⟨Z2187,Z5734,Z2187,Z2187⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6708 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z750,(R (R Z4720 u63 63) u127 127),Z750,Z750⟩,⟨(R u29 Z1471 29),Z5341,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2364 109),Z5980,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3460,(R (R Z6941 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R (R Z7072 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z920,Z4931,Z920,Z920⟩,⟨(R u93 Z1499 93),(R Z5382 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 Z2466 108),Z6036,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u100 Z182 100),Z3816,(R (R Z7421 u16 16) u80 80),(R u100 Z182 100)⟩,⟨(R Z1040 u88 88),Z5043,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1787 u36 36),(R (R Z5493 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2616 113),Z6284,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,(R Z4222 u103 103),(R Z7747 u64 64),Z455⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5163 u126 126),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1994,(R Z5627 u103 103),Z1994,Z1994⟩,⟨(R u24 Z2859 24),Z6520,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z573,Z4534,Z573,Z573⟩,⟨Z1407,(R Z5260 u103 103),Z1407,Z1407⟩,⟨(R u108 Z2275 108),(R Z5809 u126 126),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3183,(R (R Z6779 u16 16) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z7149,(R u1 Z38 1)⟩,⟨Z960,Z4957,Z960,Z960⟩,⟨(R u93 Z1532 93),(R (R Z5402 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z6106,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3874,(R (R Z7458 u16 16) u80 80),(R u8 Z262 8)⟩,⟨Z1114,(R Z5071 u126 126),Z1114,Z1114⟩,⟨(R u100 Z1854 100),Z5525,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2734,(R (R Z6326 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z497,(R Z4306 u126 126),Z497,Z497⟩,⟨Z1327,(R Z5185 u126 126),Z1327,Z1327⟩,⟨(R u100 Z2067 100),(R Z5661 u126 126),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2892 u88 88),Z6578,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4619 u63 63) u127 127),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u60 Z1423 60),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2316 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,Z6812,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,Z7245,(R u65 Z70 65)⟩,⟨(R u24 Z990 24),(R (R Z4978 u63 63) u127 127),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5429 u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z6148,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z4074,(R (R Z7484 u16 16) u80 80),Z300⟩,⟨(R u24 Z1154 24),(R Z5100 u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1920 u103 103),(R (R Z5558 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2776,Z6358,Z2776,Z2776⟩⟩,⟨⟨Z518,(R (R Z4365 u63 63) u127 127),Z518,Z518⟩,⟨Z1351,Z5208,Z1351,Z1351⟩,⟨Z2156,(R (R (R Z5707 u63 63) u126 126) u127 127),Z2156,Z2156⟩,⟨(R (R Z2994 u124 124) u126 126),Z6656,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z714,(R (R Z4671 u63 63) u127 127),Z714,Z714⟩,⟨Z1447,Z5322,Z1447,Z1447⟩,⟨(R u45 Z2333 45),Z5942,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3422,(R (R Z6886 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,Z7351,(R u65 Z118 65)⟩,⟨(R u24 Z1006 24),(R Z5010 u126 126),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5456 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z6210,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z357 8),Z4136,(R Z7565 u64 64),(R u8 Z357 8)⟩,⟨(R u24 Z1203 24),(R Z5125 u126 126),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1963,(R (R Z5583 u63 63) u127 127),Z1963,Z1963⟩,⟨(R (R Z2834 u103 103) u127 127),Z6416,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z550,Z4442,Z550,Z550⟩,⟨Z1383,Z5230,Z1383,Z1383⟩,⟨Z2206,Z5739,Z2206,Z2206⟩,⟨(R (R Z3050 u124 124) u127 127),Z6732,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),Z4904,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5350 u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2384 45),Z5992,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3465,Z6948,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R (R Z7078 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z926,Z4937,Z926,Z926⟩,⟨(R u29 Z1503 29),(R Z5388 u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 Z2473 108),(R (R Z6044 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R (R Z7438 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R Z5049 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1800 100),Z5499,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2651 u36 36),(R (R Z6298 u16 16) u80 80),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z471,(R Z4248 u126 126),Z7803,Z471⟩,⟨(R u29 Z1260 29),(R Z5167 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2030,(R (R Z5637 u63 63) u127 127),Z2030,Z2030⟩,⟨Z2869,Z6534,Z2869,Z2869⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4550 u63 63) u127 127),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1411,Z5264,Z1411,Z1411⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R (R Z5816 u63 63) u126 126) u127 127),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z6784 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R Z7187 u64 64),(R u1 Z42 1)⟩,⟨Z969,Z4961,Z969,Z969⟩,⟨(R u29 Z1555 29),(R Z5410 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6116,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z282,Z3878,(R (R Z7463 u16 16) u80 80),Z282⟩,⟨Z1138,Z5077,Z1138,Z1138⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5533,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2748,(R (R Z6334 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z502,Z4314,Z502,Z502⟩,⟨Z1331,(R (R (R Z5192 u63 63) u126 126) u127 127),Z1331,Z1331⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5679 u63 63) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2939 113),Z6588,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4628 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1427,Z5299,Z1427,Z1427⟩,⟨(R u109 Z2320 109),(R (R Z5849 u63 63) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,Z6830,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,Z7280,(R u1 Z90 1)⟩,⟨(R u24 Z994 24),Z4986,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1654 u88 88),(R Z5435 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2532 49),Z6160,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z317,Z4104,(R (R (R Z7488 u16 16) u64 64) u80 80),Z317⟩,⟨Z1187,(R Z5107 u103 103),Z1187,Z1187⟩,⟨Z1936,(R Z5562 u103 103),Z1936,Z1936⟩,⟨Z2783,Z6368,Z2783,Z2783⟩⟩,⟨⟨Z525,Z4386,Z525,Z525⟩,⟨Z1356,(R Z5214 u103 103),Z1356,Z1356⟩,⟨(R Z2162 u44 44),(R (R Z5724 u63 63) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z6672 u64 64),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4691 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1456,Z5329,Z1456,Z1456⟩,⟨(R u45 Z2337 45),Z5964,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3437,Z6907,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R (R Z7400 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1017,Z5025,Z1017,Z1017⟩,⟨(R Z1734 u36 36),Z5460,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2588 49),Z6224,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4164,(R Z7622 u64 64),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z5136 u126 126),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1969,(R (R Z5597 u63 63) u127 127),Z1969,Z1969⟩,⟨(R (R Z2838 u103 103) u127 127),Z6428,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z556,(R Z4462 u126 126),Z556,Z556⟩,⟨Z1389,Z5240,Z1389,Z1389⟩,⟨(R Z2212 u44 44),(R (R Z5749 u63 63) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3061 60),Z6742,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4909,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),Z5357,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2397 45),Z6000,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3495,Z6987,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,Z7098,(R u65 Z28 65)⟩,⟨Z932,(R Z4944 u103 103),Z932,Z932⟩,⟨(R u29 Z1507 29),(R Z5392 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2493 49),Z6068,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5056 u63 63) u126 126) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5505 u63 63) u127 127),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2667,(R (R Z6309 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z483,Z4254,(R Z7816 u64 64),Z483⟩,⟨(R u93 Z1292 93),Z5174,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2038,(R Z5645 u126 126),Z2038,Z2038⟩,⟨Z2877,Z6548,Z2877,Z2877⟩⟩,⟨⟨Z593,Z4596,Z593,Z593⟩,⟨Z1415,Z5278,Z1415,Z1415⟩,⟨(R u45 Z2298 45),(R Z5823 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3317,(R (R Z6791 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R (R Z7196 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z980,Z4967,Z980,Z980⟩,⟨(R u29 Z1567 29),(R (R (R Z5417 u63 63) u126 126) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6128,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z292,Z3946,(R (R (R Z7467 u16 16) u64 64) u80 80),Z292⟩,⟨(R Z1143 u88 88),Z5084,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5537,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2754,(R (R Z6341 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z506,Z4326,Z506,Z506⟩,⟨Z1341,Z5196,Z1341,Z1341⟩,⟨(R u109 Z2115 109),Z5688,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2952,Z6606,Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1431 60),(R (R Z5309 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2324 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,Z6835,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R Z7292 u64 64),(R u1 Z100 1)⟩,⟨Z998,Z4997,Z998,Z998⟩,⟨(R (R Z1658 u80 80) u88 88),Z5439,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4117 u63 63) u127 127),(R Z7500 u64 64),(R Z347 u72 72)⟩,⟨Z1193,Z5111,Z1193,Z1193⟩,⟨Z1943,(R (R Z5571 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2787,Z6386,Z2787,Z2787⟩⟩,⟨⟨Z538,(R Z4414 u126 126),Z538,Z538⟩,⟨Z1360,Z5218,Z1360,Z1360⟩,⟨(R u108 Z2176 108),(R Z5728 u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z3009 60),Z6692,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4707 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1464 u124 124),Z5336,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2357 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3454,(R (R Z6935 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3773,(R (R Z7408 u16 16) u80 80),Z141⟩,⟨Z1024,(R Z5031 u103 103),Z1024,Z1024⟩,⟨(R u100 Z1749 100),(R (R Z5480 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2602 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4186 u63 63) u127 127),Z7689,(R (R u8 Z375 8) u16 16)⟩,⟨(R u24 Z1212 24),Z5141,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1973,(R Z5606 u126 126),Z1973,Z1973⟩,⟨Z2843,Z6444,Z2843,Z2843⟩⟩,⟨⟨Z560,(R (R Z4468 u63 63) u127 127),Z560,Z560⟩,⟨Z1393,(R (R Z5246 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u108 Z2224 108),(R Z5792 u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6750,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4916,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1491 93),(R (R Z5362 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6014,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3505,(R (R Z7038 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R (R Z7068 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z906,Z4923,Z906,Z906⟩,⟨(R u93 Z1496 93),Z5369,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6024,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u100 Z176 100),Z3799,(R (R Z7417 u16 16) u80 80),(R u100 Z176 100)⟩,⟨(R Z1036 u88 88),(R Z5040 u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1765,Z5489,Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z6260,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4198,Z7707,(R u65 Z446 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5147 u63 63) u127 127),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1984,(R (R Z5624 u63 63) u127 127),Z1984,Z1984⟩,⟨Z2852,Z6510,Z2852,Z2852⟩⟩,⟨⟨Z565,(R Z4522 u103 103),Z565,Z565⟩,⟨Z1402,Z5254,Z1402,Z1402⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5802,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3179 u64 64),Z6768,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7120,(R u65 Z34 65)⟩,⟨Z957,(R (R Z4951 u63 63) u127 127),Z957,Z957⟩,⟨(R u93 Z1528 93),Z5398,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6092,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3866,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u8 Z249 8)⟩,⟨(R u24 Z1107 24),Z5066,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u100 Z1851 100),(R (R Z5520 u63 63) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2708 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z492,Z4280,Z7849,Z492⟩,⟨Z1321,(R Z5181 u126 126),Z1321,Z1321⟩,⟨(R u8 Z2046 8),Z5656,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2889 u88 88),(R Z6568 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4614 u126 126),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u60 Z1420 60),(R Z5286 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2313 109),(R (R Z5833 u103 103) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3324,(R Z6805 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,Z7212,(R u65 Z67 65)⟩,⟨Z986,Z4973,Z986,Z986⟩,⟨(R u93 Z1591 93),Z5425,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6138,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u72 72),Z4070,(R (R Z7480 u16 16) u80 80),(R Z297 u72 72)⟩,⟨Z1148,Z5091,Z1148,Z1148⟩,⟨(R u45 Z1886 45),Z5552,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2770,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z511,Z4356,Z511,Z511⟩,⟨Z1348,Z5203,Z1348,Z1348⟩,⟨Z2133,(R (R Z5697 u63 63) u127 127),Z2133,Z2133⟩,⟨Z2982,Z6620,Z2982,Z2982⟩⟩,⟨⟨(R Z694 u16 16),(R Z4666 u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1442,Z5316,Z1442,Z1442⟩,⟨(R u45 Z2330 45),Z5883,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3395,Z6861,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3738,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨Z1003,Z5006,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5449,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6194,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4126,(R Z7556 u64 64),(R Z352 u103 103)⟩,⟨(R Z1199 u88 88),Z5121,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1956,(R Z5579 u126 126),Z1956,Z1956⟩,⟨Z2810,Z6410,Z2810,Z2810⟩⟩,⟨⟨Z545,Z4426,Z545,Z545⟩,⟨Z1377,Z5224,Z1377,Z1377⟩,⟨Z2189,(R Z5736 u126 126),Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6712 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z768,(R (R (R Z4730 u63 63) u126 126) u127 127),Z768,Z768⟩,⟨(R u29 Z1473 29),Z5345,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2381 u126 126),Z5986,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3462,(R (R Z6943 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R (R Z7073 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z921,Z4932,Z921,Z921⟩,⟨Z1500,Z5383,Z1500,Z1500⟩,⟨(R u108 Z2467 108),(R (R Z6041 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u100 Z183 100),Z3818,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u100 Z183 100)⟩,⟨(R Z1041 u88 88),(R Z5045 u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1788 u36 36),Z5494,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2617 113),Z6288,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,(R Z4224 u103 103),Z7760,Z459⟩,⟨(R u24 Z1223 24),(R (R Z5164 u63 63) u127 127),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1996,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1996,Z1996⟩,⟨(R Z2861 u64 64),Z6524,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z579,Z4538,Z579,Z579⟩,⟨Z1408,Z5261,Z1408,Z1408⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5810 u63 63) u127 127),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3310,(R (R Z6780 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R Z7151 u64 64),(R u1 Z39 1)⟩,⟨Z962,(R Z4958 u103 103),Z962,Z962⟩,⟨(R u93 Z1534 93),Z5403,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3875,(R (R Z7459 u16 16) u80 80),(R u8 Z263 8)⟩,⟨Z1127,(R (R Z5072 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5527,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2736,(R (R Z6328 u16 16) u80 80),Z2736,Z2736⟩⟩,⟨⟨Z498,(R Z4308 u126 126),Z498,Z498⟩,⟨Z1328,(R (R Z5186 u63 63) u127 127),Z1328,Z1328⟩,⟨(R u100 Z2068 100),(R (R Z5662 u63 63) u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u113 Z2921 113),Z6580,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4620 u63 63) u127 127),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1424,(R Z5296 u126 126),Z1424,Z1424⟩,⟨(R u109 Z2317 109),(R Z5845 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,Z6815,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R Z7247 u64 64),(R u65 Z71 65)⟩,⟨Z991,Z4979,Z991,Z991⟩,⟨Z1639,(R (R Z5430 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u49 Z2529 49),Z6152,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4078,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u8 Z308 8)⟩,⟨(R u24 Z1155 24),(R (R Z5101 u63 63) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1924,(R Z5559 u103 103),Z1924,Z1924⟩,⟨Z2779,Z6362,Z2779,Z2779⟩⟩,⟨⟨Z519,(R (R Z4366 u63 63) u127 127),Z519,Z519⟩,⟨Z1353,Z5210,Z1353,Z1353⟩,⟨(R Z2157 u44 44),Z5719,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6660,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z715,(R (R Z4672 u63 63) u127 127),Z715,Z715⟩,⟨Z1450,Z5323,Z1450,Z1450⟩,⟨(R u45 Z2334 45),Z5956,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3432,Z6890,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R Z7352 u64 64),(R u65 Z125 65)⟩,⟨(R u24 Z1007 24),(R (R Z5011 u63 63) u127 127),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5457,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z6212,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4146,Z7582,(R u24 (R u8 Z359 8) 24)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5126 u63 63) u127 127),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1966,(R (R (R Z5586 u63 63) u126 126) u127 127),Z1966,Z1966⟩,⟨(R Z2835 u127 127),Z6418,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z551,Z4444,Z551,Z551⟩,⟨Z1384,Z5231,Z1384,Z1384⟩,⟨Z2209,(R (R Z5742 u63 63) u127 127),Z2209,Z2209⟩,⟨(R Z3051 u127 127),(R (R Z6733 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z774 u80 80),Z4905,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5351 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z5994,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3467,Z6956,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R (R Z7079 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z927,Z4939,Z927,Z927⟩,⟨(R u29 Z1504 29),(R (R Z5389 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2475,Z6052,Z2475,Z2475⟩⟩,⟨⟨Z218,Z3824,(R (R Z7439 u16 16) u80 80),Z218⟩,⟨(R u93 Z1076 93),(R (R Z5050 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1801 100),(R Z5501 u126 126),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u100 Z2660 100),(R (R Z6300 u16 16) u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z472,(R (R Z4250 u63 63) u127 127),Z7804,Z472⟩,⟨(R u93 Z1281 93),(R Z5168 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z5638,Z2032,Z2032⟩,⟨Z2871,Z6536,Z2871,Z2871⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4551 u63 63) u127 127),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1412,(R Z5266 u126 126),Z1412,Z1412⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5819 u103 103),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z6785 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R (R Z7188 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z970,Z4962,Z970,Z970⟩,⟨(R u29 Z1556 29),(R (R Z5411 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6118,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z3879,(R (R Z7464 u16 16) u80 80),Z283⟩,⟨Z1139,(R Z5080 u103 103),Z1139,Z1139⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5534 u103 103),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2749,(R (R Z6336 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z503,Z4316,Z503,Z503⟩,⟨Z1333,Z5193,Z1333,Z1333⟩,⟨Z2083,(R Z5681 u103 103),Z2083,Z2083⟩,⟨Z2942,Z6592,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4636 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1428 60),(R (R Z5302 u63 63) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2321 109),(R (R (R Z5852 u63 63) u126 126) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,Z6831,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R Z7282 u64 64),(R u1 Z91 1)⟩,⟨(R u24 Z995 24),(R (R Z4990 u63 63) u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1655 u80 80),Z5436,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),Z6164,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z320,Z4106,Z7490,Z320⟩,⟨Z1190,Z5108,Z1190,Z1190⟩,⟨Z1937,(R (R Z5564 u103 103) u126 126),Z1937,Z1937⟩,⟨(R Z2784 u126 126),Z6378,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z528,(R Z4392 u103 103),Z528,Z528⟩,⟨Z1357,Z5215,Z1357,Z1357⟩,⟨(R u108 Z2166 108),(R Z5725 u103 103),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2999,Z6676,Z2999,Z2999⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4692 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1461 u124 124),(R Z5332 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2338 45),Z5966,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3439,(R (R Z6917 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R (R Z7403 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1018,(R Z5027 u126 126),Z1018,Z1018⟩,⟨(R Z1735 u36 36),(R Z5462 u126 126),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2589 49),Z6228,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4176,Z7624,(R u8 Z366 8)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z5137 u63 63) u127 127),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1970,Z5601,Z1970,Z1970⟩,⟨(R (R Z2839 u103 103) u127 127),Z6432,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z557,(R Z4464 u126 126),Z557,Z557⟩,⟨Z1390,Z5241,Z1390,Z1390⟩,⟨(R u108 Z2219 108),(R (R (R Z5752 u63 63) u126 126) u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u60 Z3067 60),Z6746,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4910,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1488 93),Z5358,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6006,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3496,Z6990,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,Z7099,(R u65 Z29 65)⟩,⟨Z933,Z4945,Z933,Z933⟩,⟨(R u29 Z1508 29),(R Z5393 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),Z6072,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3855,(R (R Z7445 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1091,Z5057,Z1091,Z1091⟩,⟨(R u100 Z1847 100),(R (R (R Z5508 u63 63) u126 126) u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2670 100),(R (R Z6310 u16 16) u80 80),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z486,Z4256,Z7833,Z486⟩,⟨(R u93 Z1293 93),(R Z5176 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2039 8),(R (R Z5646 u63 63) u127 127),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2878,Z6552,Z2878,Z2878⟩⟩,⟨⟨Z594,Z4600,Z594,Z594⟩,⟨Z1416,Z5279,Z1416,Z1416⟩,⟨(R u45 Z2302 45),(R Z5824 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R (R Z7197 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z981,Z4968,Z981,Z981⟩,⟨(R u93 Z1580 93),Z5419,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z6130,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z293,Z4054,(R (R Z7475 u16 16) u80 80),Z293⟩,⟨(R Z1144 u88 88),(R Z5086 u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u100 Z1863 100),Z5538,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2755,(R (R Z6342 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨Z507,Z4336,Z507,Z507⟩,⟨Z1344,Z5197,Z1344,Z1344⟩,⟨(R u109 Z2116 109),(R Z5691 u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2958 60),Z6608,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1432 60),(R (R (R Z5312 u63 63) u126 126) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2325 109),(R (R (R Z5862 u63 63) u126 126) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3366,Z6836,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,(R (R Z7296 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z999,(R Z5000 u126 126),Z999,Z999⟩,⟨Z1659,(R Z5441 u126 126),Z1659,Z1659⟩,⟨(R u113 Z2553 113),Z6178,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4118 u63 63) u127 127),Z7516,(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1195 u88 88),(R (R Z5114 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1945,Z5572,Z1945,Z1945⟩,⟨Z2797,Z6388,Z2797,Z2797⟩⟩,⟨⟨Z539,(R Z4416 u126 126),Z539,Z539⟩,⟨Z1368,(R Z5220 u126 126),Z1368,Z1368⟩,⟨(R u108 Z2177 108),(R (R Z5730 u103 103) u126 126),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3019,Z6696,Z3019,Z3019⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4708 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1465 u124 124),(R Z5338 u126 126),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2359 109),Z5974,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,(R (R Z6936 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3774,(R (R Z7409 u16 16) u80 80),(R u8 Z146 8)⟩,⟨Z1029,(R Z5032 u103 103),Z1029,Z1029⟩,⟨(R u100 Z1750 100),(R Z5481 u103 103),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2603 113),Z6238,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4187 u63 63) u127 127),Z7692,(R u1 Z408 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5142,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1974,(R (R Z5607 u63 63) u127 127),Z1974,Z1974⟩,⟨(R u24 Z2844 24),(R Z6448 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z561,Z4470,Z561,Z561⟩,⟨Z1394,Z5247,Z1394,Z1394⟩,⟨(R u108 Z2225 108),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3105,Z6751,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4917,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1492 93),(R Z5365 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6016,Z2435,Z2435⟩,⟨Z3506,Z7050,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R (R Z7069 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z907,Z4926,Z907,Z907⟩,⟨(R u93 Z1497 93),(R Z5371 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6026 u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u100 Z177 100),Z3811,(R (R Z7419 u16 16) u80 80),(R u100 Z177 100)⟩,⟨(R Z1037 u88 88),(R (R Z5041 u63 63) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1782,Z5490,Z1782,Z1782⟩,⟨(R u113 Z2614 113),Z6272,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4206,Z7708,(R u65 Z447 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5160,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1987,(R Z5625 u103 103),Z1987,Z1987⟩,⟨(R u24 Z2853 24),Z6512,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z567,Z4526,Z567,Z567⟩,⟨Z1403,(R (R Z5257 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u108 Z2272 108),(R (R Z5806 u63 63) u127 127),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3181 u64 64),Z6771,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z7124,Z35⟩,⟨Z958,Z4952,Z958,Z958⟩,⟨(R u93 Z1529 93),Z5399,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z6096,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3868,(R (R Z7453 u16 16) u80 80),(R u8 Z258 8)⟩,⟨(R u24 Z1108 24),Z5067,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5521,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2714 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z495,Z4288,(R Z7850 u64 64),Z495⟩,⟨Z1322,(R (R Z5182 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u8 Z2050 8),Z5658,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2890 u88 88),Z6570,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z605,(R Z4616 u126 126),Z605,Z605⟩,⟨Z1421,(R Z5287 u103 103),Z1421,Z1421⟩,⟨(R u109 Z2314 109),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3325,Z6807,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,Z7224,(R u65 Z68 65)⟩,⟨Z988,Z4975,Z988,Z988⟩,⟨(R u93 Z1593 93),Z5426,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z6140,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z298,Z4072,(R (R Z7481 u16 16) u80 80),Z298⟩,⟨(R u24 Z1149 24),Z5096,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z1905 109),Z5554,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,Z6350,Z2772,Z2772⟩⟩,⟨⟨Z512,(R Z4362 u126 126),Z512,Z512⟩,⟨Z1349,Z5204,Z1349,Z1349⟩,⟨Z2136,(R (R Z5701 u63 63) u127 127),Z2136,Z2136⟩,⟨Z2992,Z6624,Z2992,Z2992⟩⟩,⟨⟨(R Z695 u16 16),(R Z4668 u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1444,Z5320,Z1444,Z1444⟩,⟨(R u45 Z2331 45),Z5886,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3399,(R Z6862 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,Z7344,(R u65 Z116 65)⟩,⟨Z1004,Z5007,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5452 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6196,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4130,Z7558,(R u8 Z354 8)⟩,⟨Z1200,Z5122,Z1200,Z1200⟩,⟨Z1957,(R (R Z5580 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2817,Z6412,Z2817,Z2817⟩⟩,⟨⟨Z546,Z4434,Z546,Z546⟩,⟨Z1380,Z5228,Z1380,Z1380⟩,⟨Z2203,(R (R Z5737 u63 63) u127 127),Z2203,Z2203⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6716 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4731 u63 63) u126 126) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1475 29),Z5346,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,Z5988,Z2382,Z2382⟩,⟨Z3463,(R (R Z6944 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R Z7074 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z922,(R Z4935 u126 126),Z922,Z922⟩,⟨(R u29 Z1501 29),Z5385,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2469,(R (R Z6042 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u100 Z187 100),Z3820,(R (R Z7435 u16 16) u80 80),(R u100 Z187 100)⟩,⟨Z1042,(R (R Z5046 u63 63) u127 127),Z1042,Z1042⟩,⟨(R Z1789 u36 36),Z5495,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2626,(R (R Z6294 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z460,Z4238,(R Z7775 u64 64),Z460⟩,⟨Z1254,(R Z5165 u103 103),Z1254,Z1254⟩,⟨Z1999,Z5633,Z1999,Z1999⟩,⟨Z2867,Z6528,Z2867,Z2867⟩⟩,⟨⟨(R Z586 u16 16),(R Z4546 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1409,Z5262,Z1409,Z1409⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5812 u126 126),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z6782 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R Z7169 u64 64),(R u1 Z40 1)⟩,⟨Z967,Z4959,Z967,Z967⟩,⟨Z1553,Z5404,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3876,(R (R (R Z7460 u16 16) u64 64) u80 80),Z267⟩,⟨Z1128,Z5073,Z1128,Z1128⟩,⟨(R u100 Z1856 100),(R Z5530 u126 126),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2742,(R (R Z6330 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z499,(R (R Z4310 u63 63) u127 127),Z499,Z499⟩,⟨Z1329,(R Z5188 u126 126),Z1329,Z1329⟩,⟨Z2070,Z5674,Z2070,Z2070⟩,⟨(R u113 Z2933 113),Z6584,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4624 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1425,(R (R Z5297 u63 63) u127 127),Z1425,Z1425⟩,⟨(R u109 Z2318 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,Z6816,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z7254,Z88⟩,⟨Z992,Z4980,Z992,Z992⟩,⟨Z1645,Z5432,Z1645,Z1645⟩,⟨(R u49 Z2530 49),Z6154,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z309 8),Z4088,(R (R Z7486 u16 16) u80 80),(R u8 Z309 8)⟩,⟨(R u24 Z1158 24),Z5103,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1930,(R Z5560 u103 103),Z1930,Z1930⟩,⟨(R Z2781 u126 126),Z6364,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z521,(R (R Z4368 u63 63) u127 127),Z521,Z521⟩,⟨Z1354,Z5211,Z1354,Z1354⟩,⟨(R Z2159 u44 44),Z5720,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2996 u124 124),Z6664,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4688 u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1451,(R Z5325 u126 126),Z1451,Z1451⟩,⟨(R u45 Z2335 45),Z5960,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3433,(R Z6900 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,Z7375,(R u65 Z126 65)⟩,⟨(R u24 Z1008 24),(R Z5021 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1712,Z5458,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6216,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z360 8),Z4156,Z7608,(R u8 Z360 8)⟩,⟨(R u24 Z1205 24),Z5127,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1967,Z5587,Z1967,Z1967⟩,⟨(R Z2836 u103 103),Z6420,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z554,Z4452,Z554,Z554⟩,⟨Z1385,(R Z5233 u126 126),Z1385,Z1385⟩,⟨(R Z2210 u44 44),(R (R Z5746 u63 63) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3054 60),Z6735,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z776,Z4906,Z776,Z776⟩,⟨(R u93 Z1485 93),Z5352,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2393 45),Z5996,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3488,Z6982,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R (R Z7080 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z930,Z4940,Z930,Z930⟩,⟨(R u29 Z1505 29),(R Z5390 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2478 108),Z6060,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,(R (R Z7441 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R Z5052 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),(R (R Z5502 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u100 Z2664 100),(R (R Z6306 u16 16) u80 80),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z475,(R (R Z4251 u63 63) u127 127),(R Z7807 u64 64),Z475⟩,⟨(R u93 Z1286 93),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2033,Z5639,Z2033,Z2033⟩,⟨Z2872,Z6538,Z2872,Z2872⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4552 u63 63) u127 127),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1413,(R (R Z5267 u63 63) u127 127),Z1413,Z1413⟩,⟨(R (R u108 Z2291 108) u124 124),(R (R Z5821 u103 103) u126 126),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z6787 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R (R Z7191 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z971,(R Z4964 u126 126),Z971,Z971⟩,⟨(R u29 Z1564 29),(R Z5413 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z6120,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z290,Z3881,(R (R Z7465 u16 16) u80 80),Z290⟩,⟨Z1140,Z5081,Z1140,Z1140⟩,⟨(R u100 Z1860 100),Z5535,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2750,(R (R Z6338 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z504,Z4318,Z504,Z504⟩,⟨Z1335,Z5194,Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R Z5682 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z6596,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4644 u103 103) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1429 60),(R (R Z5306 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2322 109),Z5853,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,Z6833,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,Z7290,(R u1 Z92 1)⟩,⟨(R u24 Z996 24),Z4991,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5437,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R Z6168 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,(R Z4114 u126 126),Z7495,Z340⟩,⟨Z1191,Z5109,Z1191,Z1191⟩,⟨Z1940,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1940,Z1940⟩,⟨(R Z2785 u126 126),Z6380,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z531,Z4396,Z531,Z531⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨(R u108 Z2174 108),(R Z5726 u103 103),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u60 Z3002 60),Z6680,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z722,(R Z4702 u126 126),Z722,Z722⟩,⟨(R Z1462 u124 124),Z5334,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2339 45),Z5968,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3451,(R (R Z6932 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R (R Z7405 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1019,(R (R Z5028 u63 63) u127 127),Z1019,Z1019⟩,⟨(R Z1736 u36 36),(R (R Z5463 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2590 49),(R Z6232 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4182 u126 126),Z7630,(R u24 (R u8 Z369 8) 24)⟩,⟨(R u24 Z1210 24),Z5139,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1971,Z5602,Z1971,Z1971⟩,⟨Z2840,Z6436,Z2840,Z2840⟩⟩,⟨⟨Z558,(R (R Z4466 u63 63) u127 127),Z558,Z558⟩,⟨Z1391,Z5242,Z1391,Z1391⟩,⟨(R u108 Z2222 108),(R Z5790 u103 103),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6747 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4912,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1489 93),Z5359,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z6008,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3498,(R Z6991 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,Z7101,(R u65 Z30 65)⟩,⟨Z934,Z4947,Z934,Z934⟩,⟨(R u29 Z1509 29),(R (R Z5395 u103 103) u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2502 49),Z6080,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R (R Z7448 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1095,Z5058,Z1095,Z1095⟩,⟨(R u100 Z1848 100),Z5509,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2673 100),(R (R Z6312 u16 16) u80 80),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z488,Z4258,Z7834,Z488⟩,⟨(R u93 Z1299 93),(R (R Z5177 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2040 8),(R Z5648 u126 126),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2880,Z6556,Z2880,Z2880⟩⟩,⟨⟨(R u108 Z595 108),Z4604,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u60 Z1417 60),Z5280,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3319,Z6801,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R (R Z7199 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z983,Z4970,Z983,Z983⟩,⟨(R u93 Z1581 93),Z5420,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6132,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4058,(R (R Z7476 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R Z1145 u88 88),(R (R Z5087 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5540 u126 126),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2757,(R (R Z6343 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z508,(R Z4340 u103 103),Z508,Z508⟩,⟨Z1345,Z5199,Z1345,Z1345⟩,⟨(R u109 Z2121 109),(R (R Z5692 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2959 60),Z6612,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z671,Z4652,Z671,Z671⟩,⟨(R u60 Z1433 60),Z5313,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2326 109),(R (R Z5865 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3392,Z6837,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R (R Z7299 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u24 Z1000 24),(R (R Z5001 u63 63) u127 127),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5442 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6182,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4119 u63 63) u127 127),Z7517,(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1196 u88 88),Z5116,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1946,Z5573,Z1946,Z1946⟩,⟨Z2803,Z6392,Z2803,Z2803⟩⟩,⟨⟨Z541,(R (R Z4418 u63 63) u127 127),Z541,Z541⟩,⟨Z1369,(R (R Z5221 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u108 Z2178 108),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3025 u63 63),(R Z6700 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4714 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5339 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),Z5976,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3456,(R (R Z6938 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3793,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u8 Z158 8)⟩,⟨Z1030,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1030,Z1030⟩,⟨(R u100 Z1751 100),(R Z5482 u103 103),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2604 113),Z6244,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4188 u63 63) u127 127),Z7697,(R u65 Z434 65)⟩,⟨(R u24 Z1214 24),Z5143,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1975,Z5620,Z1975,Z1975⟩,⟨Z2846,Z6496,Z2846,Z2846⟩⟩,⟨⟨Z562,Z4498,Z562,Z562⟩,⟨Z1395,Z5249,Z1395,Z1395⟩,⟨Z2235,Z5796,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6761,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4919 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),Z5366,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6018,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3545,(R (R Z7053 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R (R Z7071 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z908,Z4928,Z908,Z908⟩,⟨(R u93 Z1498 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6028 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z181,Z3813,(R (R Z7420 u16 16) u80 80),Z181⟩,⟨(R Z1038 u88 88),Z5042,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1783,(R Z5492 u126 126),Z1783,Z1783⟩,⟨(R u113 Z2615 113),Z6280,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4218,Z7710,(R u65 Z452 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5161,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1989,(R Z5626 u103 103),Z1989,Z1989⟩,⟨(R u24 Z2856 24),Z6516,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z568,Z4528,Z568,Z568⟩,⟨Z1406,Z5259,Z1406,Z1406⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5807,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3182 u64 64),(R Z6778 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7126,(R u1 Z37 1)⟩,⟨Z959,Z4955,Z959,Z959⟩,⟨(R u93 Z1531 93),(R Z5401 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6102,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3873,(R (R Z7457 u16 16) u80 80),(R u8 Z261 8)⟩,⟨(R u24 Z1111 24),Z5069,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5524 u103 103),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2719 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z496,Z4298,Z496,Z496⟩,⟨Z1323,Z5183,Z1323,Z1323⟩,⟨(R Z2051 u36 36),Z5659,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R Z2891 u88 88),Z6572,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4618 u63 63) u127 127),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u60 Z1422 60),(R Z5288 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2315 109),(R (R (R (R Z5837 u63 63) u103 103) u126 126) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3327,Z6810,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3682,Z7240,(R u65 Z69 65)⟩,⟨Z989,(R Z4977 u126 126),Z989,Z989⟩,⟨Z1606,Z5427,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6146,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z299 u72 72),Z4073,(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z299 u72 72)⟩,⟨(R u24 Z1151 24),Z5098,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z1906 109),Z5555,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,Z6352,Z2773,Z2773⟩⟩,⟨⟨Z517,(R Z4364 u126 126),Z517,Z517⟩,⟨Z1350,(R (R Z5207 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2144,(R (R Z5704 u63 63) u127 127),Z2144,Z2144⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6628 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z696,(R (R Z4670 u63 63) u127 127),Z696,Z696⟩,⟨Z1445,Z5321,Z1445,Z1445⟩,⟨(R u45 Z2332 45),Z5910,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3417,(R Z6873 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z7345,(R u65 Z117 65)⟩,⟨Z1005,Z5008,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5453 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,Z6204,Z2575,Z2575⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4132,Z7564,(R u24 (R u8 Z356 8) 24)⟩,⟨(R u24 Z1202 24),Z5123,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1962,(R Z5582 u126 126),Z1962,Z1962⟩,⟨Z2820,Z6414,Z2820,Z2820⟩⟩,⟨⟨Z548,Z4436,Z548,Z548⟩,⟨Z1381,Z5229,Z1381,Z1381⟩,⟨Z2204,Z5738,Z2204,Z2204⟩,⟨(R Z3049 u124 124),(R Z6730 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4732 u63 63) u126 126) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1476 29),Z5347,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),Z5990,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3464,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R (R Z7076 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z923,(R (R Z4936 u63 63) u127 127),Z923,Z923⟩,⟨(R u29 Z1502 29),Z5386,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 Z2472 108),(R (R Z6043 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z188 u72 72),Z3821,(R (R Z7436 u16 16) u80 80),(R Z188 u72 72)⟩,⟨(R u29 Z1044 29),Z5047,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1799 100),(R (R Z5498 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2628,(R (R Z6296 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z466,(R Z4246 u126 126),Z7794,Z466⟩,⟨(R u29 Z1255 29),(R Z5166 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2001,(R Z5636 u126 126),Z2001,Z2001⟩,⟨Z2868,(R Z6532 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4549 u63 63) u127 127),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1410,Z5263,Z1410,Z1410⟩,⟨(R u108 Z2281 108),(R (R Z5813 u63 63) u127 127),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z6783 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R (R Z7173 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z968,Z4960,Z968,Z968⟩,⟨(R u29 Z1554 29),(R (R Z5407 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6114,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,Z3877,(R (R Z7462 u16 16) u80 80),Z281⟩,⟨Z1131,Z5075,Z1131,Z1131⟩,⟨(R u100 Z1857 100),(R (R Z5531 u63 63) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2745,(R (R Z6332 u16 16) u80 80),Z2745,Z2745⟩⟩,⟨⟨Z501,(R (R Z4312 u63 63) u127 127),Z501,Z501⟩,⟨Z1330,(R (R Z5189 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u100 Z2073 100),Z5675,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u113 Z2934 113),Z6586,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R Z4627 u103 103),Z618,Z618⟩,⟨(R u60 Z1426 60),Z5298,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2319 109),(R Z5848 u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,(R Z6817 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,Z7269,(R u1 Z89 1)⟩,⟨Z993,Z4985,Z993,Z993⟩,⟨(R (R Z1653 u80 80) u88 88),Z5434,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6156,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4092 u103 103),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u8 Z310 8)⟩,⟨Z1186,Z5104,Z1186,Z1186⟩,⟨Z1931,(R Z5561 u103 103),Z1931,Z1931⟩,⟨(R Z2782 u126 126),Z6366,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z522,Z4378,Z522,Z522⟩,⟨Z1355,Z5213,Z1355,Z1355⟩,⟨(R Z2160 u44 44),(R Z5723 u126 126),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2997 u126 126),Z6668,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4690 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1453,(R (R Z5326 u63 63) u127 127),Z1453,Z1453⟩,⟨(R u45 Z2336 45),Z5962,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3434,(R (R Z6902 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R (R Z7398 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1009,Z5023,Z1009,Z1009⟩,⟨(R Z1733 u36 36),Z5459,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2587 49),Z6220,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4160 u103 103),(R Z7611 u64 64),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u24 Z1206 24),Z5131,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1968,Z5593,Z1968,Z1968⟩,⟨(R (R Z2837 u103 103) u127 127),Z6426,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z555,Z4454,Z555,Z555⟩,⟨Z1388,(R (R Z5234 u63 63) u127 127),Z1388,Z1388⟩,⟨(R Z2211 u44 44),(R Z5748 u126 126),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3056 60),Z6737,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4907,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),Z5354,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z5998,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3489,Z6984,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z931,Z4941,Z931,Z931⟩,⟨(R u29 Z1506 29),(R Z5391 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2485 u80 80),Z6064,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R (R Z7442 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R (R Z5053 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1845 100),(R Z5504 u126 126),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2666 100),(R (R Z6308 u16 16) u80 80),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z478,(R (R Z4252 u63 63) u127 127),Z7808,Z478⟩,⟨(R u93 Z1287 93),Z5173,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2034 8),(R (R Z5642 u63 63) u127 127),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2874,Z6540,Z2874,Z2874⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4592 u103 103),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1414,(R Z5277 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2297 45),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z6790 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R (R Z7194 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z979,(R (R Z4965 u63 63) u127 127),Z979,Z979⟩,⟨(R u29 Z1565 29),(R (R Z5414 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),Z6126,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z291,Z3938,(R (R Z7466 u16 16) u80 80),Z291⟩,⟨(R Z1142 u88 88),Z5083,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5536,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2751,(R (R Z6340 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨Z505,Z4322,Z505,Z505⟩,⟨Z1336,Z5195,Z1336,Z1336⟩,⟨(R u109 Z2110 109),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2947 60),(R Z6600 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1430,(R Z5308 u126 126),Z1430,Z1430⟩,⟨(R u109 Z2323 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,Z6834,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R Z7291 u64 64),(R u1 Z99 1)⟩,⟨Z997,Z4995,Z997,Z997⟩,⟨(R (R Z1657 u80 80) u88 88),Z5438,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z6172,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z343,(R Z4116 u126 126),Z7498,Z343⟩,⟨Z1192,Z5110,Z1192,Z1192⟩,⟨Z1942,Z5567,Z1942,Z1942⟩,⟨(R Z2786 u126 126),Z6384,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z532,Z4406,Z532,Z532⟩,⟨Z1359,Z5217,Z1359,Z1359⟩,⟨(R u108 Z2175 108),(R Z5727 u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u60 Z3007 60),(R Z6688 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z724,(R (R Z4706 u63 63) u127 127),Z724,Z724⟩,⟨(R Z1463 u124 124),Z5335,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2356 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3452,(R (R Z6933 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3767,(R (R Z7406 u16 16) u80 80),Z139⟩,⟨Z1023,(R Z5030 u103 103),Z1023,Z1023⟩,⟨Z1737,Z5476,Z1737,Z1737⟩,⟨(R u49 Z2591 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4184 u126 126),(R Z7631 u64 64),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z5140 u103 103),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1972,Z5603,Z1972,Z1972⟩,⟨Z2841,Z6440,Z2841,Z2841⟩⟩,⟨⟨Z559,(R (R Z4467 u63 63) u127 127),Z559,Z559⟩,⟨Z1392,(R Z5245 u126 126),Z1392,Z1392⟩,⟨(R u108 Z2223 108),(R Z5791 u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z6749 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4915,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1490 93),(R Z5361 u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),Z6012,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3500,(R Z7015 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3618,Z7103,(R u65 Z31 65)⟩,⟨Z936,Z4948,Z936,Z936⟩,⟨(R u29 Z1510 29),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z6084,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3861,(R (R Z7450 u16 16) u80 80),Z244⟩,⟨(R u24 Z1096 24),Z5060,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5515,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R Z2676 u124 124),(R (R Z6313 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z489,Z4262,(R Z7836 u64 64),Z489⟩,⟨Z1304,Z5178,Z1304,Z1304⟩,⟨Z2044,(R (R Z5649 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2883,Z6560,Z2883,Z2883⟩⟩,⟨⟨Z599,Z4606,Z599,Z599⟩,⟨Z1418,(R Z5283 u126 126),Z1418,Z1418⟩,⟨(R u45 Z2306 45),(R Z5828 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3320,Z6803,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R (R Z7200 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z984,(R Z4971 u103 103),Z984,Z984⟩,⟨(R u93 Z1582 93),(R Z5423 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6134,Z2522,Z2522⟩⟩,⟨⟨(R Z295 u72 72),Z4062,(R (R Z7477 u16 16) u80 80),(R Z295 u72 72)⟩,⟨Z1146,Z5088,Z1146,Z1146⟩,⟨(R u100 Z1867 100),(R (R Z5541 u63 63) u127 127),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2763,(R (R Z6344 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z509,Z4344,Z509,Z509⟩,⟨Z1346,(R Z5200 u103 103),Z1346,Z1346⟩,⟨(R u109 Z2122 109),Z5693,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),Z6614,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4656,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1440,Z5314,Z1440,Z1440⟩,⟨(R u109 Z2328 109),(R (R (R Z5868 u63 63) u126 126) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3393,(R Z6838 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R (R Z7304 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u24 Z1001 24),(R Z5004 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5443,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6184,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4120 u63 63) u127 127),Z7528,(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1197 u88 88),Z5118,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1948,(R (R Z5576 u63 63) u127 127),Z1948,Z1948⟩,⟨(R Z2808 u63 63),(R Z6398 u64 64),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z543,(R (R Z4420 u63 63) u127 127),Z543,Z543⟩,⟨Z1370,Z5222,Z1370,Z1370⟩,⟨Z2182,Z5733,Z2182,Z2182⟩,⟨Z3041,Z6704,Z3041,Z3041⟩⟩,⟨⟨(R Z748 u16 16),(R Z4716 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1469 29),Z5340,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),Z5978,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,(R (R Z6940 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3794,(R (R Z7412 u16 16) u80 80),(R Z165 u36 36)⟩,⟨Z1031,Z5037,Z1031,Z1031⟩,⟨(R u100 Z1753 100),(R Z5483 u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2605 113),Z6252,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4194,Z7701,(R u65 Z440 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5144,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1976,Z5621,Z1976,Z1976⟩,⟨(R u24 Z2847 24),Z6500,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z563,(R (R Z4510 u63 63) u127 127),Z563,Z563⟩,⟨Z1396,(R Z5250 u103 103),Z1396,Z1396⟩,⟨Z2241,(R Z5800 u126 126),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6763 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z883,(R (R Z4920 u63 63) u127 127),Z883,Z883⟩,⟨(R u93 Z1494 93),Z5367,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6020,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3547,Z7057,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35140 ok35140)
