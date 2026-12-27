import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s16785 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1134992876326207516) (lf 155659) (lf 155659)) (node (lf 59926403915789) (lf 8707601871202370748430) (lf 59926403915789) (lf 59926403915789)) (lf 119311441649815) (lf 3359007)) (node (node (lf 13490135177) (lf 963870381587218472) (lf 13490135177) (lf 13490135177)) (node (lf 31339772813337) (lf 135256305746036) (lf 31339772813337) (lf 31339772813337)) (lf 778271) (lf 3342691)) (node (node (lf 99516339626117) (lf 1135030259721961518) (lf 99516339626117) (lf 99516339626117)) (lf 1441187619047702584) (lf 16577781959) (lf 1335340)) (node (node (lf 1269899) (lf 16846028880) (lf 1269899) (lf 1269899)) (lf 119310502109321) (lf 135805928259798) (lf 83565971079192))) (node (node (node (lf 1409359877) (lf 7896125283639350624284) (lf 1409359877) (lf 1409359877)) (node (lf 12282405043) (lf 114360215797796) (lf 12282405043) (lf 12282405043)) (lf 15101272279) (lf 3277107)) (node (node (lf 112710479093899) (lf 98959536537644) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825541145) (lf 8560262117887677497380) (lf 3825541145) (lf 3825541145)) (lf 141302345474257) (lf 3416479)) (node (node (lf 87421443301511) (lf 138550545711156) (lf 87421443301511) (lf 87421443301511)) (lf 97926681079912863791333380) (lf 13429720636300764741676) (lf 524323)) (node (node (lf 999903581552459926) (lf 118756383326216) (lf 999903581552459926) (lf 999903581552459926)) (lf 59928551661581) (lf 1693418338057388088) (lf 810731500105793560))) (node (node (node (lf 13221666949) (lf 10603577374) (lf 13221666949) (lf 13221666949)) (node (lf 134702322573477) (lf 114361557975096) (lf 134702322573477) (lf 134702322573477)) (lf 1827037) (lf 3547567)) (node (node (lf 1712271) (lf 524332) (lf 1712271) (lf 1712271)) (node (lf 1548443) (lf 7674737355146901635140) (lf 1548443) (lf 1548443)) (lf 1925315) (lf 107212584779800)) (node (node (lf 1253401) (lf 9298122883533751631926) (lf 1253401) (lf 1253401)) (lf 963880284776317062) (lf 17248886993) (lf 1135019264605519939)) (node (node (lf 125356406513826) (lf 8560172030501967134728) (lf 125356406513826) (lf 125356406513826)) (lf 184724396580936) (lf 17249042656) (lf 7896125281440327368728))) (node (node (node (lf 11208351879) (lf 109961766567966) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855638) (lf 17181491270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1843421) (lf 3490135)) (node (node (lf 29139004497941) (lf 100059853537326) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107741) (lf 9076770976141740277840) (lf 8389107741) (lf 8389107741)) (lf 16443547845) (lf 13087506460)) (node (node (lf 119309428007063) (lf 123158724870216) (lf 119309428007063) (lf 119309428007063)) (lf 57729796874309) (lf 16443662517) (lf 85772107743256)) (node (node (lf 31338833174537) (lf 90169349013516) (lf 31338833174537) (lf 31338833174537)) (lf 14564237461) (lf 3162383) (lf 10469310492)))) (node (node (node (node (lf 1138821) (lf 9297969746852769595420) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059404) (lf 90169885884436) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 9076770979996205891734) (lf 3178789)) (node (node (lf 13624254603) (lf 123151745286184) (lf 13624254603) (lf 13624254603)) (node (lf 4362543159) (lf 8707610890496253411364) (lf 4362543159) (lf 4362543159)) (lf 1843297) (lf 3244399)) (node (node (lf 17044108140563) (lf 7896026217641687826484) (lf 17044108140563) (lf 17044108140563)) (lf 175926223011896) (lf 7047274537) (lf 1335342)) (node (node (lf 10478164998020038606860) (lf 16510050422) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 8560262142083443769540) (lf 7986913385) (lf 10200907800))) (node (node (node (lf 2483134469) (lf 138548935098396) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 134151425392676) (lf 1482805) (lf 1482805)) (lf 123709622509721) (lf 3408183)) (node (node (lf 112710479093893) (lf 123151745138732) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416630936) (lf 1153051257985663012) (lf 12416630936) (lf 12416630936)) (lf 1153045214564942032) (lf 3539325)) (node (node (lf 118207768879239) (lf 12214337590) (lf 118207768879239) (lf 118207768879239)) (lf 13490495621) (lf 7449960495) (lf 138546787147840)) (node (node (lf 352291) (lf 6125057697579801018376) (lf 352291) (lf 352291)) (lf 130305886822541) (lf 2072701) (lf 9297969744653746339864))) (node (node (node (lf 1543577607) (lf 7527082316872943042590) (lf 1543577607) (lf 1543577607)) (node (lf 134702591025301) (lf 135252279214136) (lf 134702591025301) (lf 134702591025301)) (lf 1827019) (lf 3260741)) (node (node (lf 114358739894408) (lf 13422362668) (lf 114358739894408) (lf 114358739894408)) (node (lf 1466539) (lf 7969930296323065118788) (lf 1466539) (lf 1466539)) (lf 7315726437) (lf 10201096216)) (node (node (lf 31337759301641) (lf 13690830912) (lf 31337759301641) (lf 31337759301641)) (lf 1646665) (lf 1153052362330144976) (lf 15033983072)) (node (node (lf 1368103) (lf 8560181037701221892104) (lf 1368103) (lf 1368103)) (lf 14027432137) (lf 3227907) (lf 138548666662936))) (node (node (node (lf 13356032135) (lf 9298077834343338311710) (lf 13356032135) (lf 13356032135)) (node (lf 105015777091751) (lf 17181573200) (lf 105015777091751) (lf 105015777091751)) (lf 1810637) (lf 3539291)) (node (node (lf 86321931657363) (lf 109955995140142) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362592311) (lf 1153052362329145452) (lf 4362592311) (lf 4362592311)) (lf 7047274567) (lf 878301993499017246)) (node (node (lf 828746454143238280) (lf 138552156323916) (lf 828746454143238280) (lf 828746454143238280)) (lf 57729259970569) (lf 1135041812513980596) (lf 711652306961285144)) (node (node (lf 57728185999397) (lf 127552744914956) (lf 57728185999397) (lf 57728185999397)) (lf 990910679371776148) (lf 3277077) (lf 810733698323677212)))) (node (node (node (node (lf 1204359) (lf 7896026204447548293148) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 90170020102166) (lf 61026049777679) (lf 61026049777679)) (lf 6510288983) (lf 3162407)) (node (node (lf 42333143932939) (lf 1135017065582231592) (lf 42333143932939) (lf 42333143932939)) (node (lf 35737953542169) (lf 9076626836764408348708) (lf 35737953542169) (lf 35737953542169)) (lf 1585320401457348688) (lf 3408249)) (node (node (lf 47832447000599) (lf 1008905279020466228) (lf 47832447000599) (lf 47832447000599)) (lf 680003) (lf 128108541542600) (lf 963877534721294388)) (node (node (lf 990895282651873428) (lf 76974940848136) (lf 990895282651873428) (lf 990895282651873428)) (lf 8560262142083443753096) (lf 7986815033) (lf 819738698689396760))) (node (node (node (lf 4630814725) (lf 963857187447570462) (lf 4630814725) (lf 4630814725)) (node (lf 64324987412501) (lf 118758396592166) (lf 64324987412501) (lf 64324987412501)) (lf 14564270233) (lf 3522875)) (node (node (lf 25840603750407) (lf 12080021548) (lf 25840603750407) (lf 25840603750407)) (node (lf 499739) (lf 1153051258119880742) (lf 499739) (lf 499739)) (lf 106994141370981130044981282) (lf 3441023)) (node (node (lf 118209782145171) (lf 109963377180726) (lf 118209782145171) (lf 118209782145171)) (lf 1630279) (lf 1958125) (lf 13422362691)) (node (node (lf 1400995) (lf 6789149491433807593480) (lf 1400995) (lf 1400995)) (lf 8707854109071898132620) (lf 9445872513900345131228) (lf 8264961083723387158552))) (node (node (node (lf 2617368583) (lf 7527091324072197799966) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424759956) (lf 118760409858116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9224371956932425629850) (lf 3227975)) (node (node (lf 3422740499) (lf 1135019264605519916) (lf 3422740499) (lf 3422740499)) (node (lf 4362575917) (lf 1153040265016705092) (lf 4362575917) (lf 4362575917)) (lf 7315693637) (lf 1134990677303123992)) (node (node (lf 48929945329673) (lf 14362001472) (lf 48929945329673) (lf 48929945329673)) (lf 40136939708425) (lf 2007157) (lf 1008923977362178134)) (node (node (lf 88859811120682653817520134) (lf 8560262102494514708488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 15101206729) (lf 3416479) (lf 7526983236581629083676))) (node (node (node (lf 9740205152082650513412) (lf 360488) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 135801968320663) (lf 129757942218856) (lf 135801968320663) (lf 135801968320663)) (lf 14832738461) (lf 3440993)) (node (node (lf 10537312403) (lf 138546787123246) (lf 10537312403) (lf 10537312403)) (lf 4228309039) (lf 7449927719) (lf 963857187447791646)) (node (node (lf 972878684850651272) (lf 138552827412566) (lf 972878684850651272) (lf 972878684850651272)) (lf 57730333745161) (lf 974935) (lf 7379409281792660979736)) (node (node (lf 10920940896786378440740) (lf 1153012773467504652) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 1098999269854576788) (lf 3326231) (lf 963856087935975452)))) (node (node (node (node (lf 1597579) (lf 963856087936139292) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 91270471270436) (lf 3691421747) (lf 3691421747)) (lf 6510288969) (lf 3391789)) (node (node (lf 42334217805837) (lf 14362001448) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 8560172045895129923620) (lf 3825639449) (lf 3825639449)) (lf 141302345490649) (lf 3187075)) (node (node (lf 84023517546404981246148614) (lf 7896125296833490157620) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1728707) (lf 68726792478765) (lf 963870381587324982)) (node (node (lf 10551960982613777399830) (lf 101164197019656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1679437) (lf 7852466233) (lf 963853888912736280))) (node (node (node (lf 10000375941) (lf 1008893184392396830) (lf 10000375941) (lf 10000375941)) (node (lf 93089501971846011145191444) (lf 135251071254566) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 761939) (lf 3440961)) (node (node (lf 10671480967) (lf 100059853537324) (lf 10671480967) (lf 10671480967)) (node (lf 11584834534455200006170) (lf 7969930289725995352120) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1925351) (lf 702645109250031640)) (node (node (lf 118209782145159) (lf 117659958689846) (lf 118209782145159) (lf 118209782145159)) (lf 98531217821732469624815622) (lf 17248919785) (lf 13690830883)) (node (node (lf 55528894341157) (lf 9076626821371245559816) (lf 55528894341157) (lf 55528894341157)) (lf 53331750395977) (lf 210014640652350) (lf 1008889885857677336))) (node (node (node (lf 10134560903) (lf 10603724830) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 114362497499206) (lf 1499191) (lf 1499191)) (lf 6510321693) (lf 3211601)) (node (node (lf 7748434236364146507923) (lf 1008923970718318636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074909) (lf 8560262136579375169606) (lf 4094074909) (lf 4094074909)) (lf 15638241477) (lf 918820090991370268)) (node (node (lf 10330573028832560971784) (lf 1135024762163740736) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 57730333745223) (lf 8389566517) (lf 702645107706527768)) (node (node (lf 1035927981061849222) (lf 1153051256106614792) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1990867) (lf 3178761) (lf 85764994301980))) (node (node (node (lf 110511187370119) (lf 98960341893160) (lf 110511187370119) (lf 110511187370119)) (node (lf 9076653869361651826838) (lf 135255768875116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 794719) (lf 3539297)) (node (node (lf 10537345173) (lf 14362001454) (lf 10537345173) (lf 10537345173)) (lf 516143) (lf 15638257863) (lf 1597480)) (node (node (lf 221195) (lf 16845930564) (lf 221195) (lf 221195)) (lf 119311039013063) (lf 7986798679) (lf 810731499300388888)) (node (node (lf 7181017131) (lf 91268994875406) (lf 7181017131) (lf 7181017131)) (lf 65426915254295) (lf 3391773) (lf 85766202310684))))) (node (node (node (node (node (lf 286739) (lf 810733699129049116) (lf 286739) (lf 286739)) (node (lf 11068316684945203691532) (lf 1153011674090078222) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 9076798002144061571270) (lf 3408159)) (node (node (lf 900803497552822404) (lf 1008906378532012072) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825655861) (lf 17181884534) (lf 3825655861) (lf 3825655861)) (lf 15101321431) (lf 3211625)) (node (node (lf 10537312389) (lf 819754092523339828) (lf 10537312389) (lf 10537312389)) (lf 1441187619047702584) (lf 16577781927) (lf 548908)) (node (node (lf 1286173) (lf 14496784472) (lf 1286173) (lf 1286173)) (lf 128106595131529) (lf 135805928259766) (lf 810731499300421656))) (node (node (node (lf 2483101701) (lf 9298077833243826683932) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 118758262374436) (lf 12148170899) (lf 12148170899)) (lf 14564384969) (lf 3375413)) (node (node (lf 10537246853) (lf 4295344172) (lf 10537246853) (lf 10537246853)) (node (lf 101717107974297) (lf 8707908128071660404772) (lf 101717107974297) (lf 101717107974297)) (lf 141302345441489) (lf 3441021)) (node (node (lf 100615985504407) (lf 8265105214304626065460) (lf 100615985504407) (lf 100615985504407)) (lf 11953940559313576148996) (lf 15906726093) (lf 548928)) (node (node (lf 999903581552459918) (lf 127552476479496) (lf 999903581552459918) (lf 999903581552459918)) (lf 130305886871693) (lf 1693417238545760312) (lf 7379508360984463310872))) (node (node (node (lf 13221798021) (lf 963857187447619614) (lf 13221798021) (lf 13221798021)) (node (lf 103916265447589) (lf 118759604551736) (lf 103916265447589) (lf 103916265447589)) (lf 1810643) (lf 3178821)) (node (node (lf 1155209) (lf 117653516058668) (lf 1155209) (lf 1155209)) (node (lf 1564851) (lf 7969885260326791331908) (lf 1564851) (lf 1564851)) (lf 1925283) (lf 900827138058944536)) (node (node (lf 13745439023113) (lf 13422362688) (lf 13745439023113) (lf 13745439023113)) (lf 1035937878814244998) (lf 2105577) (lf 14362001475)) (node (node (lf 125355399856260) (lf 1153029265873731592) (lf 125355399856260) (lf 125355399856260)) (lf 1513262256791060552) (lf 3162371) (lf 9298077831044803428376))) (node (node (node (lf 13355835527) (lf 7896107270340352737310) (lf 13355835527) (lf 13355835527)) (node (lf 93696104703966975552176150) (lf 118761215164496) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15101305037) (lf 3359067)) (node (node (lf 29138736029701) (lf 12214255662) (lf 29138736029701) (lf 29138736029701)) (node (lf 12685058205) (lf 1153040265822011472) (lf 12685058205) (lf 12685058205)) (lf 16443547813) (lf 963856087936163868)) (node (node (lf 101715094446217) (lf 138551887888456) (lf 101715094446217) (lf 101715094446217)) (lf 44535120437257) (lf 16980549861) (lf 7895909108658213191704)) (node (node (lf 57728185999399) (lf 91268860657676) (lf 57728185999399) (lf 57728185999399)) (lf 16443449493) (lf 3244303) (lf 963856087935942684)))) (node (node (node (node (lf 1204357) (lf 819740898383806492) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856010252) (lf 101165002326036) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 9076798002144061472918) (lf 3195173)) (node (node (lf 7453250302387237781643) (lf 138546787123240) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825655849) (lf 9076545771971115532324) (lf 3825655849) (lf 3825655849)) (lf 53332555800657) (lf 3285391)) (node (node (lf 17044108140551) (lf 8264961099116549947444) (lf 17044108140551) (lf 17044108140551)) (lf 565315) (lf 7047028777) (lf 123151745138723)) (node (node (lf 85837127663780156267462668) (lf 16846340214) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 7969930299079227113608) (lf 7986913369) (lf 963853888912719896))) (node (node (node (lf 4630618117) (lf 8265105201110486532124) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579221) (lf 135250937036836) (lf 31339638579221) (lf 31339638579221)) (lf 119311441666201) (lf 3424567)) (node (node (lf 918820095354028164) (lf 138546786975788) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12416614552) (lf 1153052357497307172) (lf 12416614552) (lf 12416614552)) (lf 1153045214564909264) (lf 3359103)) (node (node (lf 118209782161559) (lf 963870381587300406) (lf 118209782161559) (lf 118209782161559)) (lf 15369609413) (lf 7449927727) (lf 918844288233209928)) (node (node (lf 417827) (lf 6789140484234552836104) (lf 417827) (lf 417827)) (lf 8707854109071898132676) (lf 1711436585663037500) (lf 819738699360550936))) (node (node (node (lf 2617319431) (lf 98966650126366) (lf 2617319431) (lf 2617319431)) (node (lf 134702859460773) (lf 17181376568) (lf 134702859460773) (lf 134702859460773)) (lf 2056415) (lf 3293509)) (node (node (lf 1204243) (lf 1135017065582231596) (lf 1204243) (lf 1204243)) (node (lf 9224227824150015983770) (lf 8560226106682844512324) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7047258181) (lf 13087473688)) (node (node (lf 48929945346057) (lf 963882476215304256) (lf 48929945346057) (lf 48929945346057)) (lf 44535120453701) (lf 7986913395) (lf 16912449571)) (node (node (lf 30239724216359) (lf 1153030365385375752) (lf 30239724216359) (lf 30239724216359)) (lf 15101206733) (lf 3260675) (lf 9298122867041077215256))) (node (node (node (lf 1122313) (lf 117658348077086) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 127557845188696) (lf 101717107859607) (lf 101717107859607)) (lf 2072797) (lf 3318163)) (node (node (lf 99516071190675) (lf 112155286831150) (lf 99516071190675) (lf 99516071190675)) (lf 4362592303) (lf 7047274535) (lf 900827138461597726)) (node (node (lf 972861642219094152) (lf 8265105227498765598796) (lf 972861642219094152) (lf 972861642219094152)) (lf 57730333810761) (lf 2023543) (lf 711652307095502872)) (node (node (lf 57727112224777) (lf 130851279847436) (lf 57727112224777) (lf 57727112224777)) (lf 1098999269854691476) (lf 3162391) (lf 819740897712635932)))) (node (node (node (node (lf 1335431) (lf 9297978754052024352796) (lf 1335431) (lf 1335431)) (node (lf 11142112669538808283150) (lf 108861718052886) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 53332287348761) (lf 3227943)) (node (node (lf 24740957888517) (lf 13690830888) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362543157) (lf 1153022670682914852) (lf 4362543157) (lf 4362543157)) (lf 1585320401457315920) (lf 3424633)) (node (node (lf 30238650327059) (lf 1135006070465888308) (lf 30238650327059) (lf 30238650327059)) (lf 1614019) (lf 7449976939) (lf 1135006070465912884)) (node (node (lf 990895282651873420) (lf 81372987424776) (lf 990895282651873420) (lf 990895282651873420)) (lf 15772262603) (lf 7986683961) (lf 83567179055128))) (node (node (node (lf 9463472261) (lf 1008893184392364062) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864357) (lf 127554489745446) (lf 64325255864357) (lf 64325255864357)) (lf 123709622395033) (lf 3350935)) (node (node (lf 1215988393071165446) (lf 963869282075574316) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 516147) (lf 1153052357631524902) (lf 516147) (lf 516147)) (lf 1892581) (lf 3473791)) (node (node (lf 100615985488007) (lf 112162400469046) (lf 100615985488007) (lf 100615985488007)) (lf 12027736550504451858498) (lf 1958121) (lf 13423370312)) (node (node (lf 1351717) (lf 8560036922513145774088) (lf 1351717) (lf 1351717)) (lf 8707854107422429315212) (lf 9445872513900345000124) (lf 918817891968090136))) (node (node (node (lf 4764852231) (lf 100066161770526) (lf 4764852231) (lf 4764852231)) (node (lf 9002839869819446395028) (lf 127556503011396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1810525) (lf 3260743)) (node (node (lf 10134659219) (lf 14362001452) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 7969930297422576746566) (lf 4362575901) (lf 4362575901)) (lf 7315693605) (lf 878300893853155356)) (node (node (lf 48932092846101) (lf 15033172032) (lf 48932092846101) (lf 48932092846101)) (lf 48933703852103) (lf 8389566579) (lf 1135024762163740739)) (node (node (lf 100066766635142) (lf 1153040260990173192) (lf 100066766635142) (lf 100066766635142)) (lf 1712329) (lf 3449251) (lf 86871887822876))) (node (node (node (lf 79791760605869319544422404) (lf 123151745122344) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7010591510958326464662) (lf 130857453863016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16980353181) (lf 3473761)) (node (node (lf 12147925139) (lf 13690830894) (lf 12147925139) (lf 12147925139)) (lf 4228309023) (lf 7986798663) (lf 1134993975838007326)) (node (node (lf 237595) (lf 138553498501216) (lf 237595) (lf 237595)) (lf 114912455614661) (lf 974903) (lf 86871619387416)) (node (node (lf 10920940896786378440712) (lf 9076626823570268815372) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1761367) (lf 3408153) (lf 1008892084880769052)))) (node (node (node (node (lf 1597587) (lf 1008892084880932892) (lf 1597587) (lf 1597587)) (node (lf 3557187603) (lf 101166076067876) (lf 3557187603) (lf 3557187603)) (lf 53332287234073) (lf 3457325)) (node (node (lf 9887797112474035109892) (lf 15033172008) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737953443865) (lf 9076680879959936892964) (lf 35737953443865) (lf 35737953443865)) (lf 141302345490641) (lf 3219847)) (node (node (lf 87421443301523) (lf 9298077846437966217268) (lf 87421443301523) (lf 87421443301523)) (lf 1613893) (lf 68726792429613) (lf 1135014320695902262)) (node (node (lf 10551960982613777399822) (lf 107761266884616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 59928820162629) (lf 7047159865) (lf 1008889885857529880))) (node (node (node (lf 11074117765) (lf 1134993975837818910) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337380) (lf 17181229094) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 761883) (lf 3473729)) (node (node (lf 86871016292486) (lf 12214255660) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564861) (lf 8560226100085774745656) (lf 1564861) (lf 1564861)) (lf 1990887) (lf 878300893584719896)) (node (node (lf 7895918115861830975622) (lf 123157516910646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 127008023060679) (lf 1941737) (lf 13690830915)) (node (node (lf 88255274378863047984037892) (lf 7305793433487435923464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1513262256791060552) (lf 210014640521278) (lf 109961363914776))) (node (node (node (lf 11208302727) (lf 963857187447767070) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508503) (lf 118760544075846) (lf 65424767508503) (lf 65424767508503)) (lf 8389369933) (lf 3244369)) (node (node (lf 1220629) (lf 1135024762163740716) (lf 1220629) (lf 1220629)) (node (lf 8389107765) (lf 1153040265150922822) (lf 8389107765) (lf 8389107765)) (lf 15638241445) (lf 918841536836894748)) (node (node (lf 84122774184073) (lf 1135030259721961536) (lf 84122774184073) (lf 84122774184073)) (lf 48933166964745) (lf 7852564533) (lf 702645107840745496)) (node (node (lf 31338833174565) (lf 1153052355618258952) (lf 31338833174565) (lf 31338833174565)) (lf 1728659) (lf 3211529) (lf 819740897712603164))) (node (node (node (lf 10268778629) (lf 12080021544) (lf 10268778629) (lf 10268778629)) (node (lf 9076653868811560468630) (lf 17181802604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510338079) (lf 3228003)) (node (node (lf 99516071190661) (lf 15033172014) (lf 99516071190661) (lf 99516071190661)) (lf 516127) (lf 15638257831) (lf 123158389325864)) (node (node (lf 1286299) (lf 13288824902) (lf 1286299) (lf 1286299)) (lf 119310502125705) (lf 7986667575) (lf 83567179005976)) (node (node (lf 128654337392778) (lf 127552879132686) (lf 128654337392778) (lf 128654337392778)) (lf 103367511432038939215151174) (lf 3473693) (lf 918820090991198236))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98966515908636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856059428) (lf 8707908115977032499214) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 8191327264458147414166) (lf 3440927)) (node (node (lf 1006739467) (lf 1135007169977434152) (lf 1006739467) (lf 1006739467)) (node (lf 35737953558569) (lf 6789149506826970382372) (lf 35737953558569) (lf 35737953558569)) (lf 15101321375) (lf 3244397)) (node (node (lf 12147990677) (lf 7527091336166825705524) (lf 12147990677) (lf 12147990677)) (lf 175926223028284) (lf 15503777959) (lf 1597484)) (node (node (lf 10478020865789331144716) (lf 16846225512) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 119311039013001) (lf 135805928128694) (lf 819738698689380376))) (node (node (node (lf 4630585349) (lf 117658213859356) (lf 4630585349) (lf 4630585349)) (node (lf 12282388627) (lf 127554355527716) (lf 12282388627) (lf 12282388627)) (lf 14564384921) (lf 3391797)) (node (node (lf 13758472325) (lf 376876) (lf 13758472325) (lf 13758472325)) (node (lf 12416630964) (lf 1153049058962374692) (lf 12416630964) (lf 12416630964)) (lf 1013431976714764496) (lf 3473789)) (node (node (lf 118208171548823) (lf 9298122882434240004148) (lf 118208171548823) (lf 118208171548823)) (lf 11953940561512599404548) (lf 15906676941) (lf 1597504)) (node (node (lf 303139) (lf 135249057988616) (lf 303139) (lf 303139)) (lf 130306155323589) (lf 2072827) (lf 98966247473176))) (node (node (node (lf 7231862348606289805445) (lf 1008893184392413214) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973625493) (lf 127555697705016) (lf 101716973625493) (lf 101716973625493)) (lf 1810635) (lf 3195205)) (node (node (lf 1712269) (lf 123151745286188) (lf 1712269) (lf 1712269)) (node (lf 1564843) (lf 8560181070686570725444) (lf 1564843) (lf 1564843)) (lf 1990851) (lf 918817891968114712)) (node (node (lf 31337759301653) (lf 963880277192015936) (lf 31337759301653) (lf 31337759301653)) (lf 8486466154191170060422) (lf 1908945) (lf 14362894422)) (node (node (lf 1026919682161262724) (lf 7674737322161552801800) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 123709085556937) (lf 3195139) (lf 117657945423896))) (node (node (node (lf 11208417415) (lf 112160789856286) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407757334) (lf 127557308317776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16980386013) (lf 3391835)) (node (node (lf 29139004465157) (lf 963870381587218478) (lf 29139004465157) (lf 29139004465157)) (node (lf 16980091061) (lf 9076843033735778336848) (lf 16980091061) (lf 16980091061)) (lf 15369543845) (lf 963877533110681628)) (node (node (lf 119307280490633) (lf 117661435084876) (lf 119307280490633) (lf 119307280490633)) (lf 57730333745221) (lf 16980549813) (lf 8264843990133075312664)) (node (node (lf 57727112241161) (lf 108861046964236) (lf 57727112241161) (lf 57727112241161)) (lf 16443285653) (lf 3178773) (lf 1008892084880736284)))) (node (node (node (node (lf 1597573) (lf 7527091322972686172188) (lf 1597573) (lf 1597573)) (node (lf 61026049810471) (lf 118757188632596) (lf 61026049810471) (lf 61026049810471)) (lf 9076798001593970114710) (lf 3227941)) (node (node (lf 1155085) (lf 13422362664) (lf 1155085) (lf 1155085)) (node (lf 3825655833) (lf 1153012775078117412) (lf 3825655833) (lf 3825655833)) (lf 12986944728738600517712) (lf 3482023)) (node (node (lf 30238650343447) (lf 918833285130879028) (lf 30238650343447) (lf 30238650343447)) (lf 581699) (lf 13282128667113555558440) (lf 107214463828020)) (node (node (lf 846763051944411276) (lf 2097307) (lf 846763051944411276) (lf 846763051944411276)) (lf 8560226109437932765320) (lf 7986913337) (lf 1008889885857513496))) (node (node (node (lf 2483200005) (lf 9298122869240100470812) (lf 2483200005) (lf 2483200005)) (node (lf 29140480991253) (lf 17181212708) (lf 29140480991253) (lf 29140480991253)) (lf 15101272265) (lf 3359035)) (node (node (lf 1171471) (lf 819754091852234796) (lf 1171471) (lf 1171471)) (node (lf 516157) (lf 8560118003799113007142) (lf 516157) (lf 516157)) (lf 1153045214430691536) (lf 3383707)) (node (node (lf 100615985488019) (lf 1008906378532094006) (lf 100615985488019) (lf 100615985488019)) (lf 13758931077) (lf 1648378493627318318) (lf 13422362659)) (node (node (lf 1351843) (lf 8560027915313891016712) (lf 1351843) (lf 1351843)) (lf 8117504253868195217548) (lf 1711436585662906428) (lf 7527091320773662916632))) (node (node (node (lf 4764803079) (lf 8264952079822667284510) (lf 4764803079) (lf 4764803079)) (node (lf 134702322458773) (lf 108864805060676) (lf 134702322458773) (lf 134702322458773)) (lf 1826971) (lf 3162439)) (node (node (lf 1543675923) (lf 13690830892) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 1153035866970128452) (lf 1548349) (lf 1548349)) (lf 7047258149) (lf 963853888912908312)) (node (node (lf 48932092846103) (lf 1008918473160097856) (lf 48932092846103) (lf 48932092846103)) (lf 48933166964805) (lf 16577896691) (lf 16912449603)) (node (node (lf 56628003282983) (lf 7969930263337716285448) (lf 56628003282983) (lf 56628003282983)) (lf 1712333) (lf 3293443) (lf 711654506118758428))) (node (node (node (lf 40134926082057) (lf 123155906297886) (lf 40134926082057) (lf 40134926082057)) (node (lf 135802102669479) (lf 135254426697816) (lf 135802102669479) (lf 135802102669479)) (lf 1810589) (lf 3375457)) (node (node (lf 10268876947) (lf 524334) (lf 10268876947) (lf 10268876947)) (lf 4362592287) (lf 7986864231) (lf 10603749406)) (node (node (lf 972878684850667668) (lf 9298122895628379537484) (lf 972878684850667668) (lf 972878684850667668)) (lf 48933703852041) (lf 974963) (lf 6641539518842936737816)) (node (node (lf 57728185999369) (lf 135249326424076) (lf 57728185999369) (lf 57728185999369)) (lf 1098997070428668052) (lf 3211543) (lf 918820090991181852)))) (node (node (node (node (lf 1597575) (lf 918820090991345692) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852390) (lf 135249997512726) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 5973401673) (lf 3326247)) (node (node (lf 42333143932933) (lf 963882476215304232) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339638497305) (lf 7305793448880598712356) (lf 31339638497305) (lf 31339638497305)) (lf 1585320401323098192) (lf 3449251)) (node (node (lf 47830836371475) (lf 109963242962996) (lf 47830836371475) (lf 47830836371475)) (lf 1630403) (lf 15906726091) (lf 1135014320561684532)) (node (node (lf 8117414155484147122316) (lf 90169080578056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 13758980235) (lf 7852597337) (lf 918817891967942680))) (node (node (node (lf 11074084997) (lf 900806791724892190) (lf 11074084997) (lf 11074084997)) (node (lf 64325255864341) (lf 129753513033766) (lf 64325255864341) (lf 64325255864341)) (lf 1008925627905540248) (lf 3375425)) (node (node (lf 1215997189164187654) (lf 1008905279020367916) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 516123) (lf 8560172056890246201400) (lf 516123) (lf 516123)) (lf 1925349) (lf 3506559)) (node (node (lf 118208171532423) (lf 7896125297933001785398) (lf 118208171532423) (lf 118208171532423)) (lf 12027664485213765386246) (lf 2105583) (lf 1135017065582231619)) (node (node (lf 29140078370853) (lf 8707610875103090622472) (lf 29140078370853) (lf 29140078370853)) (lf 8707854109071898083468) (lf 9445872513899808129212) (lf 10201071640))) (node (node (node (lf 4764917767) (lf 8264961087021922041886) (lf 4764917767) (lf 4764917767)) (node (lf 9002857884217955877012) (lf 135253084520516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510321741) (lf 3342663)) (node (node (lf 14161191059) (lf 15033172012) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 8560226107782356140102) (lf 8389140541) (lf 8389140541)) (lf 7852564517) (lf 85766403784732)) (node (node (lf 48932092846089) (lf 16912449600) (lf 48932092846089) (lf 48932092846089)) (lf 57729796874311) (lf 7852679221) (lf 1135024766928781398)) (node (node (lf 126456052375714) (lf 8707908112678497615880) (lf 126456052375714) (lf 126456052375714)) (lf 1843409) (lf 3514795) (lf 8264852999531353325596))) (node (node (node (lf 10268778631) (lf 4295344168) (lf 10268778631) (lf 10268778631)) (node (lf 9076653869361651925142) (lf 135255500439656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826911) (lf 3490145)) (node (node (lf 86321931657349) (lf 963882476215304238) (lf 86321931657349) (lf 86321931657349)) (lf 516151) (lf 6912794663) (lf 10939121704)) (node (node (lf 253979) (lf 9298167937122211463254) (lf 253979) (lf 253979)) (lf 128106595147973) (lf 7986667575) (lf 7895918115857467949080)) (node (node (lf 3154485291) (lf 1153052355886694412) (lf 3154485291) (lf 3154485291)) (lf 65426915254343) (lf 3490073) (lf 1134992876326191132)))) (node (node (node (node (lf 7158066364012550996100) (lf 1134992876326354972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7717953587) (lf 107763145932836) (lf 7717953587) (lf 7717953587)) (lf 6510288921) (lf 3359023)) (node (node (lf 10537246859) (lf 16912449576) (lf 10537246859) (lf 10537246859)) (node (lf 4362543145) (lf 7969885242734605287460) (lf 4362543145) (lf 4362543145)) (lf 123709890961617) (lf 3375485)) (node (node (lf 100615582834835) (lf 117659824472116) (lf 100615582834835) (lf 100615582834835)) (lf 11953940561512800755778) (lf 68726792233005) (lf 109964249595968)) (node (node (lf 855771350710796430) (lf 108860778528776) (lf 855771350710796430) (lf 855771350710796430)) (lf 44535388872717) (lf 1693418338862825528) (lf 1134990677302951960))) (node (node (node (lf 13221601413) (lf 819741997224280094) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025198314593337364) (lf 107764488110136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 778267) (lf 3506497)) (node (node (lf 1171597) (lf 963870381587218476) (lf 1171597) (lf 1171597)) (node (lf 1548467) (lf 9076734934150581715000) (lf 1548467) (lf 1548467)) (lf 1892547) (lf 83567178965016)) (node (node (lf 7896026202252887867526) (lf 138550679928886) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 118210990497927) (lf 17248919761) (lf 13691805772)) (node (node (lf 88255274414891845003001860) (lf 7674728314962298044424) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 184723389907016) (lf 210014103650366) (lf 7896107267041817853976))) (node (node (node (lf 13355786375) (lf 1008893184392560670) (lf 13355786375) (lf 13355786375)) (node (lf 65424633258007) (lf 127556637229126) (lf 65424633258007) (lf 65424633258007)) (lf 6241755165) (lf 3408215)) (node (node (lf 15944596496403) (lf 12080021550) (lf 15944596496403) (lf 15944596496403)) (node (lf 4094009373) (lf 9076843028238220197958) (lf 4094009373) (lf 4094009373)) (lf 15906676933) (lf 10469269532)) (node (node (lf 101715094462601) (lf 112163608428616) (lf 101715094462601) (lf 101715094462601)) (lf 57729259986953) (lf 68727329300533) (lf 6641530511643681980440)) (node (node (lf 22542605918217) (lf 78074720927756) (lf 22542605918217) (lf 22542605918217)) (lf 14430134419) (lf 3326217) (lf 85766202261532))) (node (node (node (lf 13490004101) (lf 1135006070465789992) (lf 13490004101) (lf 13490004101)) (node (lf 1515577) (lf 135255903092846) (lf 1515577) (lf 1515577)) (lf 778327) (lf 3260771)) (node (node (lf 10268876933) (lf 16912449582) (lf 10268876933) (lf 10268876933)) (lf 12819292319) (lf 16040911047) (lf 109964249595948)) (node (node (lf 1302683) (lf 16845946950) (lf 1302683) (lf 1302683)) (lf 128107132035269) (lf 135805995245751) (lf 10200875032)) (node (node (lf 24741897609229) (lf 135249460641806) (lf 24741897609229) (lf 24741897609229)) (lf 103366625961301253300994070) (lf 3490077) (lf 10469359644))))) (node (node (node (node (node (lf 1106053) (lf 7896017197248293535772) (lf 1106053) (lf 1106053)) (node (lf 11068532857727317475340) (lf 1153051256509267982) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 9076798002144061571222) (lf 3490079)) (node (node (lf 9597722763) (lf 524328) (lf 9597722763) (lf 9597722763)) (node (lf 35737953558553) (lf 8560036937906308562980) (lf 35737953558553) (lf 35737953558553)) (lf 14967038111) (lf 3162479)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 175926223028280) (lf 1908841) (lf 138546786959395)) (node (node (lf 10478164998020038606868) (lf 16509747227) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 128107668906121) (lf 135805122822326) (lf 83567179038744))) (node (node (node (lf 1409392645) (lf 123155772080156) (lf 1409392645) (lf 1409392645)) (node (lf 16308953267) (lf 130852890460196) (lf 16308953267) (lf 16308953267)) (lf 123709622509769) (lf 3359031)) (node (node (lf 13758603405) (lf 117653515911212) (lf 13758603405) (lf 13758603405)) (node (lf 101717040857240) (lf 8781713118765142343716) (lf 101717040857240) (lf 101717040857240)) (lf 1153045214564942040) (lf 3506557)) (node (node (lf 100615582834823) (lf 918834384642506806) (lf 100615582834823) (lf 100615582834823)) (lf 13758963909) (lf 16980484301) (lf 117653516058659)) (node (node (lf 319523) (lf 17180983304) (lf 319523) (lf 319523)) (lf 114912724033677) (lf 2056435) (lf 8264952076524132401176))) (node (node (node (lf 1006706695) (lf 810734798640676894) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025317) (lf 129754720993336) (lf 134702591025317) (lf 134702591025317)) (lf 1827027) (lf 3227973)) (node (node (lf 1712265) (lf 138546787123244) (lf 1712265) (lf 1712265)) (node (lf 2056383) (lf 1153030369411907652) (lf 2056383) (lf 2056383)) (lf 8929278100447367282850) (lf 10200834072)) (node (node (lf 48929945346069) (lf 1135017065582231616) (lf 48929945346069) (lf 48929945346069)) (lf 1035945575395639430) (lf 2105553) (lf 15033172035)) (node (node (lf 1026919682161262724) (lf 7969885227341442498568) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 14027432137) (lf 3219847) (lf 123155503644696))) (node (node (node (lf 13355901063) (lf 7896125284738862252062) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957927) (lf 135253889826896) (lf 101717107957927) (lf 101717107957927)) (lf 15101304989) (lf 3490139)) (node (node (lf 10182836929063844724740) (lf 1008906378532012078) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16980091037) (lf 8781713156148537688168) (lf 16980091037) (lf 16980091037)) (lf 7449944167) (lf 1135014318951071772)) (node (node (lf 119309428007049) (lf 123158993305676) (lf 119309428007049) (lf 119309428007049)) (lf 48933166948361) (lf 16443547829) (lf 9297861658262689251352)) (node (node (lf 31338833158153) (lf 114358605185036) (lf 31338833158153) (lf 31338833158153)) (lf 1098999269854691524) (lf 3195157) (lf 1134992876326158364)))) (node (node (node (node (lf 1138823) (lf 100066027552796) (lf 1138823) (lf 1138823)) (node (lf 61026049810447) (lf 135249863294996) (lf 61026049810447) (lf 61026049810447)) (lf 1777753) (lf 3260709)) (node (node (lf 24740957888523) (lf 963880277192015912) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737953542185) (lf 8560118002699601379364) (lf 35737953542185) (lf 35737953542185)) (lf 1585320401457348696) (lf 3252619)) (node (node (lf 47830836387863) (lf 12080119860) (lf 47830836387863) (lf 47830836387863)) (lf 614467) (lf 15638257865) (lf 13087703092)) (node (node (lf 990878240020267148) (lf 2097403) (lf 990878240020267148) (lf 990878240020267148)) (lf 8560262142083443769480) (lf 7986815065) (lf 1134990677302935576))) (node (node (node (lf 4630683653) (lf 9298167905236374257692) (lf 4630683653) (lf 4630683653)) (node (lf 64324987412517) (lf 114360350015526) (lf 64324987412517) (lf 64324987412517)) (lf 15101272217) (lf 3391803)) (node (node (lf 25840603750411) (lf 918833285130780716) (lf 25840603750411) (lf 25840603750411)) (node (lf 499755) (lf 8707908129171172032550) (lf 499755) (lf 499755)) (lf 843877) (lf 3408255)) (node (node (lf 118208171532435) (lf 1135007169977516086) (lf 118208171532435) (lf 118208171532435)) (lf 8412634141899923931268) (lf 16040935654) (lf 13423108168)) (node (node (lf 1368227) (lf 8707601867903835865096) (lf 1368227) (lf 1368227)) (lf 8707800064226900869260) (lf 1711436585126035516) (lf 100065759117336))) (node (node (node (lf 1543626759) (lf 9297969747952281223198) (lf 1543626759) (lf 1543626759)) (node (lf 6936804533563976614036) (lf 114362363281476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1728715) (lf 3211591)) (node (node (lf 3422724115) (lf 963882476215304236) (lf 3422724115) (lf 3422724115)) (node (lf 4362575925) (lf 8560262135479863541828) (lf 4362575925) (lf 4362575925)) (lf 7852630117) (lf 1008913529116033048)) (node (node (lf 31337759285257) (lf 1135019264605519936) (lf 31337759285257) (lf 31337759285257)) (lf 57729259987013) (lf 9224480056519836713138) (lf 16913031292)) (node (node (lf 88859811084653856798556166) (lf 8560226073697495678984) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15101206729) (lf 3326211) (lf 6641539521041959993372))) (node (node (node (lf 9740205143286557491204) (lf 138549069316126) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 135802102669463) (lf 17181638744) (lf 135802102669463) (lf 135802102669463)) (lf 16980353229) (lf 3408225)) (node (node (lf 99516339626131) (lf 123151745286190) (lf 99516339626131) (lf 99516339626131)) (lf 532543) (lf 7449927751) (lf 13087522846)) (node (node (lf 972878684850667656) (lf 123159664394326) (lf 972878684850667656) (lf 972878684850667656)) (lf 57729796874249) (lf 974951) (lf 711652308303462424)) (node (node (lf 10920724715757726105608) (lf 17181016076) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1098999269451923604) (lf 3277079) (lf 10469343260)))) (node (node (node (node (lf 1204363) (lf 10469507100) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 17181098006) (lf 1466419) (lf 1466419)) (lf 5973401625) (lf 3457321)) (node (node (lf 42334217674757) (lf 1008918473160097832) (lf 42334217674757) (lf 42334217674757)) (node (lf 3825639465) (lf 7969876235535350530084) (lf 3825639465) (lf 3825639465)) (lf 123710025179345) (lf 3539321)) (node (node (lf 47832447049751) (lf 112162266251316) (lf 47832447049751) (lf 47832447049751)) (lf 1663171) (lf 1941613) (lf 100059853537315)) (node (node (lf 1302559) (lf 91268592222216) (lf 1302559) (lf 1302559)) (lf 1053954476615417994) (lf 7852597305) (lf 10200924184))) (node (node (node (lf 13221568645) (lf 10603560990) (lf 13221568645) (lf 13221568645)) (node (lf 64324987297813) (lf 130853024677926) (lf 64324987297813) (lf 64324987297813)) (lf 778333) (lf 3408193)) (node (node (lf 10671480971) (lf 1135006070465789996) (lf 10671480971) (lf 10671480971)) (node (lf 417835) (lf 9076689898154307928120) (lf 417835) (lf 417835)) (lf 1876163) (lf 3539327)) (node (node (lf 118209782210711) (lf 8265060179407863906358) (lf 118209782210711) (lf 118209782210711)) (lf 12027736542807803314182) (lf 1958097) (lf 1135017070347386952)) (node (node (lf 29140078338053) (lf 8560117987306438590472) (lf 29140078338053) (lf 29140078338053)) (lf 1712209) (lf 9335178535360133824700) (lf 963853888912883736))) (node (node (node (lf 4765048839) (lf 918821190502973470) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424645268) (lf 17181474884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8389402717) (lf 3178833)) (node (node (lf 14161207443) (lf 16912449580) (lf 14161207443) (lf 14161207443)) (node (lf 4094074925) (lf 1153035867104346182) (lf 4094074925) (lf 4094074925)) (lf 6778560549) (lf 900827138327379996)) (node (node (lf 10330428896601853558792) (lf 1008923970718318656) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 44535120453641) (lf 68727329415221) (lf 5829873772398985314328)) (node (node (lf 126455045701766) (lf 9076842994153359736840) (lf 126455045701766) (lf 126455045701766)) (lf 1761491) (lf 3547567) (lf 9297870667660967264284))) (node (node (node (lf 13490004103) (lf 123151745138728) (lf 13490004103) (lf 13490004103)) (node (lf 9076626847213796245654) (lf 17181769832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510338135) (lf 3514795)) (node (node (lf 99516339658901) (lf 1008918473160097838) (lf 99516339658901) (lf 99516339658901)) (lf 4228243487) (lf 16577798375) (lf 1335336)) (node (node (lf 221203) (lf 13154607172) (lf 221203) (lf 221203)) (lf 110514274869385) (lf 7986896983) (lf 8264852997332330070040)) (node (node (lf 3020251147) (lf 90169483231246) (lf 3020251147) (lf 3020251147)) (lf 48934106488855) (lf 3375389) (lf 819740897712652316)))) (node (node (node (node (lf 872488965) (lf 112160655638556) (lf 872488965) (lf 872488965)) (node (lf 92487031301390908245950482) (lf 108862657576996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 5973286937) (lf 3457327)) (node (node (lf 13758472331) (lf 1135030259721961512) (lf 13758472331) (lf 13758472331)) (node (lf 4362543129) (lf 8560181053094384680996) (lf 4362543129) (lf 4362543129)) (lf 141302345474265) (lf 3391869)) (node (node (lf 118207768879251) (lf 123157382692916) (lf 118207768879251) (lf 118207768879251)) (lf 11953832472922519257092) (lf 13429788191944845590604) (lf 112155286855744)) (node (node (lf 999886538786652302) (lf 114358336749576) (lf 999886538786652302) (lf 999886538786652302)) (lf 59928820162573) (lf 1693418338862694456) (lf 6715425574329711493144))) (node (node (node (lf 11074183301) (lf 86865713938462) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593222676) (lf 108863999754296) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12765570287955020955674) (lf 3522881)) (node (node (lf 1171593) (lf 1008906378532012076) (lf 1171593) (lf 1171593)) (node (lf 1548459) (lf 1153056756886061112) (lf 1548459) (lf 1548459)) (lf 1892515) (lf 83567380529176)) (node (node (lf 7896026205551422750854) (lf 8265105215404137693238) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 127008023044231) (lf 2105581) (lf 963882476215304259)) (node (node (lf 98967120789636) (lf 7969876220142187741192) (lf 98967120789636) (lf 98967120789636)) (lf 184724396580940) (lf 17249050849) (lf 112160387203096))) (node (node (node (lf 10134610055) (lf 1134993975837982750) (lf 10134610055) (lf 10134610055)) (node (lf 93696104730989123407855654) (lf 135253218738246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8389369885) (lf 3424599)) (node (node (lf 29139004465171) (lf 1008905279020367918) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389107757) (lf 8560262142076933308496) (lf 8389107757) (lf 8389107757)) (lf 15906676901) (lf 10469531676)) (node (node (lf 119307280507017) (lf 117661166649416) (lf 119307280507017) (lf 119307280507017)) (lf 48933703852101) (lf 16980549875) (lf 7526974227183351070744)) (node (node (lf 57727112241189) (lf 1152999579327774732) (lf 57727112241189) (lf 57727112241189)) (lf 16443449541) (lf 3326221) (lf 918820090991149084))) (node (node (node (lf 110511187370117) (lf 12214255656) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737953558581) (lf 17181818990) (lf 35737953558581) (lf 35737953558581)) (lf 6376054815) (lf 3309923)) (node (node (lf 12147957909) (lf 1135024762163740718) (lf 12147957909) (lf 12147957909)) (lf 1441187619047702584) (lf 16040911015) (lf 360483)) (node (node (lf 1269907) (lf 13959913552) (lf 1269907) (lf 1269907)) (lf 114912455598217) (lf 135805189939383) (lf 1008889885857480728)) (node (node (lf 59926403964965) (lf 17181032462) (lf 59926403964965) (lf 59926403964965)) (lf 103367511432038939215151126) (lf 3522845) (lf 1008892084880785436))))))
set_option maxRecDepth 524288 in
private def p16785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ae1b58353153d0d16282834489f313e41a243a786260e9a334c1a5168d19062d28b5a830f05cc0c3419b82ea066a0dec1a5037906260b98188831705cc0c5418582e6061218ec30b06390c7e185831e864b0c2c192419982ea066219cc30d0671073e0d381ce8bff19042ff46218cee1882319c6770ce917d633b85f48b9f18cc2e745df8c66177a2e6c66b0b99185e34686168b971a842e542b98d420ae2317c6ad0c5d189e3568626843f1a2c10f465b8d1e196a2e1c6990b8512c634084b08ccf19fc25846658cfa12c2331c67b096110fe334843e8c5f198c21f46218cce10fa2e5c665087d0ae631782b8843f188410f40058b9600122e4c5c90009170e2e180048b9b173400245cf8b9e00122dac17b1715169e2338b6889f710845be405780ae13ea12bc31504ad071e0d681c68a9f169c2a741fb80ae2d9a0bfc5a50b6903660bf80d8836306c40fd41d5835e07521cbc317072d06360bd818c831f05ec0c7419582f606520e2c1ad038907060d681c0838706b40e141d3835e074a2d9c5a50b6516c62d285b0868b0c541a241bf835a06fa0cfc17d033d06760be819c8b6f16942db4aff85c22bfa197c313065d09c60328270881701942054ba780c22d121d3c3a7065d075e00e84bd03ad2e9608d801c96770ddc59d4ba389fa2cea59cc37b00ba2ce21d4c4dd07511856242843483b3016c0ec42cb8c661852133c26705952d3601b838116fd2cde23c8b4c84e306bc1388b36974306bc0eb41d9835e07625cfcb1105fd2e5e1868b96973b01a4597432386160c8a0e8c1a703a12e6e13582a8964f06bc5934b99804205440394b9787ee0ce2593c26b164d2e5604484509727096425d41d98a0607622a6c54d0a0616025c8c0cd028e04625c7c46907d5000600080b4868713e418a805d0685178634c85e08d131a3c3444b8d802e02ea316c6ad0c5a0ae25c3cb8d170d17c619a806e8bbb18cc2f844af895e0cda19ac5dd0c66195418683348b0715342c143f1835e2c9a1f6c3ed08860fc25c6c0b50bc619425c5c46d031d09b61c1826c8bd71a642f543a9862600f41d445218a2614825c4c0cd02310ea61d4832e970f13bc19b4b8589f20dd4136c4d90a21076613681d897070c2c0128322969315342c044fb834e13d40e8440b89f62d22204c409088e102a5c0c06916712dfe0af827980b2020a13bc277058609e2309c6130bc71a3c2f145ef8d1617ba12bc0630685094e12b82bd04a52df62308b7b89061292593c069164d2de60928487080d290e07c846d07d5283616a82cf05a222da0a7c14f14160544521414f829e05545064b77851e2dc25bac1ad007606fa5b9c2ed08f62d4a5b8c2a1053a1e825b7c461085a12925b5c5bf0951186e35285878d1a186a0e3c4e5038d0b062a684e10ad1068e16082bb090a068a2c2c0d3027512ee2c284bb0b0d035e0be80d708a112b60788b6a895712b422084aa96db1adc318c2b90c8218c234ac2610d6218ae34a862a96d711b4183419382f6064a5b4c4850949153e1ec854e8d47013435140138026131a5b3c4f5066f0c3419b4b658c22176234dc0710c17182c34d85da96c72d7c32b46a3861a0cdc038864d8c9a1a642ec469f85d60c022e8c69f0ba219bc24746938d46167c2e9c5d30d252d8616a85aa86430c2c1904333861a0cca5afc6990c9906ee0d281ba96bb0c2c265836106412d6e2b285b295f70bf457d4b5396a6123a5acc469064e0eb2570c17505e604340cc456385d62b822afc5630abe131a5abc2df0a3a16ba5aac49116a70c145a8c6750cee18f20d0c17d03412d3e1ff865f0c0916d623785b48b8f06b401a84e3048e07122e2c0050b8e17125a6c4910b7b16f45a5c5fd0cd92d260d7826b03b12d1e26681ba968b06bc27d81d6968711a41d84ae185aa0c1255ccae115722aec2c78abc95c32b8456f859315c92b862cd859115c12d061ba8b3c8bcf1a6c2f346878d321a1a325c66b0c952cfe34d860a967b13e459d4181803a022e0c0808a86830c541a04b3b862a0d0a59cc31516712cce00b813e8c032ccc3004b398a0a0d0a59bc50303b12cd61e284a496671ab43364103820603c400e40fd81da03f400e419188da0642598c46907d10d1e2808315068d2cbe18a8505068d2cb623183c5075917a634585e88d0b1a3c3424b2b88c60eb2594c5a50b69191634d8644964f14140ec4b258bf219ba30cc6a10c312c8e579866e8cc319dc330465f8ba6197a58fc17b08e62c7a590c6450d361a0a58fc2e7032523a617782f911d10b6e2ac82db0b592c760da8a1a96370c243534b198bfa1a7258bcaf316270b645894b15860617542de4b1388be15642d64b118c6e17e635085f881af035c0d04b0f8c6e18963508624961b0c5c18c84509617086411e4b098b5a036c2a883ea960f05cc22f8186960b0a4c2ac83010b562c0e579863696030b8c07b830695ff117c2d64afd81fe05c257dc17d02460682308c6990c2118fe35b83010baf175c31f461f8d1a187a57cc4810b791876356861c95ef05f40d14af587ae0faa579c6a10d3d2bc631a8aef8d5a1802355c6b50c0f19dc30345fd8d5a1aaa2eac6ab0d5a18d2184c5d50bf906460bd80f903210c1e0bd8190855b0c24156830695db05cc22c82d3030d2bae0ba847b05da066224ac3930755124e24a84370925) (ReplayFast.packedGroup 6 0x4dc0d04bdb85fa048c0ce4bd9890e04940cf4bd7890e04940d04bd585fa04cc0ce433b8a1e0cec1c442af8336082e300848e840f082c157820697a710945e645b385ce16ca594c47316512f1e2398bc6954711cc17385b30a7e16da4d7c9af1546079454440f788e603da5e8c0f90b692ede1718bb6979f149c1d54b8b88fe2e2a5e6c0f907d110fe2eb843e9797119c58040f781ee2f1a5e4c0a7163d2f1e1738306978b17542dd4bc3814e063a5e0c483085212925dfc45705b52ef61ee80d895f30bec57c4bbb879612aa5dcc2d7036a0a5c11f4bb781ee06325dac4df03852db62b9821916da16ea032c06503a52ece26f81c08c3f187c0e5821297630adc11d4baf83ea0822594c2e716512d5e22d8b56975b0b9c0c84bab890612a25d4c2ef06012d1e23e8b46973315c45cbc2ef0b750ffe33083fe972717f45c6c47914112e2e17d8b4696ff0f2c23184a496fb11241d842778ad6041c13b4b67890228225b2c30116c72c0c2d74b5d87d6113c1d844e189c20cba5adc3db01b11a5e2eb8696969316fc5974b478ae216ea5a0c1cb04bd2cbe1ea84aa96431a641d84aa181fe094254fc48515f5186e30d8204953710442494a9981c2061a54bc6af15172bcc16d4a29820a0c1a511cb190b59167e2cf85d30d61287e31086b4943b15ec2dd4a118ae604441304a0985ea15cc2dd46618cc21ad20dfc4e3038100fe01f81be92bb119c0c9464d80ce0d02305c04b06b613d4039864d0671136e02f8b8d027d135e30581bc849b00fc26d403189ae00c20e2c03f09c609340e2454d8c6e0c0a26cc24703890e9e2a681bc807b13641be803d074d136e26d8245038924c60348b40895f135c257472f844209d22a6c54d01cd1a3e0348ba080e313c4025821100e22d940e7468b974212cc0e14651848606fa307c05b0105178e07f8af48b23047c06c458f80b20574041454f888e1292272c4e5038515362f4860e89e703dc171832388e20c1a018c03106450ed62ed85d9167e18440de81bb039e074416b822d03ea0bc415c862904c10ebe02581e517310e761d7844507690d1e54a868a863701545cb4033806627da138c02b073a089a137c48f0b9619ba113c3bd0cb2195c3228b5f04e107662818ba08197089c2a74033819600cc510858f0a9a09bc029834903b228ac27983370c9e1914512834714460e0418d454d819609bc50d8a250b22165c515854d14510d1e1a38a248b1f032c2c78a1e84db1a2c1ce826c8b1f016c59743478e5e163c0ec8a2a819727dc065826f8a8628b2065c0cb04de28645118a2500660e041a48a2103f6193c322831b943a1a2c06189e084df00cc137837b143d09be0658a2284db13e41de40cb81960d1c019840f06360e2451285950b1e28ac1368a288197032c50c8033081e0cc41c48349144a165451483e503f6194c2f7833100a6103c512858f14221a3c5048a2b17262e42065c93101962a1c2cd858f150a09bc54540cb80b2030c1868033069207ec32786510bc6032a498c15d0e5f28942cd8a1a868f103c019872f07122a6402e858f068e2a6a397c03306ee287a137c26f05511a3623285b08b0b17e457640cb80a2069c4f080850166065c09d858501961a3450446a1857e064a2e4c46107d109b62808b48846b118c1d5403384da08d401985c9142103ce07980d88d1700ac35045c98f76257c088810f12621cbc430427b857609ea05ac5c9016909b611a868b09ee09b421a84611442030c2a1853b095211241d8895d006e13641974235818608d2397c2fd03391cb611180d88d03089406c426d89ee1a0211ac9f713c22884019823504da059454b84f7143a2844042802b073a0c2c027895f0e5a1cbc399807b00ea06044308115143e170c2e786430caa09c254bc4f712bb287c1a58a1c8b93178c2e4488d87d2113c1d646998892129233bc05b09fd09b627b8a21046a09b434c44f98cb6191a136c67700ba13e44468a9706c22a8211ac26d12ba05940b383df04a6245411a8a1a8303067c2238180846b282411a8a2892bb13dc4ae4a9d890a067a4aec26d0d3300cc347895e8b8b02142e2468f943e288c1fb8a1089ef01741a0426d80ea09b20c0c19d033e0b0c162844901b20602136c68b0d1e059c1ef826d09ee286c515858d14511a3e34584f90d031a04510468b94421a3c02e868a8d1f1a645104615872a022a257c39d064109c6257832080672a7402c8271001604f409d82fd0c2a00cc01b895c8c2b016434784f904e200dc0058a210cee057c09d813d05fa185457b468f953a0164138800b027a04ec17e8a21006e00cc347895d94422bdc2208449075a257450e839d13c12a7603d82708d1f01643474a95964219aa347c3410d1e2a7c1b08a94911b0dac1af8a9884e30164138808302ba286a356c4e9066d19ae265850c87832d8c1e0427196fe288433580590682288c4fb8681143e014c4af83f5145609c450c81fb0ca2178c06189e1010a02d41088533144d19ae02c834116fe19ac5118a1f144a257c44683f503c628ac1388a188d430e745ae469986821a2a347c35506962a62346c0270b891a2e5128355143d1a065118353143d19fe04e801c8cfb0bf433dc48515ed184e05a8613039d19ae3358a9d06aa2a8227fc4ff174119de33b8a9d06962a5a33bc35f06a62a5233ac5e90009)) (q (ReplayFast.packedGroup 6 0x1fd2028c08503be0142105c47b041606620f0c2ed1849076e0ed89ab03c2077c0f589a89357076c0f681e3135107864d581e51509076e0f089ad03b6079c4d449ad955a07744db41e1951e2a1c0f089ac992b088c07580d899270494215840490d3115c22a88689923115c22a894e991f18cc248425585aa095461e42b3814e0aca300c4910c02066a646cba30335322e22180d8991310443c54017801e005a643c5251622138a642c2ef0c7e2d1a641cb75073931f610c8c50953311b454c45b1837e2ecc2d84c4188d60f9a054c47101ea02a261dc63f14392b86581869e815302a40c7420d8bfa30ec1064a09859e0c12315c2d50b5d10f62fe8c7d087a2822302cae10c0a18ac6204c5183ea0b5c15c4c418ae608641408c4097df0bec6288b46845f186415c822f0409097e10c82e918b62fbc12f4b1785b22c5a022c32d00892d9e5888982922317545b3490b9906242c4884c8385260a0c4964c5d85f63172640c21904752c561778b1498ff0b3c4c14c7d843231f263ac2d318e912be1488b9f095d1a56088869498fb15cc1064c6d88be31b2639cc730c69260e177898298f7149c2d84c798c6a31de2fe8b468ab71abc60445558aaa156c258490b8512242a116c22d040531d61778b17962e18dc4c1c29306051a5617a857b0d2a2872030cbdb024601844c14c7395de2fd2613c3c7184d31b66368b1298270bcc6094c7188be2a5c5b34c6f8bf2061a636c6a7061212ba635c31906260f9a49fc573127d31a6627863498cf0b441024c658bfa2e5a55fc4bb157d318e24082fb033116e617285650b71096e17d825a97eb0bec5fa4c6188d20ecc22783ee98bf24ec4a982870f8d09461288035049d31761818af115c1316e17482fe98b3023406d819498af108c1eb8b31864e2cc2128c24f04a2070a62ac3d70846265e234832707cd04ce099812d0039097617a8481181209740cc49959346265c0ef89948cc319841fd44e385a20c12128c24f09c60942629c46f0a4e16da628c6b50c0e2fea627c5fd181131362fc863718970bbc182420d85e217f4313820d0c5926ce0fa820293632c0c57f406180c209d24d4c9b1135207a44d94c47988e076413a4b4f88fe2d3a3bfc77f11120a843dc4b0785c22c1a49fc571127d31261a789c4988f08841394c3385c2117c6194c43811a310a281c5c114dd0186281806117411aae23f82fb143a045c3554c4585f22d1a621c3090705305602c813c84ab30543544217842e0952620c10d04c130762368c1c95c312045704c3f88b60e7c2d74135826a067a5aec46916b930f616a85ac987710f42dd4c3985ca11bc29385650b6d30de16982d10fe516e623585b6841b08342dc417f8a4e05fa355c6ab033130d614e82ac986716bc58d838296fb11045be4ba582422e92614c47f1851046e08d8b5a9683189c30e81cb050a2d02618c42507ae290a106c2b7041a097a617c45f05c2061c58d8afe96832d0415b821297c30c9c5f04c2d96220c12615c2ed053e2e8c5fd4c29984a0c12613c32707393096578819a8eff0a7414f877e984724ec142889a97a703ac00e45f58bea18f2517c469064e2f4c1f349fb89e209524fcca651442077c51749f793f227dc0ef89fa802f005c09e4c2180b6074a60fc327075530760828194981711b46054c1b853e292a60ccaff01b615441f64bcd88622f3260bc2ed033530562eb830494530b8c5144c13822e11fc0cc4bff8bae2ffa5e9c44f0755184e14d82ac84e30d2c138405180a2184a0aac35b02a92e1e0298b86846f135411b4337809a0cda54cc3d717a512be16c8a98875f0dc41d74029805212ba10fc1ab043d149616e8524981312046044a1d85ea28721c1c2e10705091e2718246945311b45144b0585aa2c12272c04309c916ce23985b2868b01a41a241c78086071a608c2fb15de17f42408c09033215ac083840697632ec4101452588ba1492607c45d06062c442924c0d88b20b6420e848f164a2fb2605c3070326021c08145638d52175c2b14c0985f616ea50ec47d1439301e23e82ef0ae22f145ff425b89022bbc2fe819904b616ea602c479091d300e0538bd0980311dc22c848e97ff0a7c1564b4f969e06625fec2e30321182e04280270c152fee23f810f03312fe62478b4b969616ea5fbc439086e0bbc2b883ff0b75260e09182fd04e50e0e22f8188856711c40c94265806a2ed2131c2650566098a018c64500610d0e1c18342846f08dc0de43a592ee260c1a6897a80270054009437d86fa0e9234dc373074913c601d8bb48003000408c44d989c613621d3c4d5046e0e9a19bc351066d06ee34d81ba868f13c41b081df068d184e10884f10c252fd6240819a89f313e41904bf388be0b842d74ba395e20c0a5c4c5870c7519d62408b670d562b82305c67501cd13be0a583f70c15137627786a28673013419c43a589ba0e941974155809a079c0aa807286f30de45d142af88f60aba024c3f304b201240a18b888d1f0bb4181464188d60b9432045058a0a1a3a123c2470381149604c81888a47148c29284c697e30c6418a840497df18ac31c4bed88b22a625f5cb1f00722f1a5f4c12f026a00725f3c3c70a4e11bc1eb8423064e0cec1f384950abd2f9623c817308b2172a5f1c3d708192f861eb842307d12f7e23c8b8d1696123a5eec2fd090e) (ReplayFast.packedGroup 6 0xc4c1e78388874b0e943a7444d84d21cca1afc2f30c090d4620c841f0d9d09a624c835106be09a42a1844c86bf0d441af8365069a126418a85430a8e2b5224cc269093112862428467094d126618a8313158d113618a8313089a2b141b58ac0889b0d641a98aca86cf12142284269818e09a21a8c269062a0c4c1a8836715862b64063836115a50d9e063836715920d3c56f436786aa0d2c5674351869212f425b851084d30c4c18a835104d20d9c2a089c286cf325c1ad837106ce2b121a8c269089a15042508315062612641a68359138109a6134835089430c541898c98893f0c4c18c8c40893326ec1b289c8889b0c5418989c286a30c541898351137e271c1a589cc86a30c54189835106ae0d8c5614351862a0c4c564835115a5112e3a783e70dc10e9624f844b09560e94216873288970f9c1d2844d093e112c18b831306321264370846708a2120c2c087450ae2295224cc3a50932125c39983150626150c1c44499862e0c4c39986e10932145c1cd83ab0e79126618a831706260c64370846708a2126424183890b021d1429c857114f1112e24f83a508962dbc399449f879e126e1d28732889b05ec36b83cf089a2dba1d2c3150626128c24f849b074a25ec1a58496893f0c544be834f069626044c2449b8b46128c18b83190936128424c849f08a1128618a897f1302284a24dc3170632126c25084508b47128c18a8a610bfe0d3424b8a6e8947168c18a831312f2295c526897706a6128c52843e7931a0c4c18a8a4d07ce1d444c08a5306ba266c0638a4e931b0f9c3a88981131a0d3c1a889a3018e29924c6c3e70ea2260418a8a5914ba0da4063899c9303150c2a28a6892ff0d7c1a58a5a8ea30f9c37d85430bfd1bee18a83130df629341aa8a528df70d2c1b08a5c8bff0c541898a5706962982134c269062a0c4c2ff469186d231222ffc5ff13760d4c4de45ff86be0d344e2426986ce09a22f9cb1b0a4916760d481ab0571125e24b897f1302128c53443e787ce055c2ce873287cf055c1f3874882af055c399845f0be617fc39e83130cde17e45798b0707062bfc5f980db011a154428b8c608bff17fc348866f0bf22bcc1c183a117e51a460ab873308be17ce249849108ea11ec23b831506321bbc3a2841d0be517fe0ab8313149e0f4c39945f399261b2a2d1c5a315420c4c24d84a112f225dc58645a38626293a2c0c4bd098a16020abc1570e65128e24f84991619055e0ab84a30b3b10b43a444a382ae103c22f859d131e19bc251459d82ae117c2d1866f0b39168e1db8af317e60c4c2fc8383011a145c1ce873c8b3b103c251c4231832123a0abc3e7076e0c4c18a8389131a128c34885f30a0e0e2c03586fb02ae020436741578542167406d8b0702ae05642ff8107082e1aa43a88aff17e215442208c6a8b3b0c54189831907da0fa42a884410b3a168c2b5841708061d42251c313094526361898479131a128c3374c1988ee1d124c6c45f131a123a4c7c2e10bf22bcc61f8382931b0edc18a83130716107404086ca894717e45798c19160d0f9e189831908c20f9c1f4849d8aa2036c61743e786260c641f34497894626342518497093a263c5864c33811a30ca550c31314ad09a618a831306da0d6c560426784d2099a0ddc04d004606ea531c4cd0a1913462b28aa0805713440154a13997629ac531835514b50fd61fa8a1307f2297a1fac3f707ea2852662c3e909c20faa65dccbb14ca0d6452c4cbb86d60d4c52e4b8388c212925aac41d15992b8e03484fe80a7014c1384adb8c8a0c7256bc0530d590c862b88898805700ac19048e589960da45c1432187420c82326c57111c91006200864c89f30e6c26884f907852b464ca81eb03ca2862566c2ef08ae32ea4e9c2ed08f62d524e5c28918b5270e4e189d313952b1e5668ad7158e0d7c56d49d3958e0d9c56d49c39386274c1a88ad093870d341ad89c2959b2b34568834b15c52b3619883531599330e053839c959b2b341a68ad6985b30b45764bc585de11f45e28c249983017404143e788c20f9a65fc44f088a0f9a5a5c479169532f623483e6821b0434179820a95eb11842108af498e731cc1564cbb85aa3014543866f0cf22bcc2eb8c3d0b1a0c0a550c22105462a82349c693187932e62498b51130532de1678293190932d623b8411091d32ce17c8a86979b11b45e6415580460552463c2d3118d046e076811a846f00b411b4bed85b22fb21dac02d07692ec616b8bb096db0bd45b642278696089a658c2f511c12e7e1698b9e90eb0bbc17c88748b7b11e42de848e991310746444caf85be16b2656c2dd0311231e16e88c69957003c00380aa83af06bc0eb4b9f973e06222c8c0eb0b212c6e58d8b5699530bb45fd4ca785de153264cc9bf19322742652c44f088a0faa5a5cb4b0921328e23c8b968167011c0594ca188f20bbc5aa4c9f89262d441564c9d88e616da463c2e1118d30761718c1c81e70f6c0794c9b85a6062264bcc97159e0d4456c4c99869e271a64bc35d06d22b0a612c2d5189516461ee8590981f106436b4bf98baa2e5a5e9c2ef04a92ab62b98810951f0b746074a8788f22fe21d5c4710755088e20c8944814b029400e40f3844603ca2c8c2230b212a161768304935b115c22c8455104526ae01c8bd293532b4c56f835d13991fd616982d105aa))) (q (q (ReplayFast.packedGroup 6 0x289c0ef8a72896315742ab84b08d832e4c31a45858aa2161235dc3cb0a791a5e24281a08d2715c45e2467f88c210bc1ea8b688c17115c16dc2d5052625fc16d46058bf22fb22ffc457187917d64d883028bc710745ef45d195e62efa2dbc47b083a16ce22b848e8b0b036c57a4569886e31922afc45704a9065623981948a9b1a5c2d04549878e307a29ec463164114e6568899514660774512452385721532257c2d9095d145610887088937126c15641e183c20ab2288c5650bc513765d18198898f0bac64344c5821e104c10544c188aa0bb425ec51d092d12de209848e893f104c600449b96a2123a24cc2ef053e2d1c2ea8014892f0b545b1830489270b4c4c6415982b217d4181447595de2baa226c2ef08970b3c22f84ae88570a7c16a8a12880717e45798b09160d0fb62ac82930d2501fe1358c2080f301fc03c801c87d32bdc1f3c2bb03250f8e272826507390d06031834087a70e740e38a2087832c1c3058382876f118c1e584a8872f0474093809e811314540448396801b00344d54133801a04ca1d6c00d17490d9e0068c0a86a300345f440fd801a03f218cc00d17cd0c560068522820700340814181801a0602189c00d0abd0b2600684c6803b003400e428786aa0f0456b427580ba2cea134c5bf0b662d22127c45708f217420ecc1d904ea074a06bc28718b9035606a80d705760c1a103c2c9057e093a0bec085170d02960da8206813f003404f80a482af0034051867e817702ec3bd82930ef102ee14c829f10f100ce65b896a801b0d443a4817d0e4a003418a8313137a0c641b380bb081e09a437580330bee2a640ab8c0f07da036c57640bb82ae02ea1d2c2d316a5055e1b3831906a21d2400683131532109407f82690ea2055a05dc70f06320d443a48725059e0a4c65c822701761b821c3c411150d0c6618c836782fa0d443a489bd0e4a1d141c385d517310c66006836706a21d24392817d137a0c54189842b07160c645cb86b70bae0e1e3928c350df10c66006831506260c642b584090806056c22083e886cf0d443a4872502fa26f40068315076e0f1c1d284910cda17f4651856b06ce10ac204803302560e1a1d2c3510e9200341898319179a1b6a1c3c17d0ae61ba21b3c3510e921c940be89bd17321d121a8c367093505f600684c10e4a0d441f382d308b20e1c0068c050cda19e42fe85d702fa1c6c1138ca313060bf4091827d0ad61cbc38a417d8e4a0d441c38459180a19bc2fc8aed01b600343a884250e8a16940be846b161a11d43928351070e1164602866d0bfa2e621a8c38706a205f4392800d159a1b9c2d2846b161a121c3728cb712f21b4a1c3c38706a2003418a83190822303c4bb86e4870f103c134817d0e4a060c16983e708220e1c2d2846b093e1d44586856501b6121c3888b6715d90e1e006831506321d544bb815686cf0034219844c86a328a400684b7098a06442b48604868f2ffc33c431788b23012138c41d053e089e22c8c0516a200520ebc5850cdd02ee1db83170dad006e167801a80672bbc2fe8aeb0a222e5a00dc2910605006616a8b72801b006c006874900321c74361841d053e2b34177873709321cac22a8c050cf2175c18182d10df9006600c85ff0d9d006600d800d04d21d242e0849908d61b5c00c82e7178e0f8c2db89810a7a1bea00cc01b001a1d242e084990dae0d443708493130219e437d85d70a7a16e435d80150d820eb4386401585a62ea2006c3d307aa003423384a909061214377400d801a006400a83a5093202aa00ac03307aa005400c80c901760d9c1d240338036005400680828037089c138844d070e109c1e884bd00360054006831300320f4c2a480c3017e2ed40eb89ef0066125c53b8a7f14ae0d1c51d43d38b7e0e92138c22704e2170424c83d30d961c9439e86e10e0a0a7c1778a8e87a717040618b1e84e31d2439286cb083a306c56682ab0c821d3a113c44b062a0c4c29c89cd14ae29844d38025009a12f453f834907a629a426e8271044e079c4f7839b145a13c453d4539862a0c4c51e8a3f1332292c012804d07a60e345208539148e0e6c11346bb8d760a7c14c870c8d771b0414986ba939b0c5418983d30a860e32225c31506260f4c1c6854308960aaa377c01b002a04ec50b89cd0ddd112e514864108952a2e20e83ac94b328e453e821113f916062c08a2c87db12dc262831307d917462e885ae93770d541b789ba92fb2c645ab473385fa0682260c749085e113225ec4c1097a14ba36bc73d07721cca302c313063203e44be43ad8c0a2fb218bc31706260eb22d9c5b307c62f1a0abc6d702ae1cda1d6c4710759284e6548af10d1d1bee37d83150626293c52c834f14c91b3e18986cf14ad27363a2810f0d95270e5a88302937f2a2c33749bd88f61bba4cdc08d19591b6e22c84550db526360c385f9194d12661e6846f093125e607f8978875b029c1d64985814e30724bfcb030d1d15a61738568832b0b9c0ca497d88da0fba4bdc471178525e618983190aca11ac1f74977890e324a1f6c3ed0ad21d46189831908d60fa238dcb8d0e351b3e18a8a6113020d3c53b4605964a124a2d1c2ef150d16064d381dd14751446083856b0811126618b8313179d113622683cf0932150c25544a3853a32121b3c4650b4a0c5c18c817d06cd12661348733062a) (ReplayFast.packedGroup 6 0x29540df8a750996000c51c81e503be078c4d28a2b14920e241bd8385017e297c53389fd07360e8c029864f13da19145ba8325048a283a001c02d004229540df8a75000628ac0f589a5071219dc1bd838514fa297c18e8a668007008452a81bf14ea132c00784ff14fa139c289870d0d16269401d89ed00560e8432186470c92192c5af86850bd2147c0018034801f06fc53a89891316003c003805b134a07b45248651038612cc25a81d50362099a004c4df176a0704004800704862e8425c81b104ce074a016c02d134a008452a81bf14ea00c432288e4806300b44d281bf14ea008452a864f006207942848a39170200d619b8a5e80632a0c341802114aa06fc53a84cb0a1a139c29a8a7c805b00b452f802114aa030c05f80c713da27f40298a66805b00b413a402f844a2ef2016c1bf14ea00b451580350062078c52485c71502010452f805d0106059c0174041804229540168a2b037e29d41328a79018627b4015864316be02fc0638332806300b45158031007b099453c4031837e29d4275802114aa132c28686830c8a00ac06189ec805b06fc53a84eb004229540ef802d0d0619aa016c02100622952011c67714f90086010802d14ea0f845368023134a02fc063806e804700840168a7507c2008c515824d14da29241f285991501008e0168a75007a297c1ba89311472008c02f8b3c804727f40168a7500c600840168a75007a297c4988a3903ba008c1f08a6d06da01c42998a7c807b008c010802d14ea0f84536835b007a07740f38a3914922e9c20589fd142a052c0348046807b00841f08a6d06b601341988023007a28541fa814b066a01ca01ec03d147200840168a7507c229b42058a490092010a01ec021005a29d41f08a6d06b601040258a67007a0df44f68a7909a608040dd404b804613d40be404989aa008c0aa823303ce135a021c3e5150100b601083e5150200b4017c59514d900b61f08021804200b452481bf005e29d2016c1bf14ea00b427481fb14bd00b601684e5145500b60168a3900a206fc53a8021009226940f58a0f0086012c2f64051805a28e40108049134a06fc53a81eb141e298c341804b967e0142024c0370702059c307404386920d7452f8b2707e20d140248a14805b139451581bf14ea077c01684cd141e010c5408237167e1a0c286404387be0082016c4e5145600840df8a75005a269401b8042805b0d240df8a7503be0724010804b06ba0dbc52f8a67005a001c1bc80570c1218440e780c114b1015e0d3802080a308dc1ef8a80805b1a6c53c802d040203144f6402d8d3629e40df8a7503be283c01681c90cd2182430686110d0a073c29b8a7d14b213240e2839909660cba021c34902ce020c063805d14ce0d5452f4021837e29d453681511492010c0df8a7500ae297c0a88a4903f629b402889a5141e00844c384cd03d6090451c804b075e0ed42ed85d9020e2cfc308816b037a07441148259054d090602b850514bd07ee27584e714722b8c53e4151837e1c3c53a405794da06fc53a8705037e29d45078a6d00a2269402b80439456010c26c81fa80af09f402684e9066205441b88021130e13340f580730bb6176459f8b5f037a0ce418d822907ea0ed451c826b0549014653681bf14ea283c1208a2b0496014452f859b14920d0c32986550bde0b2c12f837f142a05745cd82a9147209640ef805686ff01541fb8b9104b20204154425f94da0904515824b00a2297c0df8a750b3629241a186530bde193c2f38a0f005a00dc2c78a1507ea10240668055028e2e444a2888f01ce077c12f4343837e29d42748037063628542c7837f017e0cce53383a313f901461208051145509d65c08a3880a306fc53a837704ea02fc0618b8109fa27f44f68a3900a229f2125c1bf14ea0dac123c0c714cd09060df8a7514da1c142e381fb8b2a2a020e2c37304ad05f61ab86a280df27f41a18a5f0a6629f45338353018627b40be8a5900b62d12023c04700de17645af81fb168a28e2034c9fd008e01a452f83f506b617c20dfc5431505018e2a28a6680bf02fc4d281dd0046017c0318a1514be13bc53683e107be283c5408143019a0e9a0d3c3df141e08dc540402f87be165c5404003838a283c0018a81048e06fc1258241149209440f689a4800700bc27384cb0616154c2ca85590b2e199c5368a49034e000c51c80e7164e28540a18b39134907160e2803f150209142cb8a48863b0e6c273836109960c7428986430c8e2d7c34386850cb60ccc296851f07760be422b83868e1f166c536470d80b600d4345438994da166c2ca8a8314922a042e38a2b03be28e428285070a8e0e22384c54715051c162cd8a488dfb0b9c64e43e7833e067422083e6827b002c003813c893f2fb4592849e8df70a4c37046f9987a162c65146f585a618d431b8aef0bf22bac0a381868ddf149c375c3cd1985097e167825e8dd30bc45a0454988d21522288c4250a21148623c8b98864b00bc19244c989921482348c3610d21134617284d087470d5456b408987460222117c2d7045d097e13f825e8dcf0a3450846e588ae2272370c9c3091d08362b9820c8db711745cf46d785123212369c2010e011b3e0d781ad13c2278c4ee89e913d608440ef86f48d970b4c61646c397f20bfa2aeca4f0d2229920b0c1610551155e0d781ad146e)) (q (ReplayFast.packedGroup 6 0x11cc1eb8565020a108c1f541e9813a01ba097cae116ad03be1ee812f01de1cb20e8c2d51395049e08e81270169046e08d81e700e606720c9c1e707cd04860c982bb03ce06741f4812103a201ca0f3c0b9016e00720aac1e505fa11b40ce8af7025a112405a815503bd079605c8bd483c70c44187848f03c619b4158862e8387070c39141e386220c3c37082b504dd077e02d85b483a311240aa41cf8172073a0e0c0210e8d014e0e58262805b0e4c02940218e4600b40e08020805b120c2108b7f005a1cea0e0c2ef03821d0a0e7c0b700b625ea0d6caf30bf22c1c2c28afe8047120c011414385762572087c45f035900b61ea802d021e050a016c02d039e1d320e0c4150381073e376845b06220c3c0ba84810c421a9c5ab8702838b10142808256805b1214230810f005a2e0a010c0210e61043e207810f03a210840e781c50e85012612c804883ab12ec00141d1881e10a40e8848515f612ec00181c30ae61c620e8c1c30de1043e207842f0842043c0e7c1c30d99071620b81c385de0702024c4bb00910706188830d0ae22d1c23e866082fb0c9c0be8551145e32fc28b8c3316b106b617782d5092616142fa41a787a2069a010c3cf0042069e2428b6e804300843764149890a119c2544055892a01520a3c49500a5008601081c5079e050e2df84aa80431d342408020821f1d0c1868417034e0702010c02102861c8c087814908b6051c36c414982ea0c44187862f0c6a07520a3c2d5078a11840078c2b0dc5043e39182d5038a05d42338147035a116c0e8810f02921cfc1e8800e8293070c1938449014e2cb20a3c2ed038a180c31b8199028e05340a4830b061a073a0eac29f028d0746176829f09b9051e16a868e828707140ba8311061e117c31785cb0bee180c5838c6306160c340a38143039f294452d8377134107060ba8311061e11fc20b85cb0cba07020e4caef0c0e18d435a868f0b262e5a010c74d00420f3c35f81c5039212040ba8b83039e111c5c58b310d5e1c7c22d81ac839312040ba8311061e03e40e786d51716117c50f4021890200820e1c463166900863a681c3079e07140e4845308be116c00784a5088e07440ea851716c21a742fe8b8b00421b320eac449079e075461286350bfa2e2c010c73f00421b8a0eec08102d5075635c86c5064e0eaa0e8c55103a2290c4cb86c483a3265c36c41c982ea0c44187862f0b961a743578c3d0b1630220e1c1c9038a070c3a141cf89f61d0a0e1c30b061a296c528837309f5069e0e181a6838b103c2138433038a1b340e4c47f06220c342b881c307f507162138743081e11fc0e081c38cbe1ac45c541c186220c3408783fc837f10743da41bd883a327a0ddc5b90aca27ea0d8c2ef03ea0b4429141af96ee02ea0d6c30f0622172a0d3c439086e15c41fd40a185a6312a010c327086211a407c8bcd00a222341ed83d900be028401081818a1e0e420bec469185e2bfc06d86a7188622320abc289051a0a0c3d04155816a1a840454151890a01fc0d0414b88ae2a5c5c6413385de0b5456684570606164c2cc8a231945040e0918bdb02d202dc05c806881ab05ec06a845080f30b446504021804201e207ec021072d02d60108156813f008404f400d8042003203fc021026501ce01083ac80e300841b3406f80420d42034c02101f9018e010831880bf008418a405b8042040a02bc02103010156010831280a70084164401d80420072028c549089e2cc2026c18d031e0aec22081a0809711bc63d40498aea000a023c485008311941ea8b6a8043008437b403d883a2d4a010c0410042012c010803d015a130c25f852f009214540ef804d15cd00f60108051008e00f2028c021098612fc0d680bf1402077c2978a05009b150c028404b835e28d2024c1af035a2a245008515154d00f60d781ad0079011e2a18048808314ec29f804a807b26bc01e8aaf03ba275201ec1eb03be26d2010c701004201042a18535035e06b401e86cf0aae27dc10085151431008606180208083130c25f80410a5e06b4555804701861b4c4fa404180a602fc02a80c30a2e06b402089df009a1c02020c1af0a2a01043804055835e06b454685151405014e0d781ad0b0101460d78ae9140e1454558404d940e0804501404b835e06b45168a7703be28ea024c1af035a2ac455481dd13b1011e0d781ad15662aac0ee89da80870b7c5ab851d0c35010610089f0807b02fc010c1af035a0082014c5fd15de12040148198807715cc00140358ae2000a018c46716d2151c250402d8a8e129a015c457092d00a613b8c0880470f5c2108406804314e42a18580801f109c5bd4009809e021405a4003837e29d40108a5500060da44d28361048d000e0108a55000606fc53a800f14be13a454a81bf14ea00244d2802111ca2952007c1bf14ea07ec0df8a750042295400489a511ca000c0df8a7500422a5452a40098006008452a81bf14ea132c0048a790e12299c1cd800f0a1a2b6c341400f837e29d427584e7004628e2004c53f1505000e0018a79001200a44d24009801e28e40df8a751312262c0f681eb149200245154029800629e40078a39005a06fc53a802114aa00ac51581e914920e241bd838514be299c06189ed0052190c5af86ad00fe015450a402b800600f2007c1bf14ea07940ef89a504ca28aa001c02d0042) (ReplayFast.packedGroup 6 0xdde16882d30fd90286589869d15de02821a3c5d10cdd0a56168808683a31e3c0e88784841b10746024153853220ea0a6c2d302a6083434785f7029a11d20a9caed05a608340a9868e81770aac52580bb052a2dc218cc47b18190bc617c8c7c83af106420e8770828b05140eb41bb85ca06ea106c4590de903a616c80e880930fcc02441eb85e208320c6c2ed09b902261698b7280f302243df818d11e60bac14f807910ca11ec14c896904e2207c23982e703d6245c167801b162a18d431b863b15de17f430c86250c2e066c6518211119a07ec449429988ae0a620e4c457063102260c6807908aa02240e4834708f6107414f849a868f2104437802b106d0c6616a86e08393063403c808908aa1dcc3e482d508f61e5c17582370bfa158c37c8acc81130c640c6807908aa1e5c3b9847b054e11cc173878905a20b8c5b986350c6e18ec0e485fd0c32189430b81eb17ea2be465187a50422164c0fd877c80f3022403c87bf031a2d544b4433385aa0b4c411429985aa00f2044c08900f206343df8271103d064e22c82d30dc101e614c848900f217040c942418a7e291a03cc29900f20634120827116aa20a2120c7c904821d8214cc2990633063422a841d068e301214cc18d0f2e022415341bd92920ee44a1418d837a06343da894912aa21642db866f15e62d5c46041bd9292063423c87b510b223b418c82e708e60bec22a81bf037a0abc2478a87042219bc33986190c4a185c46081eb121e0a641bd4319902e11540df848f0cde17e415ac525118106f620e85bc80f301e40de82b480f301e43cb42b591da01e61bb81bd063201e423c895512920ad4460407980f20bdc1bb847909220ccc5a58b37042219cc30b866f0c4a18642fc8379121e2a2c14c881708e60b9c460837b83f6221a1bcc949118214940f5881680f301e442c437786ee11543df43778f6a01e41bb8772866f19e42eb833686ef11ec24886790bae0c6e171878880570bac01540058bd20012015c51d005501e60c68377031a0c6c22a8079037a063203cc0790f010c6e22a818d08f2124433c85d705c606f43c442e385d6138a044c48901110a9e3b084c70f11064e06a82a6831b25245ee845506f105ee1448b8d0baa04be168869e81130dec044410185aa04ba077c46d090e05ec05183e881ab121c07780d5014602740f3806f80de067a06ac48701de03540c9806f03ce0c6a06ac2e302020632044c4870b4a2ca42398b1f17d6022406a81e886f7170423982e717d612b40f44379925206fc5ef4377837a1efa18dcaf7058a0c6c1f4437597be238a1b9c5010b0500be098802e829f053c4c9899902a626821b4c45708aa1f0a1b3c46b0a210d762eb8c3486a303fc62b405d80ba2f8a18ec56706390d165ee880e8687315424e8c56867b1064430433988ae116440e41c5824a121c0e28b78854f2f74153815714950cde1758a08866b0bb4504433388f618020abc33502ae0cca19ac157053e0a4c3cf43338f560a6448143319532138461840138afe15f4009432f85de006a192c2ef05f232c218ec32b19790c6e222808a825319e42eb8a08823f04a408f431988aa252218acb8d1251047e08f801c86270cf41c541d584ee07520bbc177043606c2116c619059e0bac0fa822d18a106e616982cf100d06de0db81b905810c4608c830f8bde00120e0c3db03810c3622c845510410c2e2b9892a861315cc440430788aa25b2165c08d17610b262178b82858f052c49c42c18496095a15ac45709222c8c5ab42b1886205f2146c57311790a0e2b9864c84ef15cc49a42758a5a1a2412e426f879e2dba010c0d900390026010800884d70084258426780420f02132c0210aa90016010800484c700842e7425f8042170a12ec0210cc5095e0108666849b0084332424b80421732123c0ad020e2a72122c2ed05d6210a01cc2e30071090e579862b16c210ec117408788f2021a0a8c327086a329201dc03b1281021e177803c8073119c4ae830700720bf40a880870cf506f614f81bc8483263c31b8132846f18d4336869d060616cc2cc85fe84670bec0ba8aef0bfa097431640a198c602845fa41fb836a07c42c48bb918b22ec20e0c0f1166100ee25d803a814300842ac804f18da2c4c61786a7019a03941848119070617142f6402183820084188830f17ca18dc050872283db162c2d640e981c20a64585402180421d1c07486de838713940ed4121859e272a074c46d01d2070c2078479024207b420c841d0e6a1b4407c8be10e8211543948c3115320f5c188830f14521c4c1608a0d05262de43798175087e1a3a0f6cbad03d90486090841d08222eb4366412188221d4a074c1c303f603a208dc19117a20af415d80a3013a046a074c4110e8502a64bd80a708e202a4074812083f707b423c845706220c3c0c88c3105760b342a88bd70b5a1a7431781750dd903d603a816a809b01345ec80f501d2079a0f6c1c3083a1b220bdc48707ae11b40bd819f15ee0fa403782c71729070e0e081ed038501360928bd717b2013416182bb01720c1c64580b483d3121c0f3819f03d20fa20f6cacd0e45078e4df848e83871d340e181c10dbe0b9c39182b30e7611543648479053e078a0e1c6df038607b407c8bc70042109428141ed975a1d4a0f5c3d708da07ac2b285b9020a30741d483ee83d7)))) (q (q (q (ReplayFast.packedGroup 6 0x1f403b801c82d30764139401b859e08fc00d40e1873e27ca06ccbd90b22079a006c073088611040d0819f058602e40f3800d01b101be14f8c84806709440b44029849a235448f895300520384019890b00de149c1e682a501d2061425d893f152206d4441810f10ed061621283d700c60712037c14100de043c47d40e192a600cc1cb803311ce0df4422403380520504070812317ba079407681850066254a0c2c46b03d103a60e38c8281c323ec070829705262222070c02901c203a44a940ed844a03b45ad40e982820be40fa817304b20b5c642812f0c6a18dc577862d0b3a086c436817305ae2fd40c28c63016202bc049831081c300a45d68826802b31a400a40d5817a2df2019c38b006501be496838b126d00a6014806f01aa23143c687f3117e0ba445a8c7f0ae618d42b484ae81ab247c06a87b900de00a4496823d11de15cc17a881b01c205cc10c828105ae07d4178862d0c5217dc31186e704c20ecc0748957020e25342a8848703420aec629410f85ae043c09740d580de00a40dd80d5127507a629383cd0769035610c829105ae07f43ff80d5025d06ee3b28173040101be03788b5005222fc10c878d18be0b9c23981bb17d61a5425681e911b106ee45f88b5118a0df441c406f8052090458f8beb075606ec04e848700dd090648f823d805208f43dc87b106fa1dda11ec2d70052317c11e885510ba21140878c5a847b00a41af83a7074224b2014c9530efe090461b83af04820aac3bf82ef0f8e30dc17f8635047a00a441c423d986e0bfc31a823d0053306c2a18547148a00a4520423d90661f5411e884c805331cc014828705b5090617382ab0efe2a8c5e38b1f05660f9406280c3007228f45208999004a0d8c27c824118350ed604f822c8767206c104845d03150ebe17783030c6a17f45a38bdd12dd0eb6040843102e10eae25d893f00050ea61e48431145d0e9e473835f11bd07f617482d105fe18dc0b980e1043207f211ec0e1036a0e9c505422f838e2ecc1d9422d873a0ec41968395003906162fc822d030908063d8879b070e1e9a0fec6250bf2061411c823d040207f411743a7807e286a1d1c1f505c62e2463343a182ea0e1c49d41c5838a2f621cdc5710b3e31121c5c38b11f50e5e1678293025e18d421e893a87170e2c26388d487170e2c01c882701ee247a1c5c8d5104e2c7c046829303ea0b3c09786370c32080c0da889a8713049c0b442f385de30ea16dc505147d0a9e03a801c81d703ac07d801c8413231404c881a800b001407341ab835206ac31641eb85f206b20e8c76101321e220d6c97d168d055e14e830081ab07ac31a40d18ae21f2a04ac2e10805024614e845d05de1b6c04a8091002a124c31a8aef0bfa3114179409785de31e427140398f7e1f1c1c4809708b600e43c9878105aa147417785af0d3a1aa42fe85d7168e272c3cc8bdd0f2100e62d480d10f0e0b54153878700721e2c5ee80d503a21e140ab8783021f10f431a4039996e01243c180390f0903460fd87b4812f116c04b87930f020bbc25e409788b6025c3c387690ac60b6c61e878314521d64349878b021e06b42c6855a812f0b7c28e81f503f61af43b7817505ee2d5c34e86a515de17f4119862d0b0e318c5fa8b470412034405880af012e0c421c4c7c70712011c3e443898f8e1efc3e4826907120e5c3c9878107161d6a1cbc2a70f690e2e1768c8687131dbc3b48757098e1daa0fdc45b03f50e1e13f821903610df64888c7e847f2c3c11f437785b22db2179cc6317ea302406680b10ae60c4215ac7af05121ed2133c0cd04cd07ee17584bc83ab041c011415588b20dfa088c2f30aea2d3a043c15503f600d403c808703aa104c15a8377145232dc5fb811112090dde21c843706ee249a15ac15500e207ea0eac07103a909de13b800283f7055415a808700f200d40fd841306fa0e1c0828bef17ee0444428438797de32dc424437d97de215a0fdc43708a6219c33a82fb126a041448c894b065e0a4416786350c6e18ec58a8aef0bfa185c0cd85bb11ea041446786250c322464173821103f622521bbca1d02220df215ac08708ae00d44b44087856a0e1c15a803500f2021c16888ce856b00d44a44295883a078a0aac03500f2055414a830d05de0ddc14f863f0a410a560aa803500f20a541c38820852b09c40aac03502aa116440a41df85f232cc31885770af2087a0aac03503be0552126c6410a7e16e20efc20d0cda17f462288ea82ab01e401a894a80ff0ad440b407183ca055405b807103be016c15e80a3016a01fc5ad420d88ee12da0ddc0bd163d041611081050376307201ac03508aa0e1c106421f843e0932106c03500f21154106838908aa0a54453438985c6234a106c63d0c6608321c3c4130ae2168a1c0c2cf036a319c15b823886fb15ec1ff437b943a0df201ac48900f20dec20e838108aa00d41c285c1145202ea1c2cb1f013a2f1c0f2805a8703115403c8479083a123c33685fd12a20dfc622883e806b12ec01a437f85f6131201acbdf006a24e21becc4510790dee22a807906f6107440c83790ff10dee20e845508f2123c336866f0bfa17e429288d3188a228a1bcc571196507b617b84c482670b541778479159a04cc11b86370bfa2bcc0f68ca2829b1b044e5414585a6116423d82ed029a123c37081450415) (ReplayFast.packedGroup 6 0x131c41440fd81fa067401e817b027201e44d6833301960bdc23d8141037e2bbc0cd8aeb066625a440f8739119a013458882e2837f18d4171823711a1067601e807902f625240ce88170be623020cec36712a905ee5fe807881fb00f400680fd02f604e4434813282f721bc09cc36700f103f60068858807b03f401e80cb033a30e44c283cd12e204e42078825083205ea09cc2f7027106764a880fd833a00f40658c3901fa13cc0e740fd94520bdc23d81bf01fa051409987c8839f0bdc0df81cf081e0f5c23480ff06a20fac2a882550832258a0e7c7f516e506fe22b84591051022623d848f0cf2175c17180890fdd067601e80cb187206fc1a88985033a073a0dfc0cb145206fc0e7c33905ee11ec157848f041603a405780b10cda19bc08489550e42205c46085fd0bf22bcc1c18b0717e630246578027099e14642b7856d0581067620c894281d30ce417b847b055e123c105866f102e255439085f9118e013201ec0cb001a21ac1eb8859187200f407f8425171e1544074415188ae11643eb40e985d6157c437403d88d20f5c42c8a2901d2103c0eb831d078e31541938561067600f2074c2eb0fa611e4074413988f603a400c882c8227021c3db40cb91ba00b60168457026623b2026c04f04ce061a016c02d11fa0d9c26881fc801311ec577825b15d6066c5cf849302260022017c5f70b26313a002c027000900b601688dc8013009c004402d801a00b40178079033900be0168c39005e05e43ce402f930a073c4c282710f9900b6244883f0f2605441e6841d03ce23c422b85b7021a19bc47085f915e626143fc838317e62bfc583808d0a2e154406d8469009a2d0c6308b7d005e0e4c195822d002604e40658be3067e00b20f3cc3902a1073e23d82ed028a0a64400419d810e1e643b5879505da05fe22a81cc828f0b940bf403d80be051a00cc4570031003601e800d11d905463c9803511d503c603881cf01e2067460a80c8801b003401e890e809b11a42fc8af3160e0e0c57f8bf301b602342a885170762113c234815107dd003601e800d0099077e208822280c315c4185400d80c2077c17c800d102e11640e6895083bf2f6405682f91252230418a888703ea187c359417d88b20732026c03d009a1ed40438985102d013601e804d03f21ed2026c03d009a1ed20bdc17d12bd013601e845912aa06fc46085e3009a24a4067cbdd12a1013617c81f505ba11640b98c010b7a32cc127866d0cde19e4294857b0a3618b42fc859d03be033c0c3403d807a237401e81e7043201344028385116205ec483404d844a245c02682eb124224740d688b0844b02a4402421985d622c40bd847901d2241c2088bdd1239079e01e81e70432021c3d2421984322f2440242198f4a2d5449041f188220de20f3c03d04e21e92026c04d100900f601e81e703e200343fe41f183e20856043879683cf07c40f3806108b208620f3c079010e08540f3879883e326143fe845903e2018410cc1fd0402103c1ba41fd89760a0c00141f1987226140fe81f0842b1074208879883fb1164138813318721e72015c8d30056259206cc29f056900f601e806101b200343f7817b101d036606c81fc80c30bf411082a300c107f625d800301f715cc2b8893881b303645eb8125040203ec16182bb0066103c13e8226807b07f40438215007a1d841c287af02f61e2210ac21500f2104464484c70f81085623c821385d603a20fecc390079034609987cb01a21044659403d807a021c175807903fa28a43af87670eb206b43b141fd86d204cc109403d930a00f423c82eb01f900f63fa83cd08f20bac1828459007a07f2109c7c3098e1e3a102c2d1136500365808bb701460274006420181b203ec06c812500f605aa0fec4590c6e17e464d808d0c7a18cc17586cb01b60c5c3e4840f17a6125c2a8851716b907e661c808683cf079c60041f182f220020f4c1790f51079e33685fd0a41076616887ee839b32d463b866c832f170455f417988ae04ca07ec761053220a2077c411159903a622c83a481ab2f4407c8388816703f4076809e804301ec0b18020814b2dd41174043923e254c46a802912e60294021889a8137073c0774043805228340cb8043079a0e6414781b5175218d431b863b0c3a186430b809b05d607d44d98205011a145c1e983bf0cae1784059893b01aa01c43e3844d104d02ce0fa81b503960bc410981ef02f202ca04dc029141a0a3c5d486370c4a06d402183cd07321c2c177809b01d2239c06a80710f3611343ff40e98ab2320204dc1b50a2e14c429d853f1766026c55584e71549035657d80d517b502964a9889b005225cc46a828f05de00a45068ba90c76185c31b86190c6a187402183cd073206d405281f51366090c04685170a32146c1e980e910da05d42ce8c51043a0efc32d825c81d3073410a84e703e102960da828f05de00a45068ba90c6e2bcc31a85fd00860f341cc870b108a302457c84ed0136145c07485c115262c4c1558c030ffd026e57986250c320a3c1218381014a16ac5f981f903ee009c13585df013500b61ce8b43065600b2021c89b11aa247c4b382d70052010c1478ba90c6e2bcc0148b5712e5010e46281b5118a010c4a641bb857a09ea003c00b000e04fa052cbaf014a237a03ec9cf13520d644e2404391de256c0fa804280ef)) (q (ReplayFast.packedGroup 6 0x1fc0fa80990bee17ec3168aef0bfa161c10d821d17ea302457c8203016202bc2768529036d002600e800110b200bc1e68051056200244aa405188b20f3423c8051084a0f5c46082dd1286015428b852712aa1064127405588b21064247866d0cde30442fc899b16f9014617d81df091e19b42fe8b4712a100be000881680130f340408431064e0604234852700aa0ea2000c001003a0bbc0a0805108f6017c22c800900d204a4247802f098e1bfc0488870805f00bc4524069800a032c26388b080130b4c22c806911e623340048b7280d3001448b405f88f605d4002881f100a115416787fd0fde1b7414989d318e62c540d88177012602c4057852b0a5208740db4051800a1f4c4328051013220da028c0a50fa6326c2fc863718fe212a027c60b11950126083818c8003014402782ef079a00140008081064e10c41c8804905260a7443d404988b22e7c046853b184d000622c80050002022420c891500122322000c45908f60bbc1cc814101960734024800118fd012620c80cb08f60122027c051079a1ff4002847b02ea0bbc0a087ef100a1b7416881f505c6182c65b82930c6a18dc0f08829104a06340bb8b150362186431280b1015e149c21283d7009e14ac294821d1822177413281b705962df2028c01d05de01a405483cd01020c9c21881810d96036c028805f166102a623c8841067a084a052c45908aa1f42047c01d106d0006000863480130024169845905da11ec0ba82e3189a18d4365818915de17f40d580e501be023c575819b0b760fe4058830f172100260ba83870011000631e8001191d00261698121001218d2000c2d315de00240004093841a0e7c1d1400185da11ec57580010335013e0ba82330c5a086c08c4001809e0ef432b85e10bd60002034c01d0fa501261498192805b32dc40b401d808a0124049801d019e24aa00ec02d02360114049830d009200140dc80a517b607940918479016e0bbc0768069003a01ec081816b04fa103c37040a5800a24d448488bd10220bbc1498a8e81270124016847701a2024c22c80a517b6079409180b701da01a400e807b020605ac13e840f086206f4246866d0ce217f42e98571168e1684474850b10e9029600684591266104416c8173064a22e44708b47013207d435782b90bf2062c118822b0735024e068811b102d0126022811b009211e40498173001a0ddc46981f511f1024e002880702a22062022cbd9017202dc0348125084a0774074402d800a0034022802d022a0b1c0028045005a003404980e71889024e0a588e2808b11a457d8bdb03ca048c22480b7016603b4052801d00d201ec022402d801a02a401688fd020a045423c8093105904562438125084a0f5c2028b7901d20dcc62a4105805a23f400680a912aa0fcc082402d801a02a408a818508f2045c0ab88191256230c0b9802c82af24e40a8c2cf0299045e0c28479001a02a406882f900c216ec3578929102e05cc17888c0822b06140fe4105820a20b44a088db02e60e1a082c0cd127903a61eb81c481cf174435740d1996e0032066ca1d0baa0482049c1731282236c016c1f506ed001e0038cab166602aa015c2d102ad00160168229001a00ac002815103f100ae00c8bfd0056115422c80050452003461c87d0805708a4015841104520034002801909a200ac23b80d1091d0016114802b08220012016cbfd0031001600c8bfd000a116422b80931051001600c8bfd045200ac23b848f0cf2175c33785f9005a0bdc10581150cda0abc05880af012600640a080cd05ee08a400c81410fde231c026818703121c1c00240cd85c603a2049c229005603342088092819b08a400c8bfd0b72145c268856505ca00b417b817501fe00ac1f9845901ce03340fa82e305a20e8c31a862d0366085a066c0fd0fd5024e114801917fa134401682f7005611dc1f98141055e123c10580af0cda19bc33c811715de17e42eb81fb05c6202c0828cad012603320fdc01917fa13440fd87ea841b0b8c5c4820483f708a4015802d05ee11641058117117507e6114802b03e200b20d4c95901fa24ba073c80b01fa2062066c19b0332013c06680e70bca097c38b81170e4d01365778175033606ac026402f85da14940178a8e801311641768009035208ca0bdc3df02f507b63ed82890fb9079e17681cc83af13b45798aff0a962bcc1708bf315fe167431684cf0a26087a082c80b020a22e20e8c3df0739073e1e48b58837f31541248c5680bf0f6402f419d88b211543af417b89ca0f84129415398de19ba09cc35715b104460e887be81b30364443410585ba11640c340198452006207ecc13022e2bbc3368a9b196a10e4245811081a319b42fe837a8033032c015813902a600340bd83f3003203f40ce80d081fb06fc61c845908aa03f4082875e837f0bac0e64019882200620cec45914521d9a0bdc2eb039a1164514875682a71ed409cc02b019600340fc813905d6054c0f68bfb15de18d430986e482a707e45148151041a19e42eb81f902720b8c175847702a504e642c81ed14520ce207ec6ab0f5903de0268198807b10643dd403580f60a9a015c0fd007a032c09c817b006a03dc015897081ef03dc41284c711a500d601a87c482f703f44a8413981fa00f44b240fd833a032c01e807901fa05ec1b38455027204cc46b413983f6) (ReplayFast.packedGroup 6 0x1f92049c001112d024600088f6811300043ff4087800223ba03cc0010f8d01de5e880f9001210bc04e8127006a05aa031c56b03a9016e000805b00c600a4491882b18ea25d2031c04f00b624741778825162e25c202dc09700b6010e000804280b7016c031891d0fd20bbc5a386af07aa22dc22f842f08c20b24223809480c7016c1778cb70fe22c5c46d405b800200a4027c42f169100f6000889a807700044b0402d800221b2010c001127500660008972801b000449f400592a600060008021000a003400c832f0c6e17e45f6805b0ff900860008020803323b4000c001000a003400c803b059e0cbc31b85f917da00b4412814d068900ee01d8479083a123c22c8816807719bc33c85f90bae2fb401e4019800200ec0a08019000900f61978816800301dc0bc8005001a016c03b8001009e00b43b08459066e30143e487c500c600f203bc0010f69016e0028001009e006604d83cd00f1001603b805b000a000400c80870f9e09c4423408780ee016c0028859065e18dc30287d280ef00140008019010e211c0bc8076810f016c0518077800a013c5e4886e80b700140008772800b001402d80210122032a02dc005019611ec02d8c0d000a1ff4002804f179223f202dc005004300043cb400588f605d40008019009e0bdc043845700b60b84010837f00ee24741a18915083600142de848f021a32cc15780dd0cda19bc10781d680ef016c04383190043000400c87a50d8e00b4010405b810e000400c807700b6024c402405b80020064043807708ae0dfc0278089123a243c02d82d516e6106c48a4089810e024403bc5a9000200643da856300ed021e0008019010e02240a2847b181a243a044c02d08b2013c00087c90f8a1e9403182d90f6a02243dd4087814a000400c8761105200b402783cd08f605d40008527104a201436e88170fde018c1678291010e2c540bb81b1015a02c405782110a5614a410e81b7041a02341ce80c9065a071c3078a18814b0bdc23d81750002006402780a7079a00b45e48955014a25c4490874b07ae016c167832f0522035c31a818d162a323449e85fd020e042c084852b0a5202bc1078c090c5a15ac10e88d7036e0e8c28b86eb16fa304420683e1170206ec19140a580021f2202dc0a70792016a051c45708f20a5203bc7a5177e1f2202dc1cf072a315c2118327038201dc189805a81430f3402a40938fa602461a385b680e715c4556403f96ea00fc0c7402f80f6031c05f802e80d301cc0cf4049823a1a02016c069005a024c048804901de2fbc42340918142013c034802d012601245f780a70122213a050c069005a024c02480a1108e055440140a180d200b4049804909322fbc3e74093805a003203cc2b3057625ec05380f0805b08a40348489005a024c2e08001017500b6034849f005901a6000801900d21e8403c81e901272f2402740918a4e1bbc37e83e5032901e6000801900d21e84177817d0eb901a60008cb70f69017e5e487c8809f000403c803b0f8a000401d87bf009e0bec0bf404f8002013c01d80190eda1dbc03c8cb70ee9013e000803b009e1ecc22a879303e201a2027c00100760244027807900be1f04038809280bf000401d80790f8a1154000803b01220b3c00080790076017c050404f800200ec0488001007608543b082d9014600ec3b0804f0c6e17e4088818881471ed401d831a81431e6465b879281271ecc06687ac81230064006876c80bf0bac02f408788f60bb4043408f8ae20c22043c293191901fe3f084a3104901a603c811280ab11a41da40518526043a027c03b033901260a0801880770504043402198e2028200ec1b5052e2a4a002c47b02a6123a000c0211182008402a8001000a007407c85b5014600ec02481de803b000402a80f90b6a028c00e803b811e0cc200ec005003a01540108001175a013c64880f90b6a00ec247866f15e62d5c42f89130352002409380b500ea05ac218894711162dd41dc850b036a28b40288a20809f324442b890d129e11ec0f14049810203e42da8431075a05ac09382a4807711dc23d885a804301fc01d8055000200140348091004211540028a0d08f6024c31e86330922123c1dc840f0092013a049c3350043001450682ed08f622dc11b8aef01f216d45758107004222cc07e8411115a0724004827d016a01d406a4091915e182c4684049810203e41d6816b04fa0122047c0f9153200842da8329013a047a03fc08f007701fc01d8001000a01a404880a5098211ec168809300410296260887d08f60b4414e818d020e0082049c10702560634147827f11090246034800100fe00ec00e8005109621bc5ab86a90bae0484010812b10a5008607c842507ae06442da816d02d60af404e80750041022620c8b7280ff00ec02a8001003a01a443282ed186215442af896880d32eb4000405f88ee01fa01dc01d08f20b4402a8001000a2eb402f82ed011201a409980f90b6a2eb4492803b0526002409386e1016a103c07a4089803a01540008bad00be00140f3845708aa32dc48d407f88221bea02fc00500bd01a622b830680bf21a4437886b00d22d5c34e85fd00bd01a6424857108220fb202fc52110d50156601800080a31504512402f8c2a0a9c0644009823a03b2000c001003a0024002885902ea0bec460881705ba23b44a4890f0e42))) (q (q (ReplayFast.packedGroup 6 0x41e58055090a0edc2a18b7f08c60094007809717ba10a407881d3055202e455d81c3136e045455a4025800212141db83cb00aa14fc2a18b7f0052018425d81a701e22b944eb811115ba10041a08a9c8027000433f8001090a0edc1e580550a7e150c0098b7f04de00a4154817b073a02a405e84011539004e000848516fe00140c18041118200dc01282eb002500964558781089a2282009c8b111ae112c3c44005800200143f780250292150c02185a700ba004a002c001090a017400283cb076e2dfc01880430802150c01e4031806200ec40b4029890a0bf40f281a1025a00a2015c0f100560a742a6403b85a201fa018c001000a0f2c27d400580ba00041ea804d0a86001401880430027100427d8043000201c4032816108ce12ec33f8a29017204f401f827903b6023c031400580021214020803b05de00145ee8a9f0072004c3f387df035a1f8a009c2d105363214412400580760bbc00084850082004c3fb88010ff61f64142845b0009004e01d8001090a010400987e70fbe07b40804013807600041ea829d025e18d431b85fd15e6004c5ab880d143a13ec41040138076000414e812f0c72174c16884850082017440982f30ae6014441688090026037c01c403b809a14fc2a18001090a017440a87dd007603c4538404d800212141ea804c802f005c09e80aa800b200400287fa80c72af44dc8111156d01760d3800080ab000405f8a9d018612141db8b7f0a7e2d341ce4045990a25c201ec001056625ec01e81a28087000454e8697017a050a01ec0bf07c202a2019c2d303b100be151822100660aec0b4401380de004a016c26b01c6098a012c00108ce121406280c107d1008e272823509e22caa00cc5431345004e07885a0801b0b4c542863515de17f46318c09020e15ac2b880230f89002616982ef060a18d441b85fd15de2fec6318c0900c6234a002c51d01ad0006004803d008628a40068005015a00043fa84a2801b121c0228019026e1cca004c043145200040048093016a040c0528001001a255464380b6801b02745ab851d0d4a1aa42c385d70056021c0518bae8013010c00083cd004a030c1f1801301fe0084103802f0b220024040800c8027000402183cd017e030c04480790b82040c0028a4b055a0aa40df863501062bbc01684810332041c04a839d16fa2d0c02a832b0726004c02e40958a7629dc078803c8113170453489ff13de022429d8a7701ca034452b8a61064e0cb46604089984e10d427b8a6f021a2982012c0010b820f3453489a7004a045407c811114ae29dc5c28a60804b0e6419380b314ae19640128645022d0206066809b019a02c201dc51d0082207201bc42900b5008601d8081004205740b3816300ea2cbc1ea80f5006e022404f853f0d7500ee040802102ce058c23085c9088e03d41eb84a709ee150401d8a5d14d603f4529403b812a044c01d8a4c812b296c0828a5081232a3c1464037806e11846624089992a1a04152406b84fa3212010c095000a059c0ae803d010201d41528c21000209f403582ef0112031c0618bb70fea00840e583010c76185c0f981ef0a0e06cc4fc80f71461022600080cb0176022406b80f30a2e1474050809081670d24059411786920c7a01dc365007504561b1803a82270d6401d411186ae00ea087c355007504361a9803a820b0d3c01d40fd869a00ea07cc36f007503de1b5803a81e3142c01d40e586c209b2020c041000103765a4800081b306940db4083826203ca02cc059182a19f409d401182e2053c01c400b8016004404140cf85da0562006c00d032d02e606c82a1053a0a2c3d5406d80da00ea03ec38f00fa00ea054c38d01e200ea037c41f007700ec4a1404d88c212a2023c3050c6a05cc0d5845f18ea18dc2fc8aef0856039406e403b8172033c0268047007616fc01c87bd028e32dc3d14047809a011c5f780a9111d0136067804d0075011e067803b0b7e011c23280b907aa1dc441a82d100de2eac43140d587aa13ea05cc0b9019f00ec1ea84fb0152223c0548571178a224205cc04f007502161348000809b120c0204027807e0aac58e401585aa0bbc18186350bfa2be42408aef182e063431b8af30bf22c1c22f8bf315fe2c5c1c184cf0aa6009c00a804d02160424042856f0a260b02054c95f05de2d1c1ae86b68113117c044845b18060242051c0d50151006600c85a9055217040678a4a813b0b5416f80a28033000400c4097890e02e409a40958546010a03ec07d01f203dc07e89c68127025c04e80950be6024a081c2ef05f2021a07ec0f906aa274207cc07d01ee0dac1a989c881ef0dbc1b6813880fb01f44d4837106b62b5207ac4430a9d03c6078855d0d2226ea077c4bb01dd03c62ae80f106c60d2c4e440f193820d5c5624057818e015c5b440ef80c2000a076c4450d3103a65e589850071039e17786c281cb11fc07b405780ea01ec0af8165018602fc02b40df8852080206ec2ed185101e603c829f000902c614580b081af0b545b2402987960152000c001005100e6000803881ab000410440d180020a1a067c00118bd03360008c228197000445440bb8002240205bc001105d02d60008966816700041e140b1800224b2056c00112dd02a6000894c814b000446a40a38002231204ec00110e5026e0008888812f000444f40958002) (ReplayFast.packedGroup 5 0x640138830803305d400982ad0c6e189431a85fd15de00045148085141a1184001848101ce318c57c81ab0212042c276801900362c14289851b003e18b410e8274803f0adc0fb81ff047600b411c401b8016003447f40198902039c15686350bfa2be42768aef18c6042c0848175035631cc31b861903ea06c40578529043a03641028c67011a063c06d801b099e095c125801f0b16033a009c00b0025004600182a10021005e4cc8a41022a28f2009c00d12a10046443800f853e000a006c003180e001442c8bef0005001e000868d03a2003a001c001000e10bc3da801300060034008400380be000a009c01105da001c001800105aa1e24009876101d225ec0d780db060218dc312877d0f4a15645dc401385aa0bb402384210f89001e000800700060f2c25580a70a7e14f2008c0050ee5001e00280070ee6001c3da8007001b00040068760801f2eec0004007800600041e584ab01da2dfc2318bc101ba14fc2a1802316fa030c03e8b9d000e14e444e889906422f12003c8870002118c1e58bc10956150c5bf853f16fa030c03e8b9d01da008c29c4003800200e4001800f000e0f54008800109f6016c06e8024802301dc000400f800600e400780750022057c0b2802e802301d406380c3017e000407a80ed002200d4075804880230a8c110808b058a0afc128815b188d003e01c8003000e0a8c57e4007802200e2001c039001e001c0098003000210a40774003800210a4219840f04fa12ec17780170032000c13b40198fde1f8c039802a800702440014017806601aa009c0010026003a003c001001e001c009c0e90549001e005800f000200e41ea8021000a0a9407f816b000e136c064400f800200e4005800f009e031c0618001002212ac2a1853f004a004c166895d0065004e25d8013157203ec0188a7905120382009c9650dae24ca008c42f0001003e01c8001085e002c0008039000a05bc00880d3027e019c1ea8b2f0a8601f2005c0d50001001600080d500ba00141ea8000800b003c0028183000212140098a9d15ee0bf400580170cfe0002005c001090a004c57b82c50016032402b807b088a022c0344013800219fc1a080bd017e0064009402592aa25244a888ed03d6230200cc00f00720d0405f8005004a00dc449806d133a269c4cf810f003100de04c8029980e234a012c00f000a252404c88c080172a74064800b00b1004e4f289e702222642007c001090a0edc29f8029004a00042318325090a001400982dd16fe103c1e58031051215cc1808c850c6a00ec0158037001e23e201dc4fb113100de3138053048e1ba2018c87f094613ec49c4025910e)) (q (ReplayFast.packedGroup 2 0xc006800b002609140048a8f000211840a0824d0b7e16c41558007112a007448c40078006050412682ab000216fc00883d501ba149c025842d000e0f7c06180168013003c3f780050006004c0048000801f000c009800b0052004c0078a290016003448e800b000a004c00682ef000228a423080030282) (ReplayFast.packedGroup 1 0xd0016003c4128005001a002c43580130002002c0068011000a003c122803302e60bfc31a804503560052000c011000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16785 : (runProg 6 (evenMask 217) (s16785,get4 s16785 0) p16785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h63 h64 h72 h80 h88 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s16785 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5113 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,Z7090,Z1114,Z1114⟩,Z2224,Z3460⟩,⟨⟨(R u72 Z185 72),(R Z5357 u84 84),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1416,(R (R Z7486 u16 16) u80 80),Z1416,Z1416⟩,(R u63 (R u45 Z2398 45) 63),Z3774⟩,⟨⟨Z502,(R Z5579 u87 87),Z502,Z502⟩,(R (R Z1628 u24 24) u64 64),(R u113 Z2615 113),(R (R (R Z4338 u39 39) u86 86) u103 103)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6320 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1859,(R (R Z3046 u124 124) u127 127),(R (R Z4952 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5159,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1281 93),(R (R Z7403 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u106 Z2269 106),Z3559⟩,⟨⟨Z282,(R (R Z5418 u86 86) u87 87),Z282,Z282⟩,⟨(R u60 Z1433 60),Z7546,(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2475,Z3875⟩,⟨⟨Z543,(R (R Z5630 u39 39) u103 103),Z543,Z543⟩,Z1735,(R Z2757 u56 56),(R (R (R Z4521 u39 39) u96 96) u103 103)⟩,⟨⟨(R Z773 u80 80),(R (R Z6786 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1943,(R (R u60 Z3077 60) u64 64),(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5227 u39 39) u87 87) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1342,(R (R Z7436 u16 16) u80 80),Z1342,Z1342⟩,(R u109 Z2313 109),Z3620⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R (R (R Z5456 u39 39) u86 86) u96 96) u103 103),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u93 Z1487 93),Z7733,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2516 113),(R Z4080 u96 96)⟩,⟨⟨Z565,Z5696,Z565,Z565⟩,(R Z1813 u103 103),(R u120 Z2883 120),Z4615⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z6842,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z3313 u96 96) u124 124) u127 127),Z5023⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5269 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1383,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1383,Z1383⟩,(R u109 (R u106 Z2356 106) 109),Z3722⟩,⟨⟨Z471,(R (R Z5521 u87 87) u96 96),Z471,Z471⟩,⟨(R u29 Z1510 29),Z7801,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2556 113),(R (R Z4160 u39 39) u103 103)⟩,⟨⟨Z601,(R (R Z5763 u39 39) u103 103),Z601,Z601⟩,Z1830,(R u106 Z2982 106),(R (R Z4913 u39 39) u103 103)⟩,⟨⟨Z997,(R (R Z6932 u16 16) u80 80),Z997,Z997⟩,(R u106 Z2177 106),Z3382,(R (R (R Z5080 u39 39) u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5125,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1119 u24 24),(R (R Z7188 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2239,Z3488⟩,⟨⟨(R u65 Z227 65),(R (R Z5368 u84 84) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u60 Z1420 60),Z7496,(R u60 Z1420 60),(R u60 Z1420 60)⟩,Z2435,Z3821⟩,⟨⟨Z513,Z5592,Z513,Z513⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u60 Z2637 60),(R (R (R Z4390 u39 39) u87 87) u103 103)⟩,⟨⟨(R Z695 u16 16),(R (R Z6342 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1865,(R u60 Z3054 60),(R (R (R Z4958 u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5170 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,(R (R Z7408 u16 16) u80 80),Z1307,Z1307⟩,Z2275,Z3574⟩,⟨⟨Z291,(R (R Z5426 u86 86) u87 87),Z291,Z291⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z7560 u64 64),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,(R Z2485 u80 80),Z3879⟩,⟨⟨Z547,(R (R (R Z5655 u39 39) u96 96) u103 103),Z547,Z547⟩,(R u106 Z1753 106),(R u63 Z2802 63),(R Z4547 u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6793,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1969,Z3158,Z4989⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5238,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1349,(R (R Z7442 u16 16) u80 80),Z1349,Z1349⟩,(R u109 Z2319 109),Z3637⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R (R Z5465 u39 39) u86 86) u103 103),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1493 93),Z7741,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2523 49),(R (R Z4091 u39 39) u103 103)⟩,⟨⟨Z573,(R (R (R Z5717 u39 39) u96 96) u103 103),Z573,Z573⟩,Z1818,(R u120 Z2887 120),(R (R Z4632 u39 39) u103 103)⟩,⟨⟨Z936,Z6850,Z936,Z936⟩,(R u72 Z2069 72),Z3321,(R (R Z5034 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5283,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1391,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1391,Z1391⟩,(R u109 (R u106 Z2360 106) 109),Z3741⟩,⟨⟨Z486,(R (R Z5532 u87 87) u96 96),Z486,Z486⟩,⟨(R u29 Z1554 29),(R Z7845 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2578 49),Z4208⟩,⟨⟨(R Z612 u80 80),(R (R Z5794 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1834,(R Z2994 u124 124),(R Z4922 u86 86)⟩,⟨⟨Z1004,(R (R Z6940 u16 16) u80 80),Z1004,Z1004⟩,(R u106 Z2184 106),Z3417,(R Z5089 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5132,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R (R Z7293 u16 16) u80 80),Z1167,Z1167⟩,(R u60 Z2248 60),Z3498⟩,⟨⟨Z256,(R Z5380 u84 84),Z256,Z256⟩,⟨Z1425,Z7520,Z1425,Z1425⟩,(R (R Z2459 u16 16) u64 64),Z3859⟩,⟨⟨Z522,(R Z5603 u96 96),Z522,Z522⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2678 u84 84) u124 124),Z4448⟩,⟨⟨(R Z720 u80 80),(R (R Z6716 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1870,(R u60 Z3061 60),(R Z4967 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5202 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1317,(R (R Z7416 u16 16) u80 80),Z1317,Z1317⟩,(R u106 Z2283 106),Z3596⟩,⟨⟨Z317,(R (R (R Z5435 u39 39) u86 86) u103 103),Z317,Z317⟩,⟨(R u29 Z1471 29),(R Z7626 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2505 49),Z3883⟩,⟨⟨Z554,(R (R Z5664 u39 39) u103 103),Z554,Z554⟩,Z1765,(R u120 (R u88 Z2870 88) 120),(R (R Z4559 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6807,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1974,Z3205,Z4997⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5249,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1356,(R (R Z7446 u16 16) u80 80),Z1356,Z1356⟩,(R u109 Z2328 109),Z3645⟩,⟨⟨(R u1 Z420 1),(R Z5479 u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1502 29),(R Z7753 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2528 49),Z4115⟩,⟨⟨Z580,(R (R (R Z5726 u39 39) u96 96) u103 103),Z580,Z580⟩,Z1822,Z2946,Z4676⟩,⟨⟨Z960,Z6863,Z960,Z960⟩,(R u72 Z2074 72),Z3331,Z5064⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R (R Z5319 u39 39) u84 84) u86 86) u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1406,(R (R Z7474 u16 16) u80 80),Z1406,Z1406⟩,(R u109 Z2364 109),Z3760⟩,⟨⟨(R u106 Z492 106),(R (R Z5540 u87 87) u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u29 Z1564 29),(R u49 Z2588 49),Z4231⟩,⟨⟨(R Z617 u80 80),(R (R Z5826 u39 39) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1838,(R u63 (R u60 Z3005 60) 63),Z4927⟩,⟨⟨(R Z1011 u24 24),(R Z6970 u64 64),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u106 Z2188 106),Z3430,(R Z5096 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5142 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u60 Z2259 60),Z3528⟩,⟨⟨Z267,(R (R (R Z5391 u39 39) u84 84) u103 103),Z267,Z267⟩,⟨(R u60 Z1429 60),Z7525,(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2467,Z3866⟩,⟨⟨Z536,Z5619,Z536,Z536⟩,(R u113 (R u65 Z1705 65) 113),Z2743,Z4491⟩,⟨⟨(R Z747 u16 16),(R (R Z6782 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1924,(R u60 Z3068 60),(R Z4973 u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5217 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1328,(R (R Z7421 u16 16) u80 80),Z1328,Z1328⟩,(R u45 Z2298 45),Z3616⟩,⟨⟨(R u72 Z331 72),(R (R Z5443 u86 86) u96 96),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R u29 Z1483 29) u61 61),Z7705,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2511 113),Z4051⟩,⟨⟨Z558,(R (R Z5681 u39 39) u103 103),Z558,Z558⟩,Z1789,(R u120 Z2877 120),(R (R Z4589 u39 39) u103 103)⟩,⟨⟨Z901,Z6837,Z901,Z901⟩,Z2041,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5007 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,(R (R Z7453 u16 16) u80 80),Z1360,Z1360⟩,(R u45 Z2333 45),Z3690⟩,⟨⟨Z455,(R Z5494 u86 86),Z455,Z455⟩,⟨(R u29 Z1506 29),Z7776,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2551 113),Z4155⟩,⟨⟨(R Z591 u16 16),(R Z5741 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1826,(R u60 Z2959 60),(R Z4906 u86 86)⟩,⟨⟨(R Z986 u84 84),(R Z6877 u64 64),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u109 (R u106 Z2115 106) 109),Z3351,(R (R Z5074 u84 84) u87 87)⟩⟩,⟨⟨⟨Z176,(R (R Z5341 u84 84) u96 96),Z176,Z176⟩,⟨Z1411,(R (R Z7481 u16 16) u80 80),Z1411,Z1411⟩,(R u63 (R u45 Z2385 45) 63),Z3764⟩,⟨⟨(R u106 Z498 106),(R (R (R Z5560 u39 39) u87 87) u103 103),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u63 (R u29 Z1568 29) 63),(R u113 Z2604 113),(R (R (R Z4284 u39 39) u84 84) u103 103)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z6312 u16 16) u80 80),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1849,(R u63 Z3016 63),(R Z4939 u84 84)⟩,⟨⟨(R u29 Z1051 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1051 29),(R u29 Z1051 29)⟩,Z2199,Z3452,(R (R Z5104 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5116 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1116 u24 24),(R Z7094 u64 64),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2236,Z3462⟩,⟨⟨(R Z191 u84 84),(R Z5358 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u60 Z1417 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2409 109),Z3794⟩,⟨⟨(R u106 Z503 106),(R Z5587 u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2616 113),(R (R (R Z4339 u39 39) u86 86) u103 103)⟩,⟨⟨Z671,(R (R Z6322 u16 16) u80 80),Z671,Z671⟩,Z1860,(R (R Z3047 u124 124) u127 127),(R Z4953 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5163,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1286 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u106 Z2270 106),Z3563⟩,⟨⟨(R u72 Z284 72),(R (R (R Z5420 u86 86) u87 87) u96 96),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1442,Z7552,Z1442,Z1442⟩,Z2478,Z3876⟩,⟨⟨Z544,Z5638,Z544,Z544⟩,(R Z1736 u42 42),(R u120 Z2763 120),(R (R (R Z4523 u39 39) u96 96) u103 103)⟩,⟨⟨(R Z774 u80 80),(R (R Z6787 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1960,(R (R u60 Z3078 60) u64 64),Z4981⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5229 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1344,(R (R Z7437 u16 16) u80 80),Z1344,Z1344⟩,(R u109 Z2314 109),Z3632⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5458 u86 86) u96 96),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u93 Z1489 93),Z7734,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2517 113),Z4084⟩,⟨⟨Z567,(R (R (R Z5709 u39 39) u96 96) u103 103),Z567,Z567⟩,(R Z1814 u103 103),(R u120 (R u88 Z2884 88) 120),(R (R Z4627 u39 39) u103 103)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z6847 u64 64),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,(R (R Z2056 u8 8) u56 56),Z3317,Z5027⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5271,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1384,(R (R Z7461 u16 16) u80 80),Z1384,Z1384⟩,(R u109 Z2357 109),Z3733⟩,⟨⟨Z473,(R (R (R Z5524 u39 39) u87 87) u103 103),Z473,Z473⟩,⟨(R u93 Z1532 93),(R Z7802 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2557 113),Z4167⟩,⟨⟨Z605,(R (R Z5766 u39 39) u103 103),Z605,Z605⟩,Z1831,(R u106 Z2989 106),Z4915⟩,⟨⟨Z998,(R (R Z6933 u16 16) u80 80),Z998,Z998⟩,(R u106 Z2178 106),Z3385,(R Z5082 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5127 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1121 u24 24),(R (R Z7191 u16 16) u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2240,Z3489⟩,⟨⟨Z244,(R (R Z5371 u84 84) u96 96),Z244,Z244⟩,⟨(R u60 Z1422 60),Z7499,(R u60 Z1422 60),(R u60 Z1422 60)⟩,Z2446,Z3823⟩,⟨⟨Z517,Z5593,Z517,Z517⟩,(R u49 (R u1 Z1669 1) 49),(R u60 Z2648 60),(R Z4401 u87 87)⟩,⟨⟨Z696,(R (R Z6344 u16 16) u80 80),Z696,Z696⟩,Z1866,(R u60 Z3055 60),(R Z4960 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5178,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1310,(R (R Z7409 u16 16) u80 80),Z1310,Z1310⟩,Z2277,Z3575⟩,⟨⟨(R Z298 u86 86),(R (R Z5429 u86 86) u87 87),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z7563 u64 64),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,(R Z2486 u80 80),Z3880⟩,⟨⟨Z548,(R Z5657 u96 96),Z548,Z548⟩,(R u106 Z1755 106),(R u63 Z2805 63),Z4556⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6795,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1971,(R (R Z3180 u61 61) u64 64),(R Z4991 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5239 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1351,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1351,Z1351⟩,(R u109 Z2320 109),Z3639⟩,⟨⟨Z406,(R Z5471 u86 86),Z406,Z406⟩,⟨(R u93 Z1499 93),Z7742,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2525 49),(R (R Z4092 u39 39) u103 103)⟩,⟨⟨Z574,(R Z5719 u96 96),Z574,Z574⟩,Z1819,(R u49 Z2895 49),(R (R Z4641 u39 39) u103 103)⟩,⟨⟨Z941,(R Z6855 u64 64),Z941,Z941⟩,(R u72 Z2071 72),Z3323,Z5045⟩⟩,⟨⟨⟨Z141,(R (R Z5286 u39 39) u103 103),Z141,Z141⟩,⟨Z1394,(R (R Z7468 u16 16) u80 80),Z1394,Z1394⟩,(R u109 (R u106 Z2361 106) 109),Z3756⟩,⟨⟨Z488,(R (R Z5533 u87 87) u96 96),Z488,Z488⟩,(R u29 Z1555 29),(R u49 Z2579 49),Z4216⟩,⟨⟨(R Z613 u80 80),Z5802,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1835,Z2999,(R Z4923 u87 87)⟩,⟨⟨Z1005,(R (R Z6942 u16 16) u80 80),Z1005,Z1005⟩,(R u106 Z2185 106),Z3422,(R Z5090 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5136,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1169 u24 24),(R (R Z7298 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2249,Z3501⟩,⟨⟨Z264,(R (R (R Z5382 u39 39) u84 84) u103 103),Z264,Z264⟩,⟨(R u60 Z1426 60),(R Z7521 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R Z2460 u16 16) u64 64),Z3860⟩,⟨⟨Z524,(R Z5606 u96 96),Z524,Z524⟩,(R u113 (R u65 Z1695 65) 113),(R u49 Z2682 49),Z4463⟩,⟨⟨(R Z721 u80 80),(R (R Z6749 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u109 Z1905 109),(R u60 Z3062 60),(R (R Z4968 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5203 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1322,(R (R Z7417 u16 16) u80 80),Z1322,Z1322⟩,Z2286,Z3613⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z5437 u86 86),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1473 29),(R Z7629 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2506 113),Z3884⟩,⟨⟨Z555,(R (R Z5672 u39 39) u103 103),Z555,Z555⟩,(R Z1786 u39 39),(R u120 (R u88 Z2873 88) 120),(R (R Z4560 u39 39) u103 103)⟩,⟨⟨Z883,Z6812,Z883,Z883⟩,Z1975,Z3207,(R Z5003 u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5250 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1357,(R (R Z7447 u16 16) u80 80),Z1357,Z1357⟩,Z2329,Z3647⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5482 u39 39) u86 86) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1503 29),Z7769,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2529 49),Z4140⟩,⟨⟨Z581,(R (R (R Z5727 u39 39) u96 96) u103 103),Z581,Z581⟩,Z1823,(R u60 Z2947 60),Z4687⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z6868 u64 64),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R u120 (R u72 Z2075 72) 120),Z3333,(R (R Z5065 u39 39) u103 103)⟩⟩,⟨⟨⟨Z165,(R (R Z5322 u84 84) u86 86),Z165,Z165⟩,⟨Z1407,(R (R Z7475 u16 16) u80 80),Z1407,Z1407⟩,(R u109 Z2365 109),Z3761⟩,⟨⟨(R u106 Z495 106),(R (R (R Z5551 u39 39) u87 87) u103 103),(R u106 Z495 106),(R u106 Z495 106)⟩,(R u29 Z1565 29),(R u49 Z2589 49),Z4247⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5830 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1845,(R u63 (R u60 Z3006 60) 63),(R (R Z4929 u39 39) u103 103)⟩,⟨⟨(R Z1014 u24 24),Z6990,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z2189,Z3433,(R Z5097 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5143 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1260 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2260,Z3531⟩,⟨⟨(R Z269 u8 8),(R (R (R Z5392 u39 39) u84 84) u103 103),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1430,Z7529,Z1430,Z1430⟩,Z2469,Z3868⟩,⟨⟨Z539,Z5623,Z539,Z539⟩,Z1712,Z2752,Z4508⟩,⟨⟨(R Z748 u16 16),(R (R Z6783 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1936,(R u60 Z3072 60),(R Z4974 u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5220 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1329,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1329,Z1329⟩,(R u45 Z2301 45),Z3617⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R (R Z5446 u39 39) u86 86) u103 103),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u93 Z1484 93),Z7706,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2512 113),Z4072⟩,⟨⟨Z560,(R (R Z5682 u39 39) u103 103),Z560,Z560⟩,Z1799,(R u120 (R u88 Z2879 88) 120),(R (R Z4591 u39 39) u103 103)⟩,⟨⟨Z906,Z6839,Z906,Z906⟩,(R (R Z2051 u39 39) u56 56),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5013 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5262 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1370,(R (R Z7454 u16 16) u80 80),Z1370,Z1370⟩,(R u45 Z2337 45),Z3691⟩,⟨⟨Z459,(R Z5497 u86 86),Z459,Z459⟩,⟨(R u29 Z1507 29),(R Z7781 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2552 113),Z4156⟩,⟨⟨Z593,(R Z5745 u96 96),Z593,Z593⟩,Z1827,(R u60 Z2961 60),(R Z4907 u87 87)⟩,⟨⟨Z991,(R Z6880 u64 64),Z991,Z991⟩,(R u109 (R u106 Z2116 106) 109),Z3352,(R Z5076 u84 84)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1412,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1412,Z1412⟩,(R u45 Z2386 45),Z3769⟩,⟨⟨Z499,(R (R (R Z5561 u39 39) u87 87) u103 103),Z499,Z499⟩,(R u63 (R u29 Z1569 29) 63),(R u113 Z2605 113),(R Z4296 u84 84)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6314 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1853,(R u63 Z3018 63),(R (R Z4941 u84 84) u96 96)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R Z7076 u16 16) u80 80),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,Z2210,Z3455,(R Z5106 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5119 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1117 u24 24),Z7158,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2237,Z3463⟩,⟨⟨(R u1 Z195 1),(R Z5361 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1418,Z7490,Z1418,Z1418⟩,(R u109 Z2412 109),Z3813⟩,⟨⟨(R u106 Z504 106),Z5589,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u113 Z2617 113),(R (R (R Z4340 u39 39) u86 86) u103 103)⟩,⟨⟨(R Z692 u16 16),(R (R Z6328 u16 16) u80 80),(R Z692 u16 16),(R Z692 u16 16)⟩,Z1862,(R (R Z3048 u124 124) u127 127),(R Z4954 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5166 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1292 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u106 Z2272 106),Z3564⟩,⟨⟨(R u72 Z286 72),(R (R (R (R Z5423 u39 39) u86 86) u87 87) u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z7556 u64 64),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,(R Z2483 u80 80),Z3877⟩,⟨⟨Z545,Z5641,Z545,Z545⟩,(R Z1737 u42 42),(R u120 Z2772 120),(R (R (R Z4524 u39 39) u96 96) u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6791 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1962,(R u109 (R u93 Z3141 93) 109),(R (R Z4983 u39 39) u103 103)⟩⟩,⟨⟨⟨Z87,(R Z5230 u87 87),Z87,Z87⟩,⟨Z1347,(R (R Z7438 u16 16) u80 80),Z1347,Z1347⟩,(R u109 Z2315 109),Z3633⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z5459 u86 86) u96 96),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u93 Z1490 93),Z7735,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2518 113),Z4087⟩,⟨⟨Z568,(R Z5711 u96 96),Z568,Z568⟩,Z1815,(R u120 (R u88 Z2885 88) 120),(R (R Z4628 u39 39) u103 103)⟩,⟨⟨(R Z933 u84 84),Z6848,(R Z933 u84 84),(R Z933 u84 84)⟩,Z2067,Z3319,(R (R Z5030 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5277 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1385,(R (R Z7462 u16 16) u80 80),Z1385,Z1385⟩,(R u109 Z2358 109),Z3735⟩,⟨⟨Z476,(R Z5526 u87 87),Z476,Z476⟩,⟨(R u93 Z1533 93),Z7806,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2558 113),Z4168⟩,⟨⟨Z606,(R (R Z5790 u39 39) u103 103),Z606,Z606⟩,Z1832,(R u106 Z2991 106),Z4916⟩,⟨⟨Z999,(R (R Z6937 u16 16) u80 80),Z999,Z999⟩,(R u106 Z2182 106),Z3412,(R Z5083 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5129,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1161,(R (R Z7195 u16 16) u80 80),Z1161,Z1161⟩,Z2241,Z3491⟩,⟨⟨Z247,(R (R (R Z5374 u39 39) u84 84) u103 103),Z247,Z247⟩,⟨(R u60 Z1423 60),(R Z7500 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R Z2456 u64 64),Z3830⟩,⟨⟨Z518,(R Z5599 u96 96),Z518,Z518⟩,(R u49 (R u1 Z1675 1) 49),(R Z2651 u56 56),(R Z4428 u96 96)⟩,⟨⟨(R Z718 u80 80),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1867,(R u60 Z3056 60),(R Z4961 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5181,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1315,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1315,Z1315⟩,(R u106 Z2279 106),Z3589⟩,⟨⟨Z300,(R Z5431 u86 86),Z300,Z300⟩,⟨(R u29 Z1468 29),Z7582,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2487 u80 80),Z3881⟩,⟨⟨Z550,(R Z5658 u96 96),Z550,Z550⟩,(R u106 Z1756 106),(R (R Z2810 u39 39) u56 56),(R (R Z4557 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6800,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1972,(R (R Z3181 u61 61) u64 64),Z4993⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5242,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1353,(R (R Z7444 u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2321 109),Z3642⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5473 u39 39) u86 86) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,(R Z7747 u64 64),Z1500,Z1500⟩,(R u49 Z2526 49),Z4099⟩,⟨⟨Z575,(R Z5720 u96 96),Z575,Z575⟩,Z1820,(R u113 Z2921 113),(R (R Z4643 u39 39) u103 103)⟩,⟨⟨Z943,Z6856,Z943,Z943⟩,(R u120 (R u72 Z2072 72) 120),Z3325,(R Z5059 u87 87)⟩⟩,⟨⟨⟨Z161,(R (R Z5287 u39 39) u103 103),Z161,Z161⟩,⟨Z1395,(R (R Z7472 u16 16) u80 80),Z1395,Z1395⟩,(R u109 (R u106 Z2362 106) 109),Z3758⟩,⟨⟨(R u106 Z489 106),(R (R (R (R Z5534 u39 39) u87 87) u96 96) u103 103),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u29 Z1556 29),(R u49 Z2586 49),(R (R Z4223 u39 39) u103 103)⟩,⟨⟨(R Z614 u80 80),Z5805,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1836,(R u63 (R u60 Z3000 60) 63),Z4924⟩,⟨⟨Z1009,(R (R Z6944 u16 16) u80 80),Z1009,Z1009⟩,(R u106 Z2186 106),Z3424,(R Z5093 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5139 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1170 u24 24),(R (R Z7305 u16 16) u80 80),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u60 Z2250 60),Z3506⟩,⟨⟨Z265,(R Z5384 u84 84),Z265,Z265⟩,⟨Z1427,Z7522,Z1427,Z1427⟩,(R (R Z2461 u16 16) u64 64),Z3861⟩,⟨⟨Z525,(R (R Z5609 u39 39) u103 103),Z525,Z525⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2713 113),Z4464⟩,⟨⟨Z722,(R (R Z6779 u16 16) u80 80),Z722,Z722⟩,(R u109 Z1906 109),(R u60 Z3066 60),(R Z4970 u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5212 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1323,(R (R Z7418 u16 16) u80 80),Z1323,Z1323⟩,(R Z2293 u124 124),Z3614⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5438 u86 86),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1475 29),Z7691,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2507 113),Z3885⟩,⟨⟨Z556,Z5674,Z556,Z556⟩,(R Z1787 u39 39),(R u120 (R u88 Z2875 88) 120),Z4583⟩,⟨⟨Z894,Z6813,Z894,Z894⟩,Z1976,Z3208,(R (R (R Z5004 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5253,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1358,(R (R Z7451 u16 16) u80 80),Z1358,Z1358⟩,(R u45 Z2331 45),Z3651⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5483 u39 39) u86 86) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),Z7770,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2531 49),(R Z4147 u96 96)⟩,⟨⟨Z585,(R (R (R Z5730 u39 39) u96 96) u103 103),Z585,Z585⟩,Z1824,(R u60 Z2950 60),Z4688⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z6869,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R u120 (R u72 Z2076 72) 120),Z3337,Z5068⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R (R Z5329 u84 84) u87 87) u96 96),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1409,(R (R Z7477 u16 16) u80 80),Z1409,Z1409⟩,Z2382,Z3762⟩,⟨⟨Z496,(R Z5553 u87 87),Z496,Z496⟩,(R u63 (R u29 Z1566 29) 63),(R u49 Z2591 49),(R (R Z4258 u84 84) u87 87)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5855,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1847,(R u60 Z3009 60),Z4931⟩,⟨⟨(R u29 Z1044 29),(R Z7033 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2197,Z3437,(R Z5100 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5146 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1261 29),(R (R Z7401 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u60 Z2261 60),Z3536⟩,⟨⟨(R u72 Z275 72),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u60 Z1431 60),Z7532,(R u60 Z1431 60),(R u60 Z1431 60)⟩,Z2472,Z3873⟩,⟨⟨Z541,(R (R Z5626 u39 39) u103 103),Z541,Z541⟩,(R Z1733 u42 42),Z2754,(R Z4516 u96 96)⟩,⟨⟨(R Z771 u80 80),(R (R Z6784 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1937,(R (R u60 Z3074 60) u64 64),(R Z4977 u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5223 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1330,(R (R Z7434 u16 16) u80 80),Z1330,Z1330⟩,(R u45 Z2305 45),Z3618⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z5448 u86 86),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1485 93),Z7710,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2513 113),(R Z4077 u96 96)⟩,⟨⟨Z562,(R (R Z5685 u39 39) u103 103),Z562,Z562⟩,Z1800,(R u120 Z2880 120),(R (R Z4592 u39 39) u103 103)⟩,⟨⟨Z907,Z6840,Z907,Z907⟩,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5015⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5263 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1376,(R (R Z7455 u16 16) u80 80),Z1376,Z1376⟩,(R u45 Z2338 45),Z3718⟩,⟨⟨Z460,(R (R (R Z5513 u39 39) u87 87) u103 103),Z460,Z460⟩,⟨(R u29 Z1508 29),Z7785,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2554 113),(R (R Z4157 u39 39) u103 103)⟩,⟨⟨Z599,(R (R Z5753 u39 39) u103 103),Z599,Z599⟩,Z1828,Z2964,Z4908⟩,⟨⟨Z992,(R (R Z6886 u16 16) u80 80),Z992,Z992⟩,(R u109 Z2122 109),Z3359,(R (R Z5077 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5350 u84 84),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1413,(R (R Z7484 u16 16) u80 80),Z1413,Z1413⟩,(R u63 (R u45 Z2394 45) 63),Z3771⟩,⟨⟨(R u106 Z500 106),(R (R (R Z5564 u39 39) u87 87) u103 103),(R u106 Z500 106),(R u106 Z500 106)⟩,(R u93 Z1591 93),(R u113 Z2613 113),(R Z4332 u86 86)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6316 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1856,Z3041,(R (R (R Z4944 u39 39) u84 84) u103 103)⟩,⟨⟨Z1101,(R (R Z7080 u16 16) u80 80),Z1101,Z1101⟩,Z2211,Z3456,(R (R (R Z5107 u39 39) u87 87) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5121,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1118 u24 24),(R Z7166 u64 64),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2238,Z3465⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1419,Z7495,Z1419,Z1419⟩,(R u109 Z2421 109),Z3818⟩,⟨⟨Z512,(R (R Z5590 u39 39) u103 103),Z512,Z512⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2628,(R Z4361 u86 86)⟩,⟨⟨(R Z694 u16 16),(R (R Z6341 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1864,(R (R Z3050 u124 124) u127 127),(R (R Z4955 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5167 u39 39) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1293 93),(R (R Z7407 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2273,Z3572⟩,⟨⟨(R u72 Z288 72),(R (R Z5425 u86 86) u87 87),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R (R Z1462 u96 96) u124 124),Z7557,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R Z2484 u80 80),Z3878⟩,⟨⟨Z546,(R Z5654 u96 96),Z546,Z546⟩,(R u106 Z1749 106),(R u120 Z2774 120),(R Z4529 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1963,(R u109 (R u93 Z3150 93) 109),Z4986⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5236 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1348,(R (R Z7439 u16 16) u80 80),Z1348,Z1348⟩,(R u109 Z2318 109),Z3635⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5462 u86 86) u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u93 Z1492 93),(R Z7740 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2521 113),(R (R Z4089 u39 39) u103 103)⟩,⟨⟨Z569,(R Z5715 u96 96),Z569,Z569⟩,(R Z1817 u103 103),(R u120 (R u88 Z2886 88) 120),(R (R Z4631 u39 39) u103 103)⟩,⟨⟨(R Z934 u86 86),Z6849,(R Z934 u86 86),(R Z934 u86 86)⟩,(R u120 Z2068 120),Z3320,(R (R Z5031 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5279,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1388,(R (R Z7466 u16 16) u80 80),Z1388,Z1388⟩,(R u109 Z2359 109),Z3739⟩,⟨⟨(R Z483 u42 42),(R Z5527 u87 87),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1536 93),Z7833,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2576 49),Z4184⟩,⟨⟨Z611,(R (R Z5791 u39 39) u103 103),Z611,Z611⟩,Z1833,(R u106 Z2992 106),Z4919⟩,⟨⟨Z1003,(R (R Z6938 u16 16) u80 80),Z1003,Z1003⟩,(R u106 Z2183 106),Z3413,(R Z5086 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5130 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1164,(R (R Z7200 u16 16) u80 80),Z1164,Z1164⟩,Z2242,Z3493⟩,⟨⟨Z255,(R Z5376 u84 84),Z255,Z255⟩,⟨Z1424,Z7516,Z1424,Z1424⟩,(R (R Z2458 u16 16) u64 64),Z3854⟩,⟨⟨Z519,(R (R (R Z5600 u39 39) u96 96) u103 103),Z519,Z519⟩,(R u49 (R u1 Z1678 1) 49),(R u120 Z2660 120),(R (R Z4440 u39 39) u103 103)⟩,⟨⟨(R Z719 u80 80),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1869,(R u60 Z3060 60),(R Z4964 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5185,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1316,(R (R Z7415 u16 16) u80 80),Z1316,Z1316⟩,(R u106 Z2281 106),Z3591⟩,⟨⟨Z314,(R Z5434 u86 86),Z314,Z314⟩,⟨(R u29 Z1470 29),Z7618,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2490 49),Z3882⟩,⟨⟨Z551,(R Z5661 u96 96),Z551,Z551⟩,Z1761,(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R Z4558 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6801,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1973,(R (R Z3182 u61 61) u64 64),(R (R Z4994 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5245,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1354,(R (R Z7445 u16 16) u80 80),Z1354,Z1354⟩,(R u109 Z2322 109),Z3644⟩,⟨⟨(R u1 Z414 1),(R Z5475 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1501 29),Z7748,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2527 49),Z4104⟩,⟨⟨Z579,(R Z5723 u96 96),Z579,Z579⟩,Z1821,Z2942,(R (R Z4644 u39 39) u103 103)⟩,⟨⟨Z959,Z6857,Z959,Z959⟩,(R u120 Z2073 120),Z3327,Z5060⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5290 u39 39) u103 103),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1396,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1396,Z1396⟩,(R u109 Z2363 109),Z3759⟩,⟨⟨Z491,(R (R Z5537 u87 87) u96 96),Z491,Z491⟩,(R u63 (R u29 Z1557 29) 63),(R u49 Z2587 49),(R (R Z4224 u39 39) u103 103)⟩,⟨⟨(R Z616 u80 80),(R (R Z5823 u39 39) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1837,(R u63 (R u60 Z3004 60) 63),(R Z4926 u96 96)⟩,⟨⟨(R Z1010 u24 24),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u106 Z2187 106),Z3427,(R (R (R Z5094 u39 39) u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5140 u39 39) u96 96) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1254,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1254,Z1254⟩,(R u60 Z2252 60),Z3512⟩,⟨⟨Z266,(R Z5385 u84 84),Z266,Z266⟩,⟨(R u60 Z1428 60),Z7524,(R u60 Z1428 60),(R u60 Z1428 60)⟩,Z2466,Z3864⟩,⟨⟨Z531,(R (R Z5617 u39 39) u103 103),Z531,Z531⟩,(R u113 (R u65 Z1704 65) 113),Z2734,(R Z4469 u96 96)⟩,⟨⟨Z724,(R (R Z6780 u16 16) u80 80),Z724,Z724⟩,(R Z1920 u103 103),(R u60 Z3067 60),(R (R (R Z4971 u39 39) u87 87) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5214 u39 39) u86 86) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1327,(R (R Z7419 u16 16) u80 80),Z1327,Z1327⟩,(R u45 Z2297 45),Z3615⟩,⟨⟨(R u72 Z328 72),(R Z5441 u86 86),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1477 29),Z7703,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2509 113),Z3886⟩,⟨⟨Z557,Z5675,Z557,Z557⟩,(R Z1788 u39 39),(R u120 (R u88 Z2876 88) 120),Z4584⟩,⟨⟨Z900,Z6833,Z900,Z900⟩,Z2030,Z3209,(R Z5006 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5259 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1359,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1359,Z1359⟩,(R u45 Z2332 45),Z3689⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5486 u39 39) u86 86) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1505 29),(R Z7775 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2532 49),Z4152⟩,⟨⟨(R Z586 u16 16),(R Z5738 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1825,Z2953,Z4904⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6872,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u109 (R u106 Z2110 106) 109),Z3339,Z5071⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5335 u84 84) u87 87),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1410,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1410,Z1410⟩,(R u45 Z2383 45),Z3763⟩,⟨⟨Z497,(R Z5554 u87 87),Z497,Z497⟩,(R u29 Z1567 29),(R u113 Z2603 113),(R (R (R Z4282 u39 39) u84 84) u103 103)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z6310 u16 16) u80 80),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1848,(R u63 Z3011 63),Z4932⟩,⟨⟨(R u29 Z1050 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1050 29),(R u29 Z1050 29)⟩,Z2198,Z3451,(R Z5103 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5157 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1278,(R (R Z7402 u16 16) u80 80),Z1278,Z1278⟩,(R u60 Z2262 60),Z3540⟩,⟨⟨(R u72 Z277 72),(R Z5410 u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u60 Z1432 60),Z7533,(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2473,Z3874⟩,⟨⟨Z542,(R (R Z5627 u39 39) u103 103),Z542,Z542⟩,(R Z1734 u42 42),(R Z2755 u56 56),(R Z4519 u96 96)⟩,⟨⟨(R Z772 u80 80),(R (R Z6785 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1940,(R (R u60 Z3075 60) u64 64),Z4979⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5224 u87 87) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1333,(R (R Z7435 u16 16) u80 80),Z1333,Z1333⟩,(R (R u45 Z2312 45) u61 61),Z3619⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5449 u86 86),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1486 93),(R Z7732 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2514 113),(R Z4079 u96 96)⟩,⟨⟨Z564,Z5693,Z564,Z564⟩,Z1811,(R u120 (R u88 Z2881 88) 120),Z4599⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z6841,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,(R (R (R Z2054 u8 8) u39 39) u56 56),(R u120 Z3304 120),(R (R Z5021 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5266 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1382,(R (R Z7459 u16 16) u80 80),Z1382,Z1382⟩,(R u45 Z2339 45),Z3719⟩,⟨⟨Z465,(R Z5516 u87 87),Z465,Z465⟩,⟨(R u29 Z1509 29),Z7797,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2555 113),(R (R Z4159 u39 39) u103 103)⟩,⟨⟨Z600,(R (R Z5762 u39 39) u103 103),Z600,Z600⟩,Z1829,(R u106 Z2978 106),Z4912⟩,⟨⟨Z993,(R Z6900 u64 64),Z993,Z993⟩,(R u106 Z2176 106),Z3380,(R Z5079 u84 84)⟩⟩,⟨⟨⟨Z182,(R (R (R Z5355 u39 39) u84 84) u103 103),Z182,Z182⟩,⟨Z1414,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1414,Z1414⟩,(R u45 Z2395 45),Z3773⟩,⟨⟨(R u106 Z501 106),(R Z5575 u87 87),(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1627 u16 16) u24 24),(R u113 Z2614 113),(R (R (R Z4337 u39 39) u86 86) u103 103)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6318 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1857,Z3045,(R Z4947 u84 84)⟩,⟨⟨Z1102,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1102,Z1102⟩,Z2212,Z3458,(R Z5110 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16785 ok16785)
