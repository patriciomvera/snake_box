import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s19424 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 138550008840236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 90673421238059478307651620) (lf 117112082825364) (lf 783715955829489692)) (node (node (lf 13624270987) (lf 123158724870216) (lf 13624270987) (lf 13624270987)) (lf 12148170899) (lf 15101305041) (lf 13423108168)) (node (node (lf 7674638247921714299016) (lf 114359142055956) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4362592311) (lf 2089087) (lf 7822284257551779889168)) (node (lf 1288081174635470870) (lf 5436416009) (lf 3547567) (lf 7084333437505344225310))) (node (node (node (lf 2483101701) (lf 9371909855430677545006) (lf 2483101701) (lf 2483101701)) (lf 26941189349391) (lf 1558297154291384394) (lf 10940039198)) (node (node (lf 95118293049477) (lf 139654889193596) (lf 95118293049477) (lf 95118293049477)) (lf 3691405351) (lf 1597603) (lf 15033720928)) (node (node (lf 99516339626131) (lf 130853024677926) (lf 99516339626131) (lf 99516339626131)) (lf 12819226783) (lf 3449251) (lf 6715326497336932417564)) (node (lf 1466531) (lf 15906513093) (lf 3375457) (lf 9371909846634584522782))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 131403384971407) (lf 1843421) (lf 13087637548)) (node (node (lf 96217938927759) (lf 7674593206973476683784) (lf 96217938927759) (lf 96217938927759)) (lf 499755) (lf 16040943787) (lf 85771570872336)) (node (node (lf 5838659591) (lf 6494001601647080685604) (lf 5838659591) (lf 5838659591)) (lf 680003) (lf 3522845) (lf 98966515908636)) (node (lf 100617059360903) (lf 7449698319) (lf 3178869) (lf 864791188308672552))) (node (node (node (lf 4899086345) (lf 8265042170506912530496) (lf 4899086345) (lf 4899086345)) (lf 35737416622097) (lf 1040479) (lf 1135006073083625524)) (node (node (lf 44531361882121) (lf 91268994875406) (lf 44531361882121) (lf 44531361882121)) (lf 4094074925) (lf 139654017663206) (lf 6420241635954756255760)) (node (lf 18790662164) (lf 127008023060679) (lf 3211569) (lf 9371900838335818137628)) (node (lf 1400875) (lf 1728595) (lf 3383707) (lf 9297969755648862617644)))) (node (node (node (node (lf 1335429) (lf 7822239238048180518958) (lf 1335429) (lf 1335429)) (lf 97318390243469) (lf 5839151127) (lf 954852741669879836)) (node (node (lf 9887652990688889487364) (lf 139651399532616) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 8929043885775664726162) (lf 1925349) (lf 14228414548)) (node (node (lf 10134659219) (lf 1228822) (lf 10134659219) (lf 10134659219)) (lf 4228309039) (lf 2089185) (lf 109960827043856)) (node (lf 104464276177038) (lf 114912455614601) (lf 3359055) (lf 7084369466302363254814))) (node (node (node (lf 2483200005) (lf 100067638165556) (lf 2483200005) (lf 2483200005)) (lf 25841409253391) (lf 1827027) (lf 94568939094056)) (node (node (lf 6346382602072256233604) (lf 6493893499862860808200) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12819292327) (lf 15369543845) (lf 16912769148)) (node (node (lf 117108525670533) (lf 130853695766576) (lf 117108525670533) (lf 117108525670533)) (lf 1441187619047702576) (lf 3211529) (lf 86871887822876)) (node (lf 10773132748219717271556) (lf 15906611397) (lf 3490145) (lf 9372080983420424912926))) (node (node (node (lf 9597689991) (lf 105565330604086) (lf 9597689991) (lf 9597689991)) (lf 7010555477762724118670) (lf 14832803997) (lf 11678277678)) (node (node (lf 711647915559436422) (lf 108860778528776) (lf 711647915559436422) (lf 711647915559436422)) (lf 1564861) (lf 200119438647402) (lf 6641539514444890226704)) (node (node (lf 118209782145171) (lf 130853024677926) (lf 118209782145171) (lf 118209782145171)) (lf 1728707) (lf 3473695) (lf 9297978754052024352796)) (node (lf 1035927981061849222) (lf 12322920488879004368910) (lf 3309941) (lf 13422362664))) (node (node (node (lf 110510650499207) (lf 9371900858127027437632) (lf 110510650499207) (lf 110510650499207)) (lf 35737416572945) (lf 17114603743) (lf 1135007172595253302)) (node (node (lf 10035389073414974177288) (lf 1163278) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 8389107757) (lf 16309182643) (lf 7084333429808762830864)) (node (lf 1279055281468375052) (lf 1035945575462789314) (lf 3408183) (lf 138548935098396)) (node (lf 11611234443) (lf 16309199059) (lf 3539327) (lf 9371765739143089799212)))) (node (node (node (node (lf 1335431) (lf 7896071250339426730030) (lf 1335431) (lf 1335431)) (lf 6936768500368374268044) (lf 122609976533143) (lf 13087506460)) (node (node (lf 10537246859) (lf 138552693194836) (lf 10537246859) (lf 10537246859)) (lf 3557072917) (lf 1990887) (lf 1144030864524427348)) (node (node (lf 14161207443) (lf 96768029491236) (lf 14161207443) (lf 14161207443)) (lf 8523341871) (lf 2072769) (lf 117657408552976)) (node (lf 999903581552427150) (lf 114362699792520) (lf 3293521) (lf 9298023791147809767454))) (node (node (node (lf 10000343173) (lf 9371810779537410097204) (lf 10000343173) (lf 10000343173)) (lf 91277957943850287122169894) (lf 1810525) (lf 1597480)) (node (node (lf 3154255887) (lf 96766150443016) (lf 3154255887) (lf 3154255887)) (lf 855784546461073558) (lf 15503777959) (lf 17046683715)) (node (node (lf 954848892909928580) (lf 114362497499206) (lf 954848892909928580) (lf 954848892909928580)) (lf 175926223028272) (lf 3522833) (lf 1134992876326158364)) (node (lf 810742502000967812) (lf 990906280788394124) (lf 3195235) (lf 900814488306286632))) (node (node (node (lf 10134610055) (lf 116560447045686) (lf 10134610055) (lf 10134610055)) (lf 8781505959783715618958) (lf 1826911) (lf 954862087988478004)) (node (node (lf 783713206178758790) (lf 114358605185036) (lf 783713206178758790) (lf 783713206178758790)) (lf 1564843) (lf 15906676909) (lf 86871082516496)) (node (node (lf 118209782145159) (lf 129754184122416) (lf 118209782145159) (lf 118209782145159)) (lf 14295834821) (lf 3162407) (lf 9298023790048298139676)) (node (lf 2751782949) (lf 6510223377) (lf 3449251) (lf 15033172008))) (node (node (node (lf 900799099506311300) (lf 123158187999296) (lf 900799099506311300) (lf 900799099506311300)) (lf 106114751783057) (lf 17114587295) (lf 954868679756505152)) (node (node (lf 79724190736521) (lf 108861181181966) (lf 79724190736521) (lf 79724190736521)) (lf 12685058221) (lf 24965185588) (lf 7822230214356251344912)) (node (lf 103364630315148) (lf 1035945575395639430) (lf 3473723) (lf 810734797835272222)) (node (lf 8633859947400709554314) (lf 1744981) (lf 963859940119330832) (lf 9371810775139363586092)))) (node (node (node (node (lf 1597579) (lf 116559910174766) (lf 1597579) (lf 1597579)) (lf 8707709974640019669132) (lf 118211594469526) (lf 810737553727979550)) (node (node (lf 9731940485) (lf 139652339056726) (lf 9731940485) (lf 9731940485)) (lf 12685058213) (lf 1925315) (lf 14362894422)) (node (node (lf 3557007381) (lf 130852890460196) (lf 3557007381) (lf 3557007381)) (lf 12953575583) (lf 3187075) (lf 9372080975723843518480)) (node (lf 417827) (lf 1663115) (lf 3424599) (lf 116558836432926))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (lf 105015240155303) (lf 8389369941) (lf 864785697394393132)) (node (node (lf 87420906365067) (lf 1114120) (lf 87420906365067) (lf 87420906365067)) (lf 1581237) (lf 24159780904) (lf 702640709391581200)) (node (node (lf 1237015) (lf 1704016) (lf 1237015) (lf 1237015)) (lf 1581233) (lf 3375389) (lf 9371720694350722990108)) (node (lf 8412526040113556504708) (lf 1062970472298741900) (lf 3309929) (lf 864786790262095912))) (node (node (node (lf 13355901063) (lf 9371954895824997842998) (lf 13355901063) (lf 13355901063)) (lf 35737416622125) (lf 6510338079) (lf 12080021539)) (node (node (lf 26939175854089) (lf 129751768203276) (lf 26939175854089) (lf 26939175854089)) (lf 4362575925) (lf 8523735147) (lf 864770297587630096)) (node (node (lf 963870385950048390) (lf 130855172161606) (lf 963870385950048390) (lf 963870385950048390)) (lf 15369674949) (lf 3457327) (lf 9371846795140289593372)) (node (lf 3288670245) (lf 14027399313) (lf 3416479) (lf 7084333445201925619756))) (node (node (node (lf 1006739467) (lf 116561655005256) (lf 1006739467) (lf 1006739467)) (lf 105564995960976) (lf 1585320401457348688) (lf 12886237248)) (node (node (lf 114910844559503) (lf 91269397528596) (lf 114910844559503) (lf 114910844559503)) (lf 16980091053) (lf 25099419702) (lf 7084369458605781860368)) (node (lf 990895282651824268) (lf 4899528713) (lf 3440961) (lf 1134993975837786142)) (node (lf 26941055082509) (lf 121510330671253) (lf 10939924496) (lf 9371900847131911159852))))) (node (node (node (node (node (lf 1106053) (lf 139649520484396) (lf 1106053) (lf 1106053)) (lf 97318390292645) (lf 990909030104334484) (lf 810737553593761820)) (node (node (lf 909820592747806859) (lf 9298167929425630068808) (lf 909820592747806859) (lf 909820592747806859)) (lf 16308936883) (lf 123709958095056) (lf 13422362691)) (node (node (lf 936845489248256140) (lf 96767089967126) (lf 936845489248256140) (lf 936845489248256140)) (lf 4362592303) (lf 1720444884026638398) (lf 105562780467216)) (node (lf 1288081174635470862) (lf 12101424440460528091144) (lf 3227973) (lf 95668115193886))) (node (node (node (lf 4630585349) (lf 123156980039726) (lf 4630585349) (lf 4630585349)) (lf 26941189316623) (lf 1827037) (lf 10603749406)) (node (node (lf 10537246853) (lf 76974940848136) (lf 10537246853) (lf 10537246853)) (lf 3691405335) (lf 8929278100447367282850) (lf 15033172035)) (node (node (lf 117108525670547) (lf 108863462883376) (lf 117108525670547) (lf 117108525670547)) (lf 17114325167) (lf 3482023) (lf 7084261378811794538524)) (node (lf 1351717) (lf 14027366541) (lf 3408225) (lf 123155906297886))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 105015105872015) (lf 15101304989) (lf 1135014320024813612)) (node (node (lf 96217938911371) (lf 91268592222216) (lf 96217938911371) (lf 96217938911371)) (lf 516147) (lf 1071986469458493610) (lf 9297861653864642740240)) (node (node (lf 5838921751) (lf 91270471270436) (lf 5838921751) (lf 5838921751)) (lf 1614019) (lf 3359007) (lf 9297969746852769595420)) (node (lf 127005875364007) (lf 7449665551) (lf 3195253) (lf 12214255656))) (node (node (node (lf 40134926016521) (lf 109964048269376) (lf 40134926016521) (lf 40134926016521)) (lf 35737416605737) (lf 778271) (lf 1144013269854871604)) (node (node (lf 44533509398541) (lf 96766553096206) (lf 44533509398541) (lf 44533509398541)) (lf 4094074909) (lf 131407344877742) (lf 6641602564839673528336)) (node (lf 18790662152) (lf 118210990497927) (lf 3391797) (lf 117658213859356)) (node (lf 3154485291) (lf 5839167571) (lf 3408255) (lf 9371756731943835041836)))) (node (node (node (node (lf 1597573) (lf 100067235512366) (lf 1597573) (lf 1597573)) (lf 130304007577765) (lf 5839052823) (lf 954870333855924252)) (node (node (lf 86321394720907) (lf 117661971955796) (lf 86321394720907) (lf 86321394720907)) (lf 1482805) (lf 1876163) (lf 14227767363)) (node (node (lf 12013707411) (lf 96767089967126) (lf 12013707411) (lf 12013707411)) (lf 4228309023) (lf 2089153) (lf 116557896908816)) (node (lf 122056462221454) (lf 114362699792580) (lf 3457359) (lf 100066161770526))) (node (node (node (lf 4630683653) (lf 9297978767246163886132) (lf 4630683653) (lf 4630683653)) (lf 61026049810471) (lf 1827019) (lf 105564055535656)) (node (node (lf 1171471) (lf 81372987424776) (lf 1171471) (lf 1171471)) (lf 12819292311) (lf 129757741613220) (lf 16912449603)) (node (node (lf 117110136348821) (lf 108864805060676) (lf 117110136348821) (lf 117110136348821)) (lf 1441187619047702576) (lf 3244301) (lf 9297870667660967264284)) (node (lf 10773132750418740527108) (lf 14832672909) (lf 3514795) (lf 783720896249823272))) (node (node (node (lf 10134560903) (lf 9298023804341949300790) (lf 10134560903) (lf 10134560903)) (lf 8781505959783715651750) (lf 2072797) (lf 1144009973803499566)) (node (node (lf 783705509597364358) (lf 114358336749576) (lf 783705509597364358) (lf 783705509597364358)) (lf 1548467) (lf 16980484331) (lf 7084261372214724771856)) (node (node (lf 100615985488007) (lf 107763951239216) (lf 100615985488007) (lf 100615985488007)) (lf 1613893) (lf 3490079) (lf 9371765730346996776988)) (node (lf 8486322024707295297670) (lf 1712209) (lf 3211639) (lf 14227767336))) (node (node (node (lf 110510650499205) (lf 8265105220901695832128) (lf 110510650499205) (lf 110510650499205)) (lf 11215841098488869093392) (lf 15101321375) (lf 1144014371850010678)) (node (node (lf 10035389090457605750796) (lf 130851414065166) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8389107741) (lf 16309174450) (lf 95667175669776)) (node (lf 1279072875734867988) (lf 963880284776317062) (lf 3424567) (lf 139648446742556)) (node (lf 15772000427) (lf 14295916691) (lf 819744752043212816) (lf 7379562415175108132908)))) (node (node (node (node (lf 1597575) (lf 105564793733166) (lf 1597575) (lf 1597575)) (lf 8707709976289488486564) (lf 122060220809414) (lf 1135014318951071772)) (node (node (lf 11610988683) (lf 139652204838996) (lf 11610988683) (lf 11610988683)) (lf 11363464594523139899412) (lf 1892547) (lf 14362001443)) (node (node (lf 945853788350218387) (lf 108862657576996) (lf 945853788350218387) (lf 945853788350218387)) (lf 8523341855) (lf 16980385985) (lf 123154966773776)) (node (lf 303139) (lf 114362699776136) (lf 3342675) (lf 9371810767442782191646))) (node (node (node (lf 11074084997) (lf 7896107282434980642868) (lf 11074084997) (lf 11074084997)) (lf 91277957943850287122169870) (lf 6510321749) (lf 139648916504616)) (node (node (lf 2080497675) (lf 107761266884616) (lf 2080497675) (lf 2080497675)) (lf 12953510069) (lf 130857387475110) (lf 17047249022)) (node (node (lf 954862087519248530) (lf 1622086) (lf 954862087519248530) (lf 954862087519248530)) (lf 175926223011888) (lf 3408153) (lf 7379472334386467536924)) (node (lf 1026919682631049378) (lf 1062963874826322060) (lf 3260771) (lf 963864884028997672))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 8781505959233624260750) (lf 6510338135) (lf 954862082686738484)) (node (node (lf 1187857) (lf 130851279847436) (lf 1187857) (lf 1187857)) (lf 1466539) (lf 16980484269) (lf 9297870661063897497616)) (node (node (lf 819742003734659206) (lf 108864805060676) (lf 819742003734659206) (lf 819742003734659206)) (lf 15369576645) (lf 3457321) (lf 9371810766343270563868)) (node (lf 3288670247) (lf 53331750363153) (lf 3187075) (lf 16912449576))) (node (node (node (lf 109960357789828) (lf 138551351017536) (lf 109960357789828) (lf 109960357789828)) (lf 106114751766673) (lf 1843297) (lf 954870336271843392)) (node (node (lf 97316511015053) (lf 114358739402766) (lf 97316511015053) (lf 97316511015053)) (lf 12685058205) (lf 204517484953652) (lf 98965710602256)) (node (lf 120956816359564) (lf 1646665) (lf 3350935) (lf 864777994169024542)) (node (lf 1417261) (lf 5704818709) (lf 963849490866397200) (lf 109962706092076)))) (node (node (node (node (lf 1335443) (lf 9298113871936450363438) (lf 1335443) (lf 1335443)) (lf 8707709976289488437388) (lf 122060220711062) (lf 819744752982736926)) (node (node (lf 95118293082253) (lf 9372081014206750490710) (lf 95118293082253) (lf 95118293082253)) (lf 12685058197) (lf 1925283) (lf 1135024764781297750)) (node (node (lf 5704491029) (lf 96768163708966) (lf 5704491029) (lf 5704491029)) (lf 12819292335) (lf 3318163) (lf 711654505716105244)) (node (lf 1351843) (lf 14027415749) (lf 3359067) (lf 9298113863140357341214))) (node (node (node (lf 13221601413) (lf 9298113875234985246772) (lf 13221601413) (lf 13221601413)) (lf 97318524477583) (lf 6241820701) (lf 963864889196724268)) (node (node (lf 96216999387275) (lf 6493992579054663139336) (lf 96216999387275) (lf 96216999387275)) (lf 12886393012) (lf 7449976939) (lf 6641530507245635469328)) (node (node (lf 2080563219) (lf 130855843250256) (lf 2080563219) (lf 2080563219)) (lf 565315) (lf 3391773) (lf 95667980976156)) (node (lf 1368103) (lf 7449747527) (lf 3244397) (lf 11677319208))) (node (node (node (lf 13356032135) (lf 138550679928886) (lf 13356032135) (lf 13356032135)) (lf 26941189365777) (lf 778327) (lf 12080930868)) (node (node (lf 44531361898505) (lf 82472901722126) (lf 44531361898505) (lf 44531361898505)) (lf 4362575917) (lf 8523735087) (lf 954842291477217296)) (node (node (lf 963870386419851398) (lf 130855843250256) (lf 963870386419851398) (lf 963870386419851398)) (lf 14295801989) (lf 3506479) (lf 7896161312436369653788)) (node (lf 2751766537) (lf 15101206673) (lf 3506557) (lf 95669054717996))) (node (node (node (lf 9597722763) (lf 8265105225299742343240) (lf 9597722763) (lf 9597722763)) (lf 105564995944592) (lf 193520556818512) (lf 12885450816)) (node (node (lf 97316510998665) (lf 114359142055956) (lf 97316510998665) (lf 97316510998665)) (lf 16980091037) (lf 2072701) (lf 100065222246416)) (node (lf 1302559) (lf 5436416069) (lf 3473729) (lf 7895981169550786134046)) (node (lf 59926672416805) (lf 120960574963908) (lf 9664225296) (lf 117659287601196))))) (node (node (node (node (node (lf 1138821) (lf 9372080991117006307372) (lf 1138821) (lf 1138821)) (lf 130303739125925) (lf 120960574849172) (lf 819744752848519196)) (node (node (lf 1155085) (lf 9371954905720602493000) (lf 1155085) (lf 1155085)) (lf 12282388627) (lf 194620672196642) (lf 13423370312)) (node (node (lf 936845489248256136) (lf 108861718052886) (lf 936845489248256136) (lf 936845489248256136)) (lf 4362592287) (lf 140203706269886) (lf 9298023783451228373008)) (node (lf 10551960982613777367054) (lf 114912455614661) (lf 3293509) (lf 9371729702649489375262))) (node (node (node (lf 2483134469) (lf 138550143057966) (lf 2483134469) (lf 2483134469)) (lf 61026184060967) (lf 1810643) (lf 13087522846)) (node (node (lf 11610988677) (lf 78074452492296) (lf 11610988677) (lf 11610988677)) (lf 11437260579116744491030) (lf 15906676933) (lf 15033983072)) (node (node (lf 117110136283283) (lf 114361021104176) (lf 117110136283283) (lf 117110136283283)) (lf 17114325151) (lf 3514795) (lf 7379409283991684235292)) (node (lf 29140078370853) (lf 15906611409) (lf 3440993) (lf 138549069316126))) (node (node (node (lf 2617319431) (lf 138550545711156) (lf 2617319431) (lf 2617319431)) (lf 131403384938639) (lf 1810645) (lf 1144008874291871788)) (node (node (lf 96217938911367) (lf 96766150443016) (lf 96217938911367) (lf 96217938911367)) (lf 417835) (lf 1941613) (lf 711647908646338576)) (node (node (lf 100615985488019) (lf 96768029491236) (lf 100615985488019) (lf 100615985488019)) (lf 1630403) (lf 3408159) (lf 7084369465202851627036)) (node (lf 819750800901554310) (lf 12322920488879407054862) (lf 3228021) (lf 12885426216))) (node (node (node (lf 4899282953) (lf 7896161332227578953792) (lf 4899282953) (lf 4899282953)) (lf 26941055115281) (lf 8523603999) (lf 963870386754863158)) (node (node (lf 44533509398537) (lf 108861181181966) (lf 44533509398537) (lf 44533509398537)) (lf 8389107765) (lf 139654017663150) (lf 7084324422609508073488)) (node (lf 18790645768) (lf 127007083520135) (lf 3424565) (lf 9298122869240100470812)) (node (lf 7181017131) (lf 12470386349580669698066) (lf 3473791) (lf 7822239236948668891180)))) (node (node (node (node (lf 1138823) (lf 9297978763947629002798) (lf 1138823) (lf 1138823)) (lf 130304812884133) (lf 12617996332616565440534) (lf 10940022812)) (node (node (lf 9731940491) (lf 9371909876321398472788) (lf 9731940491) (lf 9731940491)) (lf 3557187621) (lf 1876131) (lf 14228676692)) (node (node (lf 14161191059) (lf 114359276273686) (lf 14161191059) (lf 14161191059)) (lf 8523341879) (lf 17114603713) (lf 9298113855443775946768)) (node (lf 122058542669974) (lf 936859236700815496) (lf 3539279) (lf 9371765731446508404766))) (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (lf 61026049777679) (lf 1728715) (lf 117658683621416)) (node (node (lf 25840603766799) (lf 90169080578056) (lf 25840603766799) (lf 25840603766799)) (lf 12282290327) (lf 16040911047) (lf 16913031292)) (node (node (lf 117110136283269) (lf 1605700) (lf 117110136283269) (lf 117110136283269)) (lf 175926223028284) (lf 3457297) (lf 9371657643955939688476)) (node (lf 99517413499013) (lf 15906414733) (lf 3539297) (lf 810742494416699432))) (node (node (node (lf 11208302727) (lf 8265042165009354391606) (lf 11208302727) (lf 11208302727)) (lf 8781442908838841073806) (lf 1810589) (lf 864790095440904244)) (node (node (lf 783713206245908618) (lf 96766418878476) (lf 783713206245908618) (lf 783713206245908618)) (lf 1548459) (lf 15906726061) (lf 7379409277394614468624)) (node (node (lf 118208171532423) (lf 108863462883376) (lf 118208171532423) (lf 118208171532423)) (lf 1459205866317692932) (lf 3522847) (lf 7822284264148849655836)) (node (lf 26940786663461) (lf 6510223433) (lf 3252619) (lf 14362001448))) (node (node (node (lf 79174032212100) (lf 117660629778496) (lf 79174032212100) (lf 79174032212100)) (lf 106114751783085) (lf 17114587351) (lf 1144014369366499382)) (node (node (lf 10035389090457605750792) (lf 90169483231246) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12953559213) (lf 8389304373) (lf 6715425569931664982032)) (node (lf 1279072875734867980) (lf 1035937878814244998) (lf 3359035) (lf 9372080982320913285148)) (node (lf 11745452171) (lf 16309215443) (lf 954852740864573456) (lf 105564659515436)))) (node (node (node (node (lf 1204363) (lf 9371810776238875213870) (lf 1204363) (lf 1204363)) (lf 8707655931444491223180) (lf 999917328870719638) (lf 89620801191966)) (node (node (lf 86321394720901) (lf 123159664394326) (lf 86321394720901) (lf 86321394720901)) (lf 12148170917) (lf 1892515) (lf 14362632278)) (node (node (lf 1220629) (lf 114360215797796) (lf 1220629) (lf 1220629)) (lf 12953575607) (lf 1843393) (lf 138548129792016)) (node (lf 319523) (lf 876619) (lf 3391829) (lf 8265042151815214858270))) (node (node (node (lf 13221568645) (lf 8265042163909842763828) (lf 13221568645) (lf 13221568645)) (lf 97318524510375) (lf 8389402717) (lf 783720904101576748)) (node (node (lf 2080497671) (lf 108860778528776) (lf 2080497671) (lf 2080497671)) (lf 1499317) (lf 2949192) (lf 1144052854756982908)) (node (node (lf 954862087049461892) (lf 129755660517446) (lf 954862087049461892) (lf 954862087049461892)) (lf 12953575601) (lf 3424537) (lf 94568469331996)) (node (lf 1026915284114751620) (lf 1062970472298791052) (lf 3178857) (lf 11543085096))) (node (node (node (lf 13355835527) (lf 9371909859828724056118) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 794719) (lf 963869287243235380)) (node (node (lf 26939175854093) (lf 90169349013516) (lf 26939175854093) (lf 26939175854093)) (lf 104466222563498) (lf 1135037413930598572) (lf 783705503087001616)) (node (node (lf 963857191810515078) (lf 114362363281476) (lf 963857191810515078) (lf 963857191810515078)) (lf 13490495621) (lf 3391789) (lf 109961632350236)) (node (lf 2751782921) (lf 1513262256791027728) (lf 3219847) (lf 17046683688))) (node (node (node (lf 109960827576454) (lf 139650862661696) (lf 109960827576454) (lf 109960827576454)) (lf 105564995961004) (lf 1585320401457348688) (lf 963875879145463872)) (node (node (lf 114908697059469) (lf 130851414065166) (lf 114908697059469) (lf 114908697059469)) (lf 16980091061) (lf 8523538487) (lf 9297969740255699828752)) (node (lf 120958896808084) (lf 4899528773) (lf 3375425) (lf 963857187447570462)) (node (lf 26941055131661) (lf 12544200348022960848916) (lf 1008895936393117712) (lf 116559775957036)))) (node (node (node (node (lf 1597587) (lf 9371900848231422787630) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 778333) (lf 963859941058854942)) (node (node (lf 10537279629) (lf 138553498501216) (lf 10537279629) (lf 10537279629)) (lf 12148056213) (lf 1990851) (lf 1144031964036055126)) (node (node (lf 5704687637) (lf 108862791794726) (lf 5704687637) (lf 5704687637)) (lf 12819292319) (lf 3326211) (lf 6420178592157042720796)) (node (lf 1368227) (lf 15906463941) (lf 3391835) (lf 8265105202209998159902))) (node (node (node (lf 11074183301) (lf 9371900851529957670964) (lf 11074183301) (lf 11074183301)) (lf 131403519221927) (lf 8389369885) (lf 11543085091)) (node (node (lf 87420906365063) (lf 90169080578056) (lf 87420906365063) (lf 87420906365063)) (lf 516157) (lf 16040960235) (lf 6715317483540607893520)) (node (node (lf 3691241495) (lf 1933420) (lf 3691241495) (lf 3691241495)) (lf 581699) (lf 3440925) (lf 9297942725255005323292)) (node (lf 30239724216359) (lf 5436399631) (lf 3285391) (lf 12080021544))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 8523604055) (lf 12080144436)) (node (node (lf 44533509398543) (lf 82472901722126) (lf 44533509398543) (lf 44533509398543)) (lf 4362575901) (lf 140203773485231) (lf 9664004112)) (node (lf 1543675913) (lf 8412670170696942895236) (lf 3522863) (lf 116558702215196)) (node (lf 3288670217) (lf 123709085524113) (lf 3539325) (lf 7084360466799689891884))) (node (node (node (lf 13624254603) (lf 117661166649416) (lf 13624254603) (lf 13624254603)) (lf 3691421747) (lf 193520556802128) (lf 13087801408)) (node (node (lf 114910844559497) (lf 1212436) (lf 114910844559497) (lf 114910844559497)) (lf 9298023808193998979228) (lf 1711436585126035516) (lf 9371765723749927010320)) (node (lf 1288063580368977934) (lf 44535120437257) (lf 3506497) (lf 94568603549726)) (node (lf 59926672416781) (lf 990909030104334484) (lf 13087408144) (lf 9371909854331165917228))))) (node (node (node (node (node (lf 1204357) (lf 98967723868206) (lf 1204357) (lf 1204357)) (lf 103915728511141) (lf 1761367) (lf 864780749122306076)) (node (node (lf 24740957921293) (lf 138551887888456) (lf 24740957921293) (lf 24740957921293)) (lf 16308953267) (lf 1892581) (lf 963886874261880899)) (node (node (lf 936845489248239752) (lf 114359276273686) (lf 936845489248239752) (lf 936845489248239752)) (lf 8523358271) (lf 2089213) (lf 8265042144118633463824)) (node (lf 105014031999119) (lf 110514274869385) (lf 3457353) (lf 98966650126366))) (node (node (node (lf 4630618117) (lf 139649654702126) (lf 4630618117) (lf 4630618117)) (lf 61026184060943) (lf 1810635) (lf 1144003926154002462)) (node (node (lf 11611119757) (lf 6124958618387998687240) (lf 11611119757) (lf 11611119757)) (lf 12282388647) (lf 15906676901) (lf 1144037461594194016)) (node (node (lf 99516339626117) (lf 1441840) (lf 99516339626117) (lf 99516339626117)) (lf 1581121) (lf 3547567) (lf 7822131141761518780444)) (node (lf 10773096719422698307588) (lf 15906513037) (lf 3473761) (lf 139648580960286))) (node (node (node (lf 2617434119) (lf 139650057355316) (lf 2617434119) (lf 2617434119)) (lf 131404458745999) (lf 16980353237) (lf 963865988708352046)) (node (node (lf 6420178585566483398790) (lf 107761266884616) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1414164371881738282) (lf 68726792478765) (lf 6420178585559972954128)) (node (node (lf 118208171532435) (lf 129753378816036) (lf 118208171532435) (lf 118208171532435)) (lf 1663171) (lf 3440927) (lf 100066027552796)) (node (lf 1035923583015338118) (lf 12322920488879407022094) (lf 3277173) (lf 1144019866924613672))) (node (node (node (lf 79791760605864921497911300) (lf 116561118134336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416605713) (lf 15101321431) (lf 12215148598)) (node (node (lf 10035244958226898321416) (lf 114358739402766) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 4094009373) (lf 139654017630382) (lf 94567664025616)) (node (lf 1286173) (lf 127008023044231) (lf 3359031) (lf 123155772080156)) (node (lf 11745468587) (lf 14430150867) (lf 3506559) (lf 100067101294636)))) (node (node (node (node (lf 1204359) (lf 9371765740242601426990) (lf 1204359) (lf 1204359)) (lf 130303739076749) (lf 118211661586583) (lf 10469531676)) (node (node (lf 95118293049483) (lf 123159530176596) (lf 95118293049483) (lf 95118293049483)) (lf 3557187605) (lf 1925351) (lf 1135023665269669972)) (node (node (lf 12013723795) (lf 91270471270436) (lf 12013723795) (lf 12013723795)) (lf 4228243487) (lf 2072801) (lf 9371900831738748370960)) (node (lf 122058542669966) (lf 110514207752328) (lf 3244369) (lf 105563719991326))) (node (node (node (lf 9463472261) (lf 9298023803242437673012) (lf 9463472261) (lf 9463472261)) (lf 91276186993368266130636814) (lf 122060556353738) (lf 1335336)) (node (node (lf 2080514063) (lf 91268592222216) (lf 2080514063) (lf 2080514063)) (lf 100617327796375) (lf 16040911015) (lf 17046986878)) (node (node (lf 810733704834072708) (lf 130855037943876) (lf 810733704834072708) (lf 810733704834072708)) (lf 1441187619047702576) (lf 3490065) (lf 10469310492)) (node (lf 125906229502117) (lf 1062970472298791108) (lf 3162467) (lf 864785690750451752))) (node (node (node (lf 13355786375) (lf 109963377180726) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715651726) (lf 16980353181) (lf 954862082686615587)) (node (node (lf 783713206245908614) (lf 108861046964236) (lf 783713206245908614) (lf 783713206245908614)) (lf 1564851) (lf 16980484325) (lf 7822131135164449013776)) (node (node (lf 118209782210711) (lf 114361021104176) (lf 118209782210711) (lf 118209782210711)) (lf 11953868501719538221060) (lf 3195173) (lf 105563585773596)) (node (lf 22542605918217) (lf 5436416017) (lf 3277175) (lf 1144031961552699432))) (node (node (node (lf 900799099506311300) (lf 9298122889031309770816) (lf 900799099506311300) (lf 900799099506311300)) (lf 97318524526737) (lf 14967038111) (lf 954868685058244672)) (node (node (lf 10035389090457605734408) (lf 6494001589552452780046) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12953559197) (lf 24965513300) (lf 7084360451406527102992)) (node (lf 103914386137229) (lf 8486466154191170060422) (lf 3391803) (lf 783713199668396062)) (node (lf 15772016811) (lf 14430134419) (lf 954842291477438480) (lf 9298023798844391161900)))) (node (node (node (node (lf 1335435) (lf 109962840309806) (lf 1335435) (lf 1335435)) (lf 8707709976289488486540) (lf 122060220809366) (lf 774708756708950046)) (node (node (lf 95117487743109) (lf 138552827412566) (lf 95117487743109) (lf 95117487743109)) (lf 12148170901) (lf 1990891) (lf 14362001475)) (node (node (lf 1946329093) (lf 1343524) (lf 1946329093) (lf 1946329093)) (lf 12953575599) (lf 139654889996480) (lf 139647641436176)) (node (lf 352291) (lf 1925323) (lf 3359063) (lf 109961766567966))) (node (node (node (lf 10000375941) (lf 109963242962996) (lf 10000375941) (lf 10000375941)) (lf 131403519221931) (lf 6510321693) (lf 819749701120606252)) (node (node (lf 3154370575) (lf 114358336749576) (lf 3154370575) (lf 3154370575)) (lf 1581239) (lf 24159780904) (lf 5829873768000938803216)) (node (node (lf 954862087519248516) (lf 130855172161606) (lf 954862087519248516) (lf 954862087519248516)) (lf 12953559217) (lf 3490073) (lf 9297933718055750565916)) (node (lf 1026919682161262724) (lf 1062970471896088716) (lf 3211625) (lf 1135001672419213352))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 26941189365801) (lf 8523620447) (lf 1008905283517022260)) (node (node (lf 44531361898509) (lf 96766418878476) (lf 44531361898509) (lf 44531361898509)) (lf 1548349) (lf 1957999) (lf 810727101253877776)) (node (node (lf 963870386419851410) (lf 114362497499206) (lf 963870386419851410) (lf 963870386419851410)) (lf 117111478853765) (lf 3359023) (lf 9298059818845317169180)) (node (lf 26940786647049) (lf 15101206729) (lf 3391869) (lf 1144052852273938472))) (node (node (node (lf 109960827576452) (lf 9372081002112122585152) (lf 109960827576452) (lf 109960827576452)) (lf 864788446912544912) (lf 193520556818524) (lf 1008911880586788928)) (node (node (lf 97316511015049) (lf 90169885884436) (lf 97316511015049) (lf 97316511015049)) (lf 12684992669) (lf 25099747414) (lf 9371756716550672252944)) (node (lf 120958896808076) (lf 5436416071) (lf 3408193) (lf 10603528222)) (node (lf 24741897609229) (lf 117112149942421) (lf 9663963152) (lf 9298113870836938735660)))) (node (node (node (node (lf 7158066364012550996100) (lf 117659421818926) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 26941189349415) (lf 761931) (lf 1008895937332641822)) (node (node (lf 11611021453) (lf 139653010145376) (lf 11611021453) (lf 11611021453)) (lf 846776247694688404) (lf 1990819) (lf 15033172003)) (node (node (lf 46732801187861) (lf 1359910) (lf 46732801187861) (lf 46732801187861)) (lf 17114325175) (lf 3416479) (lf 6641539521041959993372)) (node (lf 1400995) (lf 13624713357) (lf 3318163) (lf 117658348077086))) (node (node (node (lf 13221666949) (lf 8265105214304626065460) (lf 13221666949) (lf 13221666949)) (lf 131403384971431) (lf 15101305045) (lf 11544059948)) (node (node (lf 96216999387271) (lf 6494001586253917896712) (lf 96216999387271) (lf 96216999387271)) (lf 499763) (lf 16040943819) (lf 7084252365015470014480)) (node (node (lf 5838725143) (lf 1949806) (lf 5838725143) (lf 5838725143)) (lf 614467) (lf 3490077) (lf 9371729701549977747484)) (node (lf 10846892702916925472774) (lf 7449747471) (lf 3482023) (lf 1135006070465789992))) (node (node (node (lf 2751602697) (lf 9372080996614564446262) (lf 2751602697) (lf 2751602697)) (lf 26941189333009) (lf 6376054815) (lf 13087703092)) (node (node (lf 26939175837705) (lf 90169483231246) (lf 26939175837705) (lf 26939175837705)) (lf 8389140541) (lf 140203773452463) (lf 1134986279256391696)) (node (lf 153933104447496) (lf 5839069255) (lf 3178801) (lf 9298113862040845713436)) (node (lf 10920688686960707141640) (lf 123159329702032) (lf 3359103) (lf 98967589650476))) (node (node (node (lf 11476787339) (lf 9298122893429356281928) (lf 11476787339) (lf 11476787339)) (lf 12282405043) (lf 15101321425) (lf 1144019866924638272)) (node (node (lf 936828446616682632) (lf 96766955749396) (lf 936828446616682632) (lf 936828446616682632)) (lf 1564735) (lf 139104060407996) (lf 7379562399781945344016)) (node (lf 1288081172555022350) (lf 4899512329) (lf 3522881) (lf 9297933719155262193694)) (node (lf 59926403915789) (lf 120960574963860) (lf 1144003925214478352) (lf 123156845821996))))))
set_option maxRecDepth 524288 in
private def p19424 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6da522c2d1042d290e25481b4948308240da4a3f809601b251ec04d00d9281e17983b9889a05d21d9c3b3084e0ee210dc1090436281a51dc4770ade168a51cc28707d128de0f784a2946b013c03645bf8b7e237a519c2cd02ed16fe2df88df009e24541df8371095a2462518c4ad06e128a619289f388e2063a4e5c441075d009e01389f293370b24158499985de05d24cbc3190311262e14081128b0710ac24145718ae2160a2f0c46b031516fe2df89148bb3013c1b545d188e206422e7c3990105173618d89988b7f0ef448945bd8116007a2d9c44305e605da2d5c44302e516a621b84768b3b06744e5459b805e28a22c9c445133506ae22689968327064c0d541a9832606a22c0c321131515062c085408a63160429845738b5616a229bc5ab0a6d00062b980008b0f16fc2c345538b7e154a296c5bf0a5915962e885648adf17642b7451d8bb21472210c5e10841159e2f085668b1f16f42e745718b9a163a242c5b3090910862cd84208adf167421043e58b260f92163c571058d14762b782c6800314740004a2f895a0da2516c4430ba50db61a2836c839706740e541b9833606e24f5c46313d5276e02b89da83e3067c0f841c7833a071a0dbc19b036d06ce0cd81b2836b066c0da41c5833a07121b7c34506dd0a260d082888363066c0d849b980b626e24c7c44b131d28ae1f38412945303ec036421b8172007a10ac215059a086a513c387139106560e98194944b12b44e449838636260a272c2a705a906560ca822509c9277623689dc93c7115c4f14a2380da00140654a0f889a283a2cac5d90b2926ee29d832887f3016c4dd43f787f20fda1a7c33b069d1f860ce87e0837f06540df47e1855a1f8203ec07d085d288622283fe943f0fcc27845518aa209aa2b6c5e10ada0b1a24bc49709c510160ce87e088031004212840486bb0d0c1ae4585889205ca2afc42d0856104a2a8c55f0aa10a5e14d829705a90eae1d5839f085d07260ce81c88a37146c2c24a1d897a138a50dc52f0a8928661928471031927ee21583ae837f08940df441b868a0e1c4fd4419883210a420d454d80b6153250bc3e7082d26be001815486d30d141b4436d80aa0db2417c46709051f8602d89ae8bab0f5c50845b1890a13dc2d885d50b951f760ad882f05d21f720adc2df05b20b6c3f0415782b6003c0ab4a15833600e40d84a13821204ba508c43f0905283e00a809109cd28361eb84410771282e0f18232837312a40dc43f787ee10ba504c46b031d072e18e83210395281e084815492f325e41194a05894a2692501c109026926264c4842e9403048c5004521862e14822b5c5d10ad5280622481748ba711ac24143e987d213aa2e1c5d50b85171e03d80c88b6b067c0f4801e8b3f16f42e3454f833a12bc25145298a9e175429444e5896e06fc27285b48b23167c2c8455f8ba6157a4ffc00f002a03224fec1e7049127ee01a835c8baf0c0c195451f8bae147c4fcc5a308ed27de16e832c869b0cec1a6490f93ee07640e9890e93ef24440e8891a834f064c0d349f5809601ba4f9c33b06f60d324f8c1090261279e4f3847693df11141a883b093db0c2c09e818093d70c3c05b818293ab0c0c4ea49e988f2279e19789e58b5216ac2be452183ce09b41274137888e13fa099c5210a8d01de0998007026d01d603b800300e9278e23c89e18a06177c2d049df8b4a14d62e8853493bb0c8c28249db833a0ab40e449d9888a0ed24ebc03f0269275616f832e93a700540aa49d1821205622e4c3e7085d146e28d85c8939f17542a7423982160b5211ac239046a0b521b5c34506d527261a2836c938312b4258824a8a9b0d144e445278a9a11e429385ac8a8727042a145e589ae093a2c5c5e50b15273625e84e09397072c2578504939312c41b649c78212054a4e2c3d70905270e2218962938317842d049bf8252048c00f49bd888a0ff21b8c34506e126ee1a284b106e126e60ce84b1039526de22083d7076126d61f384028a57173429545898bc216222ddc5cd0b7526ce44e84d30ffd26c622083b0935f12c40e445978bc2165a2ccc52f0b4515562ec85548a4314842cc49ad889a26ae177817693530bb44c94965889a25924d3c44f05f605da4d2c4bd09a9268e0f3824a9343124424b84e0933f121c24484e08bb70ccc2ed499d810a13144c9499b825a0d6c202499985620b4c1294997814605da4cac19f03420b524c9c1e7042d264638482670fe5263e17c84d309fd26364bd832c8a47148c29680ea8a7715dc297c5d90a751496292852e931703140c74989822206322b1c5d90ac5261e1a38349085d261608a83fe930709fc4bf498185be0b743ab497f83ce0bc416a497d887a05aa4bdc9730aed139e0bb817305e604d2272c5d30aa1033e272848f09cd0336066800d019d16be195857f8a4e15fa2aec5270ab9146628c85af090925e64bc85028bcb16fc2f249798bca15662df85588aaf17842ab49778212007a4bac3e707fd25ce2ec85d692e30124064496f8aea25b62f0854292d7179c2a5c5ab0a95177e2f085de92d30bc41094967865e177c2f0857492cb029c4b1c2f702ed14fe18182dd04b20cbc043857d02da0cce292853e8663115423c42bd86660af41984961886e0b740b5495f88b20c140c0447d872e0eba23dc47d083a11ea4aec3010661) (ReplayFast.packedGroup 6 0x177c53c4b6588ca27b24dcc9b9038a015c20c40ed879e03b25b1c3010659039e07385010a2d2d8608a829e96bf11144ba422f845e0b1415240e7913a0a2c06980e711020f7c03a8061079e22da2cec471064a1672291c0af0a452d7626f8b0694f3118453c403b80760ff22f4cb030bd12d6e202841896b30cbc5abc57516ab25b45874b53860a2c3a5a8c96b03012d3e212842d076d2d36297826704d52d2e0d08b248ad32a542b48ad88bb7176c1a74b1788ca2c5a150c2a104612d2619485258a4a03b25a3c0a702e1148e2918548968b25bc0c04b43887a13f25a0c30f03052cfe4b984fc92ff0a044bf4b2d818a2cb2589c18f00f62c4a59ec121024e007a59dc46313d92ce64b78182966f2b040c64b3582b206324f9c399162516762ce805313e52cce4ea8575166325b44f54b2f89a22bda51bc2d3059a28da596c0c3003d2cae1c883a1071d26260c6898902b1146e14184ea8057146c0154b2982c214de29b857c964f1a9435084a2964b0a0400f4b2385e225fc4ca82830945039e42180e7113d2bee222835115f60fea2a5c9eb061e152a590c20f053d29ce22682f314e606ac0ba8581141e2c7e090801e8a4b14942be4b1d84962c7412748df91c2074446f4a37932a28dc16a4b1d80a6072258dc53b0579038607088cc96330a0c16a4b17815a060a58ac56113d92c4e0c6818f00a2032a588c96f06512c2600a815881cf039c4384af9809a0712073c0e7098a0b7c58482bd0aee25cc27e843d08721d9c57c888e961f02bc231818295ff099c3ff41df852a0b52073c2b503be039c58482bd0aea155c4b687ff0fa2215c411830103c606f457f82310f462c3626b8b0788e20c942824553825605e2073cb09057a15dc2bd852d0a5e1ffc54e876705e611340bb83230fa2017c04280e7015602bc4f987a283bf2c2415a82df057a15dc2978b0704f22c2415e857b0aa614b42ba896d0fa2215c411805f060206f457f81df0f46068c2388325042a021458080e69617137c2514b0984d21f42583c323160e1d9c21e8ae702d6223c08a8af4960f079c17880a712fe0a5410c4b0584c22752576c44915d907ae0f584c2960715fc1964b018156063a57fc0ad027a05f2520c32104a500e601c8a4095fb0bcc5394afb885a0eba57cc12b15e92a7621e8a9c95ef0d4c2554af586a21002579c2150432079c13c4aeb85e605d2566c44915d52ae616f8acc955b11545564a0f800a283a0e5c05b039529de2308ab882ff117c0bf48a985c629da1f2c34107c90d3e17588a8805700ac1a74a6985ee29a2539c44914e52bc618c8a089487010452141b9808206e2577c31312da11940c08139082d2bb60ba817700f626fa575c20f094e06dc574c12902f12b9e21c811b05d605aa572c2db04ce0ca2571c45708ed2b8622985a885430a842b64a618306298407648ef88be04fc0c048a9887a05b22e8c44d02ed0ea619285d0873b0e741d4842e839712c41b8846f03960632453c8a703ba075447748a7914e074c4544adf897a12b42704add86a20e4a068c05101a1287e15a8156841f00e410746358082082a28dc51b143d083e253820f0369082e10585e48c031804043863495b7015c15681c495b311940c1434d8ae20d32525c43d05d613f22b0c96f0659154602d8a4a84d715dc1944025804a158413541bf844a15440df4ad784b21b9a012c1d90049284e01f8a128a9f12f42a74ad5835a08422b0c9cf0ac12b4e22c8aa295a30c14196417f827e05fa567c12b05752b3621a898d09f92b2e237814f082d2b262248081085d2b1e21b8a76958b04b42004ac3934e00dc1284ac1828e053400f4abf86860d1c1d74abd84ca017c0774ab983c602c455c4abb863a11bc0a7818c9573096c4bcc31109b625e255bc31d0296062255ac437153a2ace2cc847695630f4422a8aaf886e2a742cc8478955b02bc1e881831557150c23d4aa981d614c629885ac954f028c0bc4aa5885a10ac20b4aa383062a862a18476953b0b9c043816c84a3113c54e424d84a20b441264a9f813a269a54ec2fb02e929ae0f08a6a953702740b94a9987de044a54bc05303892a5618984650a05179625381b48abb08cc2ae83c48ad302ac2f2454b8a9608ca0d9c4a70365156e28e85690549152e2a5855a9527155c1194a91813a26b2547c3db0882120a252c4a506b925ee195897b09f92a3621683b4951715ac2a34a8585ee2a12544c46909052a1e1f58112950b110c5344a8384222a0625381b6882b0f9c20a4a7f8b060ed253ec04901a1156604f8216858f09f40de82c70ab208c2537c32114dd29ee262821694f3136c2814a77823205aa2c5c5030b160f1253ac4d7101602ac2904a73825605d2538c42907f529be0608a0894db03041274a6b8376092a2aec55d0b19299e533815e94d3026c0bb4a678a5e14ca0d8c03d03612996221817694c701641b54a618a5a1522272c31b09ca094a52fc033036925de028897694bb043400f4a5b88de063252cc05514490d3e1f9834e892f124424b4a57866a0b5252ac4a914a91306237818e83e313040f84a5580820d72529c29d036d130e1cb84c2949712c40e344b7809a01ca0d4c377096d009601281f9034d00b60168375149606a2528c423082d293e1788992949b012c0394a4b939e12e62db84b8949310a42414a478952)) (q (ReplayFast.packedGroup 6 0x15d2157c2d3055d30de08d8241128130d6182845913d130ce05783d1181d30c62be85730b5130be08d8b7b185b16645704c2b88d60c640c64193827a2e544f640298052064a614c09d0765309e1cb83b4841308245214c2593762582611c445076d2fee5fd8842984310b421383fa838f11141fd404d809a071a5dfc00f177d2cde18c8b36983f04f418587ae983b10fc4ba4a1b96f6286c0c04c1b88ae0b7c183847918332c0c2d646bd95761af260ac4370d81130e26584c289ff133c27f47ef85ba1fba53cc31114f12b1e1718ac6858f0c24163421b80a2086a57fc2dd1829278622b89e108ed297657f8ac507f6297420047c18f8e13d43e0480f860e0c0c180880e9287250c28288c786f6231a60bc2e702d91fbe17387ee967f0b7c59f4c1596fe05b25a0c30511dd27de18289f6815b02b45a048a58b4611e206dc4590a7214bc4b685a30306037423c40d981b6036445280e511cd230e22b89e883bb07740e988c286df121c1b74c13885a109c1ff4b8d85ea13fa4f2c9e505792cf608681308427066c1094b25889e13fa03fc07f05a91fbe17587ee8aa70bcc2a94aa180c2058a0eac8b103aa246a4aac37f12a9254e59e817492930b740b64213833e084a4a1c37906fe254a468c2df171903864b78b9681bf037c07043af889a0eba45ec099003d22de2538a5e9147055c08940d981b6036406e88b68ebf10d421b84330ebd14164ab837911950c7e18f85048fb30b7416d82df0e6d1ee6027803300e1036e47180db12491ebe22c8aa103010a661828b3883bf0a640ef47ab88a611da3b7c76f03a2076c461476f917a07544a140df8ede234406f88b68edf038c07288a28dab0b4c166829e81c3249407088b084af1b5412b46e585e6265459282d484af1dbc37282570f5d1dbe3ec87b904ca1ba2113c2270446252236ac7ab0da91b1e3638c1304c209a43b746c78d8e1b2c12e86c498271e0412f8772982302742e848d791ae07fc4a24c0f88b20c14584c4790a86060a56bc56103051dfe18189d5172e1dfa12bc25704b61b62551c459060a2a8a370c57308f51b5656b86e104c61b523d5c26704c209a43d5438380c20f4c1c145258a4a0af2006c00d16111b9612f82570dc92fae2248a6884530c3c114423184ae078c1184b4385d614bc4b9834f168602145f5422992da159c2b6817d04520a92606c3e715dd2e6e13e8bf4971701440aa40c7818e2e2a002c0051735302e0028003019130265e28b6c980f00cc03640c7802a003c0634c05888e0fea59bc46f166d300e1828b58968f0bdc5a34bd585da0c5c1368bd495d3112417b80a115d1300621e8b1a962f0c4458b4bff88de285a5fdcbfb0fa12ff60d98a15037206c45da4bfb834a1ffa5fcc1a512212fde16f84fc843f087c15249f3885627ca42cc30b062621625fac1e305c21472100c5550a3a0a341004bf3856e215a58dcb1b11512fc617c82d497db11141db8bed07692fbe00a800f01952fb61a883de97d7131410a4be9822a100a5e3c2e302322f1c4544be5860a2f92274c4e907de0a225f3c31316ad2f965ab832c975f0c4c5d745e9860e17a25f1c43d17bd2f8624a849b09c115a64b685df0ad125f65e7897c97bf2dfc4544bdd913e136c4114bdb827e05821cec39d07f5014e166805282ff02bc0bf45e7863a179a120cb1f0a7907c612081f097b30c4c5874bd7894e2f5a157c2af04912f5e01981b697ab079c4ce85e30a8a15a2533c11914cd2f4e5d2842d13dd12ae1ac84aa97a310f44544bcf822a25d25e6c2e30876047c0b5499d85d610f42978973133915a61898568933b0d3c4ce84fc979714bc0b54bc98082291a5e3c53d0acb15941494bc5800e003c0364bc388560ec257fc34906860fea073c0e701a60ae457f8bc081b7036c4584bc184f6249a585c2db0401137626e8b0a8297052c1d44bbf800604c2029c24f0496014c2e34bbd88ca0c4c0c04bbb85ea04da56cc31315b12ee615c8516976f0d6c09689bc976b11141db842d08052ece1af8932976314ec5724baf865a25bc5b24bad885206425d5c1ed0122173a57fcaff10e12ea626b80ab04992e9e1f38ba586a226f22f4c5e90a052a2e54582a497470f9c222835107f5123e24784d49743052c0a2801e973b2e7402b8248973f0c2c58742a3861a11941518180973b093c12481c9895e07222e4c4450b912e6e00180ca83e301fc0f8402f96e200bc00680a897330fbc2174b9785b60cba5cac547163f14d40b04aeb95fa0bcc22681ab141e2c7c5754b9188922e425c9c05902b12e460958974971f02144d6422f837a08ba150c3110aae0a825c6c307065d2e2e0288152971301240364b8788de06425c2c319031d179e237814f03210cce19985e6970704e40b040ef8a5a03ba5c0c471130d2dfe29d832c96eb02c4075494188762dd2073c98f01cd22ee45d81d503b625022c5c4610b152df621d82dd16eb046c0b548bf85e20a545ba48bb9176074445f4b7796ee151a5bdc2eb12f92de61f6851a96a30c4c2328b511529039e07382b910e12dde29a816296eb081416a48ad839a22b25b9c18d00a2063a494c429031908b648d88e3045a24a25b8c02f00d92dbe025815294cf0bac533897c944701245114b6d809605625b5c96b1529039e19380e696d30c1c5b345538892154a5b3c32f0aea) (ReplayFast.packedGroup 6 0x2d3460b4aa785f6113c0948aa6966b10d4288885a962f269c42d45fd83ce09244c985fd0421239e1af840c82d70b740b588e695f314bc4be4a1387fe284c1fd453782ca14dc19649af935e2c5a530c927187e22e24d7c44309060f5c427806112ca1f9c1e5846114ee202c59b8829166a26bc3c58313015e29841338af8935f110c24183d7109e01844b287e70796199c1908581141226bc055884904ce149259bc0610cce2bf417988bd141e1e2c4a980af11d2012445c4b3590a2143c276885a965b136c4f14b2387b6120a58bc50910b92be628a884895db0c1c575c2d917c5002e2358a090016063253acad9162e29d454a4ac1860a2aae5ca818094e71454424850f10b629b616f8c72930b14bc4c28b7a841b0ab457c4205840a083416a4a5d88d2033a523c07b006e002a51bc18f14570b240bb4a2780aa0daa25ec4bd095a128a4f0c3b3037224524dfc43308ed25de2338a2a8017002c4bb49af801631124c3c00b166d254e005895292d7002c5a546e580161b924afc00b1741137600584dc9263002c57548bd801629ca359c00b16591ab60058b228d4b002c51b468d80162bb22a7c00b0a9d1a160058ac08cfb002c4df421b8016086a2dac00b0b69128e00584a2803f002c00f46738c8623d41de89588c870eec1df88f08c83013c513451f886a115c28f463197ea15da312c81f09b62262198cc3d102d09ae1e8833081b70c1416e843702da14bc06d826a8c272c144b78b1683f301045218a4f148d00960ec81f90049182e005808d117916f600580950b7917f600584a70a9d124e00389ae83ab07740ea434394f225ac4f542e784d20af2009c1e70685002e64082e70cfa190c00985fd060e115c005864104ce0b6c00e89e708661ab4602868c8017002c134863082630b7c196400b801604c44f28ae308f610cc2498c050c1504c600e800b0c260af42be8573092611ea00ec30708ae10d463c400b85ce059c00e800b0d0a04c43128abf0ce5189631286b3086e2b8c2d6857f11cd1a166028c688c23030419081e704de093a250c2d906590d264b68c5d12bd0d1e1df89e086870c84536401988de3152009cc5919021a944c3842308a21a14009834706860f6449883b1010a11dc2d1852f12921842009c4a1003a004c0058343069200645558a5d07fa24c40974aab926231d24d1c4db13c1261e4d1844b130d268e31282e7127711cc28b493187b22e02473c2dd189d1a96173867c868b02ac1a246438c4a1aca24ec31309332aac47742e785ce2594308849d0a221ab2249c3cb16690f0e473893b078624c2245c31704da268a1a2c22704590b9e24983cb18861a9417383450a2210dc24c848b09aa12743218c7b182e02146114345868a1842173c68d18861a941a28c7509260f2c22a84750b4614bc308894105ce190249bc2e712810d160098a91001601b42498c43068a0d0c1c783de91cb233c48981ff1269124e32089370926002c00c80a9068e0d0c1d784990916312a249c08518b6310c352834506862a44308843708aa305c29785a311ca0e34078849291cb310c23c86a48927124c47283bb077a23aa625c51109a924de1a383430762312c1d9451f8a3e13f22c5c31109b602c42c548e589260d1449888e5077e24da640cc430d4931fe06085e698fb2c445a04c7b8a5e168c1984c55818231525c0c34706862e02625c4990916312a634c49d0d59308e1a383431845315e17381fd02d92cd61a38343089a029c1d844938932124c59a84e093fb09b44fe4c4b889613525c0c44d18d12cd662186250d49197e0608a288c4b312c3128b81166a141c3568c5708921a3427682b50cbd2cd6312832508e200740098b3498f30b7c4f34c7396821a664b78ad08c4b142c63c850718961ab462b8455068e0d0c04e844d07620f2c312867d0d321ab421a8c7298f331e4285867c98f318942fe85070d5a10d46194c35886e0b7461a4c77886a0b7c61a4c75886e10cc3054c738a4e2d02638c599128131be23a8c6d8b322b1a635c06502c9152e0f180b70a9531a604e83b098cf02742a94c65889a02740bc4a9b85f605e229dc44d153505ae29d816a98c70b7c5b14c618a5e314a62fc59908f5317609c8418935309b44d44c5b98b21a12623cc471299130618c84c093fb0c5c4fe4c59868a24cc1a18375125923660fc88d8980b0d0c1a48c04989711b46254c57893a184262ac321031d310e62a8c43068a0d0c1c54c438d0a31541a28c4298931204217449d868624b424e8375068a24ca55fc11b11f91276624849d157e1a12626c3210319312e1a2834908253126626843d066231241a185a30a5e25cc6258b7b069e292c08a8085098a2ed43464c5588fe12044c34abf87ae2afa629c5a318a3115423b4c4f860e0cb2626cc4d0796127455fc441157d127624c8493091612745934c4d87960d0c22a8c4d0b4614bc4b9834f1496021426283b2989b10f423b4c4b8a5e0fcc5bd4c49868624b255fc34706862afc1d884c50bb702142ed8a4a988f102c4854c4585de2bb2621c93906ee24ca0d4c1d903512636175898d149531061c385d886670ccc53c4a53807a294a61fc0fd00e930f626d88889877013c0394c1b886a306a52ac3d714a90d361a683d4834f07ec0d348d583f6235261cc6e70dba098c3814229860a0b6413e83290452))) (q (q (ReplayFast.packedGroup 6 0x25722fac629063219e431482fb08661a2418e866f05fe098415e86670cb615dc4c7827d17ea18fa2f5c3210c910cd6269821885630cd415882550bd617e433c862108b20a6605782988bd70bfc12a861f0cee17d4073865705b22d62158c2b104de0cd417f825512ca183433c82dd065e15d44b6864913d61882158c26f066a09544b2860d0cf20c9435782dd05fe2d9c324429b833a066c3b741cd833e068452b401b8c1a10dc32d819d0012006c0cd829b0232246c58d812f11ee23e418281cd0c290a6e32d860d18960a6c5768ac7185a1a7214dcc4b063a196c3068327033a068430c82b105fa04e414d85ad0bd615dc297864c8bd710dc16e819b065a0af41618255168614cc08c8ae1178e057c0eb862c8537150432640718bd618343548509064e01c435783070c3a25dc14d8c1d0d1117ae28485ea8bff29e432445f187b61a422f5c32700e20ad430685eb05e217c4334869b09ea1ad22f8c32700e2187434e866b02862c5c0d0819b16c117ae1938071056a183416e85f10bd62da462c861b0c8a18cc2ff86268c3713d4639861a8bff098c63e45eb8bfe17ac27a86688bd70c1c21e84f50c6e2cdc2f545ff8d6a19ac32285ff06022ec454e461d8342066c21e8b6102d517c61938071056a183416e869b0cca1a7431d843d06022ebc59b861d16d217c25bfc4410ba52da62358a8e953710d41354a7f8c260cba538ca11087e29c253bc52f158d272622c89ec92ef0b745bf8b7c8d2b2b645d48a948d1f045460e466f8342066c095829e8cab177c328c4570a051936563860c8c330c944ca46138afa15cc135444f889e2a6a304c6790cc217e2056c4590159084e26982f9042517b624d8495091a127c59340c98a2a01c633c80090036182406481350a760324287865b00e22f7c2f640c98d1e182428482df00e21abc0648c7315a21a542ba846718191826284868f0c1a1abc576865a8193196c16c85090bf2193431086af14de192412c8b6880e3032406980710c5d0326064844108d62712301c3d7105d032633c850f0a12034c24a819d0012067c008801b002e1824220882f01922f841eb89c912ee04d4301817512ca0b2412986548c13184c30c460380360024097850f0c0619bc30486508c07180c47e4071833a0024008819b00e21dba348c44114fd1a3e28786a88cc3099c31f46558c7e1abc53b86488c9b2a1431f464785be2b42304c68f0c122bb43484613803600440aa819d05b23164196857512da177c326861d0d3a2a5456c8baf09ae02ac332869b0b9a17c430986468c9b0b6463986208c33193430c866114da195262cc305060e189a625c19d03420c740a782b097bf13b43544603823604743014bc19266102c484491b85c62f7a315c46d142d18a617d8994862b0f5c51641cf81a60c5431482b70c7209a40e74315856e0c54315826701a62f0218ac0d30629073e13d81ce85330a6415e431584ca073c18a80d304f50c5618a83371329073e0ce891b033624440048011039e01b44584c458636094a615c6b314511c261e68708849f093c2a78248984714c423c470781ce1c1a598c5690b412c5e1208b7a8ac315840c04b11887215ba554c30504c22c4405649af864228224c9c45b079e0d7c1e34851966214e2261c1ef09851f0e5548b17135e215c5548c230b5a15fc3e18849188a217418384a11052154c42884330b4625cc615880b17ee23442628992984726bc42b8c230df62aa41358435162d31162d6857f0b4625cc615880b0f8621244d788570a0e216c21a8bf7098a0af44c9cc230df62aa43e1884904aa099c3f382f7132530ae4d7885718461bec1e887c310922aa4181826118562c5a611caa9184621443e18acf0b09308e611885b09da20a4621c2f3182130f621987ae985726bc42b87c310920b7c5f1832e98472aa44d34523961e0f442914c1787a611ea602c13f0f5d2e061308b74966b0c840608188955302743e1884912ca1f9c5c089af10ae2cd43c580850df60f44554885d18070c1c5cb8be38dc215f2554c3d1145202ac554847a97031f0c424809d0df6099c4b287e6966b259459a809d0df52cd63f387c3109229ce13382db180526be3e188490886142442e850f10b629cc37d83070cce26bc130826710161f9c17b89c3011e02840ba8b230f161a6634c8b0e96470c8400549af8a1e216c3e188490a12217453986fb060e23442ba896d161e1e2c23589ae8d330b7c34c4af184b2175a539caf110a629cc3c583db14592bc62218a7588ce2c8a4d5cbd90a87150c13547c38f86113c224885b170221423e1cb350a2a215c1e8851510ae26ac042847b0b42169c4b685df0a5a2bc43c5850b10ba1f0c53a8abd0fcd2cd654886fa95e3199c5a58857166a16842ef8af11016142c53c885c970313b415c882896970bbc2218a65169605d2578c2ef0cce2bc45c08857088630ac5328a4702e92e065c087c295e30c641778af1031e265c42b842302722cd40ba85a50a6a04540b04ba1831e2dcc3464b3597422144177844902ea04a44d586670122261c4298b350f552e86177866707e206ac507898710a62e5622989be97032a4437d83d1062e017c23d85a70b4a14b429a8163027206340c48423015626ac04280e8969b0fbc0a3841695c710dc5714b4b9856291c578497b85be25ea59bc2dd010e) (ReplayFast.packedGroup 6 0xc1c250433b88f604542d185950d160cec1a0843307e91a66128860e8d2f0c4c556468f833a2ffa336c525031904ce33686ab02661a8c21a868d88aa0cfa344c4d704c20b021f7c3ef028e04844c5439d87ce0e7409b4687822a319231dc63b0d0b02f405c801e8d072d542d04681864207340c4467f8cfa0c742248189031e051421584950c5e161233ec0bd156d19e618384a10cef15f42b983d108f519d626e8a288ce310d423b45858336161226ec0bd09b9106e1778319093d0cfe1a0833f14750dbe027836f083519be09986a28cdb141c358466b9432269c12885251451194e54a83bf15b104ce09985150cf5188e5148a59160d137605c819b0a750cf6297868f16f50ace2338a1682670acc5b483db088220bc34b81330c450ace2fd82b3067a1a0a206c2f71386023c0ba80a109b90cf6069833b067a018445c892d126600d4027806e8267117c20681331681180e16e89bb11510ace1eb82b28be70d5c4da42b385662dfc31145db86a22bec61084c50bb627ba2f7c2610bad15be27e84c515f50ace28786ab08c6145428482b30c1e19ec16f8341067e15bc588866b0bde158409f86670c060d4421585f3013a26da2f7c4430bde0f74608882f05e61a1c31386528cd719ec331c3050d31158618285608cbb1a2c095865c8adf15dc32342b386820cfc21e82eb084215bc29c85750a8a2dec4a088a913da04541598663027e2b443388c1d0ce9198e5de8181060a19fa159c66b177a198c159866c8cd70cec19e815d125a24cc1c388b88cd3110c241466788822712301c4430c0510361a0833d027e1032332c46f0829198602f8164883b02c40578782858302c418183d108aa10744f4826b05822a4c2d04649839a0642320c47b0a622af231fcb211775162e30d841f0b1518be24a8a3301051886235829b0319186e18883d11659186662f8ae68c1b18e4526460b849603dc12945f98e0e20d22f6c1e704a516f62128a8c8a9703c45b8400980121982292c009148d12f600484bc89bb0024591400b8012002a251c0091855127e0048ba0893700245a54495801216f2246c0090c150bfe0048986856300242f6429b8012257a10dc00909b908160048930839f002445e41cd80121aca0cfc0090d19067600486848337002433e416d8012086a07ec0090945007e004801e802f08140da40098c5e002400b407189b6152a008c2d90c11002619c849b092a123424f8071002219e412a800901fa1924181816c81fb0024038867904aa126c24a819d033e18bc29280fd04a613840b68305145218820b6c60d086e0b7422a8c25065e27a408a857707960f34297868102da02145e98b7d0d1103f630682dd05fe0c8c197857d0ae60732004c071153e0022038c2b10d4219e412a80710c1a115461882bc80e30ac4350862f0a4a01c435486790012095424d848d033a066c51489650536237c31084d50c7e03f407d8c7718520ef40e788e485631424038c5170cf21abc5f0862f0d520b7c0048071150a09d41588621175e149430d86668a4b00240ce819b01ee1dba19bc9ed12de2572158c19d033e030452041cf892a19020e6c50f09361254246849f164e183457186ae8193017c292401b88b22aa2004c0090d52006c17582e90c1a259431f401b8012006c35080c90cf201c44b2827b0193006c06486a08037006c33c81cd00360cdc33c401b80121aa421a85f904aa29fc19384730d52126c24a848d05fe0c0418186670c92073c356801b05ee145c30c82b11329032615c80c88cc3112433e8974880b1014209465b835a25aa32bc2851531031e1e8870a80ff014403f80c68c9b12a45294187806a0e1c61d407f8196061c03f464b87ce2b2a322c2fb164918ee0c58189084628aa31cc0070006056231bc2ad054e044a319cc2d158d18b62228b4f17d118a616e89e68c4f0b6463942af859e0aba30ec44712e9185e0188a3e8c2b11bc5a644ff889613fa014c2910051181e16886a48c0b1f0c3a341eb899a07aa300c2e1040117fe175897c8beb2dcc4c445ed85e6254a2f5c3cd08f516be16d8c728b1b269c275c137075a0fea143c28709d515761828ae4883b0c0c20e841f078a15742c682c10b5d156621a87d28a470ab41294345983211da116c2f909a61562112cb3f0aed084e19182d48343095415e4087868a08b4475822511c1005e0cd819d121d00462878b26801317e400b85ed001200444b28660802300244d380850c52143c00882db010e002431483250bea17aa043c009134e021431482ff0a46259430b401185fe0cbc2ba896d00220bfc30a40118af614b42ba85df06420c942ff861c80131834288819f0012004419081a105aa0be40e780d305ae17b410984370c0e021c0b683358a5e168c1354087886e18141e8830108aa27a2008c60d002e17b400880db0c41004600b85ed01a61444109819f03360214043801101af0b741828459186a0cbc06b8b38802f144433c40118c2e0be419a400981a61444109849b092a004400b80cb09c6263c0698009002e09dc05486008bdb143c2f6461f87a22dd230ec6a70c960f445c046078c0e2ac431c46058c0a021c31b4609860e230a109c2550426182230dc19d033e311230acb0f0c4118060ce88cd045a18022fac629063217d433c82610d5e115c1e88629063a199c23c85ad0afe)) (q (ReplayFast.packedGroup 6 0xf1617c83950d9e1c2a1cac6f305f30e54218896505f21d3a1cac82d05f30f444b28395078a10c42d882f90d7610cc3ae84d3026d1aee61987288b6316c4327c4350ed116c622a8c3308f216b42bf82e70e350f161ca83c5086310dc636826a878b11bc35b8965078a10c421985b105f20e743ae45b197461d7a1e2c39504d616b42bf87fd157618121cac965072a0f1421b80d50f0d0f1638f8c33086a263c3a14395931e1aec35b843704d616b42bf82dd15760e545b1882a872b10dc13585a30a5e16842c482dd08aa306c5d1864f072a250441e4395880e14045148b070156135c1e283950b61193e4a0864e8d7725943a046b792ca22d460a86b70dfe1bbc35f83cd08aa11e42d1852f179a1c04171898f0e0a111457c46b7916a1c244b288b50d6e305422c84790b5a15fc35d82d915a11aee4fb86ba8d6f259445a86f30d6e305422a8c6e8d6f305435d86b708aa11e42d6857f0ffa1af2475c435086e1d42472c43708661d7245ac3d108e622ce1ef89388da7098440c46cf89da1c521bac6cf06ea0dfc45a46cf92560de445943a5874a10ba364c6c90d9e13b436945b58b6a024c00f421383ce084a374c7af060a0c3c37448e1816e2a8a468c2f702e9233622c8b0882a305440a4801e91870c1c22b8344917b0f2c23c4131860e04c2435c3010fa51c3e2128a508def1c6438784ed0ded133626884cd01f916d62da801e8e1b10d4219870c8143023c05046498642192242ac359038d16d62da85ce90a70d8407e40a18142067241fc42701051ff616c8b62850b0a145f8468388b21a0c23c47d388aa0d123d9c45513cd182616f86088f430b445b985b48a4f11bc190818f031a051c0e6438d86c60e32292c2f70892258c2928174815b116429380ac8f3b035c288861a8ef7003c00181348e8f277c330461b8c36143c06b46b583821732357c4371865186e44a871107a21c4430d886d0d6a1abc3fd8c031131159e1f585668e0f0c145ab461b912a1c441e8896501ae134c22586b5171a22643b184370c351ad628380d68d670ad442946b180be058a357c7fb04ce21b2356c26d03ce0bb44d48211094e294c5e484008d5713145a746a9860a1e7a352c3550765081e1e583b48407080c10382d481af035c44b459f860a0b7c5f3832e81af167c34e871101221aa428480d70e22099c2c786ab172d035e3fe80d70aea25b435246a98122167c354869d0e2214243fd86ad0d5e15dc2978a9d0ec51abe13388d111311ab623581cf0b0226bc05580c304ce0af42bd852d0d5a02142c2884109da222a356c0eb079628b206bc8d104ce035a352c6a50ef5167e388869d0d52167c4b287630d5a10f458d898310811a4e23085e88b3f1a7438886ad01221a74284859f060e0c0442a459f81221a74284896505be0cbc2bb852f0aea177c34988990ec61184281843d12362df426c848589e2167c24246ad84d21f322c7c307060a1e8227cc4f90b1e1212355c57512da2c3c3cf440d88861032076c06101d91aa634e8091103e1aa43888b050aea177c53c88988d531c44130830305be1a8443e80b100c20f3c5a4413385e209e410b400182660002242c1330909146609985188b6304cc2d846a785ee00da352cbd90ff91a8e08d8a1a8d4311041eb8a888d3b21b428a80908d370bcc01b4091812222522c5c2670a93279454d4091912e02443888a9b0b5a15fc17387cc81230244436441b8b322a6a077c97f1306056206bc2690f65024644a850b0b161c4444b8549086a226422b87cd00be0f44048847904aa26b42d3808501dd02462c580d70e22225c21a82b70572115c61182ef135a11340d58085012205d434d841b0336280421480c50d022db40e383a301b11a6e09a8109132e02ac074805f0f9915262a4826d05da1d8c4ce85a315351a664d681ab1402024414d86808b17142c2c588968c37115c23c85a30a5e210456387628b171c4421a881f0c3622622a4c7fb0d32115c44c40db87a2162a06bc7110a92035c435879d01ce0c1441f8b570941035e3888897086a1e7c619854910d9035606d80d701aa038c6074549912a142c38885490f3e0c5c34d81e704da225c44c8b3115351a6e38885490f3e1a6c44b84590ff61f341e8843508f2169c2968b8f15791a6e34d889711322f543b1469b88b21c443fd8699956a1d8a346c99d0b45152638888970f3e1a6440f89650e2202b42a4852d0ff6096c34689ac8d33207c21a80ad0ec6151429788a905722102346c0850c3d1a2e05389a88cdf2a5c0e28057132d00de2218a6502ea00dc18e862100f6282210fc5450a8e14742b5821e80e30964038410f821e19ba33dc30705b629e412c89668cdf015c0ac42a3862625b4151856c8cdb15a42ba456782462e92117c5670aae0c0412e822e826719bc09984370d19199609c862a8cbb0f9c23884168c470c64237866d098114960b7812900fa14940cf80550cc9183e237819d0321089611284a08bf70244051801e8be70d441ec8c2107611656224814d033a066c2f943f58c46104a19fc4db0bd10cee224897508de0f9c091812900fa2b240ce801f06c6199203ec46f07ce11240c58a3700fa0672099c1330cde0cec21a8457067d0cee19d85110d550cee35581330cde183c17d86990cf60cec60883d10bf50cee19d83f108f616b42bf865d0683) (q (ReplayFast.packedGroup 6 0x227a300c11904fa07da0ffc3b3076a0d6c1cc801e83ef158c2978169052607fc0fb8600850725b459d424f85a60a0c127419992da15d44fb4197832e06642b6403b87ce10fc2358581135e030c293819b00761612386c1e304b225e2384c2690651167e134859e8e030454162428f851e15b2372c6e506d118c6181827d0c620b42372ca270dc90a160f3831b05091b96256854d0499127e17b849e8cfb04e41594241848222a224ac32508e2026c50c8b731452003431c86e503e22c1a160ca190cfa28a40a2849505821a1237fc43517ed19fe13389e484a3067c1288b34848304641204649828604fc3c4419f8cfa19fc05c819f0b0a066c1658095092a0a6c543416d8efa098c3bb409b85ee026c0b64553856a1e2a274c303094104ae13f812b09d2154a0b8c1150252048c0b081390c9105b650c8a290c7205b40b846f78d3a1e3a317c62f057a2d8c13387e88dd3099c401447588ea1282370c453068918be16d82d90fc50ac60608c550cfa2cd4211842b028a18bc15846d3958e1daa162c2d904c6069458582c505251b3e15a88488d9304fc0b146c782861ac235eca790dd51aee15b87c28d6f1ab43c742519586280c12846ad8626301234ec30f18091a5621983448cbb0c1458a465785ba10dc31fc459060a0d1231dc3050c430b6c58a434786260d1c56943e187c21082304c0bb017e007a224c2630f790f1618d844912da177c2b48695059a07b40e0819b078a05e22f9c4ed0f31172e4df883886130adc3024231861206f411845c79732007a2d8c3111735166626d87a68ab3307c302454b84b6200a290cc1f101513de22285f289d30bd431f4017894e005a269c3d10e11134627d869c89830c7431040d585b2035219ac305066912f6002879c86df0e1c1b740498092152a0e9c2eb15f106fe0e981be88eb0c0c18383050f09105621a82df06890ff616e85e887eb10dc16e834487e7046450d43ef85b217a21e2c14909290e962d682df16050e5616e8b6285a30b6c57840f588de0f9c03e8ac9017a03d42c2407d889211bc03e8095146d062e23783ef05a202540458685033a062a168c46f07de0b0431d819d0d0a04ba160c2f3024e05c211cc4350c1104be0c782d1107e28da014c14d1449001601482b9000903360a7865c800b001401483e705820c5c0f382ed12ca1ab451080a5047204ba002c029057200a4160831704da079c002850b0a221c3437b8457019a0e5423b40cd88de00a416080cd17090e562d085690d910d561aa81d486af0d8425942c18052142c00286dd05820adc4dc8357144607521abc005019e021c37541df83be08421aacc07121d0bfe21189fa81d311ec29880e880df0f9c1aa82ff00dd0d5601a803107f90bfe025804f082905260a4865681bf00540038bef0c1d001601480050572037c1ab8c0b05fe171c02a805108310bfe13681e705da2a0c4d440df805200141e280cd818611bc18b826d0572079c28582ed056e06b420982ff080a029424589a9035e268425e400586aa03341aa800517120d5401482c1000a2fbc18c846f05da0adc15c82ff16261e8404080df035a0e9410b435580520d5415b8bc513720f145b78395180e013c20c411f823e1e0a1aac0290582144415b89b9098207541aa43c5898200a21cac0290a2213041aa841d11bd0d561e8835486af14844fe84af056e276c5ad43558ab21ddc05687ba865b23f41f9892c85830ce401441af842e129c10841ad89d20b5208fc0db0f4d035617282e30ea101fe08e874708e900a606a8703035a01fc08f8b7913ba086c0d78b2f023e01fc4ee8b79043606bc191850103ce07cc203847307a20f7c48a84f70b96273c014829711f50a564df859915cd02be05b8ad280ff01fc06a870280ff035403f80cd015e23a203fc473023e263c03f8516815f02bc058878084330e2c01a839081ab03540d641a1931e145a06ac1a1023e03545bc89dd043606bc0f384d112d2095415e8af70afa1c2437041a1834206b64c7893a834311b408f8b7912ca035460a81a1035a033413c821902721ba4363892684331c3c5528419082e2e641b183610b6a13340528355169d06b608f807f88da0bc455d8a29064a286403f8b1304f20b4c17882950421068606a84730e1222ca016c92d005a24ca099c3e70826016450b40d58266035408f83e708e628844c7851708da18ac209805902d70ad44e34133823e03544c784730266145c190846f07ce28a44bf81cd07ea0d5c5624133823e03544c784730a2e0ad423783e705e218ac5148325160e104c256807f16262874169813281ab0b040d0816b086e035416e811f035a086415a832d066b0c1c180878c84332de40f3843705e2277410d81af09a20864042833512910b060d0816b086e035416e82c10bde1e0a160c16b035b10dc30941a182d610dc13585ad0afe168c2978949010a0b040f3811f05e2149c0d681a0858305ac21b826b0b5a15fc16e811f056a0b04407832f05f3098413487ba858310dc13585ad0afe168c29782dd160e135c5be86d3065e0b04180880882d725940b5875d08661aea0b5c11f05e205ac0f38965131e1d7c13585ad0afe149c0d680a503430684108416b92ca263c3af826b0b5a15fc3b48b050e75047e17c87030d6e2e8c1e2850712ca0be41ca86c1182a1c2c08f816b0e2d) (ReplayFast.packedGroup 6 0xcdc5cb87e490d31c3c43448a9815e0b04343813f0122101c0ab82f51206095c448c89118c91a1e28382f5015e0ad404882c1116609dc343881b11521e4c3e18b2912b91e4e3c484f50f2522ce048840702ae0b0440d890b1153050c3e14891822a0c3c229813f15551f4e548879c815b0f4405640af857202ba33dc44503a6314a151c435086e1caa110c10314fa041a057c2c1012202bc436879f0442225c21a8c1f0d6508864c785070ff622640f182db05a215d415186b2815f024416080af044219ec3e9834313d61514297889116be05ac08a89610ed522463af88e08fa7263c28386570fa61daa33dc091058202bc110867b1722238441fc4350866224233dcb910582141c2d4843311c116a61a18892844302bc18185a904421e922d4c98f0a0e1df433d87a6815f1e3c22c80af0e9e27ac4b685a10b5102be3c7830f1722219c21980ae8f3710d4219879a82d711b43158b5f026605aa41ec09f042920ae1e6879690371e3c12c877c8d2b0f44368466f886a26aa2a1cafb09a5148616d869485830b04403417f8a8605fa160c2b901220b043c188130cae1cea160c0910582319c3c1881908660ad429042c192ca095c13b8926837b10d4219881a812306f440382b9037a024440941bd907a0b0442384db10560b0406782b70cde1ef40de8828907b142c415c2c1012220b23f1c50b10590e0e1af83828f430f44379402d805a245a370ca31160d1676586899285831b84048859d14320c942388b730f420b0415a8159024a141c15c882a8f430ae4283818b0fc61d3c3d0887290571d3c439886d185e219a3f1c4710fb31f8c58347b398e226fa3d0c3eb10cd1aae1a78a4b010a1aaa2cec2b90dc2024413c82b50b3a28a451181d50f891c3e27a88488dc30244370870f0572310c3a7470f81220ae438780db0e051c3e15c88748c4711344cc862302ed1b860488437057221d418889a28c53219c436822310e50f4e1e98aae8123024431488068d1f0d6c34746298e1e141c3d080910606211421a82df0e82259422a89e704b21f7a271c47107ce17241cb8b0709c612b4209414b817a052a10fc52f12e618a2048c091043e1b84621873a8dc3087c15a86e10b5a15fc1ca880a8dc310dc6284495886a1eaa10fc0910e1e141c10f84950606088224ac9650ed2125416e843706061b8444b449588e22c1c3f1830312ee2242160c2c10929087e62187a10f660c0c404821f13aa15f42b984550ce1087e3b28453043e19d43b447b38f4211c4181818b160e1f643f1875f0f66202612c87348fd3096440046a587b202f4342848d0d491f8e2e48ba302661e36512855e8e1f02443c6898f0e1d1db630284f50ec51c3e3b6870f153e1daa387c2dd086e200c12c870e8edb1db454f87d38cf61cd23b6c2dd0ed91e8618187a087d7115414a41e983d2173a092c3eb024a28823d0c2dd086e1f4a3c6c32712751db626d86888e1f0c0c3d9468988ae17a2314cc570dfd184e12a8a7a8a7f2a6c3b6421f8fb21d7c4f34091843e14fc10f80910a0e0ad440380db108d0246048821f056a21121cec4370c51087e048821f0e2a1bac4c785070dce19ec38b421f8122087c422880701b6141c423421f843e0bd4193844b131e141c12b86131016209c4ae845709ea15f430d857308de26fc1ce88188c2719dc4ae82d10fcd087e41280db11421a245834091843e024415a88068123024429fc2b50de50246181843509f611cc1308b050aea15f42ef85570ae61eac53c8091097a0ad42f3846f0fbe211c055831f09ae282a10fc435043e1bec302880b160a14fc2be87e70ae61eac25e421f886a318c2be85730c262c1c26b821f04d61baa118c1391541087e63185750aae156c25e821f0dce08c436e461388e60c9c301c4fb0a2d156e22983010829088e22281d28443115420a421f886a184c631417d827a087c0be82230442156a163c30518f90026236813300110a3e21e860284e3210c147870f04e20b1a387c50b051d0b1e139825517ba1ffc41187d105c2078c16341b3922a06cc4f042c7858e2fca2ebca1d090e269226ec2c3178d0a3e147887084030b94100428f908605a444e84dd051e09bc12a870f05b2208c2eb84ed0aea223c2ef867514f2227a147c4dd02d20a3c32f85168e1f30043b3428f84aa13b414787ff1046223c33a870e851f0af42bb852f0aea0b643ff88230ece0c0c0f1828f16f5137626e81690a2d13be2268a6889bb137418287a289bb13b416c8255065e15d44b687a3111e118c0c081390c5613ba03ec4dd00f91d1e165899a81f303e4514474381ee28a238fc05113a6034238dc8c71195187602c81548b7701ac034801e89df1e8c313889489b3256447a83bd12b505a64c7816881e703cc51444c9881605820ffc48d03fd05a60b4851110e106f60de892083eb0f9c50941698ffe141c26481f50f462a7c3b38857113e0c1c225816910860bd44bb888f09ea22540fbc46f073905a642b8a9f0ece227c13e830705b60e5427a8169112907d63ff85070992136442b41698aea15dc2b6852f179a223c30e811502d207d40fb44d9913e0b6c5d744c98a0e227c18387ff153e1d9c3e88263172e15dc29785550ac624dc15a87d108c21ffc16d84fb1086046416284ef0b8a17a42dd84d90991180618082db065218042bb470f8cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x235c0fe88d4853f251c46c8950828311640a08476849f093c43342918f4a1e642768786849f13b443940ef81de30ca029c2c900a5092e189830f1029066618281990305087e21b821e8493099c3604245862610dc4f18479119a16842d183c107c2261211bc5390a5e085c452422d83a615da10dc5a112da27ac409421792da177c32941b3834a06ca109c2911201082e1ac821a83ef17a444c41ef801a1f7a0f6cab10ff1077e1358702832b177c0ca41cb801a1bca0d7c3d10d85065653c873a82f313d4302416b87a21c520a6c4f50f85051e3878752825b2bd4269412b8aba1c52080c5fb02f103ce18282db08b20d12077c43508661fda05fc335065d02ee1e88682815309bc0f3822c801b02a414580af13060a2c05780a9017600ac4b2800c80570c8c4bf82f10056084a006c00d01520ae405f84bd000a055c077825502020a8c3d585a50b5a14d42bf82bd0f121b2c363877281df0034054800502ae12f414580af057202fc05d82f101e602140778101827e2422077c2a30f56168c29780ef12921cac2ad872081e70c8c17881e703bd03be391899d0f2100ae17881e704de027c0418687042e06bc015801e817f141c05dc0a9131e0402054c0bb057202fc0b380a9056a03bc21a855881df1164439885b0c76200205fc0bb0152003415c8afd0f361e943c782df001a0ad4435878a81770ae405480bb017e03bc21a80f30ec61d3c1828c0481e703bc21a8657183e1b3a05fc00d057202ec05487a50f1e1e7c2ad855281770ae405480bf01de03cc3a782b5017503ce21a8459080e195c14a862913f103be3b4865710e502fe00687a50e5202fc0b583eb0f3102fe15187a50e521e9c22b82950f3211140e989f881530ad4288850701522bf45038115017e116407787c3027a2b02077c7c310ce0c2c09e8c3c817f003457e878f066a1e9c3be879908ae1482054c0a9056a144405d874f109210dc60f40bb88b2195c18286050c421cd2054c455056a1444283800d0f1e1ca419a83f4810707b405d8399011a020a017c3d913dd00ae05f824e802727fc5c5400d851602bc00682b500260c8401580ef015211cc514802e81df0a2c057800d00260c8415a802b03ce03bc054c125039900ae222835b025a26d420186391251003614580af001a004c19080a90056141c07c80f3160e08dc14b8401182628144ec402b805604062398bb880570a2c05783210026003401580a9056a04ac060810107e213ec5dd820b122e2cd43068a6309e622e449985c303b60de425c41419796168a095c44506a2071c61084290be902a6006828b015e197c23982b90152145a080c44506b604b431c8bad080502a615a828b015e004c006802b01820c8427d82f51776141c27f81250492093c2c982d5002e1b5408a8b3507e204e45b680a9075a0e9c4a184f30b8616dc25a40a982020f2c23d8b1f0b4900ae095802a801b004c57e8141028e004c14580af064211cc15a81250b261a040e6814d001a063c07780a9085210ac0f7885509aa2fb20a6c32108de04940e686070b91051e288827b00260a2c057851108e6051c1e88c39124d051e17a810f0a0e2eec19081251272164c1ef81cd0d0228fc30c410f888e07da077c321173a0622016c2670f6900ae0608321170e05340a3860f091a0e92009c2b5051602bc00984710572141c32f8a291432073c2c0802d048a09ec1aa802a805b0c8400280ee805717f41e886dc80270a2c057847300562cd462a8c430026006431c842313e20ae428b82f5171a179414f8281021e2db45c9876f16561294016402b851602bc239802b005e050615c827a805f263c136851680570a2c057832108e60ae428b898f08962e341258189031a0314215846f040a1e740a0802f171201d46038031006a0dcc1d8838900550506190818d08de1cb437281cb15be0dcc4938909123e24fc0a081948497112c5c684cf09960bd44c7828b015e1cdc062824b171201d46048c070c2e00d41b98b7901fa0d84015c02d0056076448b424b851602bc39b80c506421cb437b87e115be092c16983570c7227442f2829e86af2de41ab80fc8def11cc37b472d88e61cb239bc28b015e0c84239818f08de3024124872d96561bde1ef84d3127100ae47f802b129518661248b2a8bfb1cbc2fe87cb156218643db46e1921a102c4ab46df83b2249236dc3cb13de134a124c3f90492093235cc3d910c51a765ca8ae10eb909161228b068c0f0e6430745fd8dbe1b6c30c86b8849309244d0899f095a181a009c0c1064209bc0f382f10026027c58c85fc8d0f09bc0f382f115a9173e02c86e0874b07b42e7412b87ce2eda070c7170ed62ac440140af857202bc160809101c204ac3438965074a1a7432b864e874b0c0c15187ab074a1e92343c96511d61bda095c98f01c302bc160809102561a1c07045a9879a218a070c5a9086a10dc15188eb0e6e1fa418780e1168116a634e85a88d0f1a1c17982b5027e101c0ab889104ee095c48146878b522bf43cd45a990361eac2d6857f0efe1e3a095c0af05820244283812b0b520c3c09f87af086e0ad422984070eda1d4c3a58809066d16a640d82b508a61e4c181839d0e5a13d4390412b8fca0b043438507015e1a74219812b0b511f961608687061e141c05784530d3a23bc57e843312da15d4454825510d2) (ReplayFast.packedGroup 6 0x2ec3d084790b5a15fc17387bc801317241cc8008819b0c1424c40bb80521f8a051c029012202bc3c380af00520b04051830308b2141c20a8844814700a428583c0805302ec05184370c662b1c2a085dd0052195c48d8b1b058609545e381a301de13b452584c503f60334041883d0efa1fec25287f4819b03bc01480a3086e246c1818ac70a5e15dc3fe86570c660d543c1881f019a202a077c029014610dc48d8303158e14bc2bb87fd0cae18cc05d80ef0a0e225c3d28c7f10b503be28388248053028c31980290516142c283887306ae1114077886c814702ec01480a30266058c0608083075204e407c843509da1d7425287630f56156c2d185a50c0a25cc29a814b028a0a6c37f8161091a0d6c262862c82c704cc01480f909da1d7427183090ec504ce01487290052028c16c80f909da1d7422c86270ac204e41c640f98a0e04ca01ec1e90752027c0a58145053607fc1ad80f9176a00f410a40bb8176286409c8163086e09020b1c0290a1602ec5148a19064a0a2c28381630c3612f45838abb05fa07c40d68171088a284a0b1c02908e602ec514817f0186141c50c813902da114c0dc81df0ab619c430285a50b5a0c7c14d8a390a6a15fc26f816102c60af40fe86c1022a01841248af50e6507f61ad80a5099a0fd20efc407088d06e634e85a50a6a100c0b0417f805202ec238832502da27cc589850708e605c45f686db098a11ec2d185ad12e615fc37f84a106061cf20b8c76909da1d7205dc16d017610dc32b8633163612f41c186d08177141c0b6850b00520a2c0b8861b01761114077c3e7142618aa05dc171097a03bc27680bb0e4d05c6313872882db142c014850711d6028c563852f0b46077a099c0290ed1028e285874f0053028c04e8029051605c421a84ed026611c433a8c551432206429d8a03060600fc25082250afa131422a8573117a0eca099c02902e205fc099845502da1aa420a416d82e200a421a862706961eac2d6857f02da0af20bfc17109da00a40bf879902e213b401480a3089a0274445843505b211641828ad10ac208942be8139098a15cc552820708f105fe27d828b03f905c60b885070266225c01481710a0e028c33a817e82e3028c14581710cd6286429d8a03007e06e444b853b14320424238832516e628a44b28c550cd6113404e8b070bae1a943c683b6837314ec08a8a19021204e4238832516e6259462a866b080e05640b0831f0a6a175c2d28c29079611ea0b8c02905b205c441f863f0f4905c654f80a392ca093c238802905b2142c148817109da084c0dc84350a1611cc3d5855b0b4616b43e189730afe0c7c27e82bd098a095c51c820b0145084e25c854882e30a4412784710a1613b4385817103731f6430d417180522594148824f09da1c2c21a847105b20a2c28584730f56168c2d285ad12e614d42bf84fd057a131412b817101462bd409681b907be084c48a429192ca093c3358029052220041338677057909ae13389e504d50d2e21a845305b21eac5a380a7082a168c2d681150586158c4b9857f052613f415e81a3098a095410a4291849e19ac38a424f849e00a44b2834b05221b442a4838384ce1df21a5c24f0a0e1e94148c0290a16116416c86270ac2199430d424f849e0014014850701de17cc05dc435060a02ec095c4ed0e1503be38a87a501de1c1c095424f8a16186c014828b0a0e07f6313829082ff189c3d24029805204cc0bf402980520274145850b049e11c4192866b0cea315450c8a2916e6259429d85cf0212280c0ac89d7006200f418f85d70d4a30a407c81fd06ea1faa127c24f02fe142c436850b086a1eac2d285350f1e1f145ed86c9022a019457a8862849f141c285887282ff142c0148a9f049d00a60bf847106962c1c26a85c90c560e642af859500510d2e0bf866b0a1611cc30d84d507561c0c439843505ca2a6c2d185a712e6161c27e84c501460d2c1a8838310c50eae0bf866b0a16186c26a832508e211cc3818873102610d41728a9b0b42168c2c48973089613f443184c506a22c4c1fa40a387ea028c1d5812309450eae4de8af5085a0f7c1d7417f89aa05fc099c46d07ce17240998399033616141d589bc82ff141c285861b0e0621cc0bf878e89ab142c283824e89731c2c13387f4871b18ac3b1402f813a0f2c415802f07320e343cf44b5805e0e641c6cba706a2159c2dd838d0335129623685c90d1e3082225c0b10b39111e3b48633112d1086006874115621f7a204c4351089100e08e875c8803187c298826a87eb30845f643eb809605521f2c2b70df505fe21a817e80370b6400d43e185b21c220d8ca15036205ca1e6c31914b50f06006882c874b0adc414436b86d6298c02a8188867f046408e874c8613024431984530e760c2419f8769074a142c3a743a58606105219fc50706130244319833f0ed61d3c27a8308867f114c16c86330ed60cfc39d431f88e20c7a1acc5990f050d5e43384ed10590d5616084ed10310cbe1e588250bb60ac61e68816816b136c40940b3816e2b5a000c3c1016a02cc210800108120f920ffc44503fd09461588250864711ac24f424b860a092a04bc0970d0d0bd61778622815f0a2c05741e9812607a203fc43300fd0b4e1e584790b4614bc4b986ab13090a8e2888756848b0f34122429f8e4a2ac436641fd853e)) (q (ReplayFast.packedGroup 6 0xf641d8838701fd04ae03e82d915a215d422c811f060a15f42b989bf0cba189c0bd8327089a003400884bd097200f418d827b036215a448881e1051a15b208fc45900fa0b64568857d0ae626fc057407f85de11344cc81ab140204545c1868080fb05242768435025601fc03e8457089a11dc2d28535023e1f4c17a86970f322e8c3cb8061179e059208fc11f056e01fa0a4c12b00fe01f40a487c309ea0c343e982f50a222ab43d24149829a04ac03f807d0022006c28886970f4904062ef896d089a2b645de8a95015604e426b8bab0d6a066c0a48100829b01fc548807d029a0bd43ce84f50d7505360a6812b00fa115c3cc811d137e169429a86610eed0536095869700f904ae03f8a9100fa0044095817105ca147c262868b02fe0bd400d814d0f3905fe21a86e7098e17dc36886ad183e13e2095c07f152204ac0b8c07f1522144438a415189f6053e23980290a2d01fe23980290c0601fa08fc14d00f902ce1f3844d0b1901fe03f80b310e6031617d89a7026e0e9c1e889388177179c062814f089a11cc56584190c2a2a941f685fb089e275c5a783b1099e132c42983de80ff02cc03e845707a2219c03f87c48167004405d811f02a205fc0594151823e054405d817110e6027422781150f1e01f422b81930f85047e05d8011023e1c0c0bfca9f02fd054605d801102a21c0c128817f803221ba0a8c0bb0022047c0b88873013a020c17d8aa709fe113c09b819b099628e407e886d02a20d9c20c4171889a1c1438882fb134e0f9c275411f8e06047c54f8790823f21cc2268a6910ce0274227811500fa115c0068433137e169429a87ed0f8a0d1c63586b9036502ee03e84f50176212c54f86f8817702ec08f819f0e05047e05d807d0e061e3c24e809d09ee16a205dc0bb0e0603e6014801108e6094428b40bb90ce01f421986b680fb01f421a8029023e2a4407c80bb02e2134417a83d108aa11e42d0896d0f4e2e7c42e4171886a00a43d585a50a6a217436387d4817702ec08f40f9856e047a05dca91014501f603e811f07a200a42888965135a201404286410fad02461d681c680fb00a438b8029152202744d3887680370bbc34c40118176115c008807d0036024407c8437158e14bc2d18479104a0cbc1aa40f981f2068a008c511002103e60088a9100360bd43ce80bb09ea01f440582b70023006c04880f902e20d042bb852f158e00440ca857481f3004403e801b012200a407c881510421cfc21b8ac712361154297880f0b46053c4df8bff103903b616c88c2802300a423980ed017605fc014807d003611cc25e861b04ae1bac008810f0a2d004603e83d10036024440c84330022204a0bfc07d0036114c05d84f502fe2a7c60882d710260c1c4618415037a067c406417f817601f400d80910dd60f440bf847a834701f439d40bb80fa02ea0bfc5ad0afe0d044094171902601f601480cf00fa136c49f40ed953e145a059c705021e1e7203ec01b012202cc27d84ed00fa034c0b8817f097a035c0d180ed08362b1a076c4fb005214fc39c85a70162096c29680ed17461d620d1c02903da1d820b8c07d016605c44b289ad010a10d4014854b080105c60d1807d82e201f400d8091016613b4014828b112611140d681b903ea0f320dcc029113106b600d807d061105c603e801b012202cc21a8029023e0c0c48d876a80fb00a403e8a910e2d01f60b880b3086a00a400d8091023e13a42be85730f56028c03e889882e3006c04880b309da02ba059c1710165043e17d810e816702cc0d1c01b0122047c33b84e882ff00a4319876a816702cc0b8c0290a222282059c02900360244059811f09d215dc29786d2816700a40518a9f114102be0148892803700a405980af05821e1422b801b0e3a058e21b8ab3158d006e0598029015e1e1422b801b05822a443c082d90bd200a41ac40af816602bc3c3817102c60c44059802906b219442f18a770e5105c605780b30f0e058c22b80b3003605c4548878e82e3136c1f741638166052e01487a68167058c05982c108b2052c077c43701dd052e0a580b30e75052e00d80b302c6052c160845900522a440b8817f0266068c23a857d0ae60ac423d41a39522204a0bfca91058200a440882d90c4a17a20b8c2c10c4e204a0a5c14b086620620a5c73b0626206422c8a91058226fc0a5821a82c702ec059c343015e02cc0b1816d8052211a0b1c851158d02ce059816180521daa059c3430165052e16c83448167006c54880af005202cc08f4133813a0f6425a411f805221d2059c847061e116416c80b281f30b0401486330e7d03be11b8ac6815b00a421b84330ec1006e014801b023e02b206dc2d90bdd02b6368801b801a03bc00d80ad01f212f43ed813314e6036a07cc0f9026719bc41240f98582189c06dc511102502b605d801b81de036c0778029108e02b421a88a10036144443a40ef8dd60d0c05140bb8052209a051c0290e2d00f6302878b0df61abc4244029801a00a407780a3007a197c3c3403d805200f43ef84550176141c42282df086a0c1422489e6807b00a407780a308aa02ec283884505be13bc3a08657052a1e1c41c8445007a20a42ad8b63045a210201ec26f01820ea45ae82af07d2133401e40ef817600a42838845086a1bcc077826b0fbd03be25e845300521bcc2838845086a) (q (ReplayFast.packedGroup 6 0x1bca002c03d003621144c78437005e115c23b85a30a5e006c00284210dc624dc378403d803600143a0402f803605b2014c445086e0d4416985da803700a422b8163005200bc029801b000a004430284f5007a0064394403d800a1d8a017c053000a1164017807d007a01fc21a875f0e9213d40c989c90eca04544b68ba70b4217ac3ab407f8ab201f622c80ee807b1444029802f000a01f423d803d0682085c2ba407d8b4216b44b6857f13920d043a2402f805e10dc17181190281014e014845702c6014a000c5df12da0c4c56c8bbd152a065c0004053856e014c0148005007a193c07640538a22006c008800500fa014c63f876280a7006c0298029000a00f416c87291472004422b85e909ae130c18380a915ae1584055813917fa17340e180fd099e12aa03ec05300360044054802908ae001403e80c117fa00f416c83410bd215f42b9847b0e6a1cbc0d283bf11d901f605680050c4e1d3a029c2b7000a00a401e88e501d900a6029802e803702bc22b8163015e115c00d807d00fe0014014843508ee169429a8091097a035c1f38ba3088a25d45098115014e1a5c0b2806117fe0a7c399409180fe05e4057402980520014361874909ea035c04880050b4216944b6853513922e8c39582a304622ffa014c457000a004401480d5014610d423b85ad0afe313c3a28147183e035c39183e70a4e0d6c0e340a3800a028c3a840af803601f40178437015e18cc33d80d68167004425e826d05da1a3457040af805210c438c40ad800a1ca2053c0050d8101fe15b807e81470d042be8573012306bc23d407f829e01f6288807d08ae058c03e807f0cf200f203fc005182a03b435f407d800a00a44c780e0803701f422b8163000a006c03e875d000a1d7c22b84770b4a14d427686c3023a1984398407d803602ba029c45502c5006e002801b00fa001403b851100a501f607686791829014e002833f11f900f6002874e805f00140b0401b800a02b4630800500521b4a002c02f00362a44059803d000a0034029840900f9014e4b2800503dd00be00d8a91001a001401e89650fba01fc02988c3005d01fe2198435107501f60298005001a03cc3c3405380362a44048403d953e006e029803d003600bc1838005001a0f4423d85ad0afe0b9c57287ac80a700f400d802f060e014c03e8005001a12f427a882915d200445a38123039a030c0cd81e7064207041e8825308f6135c32a85a08037014c017801b00fa004404883d108f6169429a807e803701f4002800d00221bbc17a801b0f3a13d43764053805e115c0518307007a014c2d6857f15ca0b9c2d18973000a00343ef8005001a004417b81e7131e029c3df801d0c261bfa051c00d000a01f40088321007a113404882ef13320f444d681ab010a280c0c480ab01d2017c3de4091801a0014416407d80fa10d4002800d007a05b44d5800d000a1e1a03ec005001a211401e807d0146001400682fb134e0f443c380cd0f3a04dc1f38090814701f4002800d0146031442240a3800a003437785110de901f6017803d08ae00340028839137e003400285a112da2f643c34053800a00342e5403d800a072a017c005001a05b2002c03d00fa0c9c0298005016602ec1a0857d0ae6028c203802f08f5028e03e80bb068215f42b9832700a6001405180b3007a1e7c24a87a4817700a403e832700a60014059803d0f4d02ce0cf8acf0a75028e54f800580a600f403e8011018e001405183410afa15cc05980bb018603e460b810109a6221c4c88238820311bc2ca8a1681f30d042be857308ae0c1c38a8435157211e426283cb0a85030e0618baa8177115c34a8479086a1e92059c2fb00a602cc06340a3818e0014014807d0176028c450858b1005031e03e879d08a6031c1838341082a15f42b9847b02d601f43ce80c7068215f42b9847b0aee158c2aa805307a2263c17d86e7026e04b426287010db9031e229807d005202ec38b88a1069619c433f8802817701f4014898f025611ec2d6857f057a1ba438b4053807a01f400880530176115c1a0857d0ae626fc06380190f31031e03e80bb08ae0b642f484d700a6003400880c7064203040c48c110a760424166877b0a460562063c0bb08ae01f41a0857d0ae626fc01e87988177014c01e8029002202ec00c87a6817700a444980bb0052014c01e807d05b20c9c21984ed11361ea422980f9068a0c0442f40bb953e014e029845700fa0d042be8573137e031c23d405380a602be01480af09da2282029c10100fa00f40a58011000a0b6400680bb02562f8c5b18052820301f416c80290f3a114c0578433023a26fc1a285a30b4a16b416185630a6a15fc1498165057a075c3ea4053801a00a431786fc807b01f416c84590cba1f0c01e809d00fa0b6422c81330bd2135c182811f00222b5c0558bab0ac204e435a8584807b01f416c8ad10aea116409985e909ae047c1828ad70156158409c865d0c4e05ec1938011097a1e7401e8bab02f61ad4080827b00a61612099c11f00fa0b6422c8561027219743138029029206e442e8133013a113420c854d0e8e05da0a4c07d05b22b442be857308f604ae01483d10e2d047e22c807d05b219743e1812b013a01f416c8ad10aea116408f85e909ae15f42b989bf00220c1456b80ab0ac204e4313844d0b9a222c1a48aa50a9a) (ReplayFast.packedGroup 6 0x5dc09c817988c615820bbc2b5006e05d401780cd05be31cc276812b0c56006a0baca19019a0b7c09c82b5006e13b401e801b033e02b421e8bd115d62c6c08c8a670a7a0b0c0eb856480fb0f1403e41718a0a0e041bb88c882cf04743304027804e15c409b40f5806e046407a4145827e2d42000c465000102f625f83b4817324540ed81d1118102d613980b502a2145c0a280b502b209bc5148325017202f40b3803d14321d0c56d876e828b02d4137827304aa05120b6c2b5006d02d65478b6904de09cc12a846908ce297449f83590c4a092c477896d0aea0af405a887482d71094524416985be0b1a0b3c65b0405057647e88b902ba242205bc78f10ea0c3c23180b7030a136c5b541638aa20e420b0c4270b0505362208bc3151d051601780cd001a2ccc00e413186021c2207ac403006d03360a8807e805300a40b187148053058438181450da200a4066803709da1c2c07a86c102621c4455d803b0a4a1bec37586310dcd04c60b08029028a1b44066803709da1c2c07a86c10a121c5c21f84f50df60c7419186e70dba06c461c827b17f103d60988577019a00dc2978bd0819b04c42bb89730a5e15d42ef85f7051603d437380cd0d822dec52584c70a32170408d84f0819b00a40a286d108d603340e7816681eb03d409885750bbe05143688029029a1b04066840d02cf1af438b414d82c21c0c09885770a5e00a45be870b087e17fc38884f5029904c6014814d02c204c438141618a2a00a20a2c14502ce1c440b086270e050586014816902ce058438841678052059c28a870282d3143438b41678052119c0b18715028a0c1425084ed0aea1c2c1f38aef0299058e287802882c313d41f24145806e0ad401486fb028a05362848716828b00a4287871505721c0c16f8bae81eb0ad437d40e989da0386070800d0a2201fa070c5150a1e21ca066c469064a2dcc10240c98ff603843be80f5012203a43f680c90d361cd428488030a1e2004145863d05be0c1c22e8977131a05842f440c9812203a43f6831d08d600dc0668a2d0a1e063c1e58801015613b43fa819f0dce1ed413480c881d3028407440cd819a00da07ac7e70ff6024428484f5100503a606682b9006d03863fd809101d203843f640e98ff602442878a6d1001038628682b7100613d43f340d589da13d401b869b0f85033639a80910a2a143c28488030fda2bb440040cb88ca0c4c5bb8180818f04f411440af8a160042054c487091d028617a82b715221e7424d81670a1605e4008407d93d60072037c37d029900de03e80370a1e211201bc037105201f403788410a1213d4423403780fa00dc037884101aa1e1c235831d0baa20dc1b58bb2806f01bc42080a1108e117406a878700fa02a424d882d09ea20a418e803714120bdc05587df015e1bcc537870d100d02be054807d01aa1e1c41c80a1108e01bc420849b105a13d4414803705ee1f7c235831d031a051409c8b73060e110c21c826715ca25ec2ba8a0f0bf613142cb84c102e602bc01f8a0d106d02a641c874100ee2afa050c50900f901be03e850900fa03543c3846b018e1d04221849b105e028441c833b0a4a00ec07a883700de09dc12b86f300c222c2050c07d01aa1e1c0638741088620bc1f880a9019a023e17b840d138605d4050808f0ef6032c2f040cd80fa03543c3849b105a02a437987df04ce0c5441b806114c1031e42380d50f0e01f455d8829061a033403e839512ee031c2bb40a980fa02a406ac0e90e8201f406a882d060a0384420850f108a058c41c845f027e1a8a0b1c07d01aa143c4228509108e03a40708841105a0c143a0865907e204fc4778b510a8a25cc525816189761212002c00517b90566002827082a300140b4414f800a17e20a6c0050699052e0028bfa8293001442c4147800a26ca0a0c0050d3d04de00283d482670014426412d800a21ea095c0051129047e0028794821300144304101800a215a07cc005110503ce002888081df001444240ed800a20d2074c005108603a437980d5105a143c331884481d3001442180cd000a210c22180e914ea2102074c0051086110c53485af0fbd039e1898465067a151433e818081c30014421882d0a1e1424422884701c21bcc2cf87bc81c3001442180d788ce2a3a06ac0050a2a210a066c5151059031e19e8838818b1194182813d175e27b415f8a8a8183119c33340bb85ba26ec5be40b385922912057c45b07c6239a056c0050ecd02a65b48786814f015451840a38e360e044aa4091800a1ffa03fc005113901f6002884280a70014073403d800a1f42017c0050f4500a60028712803b0014411401b800a223a008c005113d00364388005801a001400d8011005200bc00e8019108213d41d2401d805e115c01e805305d600a4002801b00221ecc41688390d12111426b86110fbe00744208c7f03a620a42bb839480a7006c422851100360044002884501521f7c01e802f105a0c1c22b8449073900a600d8787005e115c01e843700361ab40148295108220e42228ba3048a20da014c02900361444422402980361e1c01e801b0cae20b200ecae1003a087c2d140058036001403e802f08ae00f4029807f0fbe0f4c014883680ff00f403e80b302a201f601e801b02da115c0298ab50fbe263c4224005807a0014017845700360a5441c40538036)))) (q (q (ReplayFast.packedGroup 6 0x642bd852d0aea177c133846b0a02140c01d861b09ea213c18e869b16e62824055803709da21e450883cb01d60cc404280c30b0900ee18380570a06001423585010662073c01d883709da21e203ec053110e01f44b2875480fb01e403e884f05be01fc09887c880ff15dc0028019064e01f442784f50c360cf42978ae710f101f60b6807d0f2e0c1c250857512da2f6403c407d80a6221c0028019060e0c9c03f861b09ea213c353807c80ff0a2c00c8307000a01fc57587550886023a03fc3070a4a01f6575875480f30064014405f846a173200cc00507b6006402bc88700a7143c002402b96d2001200cc02b0f2e014c00c87c880a700ac3cb8307000a119c334875501ce25dc43c402b860e00142358a1110f213b401b802b10fa062c4bb875480570014537881705be03543aa83331281006600c80530a1e00aa00cc46505be1974639884f025a00643aa8aed056a20ca029c87f01f231cc00c8980805705440968627029d0066193802b0032186a015ca850fe60b6c13182c710f9006618988ef12da15d4323850f110d003600c802b0722003400284110ccd00ae00c802b0a9a05c2015c54d000a00ac220800d08de120a015c2ad00ae006c00681bb005500f60b58004805f120c002402b8272054c088841308a2119c08f80ef026605244f685470ad60a9413e80ed057203140844019801a0ab400c8405003b119c0024019855a015c006820d0222054c00c82ad00ae04440a9800d041a1f8410c819d010628f200cc01900e900361fc800d00371424002400d80360e4400682ad10fa213c27a888880370ab45b6820d02ae2f14008ca6f0009003615683730c1a05c2004c465066d0016015800d0122017c0808009005e0c2c002827d00222fd42a28b65015d0046015800d01220b8402f8101001200bc09e830b000a09f400e8339062e142c0088b51177a135c2a285470ad60a94535851c801b0014057805f02020024017813d06160014193802b04fa2d445de84d70a8a151c070856b05ca0a9428e81bb0456122c00e40098012142c002400980be0404008802b000a02840568009003a29e42f1852f0b6202440158bd1131e01fa004c011000a00ac02f810109ea04ac19c846108de0c3405080ad05c60c64193827d01c203a45e8801b0a720f9c2ef856d0826140c0f089c109ae2c72002c05f0202001400e80090052003401e801109ea0064095403d800a007400480290cbe0036015800d05b2017c080802f027a05e2004c02b001a017c0808301094215d44b6814700be0404015800d007a02441338601015a002418084a10aee158c16c827d0516141c00884f50256043c00d811d00a5002602f81010056003401e809104ce18040568301094215e429a807f0a2e13b4238801b001204ac0a1807915ea2a84079407980be0404015800d007a0c0425085770ac60b6413e828b022a014e0a58292807b001400e8321001a00ac02f8101060200f409584f5002211c4283807f15d613b4056849f003500f602f8101001a0c04015846f034200f403f8aeb09da02b4004801a807b141c0d040058056003416c821d00a600bc01e8011000a1a4a029c02b05b2017c080830104fa05f4063403d807a003402982610052033402f8101060200ac575807c80a700f402f8101001a0c04015805300520334147807c80a7003401e8079064a087401580d30162037c06d85750aae2c1c10e805f02020c04015828b09ae125c119828903c22fc416a807f05ee014a03cc02b05b2017c0808301025601e401480db0aea15dc2bc858912e614d4283807f051e02b401584ed00362c1c26b805f0202050c5a381150992057c22d80b1078e0f2403083cb083e15bc079407980be0404180802b019a026c029c28f015900f6006805f020200ac0488259018e00bc01e832508e20c0416885750aae2c345808a0a807b003402f8101005609640f1821d05b200441688575000a0a82015c037057200dc015812b00a600a4066803d015a017c080800d0602318c4bb85770446006a01ec00d00a600a40c58079007a15d203cc0cd00be318c080403d80be0404141802e805700dc0158053188600a2015c03d00be04040a1803700a600a4066800d05be02b461b843d02b20c040a08c63131a2bfc2ba85770a5e2dec08b84f10b82171428c852b098e02240488079005608bc00e415980be040427a8010828f2d4c017407d815a03345f5815880bf05d400882b7001a0c1c0bb8029056a00dc01e82d900be01f405681190a6d01f615b800d02ee00a40ba8011060e00f415a803707c215dc2b185550a2e13ec03e8645098a059c325801b023a0b140a34167856e05d40bb80290a2e191417d800d00220c1c01e82b5006e0f842bc853505b201f430d845d02ce17a400d84d7159a05ec0bf81e715d20a140e684e482ff0034014803d04d209ec0a5894482f705dc15b800d02ea004415a80370c360b6422e80050bd105de03e82b7001a05d400880cd056a00dc57680ad033e0566276801a80fb0adc006817502ee00a4066802f0c8e15d44b682df002231cc09582b5006e056457684ed015a01f400d417782ea00440178465056e003401e8269053105d60ba82b7001905d60ba802900a600dc16c817717ca00ba0bbca1902ea00a409c803d05ce15e429a86b082eb033416f8175005e) (ReplayFast.packedGroup 6 0x6449640fb9172036c49940f7883a00a205bc0b70051011e02381be80cb000413d400580ca0012077cc49000903ae0878004800f001c00240e981d60012072c0ef000900c6018800481bb26c400240d793960012037c06f000902c605880048193058400240bf951e001205ec691000902ee52a8004816b174c00240ab936e0012054c4690009029e235800481471204002409988fe001204ac0a70209023600284af0882153c05e80fc810b013c518408181ba00a2038c6d90d8a189c36b4057871e015a033c24702050196040807b136d017e08383ad011d00b6016802880a70f6c002400b8002041a004c02103ae019a003cc43000e222c01b84ed153e225a003c44314d21fec28488990002143c44b851510da0274532817305920b340918129000e1e7c038881f0cda191a003ca650592110c0b9846b0d0a04bc0054001803602d4032800901ca00ac0428089000e0fc412a858f065215d42bb896d0a5e1d8c44c879f177a04ec0398897018e10f408b80008013022404280b50ff6006c0038afd006e02240158065010a163c02980090f3d014e04480851131002612a8065057a15dc2ba85df016a001c57e805302b602140048a95032e017c04684bb09f1023610081e509f1017e0448085112d001e042805f00360214044888b011200ac042858f000e095405d876280cb021402fc03b011221b2003c089010a00ec4368005010a02d40448509000e0f74334850f08a2019407d85b302b6017c26b81f680cb02d401580850112001422185090f3e00ec00380c507ba19a4228850f04aa01940d8815b00be135c11e85e90ede1f3a032c3370d65017e002800707ba19a401d80c5127e0194228850f011200ac2218509010a163c05a82550362056c15e857512da023407f80950f3e158409c815d057604d40b7810b00bd0236055823b03061dbc3ba4065800a0f7407b80fb14ca0b24166860b0146190c1e14007810a022400388b900ca1f32044c0d70009001e00280fb000e00c2042c08d01120494042813f080e00ac04c83eb12110266046800501320d4420380b500a602fc2f880a906d20f6c03e40bf811a02240928085027e101c064802b0c3a242204cc00507b629c2046c00507b60234047808d000a03ec037408d81d20014203808918860dbc08880b500a602a424383db00360214015803b02d617c404c808d06ba0d9400f896b022a0a7405f4115943e044a088c371177e01640ae40e98112101c0158a1f000a0f6c042813f00fa03dc4828907077a236a064c00507b603ec03e40bf880e0fe412a813f08be0ad405f876f0f8102fe18280be8113021409f845f007602d412a8073019205a40748089003600ec1258119007604441f98752811303a412a8085000a02d401d8073019205a4203802b08860f6c544808881d3095404280b5007601cc0648169080e03a408a811f127a006c05a80a9023a304404e853b09ee273407b82c9059a04a425b8252823f0014262809d0be1047600280b501520f6c04e84f7023d045601b80b504aa00ec0428073019213b408a40e984aa02d401d808500e6032407482c704aa02d401d808500e6032409f845f003600ec05a811902221f1c3f88753034a10f426e83f282330c4c3a783f3006d045601d8866822300ec00d8830819321cc0ad82c6810b021401580530f490216042802b0e520464002844300560f6c54487a7000a14ec08a809d016a13ec088815b080e00ac12a8307019200dc19585770be215542b184c5058a1dda08cc0850056310c39440858056001408c80530222047408a811b0f3210fc00d83ff056a0cd43d28255057a15dc2978005087a0d3c4bd8085098a0f6c2de411d8056095415e85770a5e2dec3d24119805600ec3c7802b02321e6401b843b04aa2c6a08cc02b007602d400282550036047428787ef025601943c7812d023200da096c1650a6614d4297857916f60ca418387a882571dcc3b88c010ef1047e1b4807c823b0d4400283dd14e102fe07280be822300ac01d878e817f2d1405f410f905e0322072c2dd05b61cd2030c0611171008e072802281bb042406e86e08213237420588f081c300b410a81f901a60be4070410182021f6c13287ba8203096c12f87b4805b00b413482650fd900b601687c480ff01fc46440f985660012060c0c1000903ce333800481df119c2e440ed8bb2289c082409784fe0bc405a81e7012e293c18d8017042103ae52189cb041e26c2074c2eb05d21cd2073c6a1000903863e280a1814200a2033c37300cd037e1b9813680330dfc00c406380c6006206dc379003103561bb8018819b0e0400c406f87b60532013c37b004d008e011806e8063110c2d5803109cd031e3b18b7b112d031613a80b504f1030e1eb800480c3018400c40b7879e006202dc00500b615341c284b106e202c6220882e815f110400240ad800a028e258805b08ce0dc2050c26904be204a039c50f02a1001e003800f00e5026e1ac813f0c4902264098089016d02462898150811f028c1c9801881131e3c09f886c80ff0d7c00c406580ca006203ec39102e2006203cc0591461015e1ba8019800a145400c8862807714540024019800a142444480190f2e01e4539807900fa2f644b6857505ce1ec200cc019005201f43f98461000a015c1838ae50aee14bc54e8755064e)) (q (ReplayFast.packedGroup 6 0x4600e80a70019003e000801d014e03fc07d400d80022f141f5400b81e60026004802d01f50026000800900c200a2004c5d9000202c403a80190002028c03a83a30736002400e841701f200fc0ae4009803a103c07740078052000600d80090002002c00384d7011200ac4e680230f9a1ddc0a287d48017014c03e4007802e0004005821d01120024015803101a601ac00680f10c12001c008800f119e009448988b71502012c0f980970486055c48e80471209003e1dd800e8023014c018800d000e00f4035800b0c1203c400b821d0112002401580d311a6009448c8a8100960a74008400d800219cc00740078002005c00780f1002a0eec497800711a50006044800d00a600040428094801b00240188027070e0032013c009001a002c04483f900020934078806e802b233c003892a8017002c015801b0eee1f541a187ba8017002c00a80090062014c00081071162058c10788ad115d002e018806b00a600f4004800100460134487800b1501008e2488002802b0174004800d8002014c02f400980a6005445c800900860114484800d123d00260298017001e005445c893d004624b40008107020a01ec015803101a6002448b80b1004e0144068815702aa0c6c0254027802a057400b800f002a22e4011864d1259007e3bb87c50c4e1f3200ac00f0062000402980150206005c06480d301be02bc06080d7013e03a42c880eb0b7e16e40fd81a9188224d200ac0530029005e0008926802b03c405e4011859e0c6c451400f80a624e2005c51b0005001e07180268007001c001800b018601f2005c00f006200ec003800300fa015c1d083a30736002c00a801100c601fc072861a8017015c01880650015005602b807d017600c457982f100ee004403180f5115500460188028801f0044003800300ae0e8c1d080310076003c0054011800e000c03e400f92ca0192003c035006600b4001802f07160d440088041000e0054007871f0002040c04f801f007216fa00ac001013a0054110400f80060044019802d005e0e2c0208001000e311c1a8876311161e7c40f811b13d615142978073018d001e019802d0082000c017838b06a20044003800f0e3e2f02007c011006600b4001802f07160d44020800700020d4c10c8017041a243c07380cf0966003a003c0070ec6222c3cf881f023627ac12e854510da14bc04880c6802f01a41c58353043201740848049038a07642df8a4314a60aa4153809f0b6a044c00b85bc8093039c067822709b21e0c413809b019501060168003005e004451180f701ce033c33988f28073000436f88e3077a248a01ac02f021d004601780af016a0044019c02f016100460088001178a0fac19c861b00062f02008c039006200e40418011007600cc01a8003005e0d441a985bb0082030400d80490206016c487800d1782001c43680671115012601c8033017e114401780c10006010400d8351002200ec024809f013a0934521800d0b7e2f0408586de80cf04343b1405b801e012c12184b28083016c0198039010616ec18d804b06a600bc0348351121e023404e804080b700cc01c80830b7600bc03481c9121e290c025809f00cd012e5e4897f1485010601781c9047e00f40628636807300ec0198035000600bc0368b89009602c430d8c470102186a019c003005e0e2c016402f80a6030c03a402d806201d2002c00512e1002e06d80e10051000e001804106a60d440c38033005e030c02d8039011e03cc00580ad0059023e4d680f3003a044202dc041030e12c4017876e8083000c01980c3019202aa019c003005e00cc01d8040805b019401688ba8083019407980ad121d00ce04f8033009e2dc2019c033022a000a019c187005e000c05780a501260e7c01983f90edd00ce00e83630b8d00be01780330412061c02d81d4807302bc07e84cd184d00ce0178003030e016c06180bd0c6a0752017c003018600bc243836106ca294c01c820f015610b41cc808f006601b452f85bb17ae00ac1408113117e0aac0ab403981860352017c003018600e405780fd094e00ba01cc0af072e11f410780dc803f0324074400f81fa07ac0da40038062003c00187b90031003e018800300ea003c076808e801f153448740038062061c2a6876f00060e6c05d80e514c6061c04c839b07ee0572001c003001e007c25480390179007e0c3854d0edd003e0c3854d0c6a02dc05c4003830e153400183a10199000e0c3854d0006033400781870a9a0e8c00f80bb008206d432681f9016628845af8429144e298c453819101ed007e00783a30736061c2a680af042a007c372824d003a1724217835d081e3134605401f91760404014400f8a9a061c24384a906da22ec126803b0141000e0018489095a006c2704003944a000c0078a2f003a0d7400f85c8819b077446280cd129d0456061808e821f02bc05a4007800e1e72085c10b0ec621b4086c58f12ed042e0038799111a1d6c4328199077e0ff2076cc3f0031035606480d6818b0a5c03b402f85fe00ba045c1430c9204fc390833512ee1e6200fc397073203f41b3801e804309ec2f680c48013075c01081a70a52002201fc03f021a139c59e4031806202242ec893300a6035449c403180a602bc03e8053000200bc00e80ec802b0054045803081b7231406d894c81ff124c4fa40199172) (q (ReplayFast.packedGroup 3 0x600080a70006001400e861b0152287c15a808b1211001604c82f30ba2003c5038121024e00144b285fb000e019402a80d8800b000451a4003801e00740538005001a1dec1b884910006007c01b400d801e108c21488d1077205cc165800d02ba044c02785fa801b0004007801d0c36029c21481570026298c14380c3000600340328010800b000400780ad003a186c0538077000a124c0ab801300b201e41b8800d090e06dc155876f01320084008c0d900e1001600080ad003a029c215815d0bb202146208389009e0374196859b000a09340438818801f0004007801d1782186a007c00f002201f2007c0c3001d) (ReplayFast.packedGroup 0 0xb0076003c000800301322b740044003803a108c2148c4107f5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19424 : (runProg 6 (evenMask 217) (s19424,get4 s19424 0) p19424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h16 h39 h44 h56 h64 h80 h84 h92 h102 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u52 := (R (R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108) u116 116)
  have u58 := (R (R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108) u122 122)
  have u59 := (R (R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108) u123 123)
  have u50 := (R u58 (R u52 (R u49 Z2524 49) 52) 58)
  have u51 := (R u59 (R u52 (R u49 Z2577 49) 52) 59)
  have u57 := (R u59 (R u58 (R u49 Z2895 49) 58) 59)
  have good : Claims4 f s19424 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5504 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1117,(R (R Z2186 u108 108) u122 122),Z4134⟩,⟨⟨(R u65 Z233 65),(R (R Z5779 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1286 93),(R u128 Z2475 128),(R (R Z4574 u56 56) u120 120)⟩,⟨⟨Z402,(R (R Z7265 u44 44) u108 108),Z402,Z402⟩,(R u29 Z1554 29),Z3211,Z4852⟩,⟨(R (R Z747 u13 13) u16 16),(R u52 Z1837 52),Z3620,Z5224⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5576,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1151,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z290,(R (R Z5871 u56 56) u120 120),Z290,Z290⟩,(R u59 Z1375 59),(R u113 Z2520 113),(R (R Z4694 u56 56) u120 120)⟩,⟨⟨Z491,(R (R Z7419 u16 16) u80 80),Z491,Z491⟩,(R u93 Z1593 93),Z3333,Z5061⟩,⟨(R u113 (R u65 Z876 65) 113),(R u102 Z1962 102),Z3758,Z5302⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5639 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1190,(R u109 (R u102 Z2357 102) 109),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨Z334,Z6810,Z334,Z334⟩,(R u29 Z1470 29),(R u113 Z2720 113),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨(R u12 Z521 12),Z7489,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u49 (R u1 Z1679 1) 49),Z3458,(R (R Z5123 u56 56) u120 120)⟩,⟨Z979,(R u39 Z1993 39),Z3842,(R Z5352 u84 84)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5712,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1209,(R u45 (R u39 Z2396 39) 45),Z4462⟩,⟨⟨Z366,(R (R Z7069 u16 16) u80 80),Z366,Z366⟩,(R u29 Z1505 29),(R (R Z2834 u103 103) u120 120),Z4799⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1799,Z3546,Z5177⟩,⟨Z1042,Z2083,Z3881,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5525,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1133,(R u59 Z2205 59),Z4162⟩,⟨⟨(R Z270 u38 38),(R (R Z5785 u56 56) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,Z1304,(R u113 Z2507 113),(R (R Z4658 u56 56) u120 120)⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1564 29),(R u128 (R u124 Z3296 124) 128),(R (R Z4864 u56 56) u120 120)⟩,⟨(R (R Z771 u77 77) u80 80),Z1851,Z3680,Z5247⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5594 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1160,(R u109 Z2318 109),(R Z4254 u84 84)⟩,⟨⟨Z294,Z6736,Z294,Z294⟩,(R u92 Z1391 92),(R u113 Z2558 113),(R (R Z4714 u56 56) u120 120)⟩,⟨⟨Z503,(R (R Z7430 u16 16) u80 80),Z503,Z503⟩,(R (R Z1627 u16 16) u28 28),Z3352,(R (R Z5069 u56 56) u120 120)⟩,⟨(R Z907 u50 50),(R u102 Z1967 102),Z3762,Z5312⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5659 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1195,(R u109 Z2362 109),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨(R Z348 u103 103),(R (R Z6849 u44 44) u108 108),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u93 Z1484 93),(R (R (R Z2755 u38 38) u50 50) u56 56),Z4771⟩,⟨⟨Z554,(R (R Z7614 u44 44) u108 108),Z554,Z554⟩,(R u113 (R u65 Z1705 65) 113),Z3464,Z5136⟩,⟨(R Z986 u84 84),(R u39 Z2003 39),Z3848,(R (R (R Z5378 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z174,Z5737,Z174,Z174⟩,Z1218,(R u109 Z2411 109),Z4506⟩,⟨⟨(R Z375 u16 16),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u29 Z1509 29),(R u113 Z2939 113),Z4815⟩,⟨(R (R Z692 u13 13) u16 16),(R Z1812 u103 103),Z3574,(R (R Z5188 u56 56) u120 120)⟩,⟨(R u93 Z1076 93),(R u109 Z2115 109),Z3886,Z5453⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5536,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1142,Z2233,(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R u102 Z282 102),(R (R Z5848 u56 56) u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,(R u58 Z1327 58),(R u113 Z2512 113),Z4670⟩,⟨⟨(R u65 Z447 65),(R (R Z7399 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1568 29),(R u128 (R u124 Z3303 124) 128),(R (R Z4890 u56 56) u120 120)⟩,⟨(R Z776 u77 77),(R (R Z1869 u108 108) u116 116),Z3694,Z5266⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5607,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1170,Z2329,(R (R (R Z4300 u56 56) u84 84) u120 120)⟩,⟨⟨(R u39 Z310 39),(R (R Z6781 u16 16) u80 80),(R u39 Z310 39),(R u39 Z310 39)⟩,(R Z1412 u123 123),(R u113 Z2617 113),(R (R Z4719 u56 56) u120 120)⟩,⟨⟨(R Z507 u76 76),(R (R Z7453 u16 16) u80 80),(R Z507 u76 76),(R Z507 u76 76)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z3399,(R Z5086 u84 84)⟩,⟨(R Z930 u84 84),(R u102 Z1972 102),Z3767,(R Z5317 u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5689 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1199,Z2382,Z4442⟩,⟨⟨(R Z352 u103 103),(R (R Z6938 u16 16) u80 80),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u93 Z1490 93),(R u102 Z2779 102),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z558,(R (R Z7668 u44 44) u108 108),Z558,Z558⟩,(R u102 Z1749 102),Z3498,Z5146⟩,⟨(R u52 Z993 52),(R u39 Z2039 39),Z3861,(R (R (R Z5408 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5743 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1235,(R u109 Z2424 109),Z4527⟩,⟨⟨Z380,(R (R Z7138 u44 44) u108 108),Z380,Z380⟩,(R u93 Z1531 93),(R (R u58 (R (R Z2970 u50 50) u57 57) 58) u60 60),Z4831⟩,⟨(R (R Z718 u77 77) u80 80),(R Z1817 u103 103),Z3594,(R Z5195 u84 84)⟩,⟨Z1091,Z2136,Z4026,Z5463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5568 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1146,(R (R Z2239 u108 108) u123 123),Z4202⟩,⟨⟨(R u102 Z286 102),(R (R Z5859 u56 56) u120 120),(R u102 Z286 102),(R u102 Z286 102)⟩,(R u92 Z1344 92),(R u113 Z2516 113),(R (R Z4680 u56 56) u120 120)⟩,⟨⟨(R u12 Z471 12),(R (R Z7407 u16 16) u80 80),(R u12 Z471 12),(R u12 Z471 12)⟩,(R u93 Z1582 93),Z3318,Z4903⟩,⟨(R u49 (R u1 Z850 1) 49),(R u109 (R u102 Z1906 102) 109),Z3719,(R (R Z5294 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5634 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1179,(R u45 Z2335 45),Z4326⟩,⟨⟨Z328,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z328,Z328⟩,(R u124 (R u92 Z1452 92) 124),(R (R u52 (R (R Z2652 u50 50) u51 51) 52) u60 60),(R Z4752 u84 84)⟩,⟨⟨Z512,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z512,Z512⟩,(R u128 (R u92 Z1650 92) 128),Z3451,Z5101⟩,⟨Z934,(R u102 Z1976 102),Z3799,(R Z5329 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5701,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1203,(R u45 Z2386 45),(R (R Z4453 u56 56) u120 120)⟩,⟨⟨Z359,(R (R Z7017 u44 44) u108 108),Z359,Z359⟩,(R u29 Z1501 29),(R u39 Z2801 39),(R Z4788 u84 84)⟩,⟨⟨(R Z562 u76 76),(R (R Z7778 u44 44) u108 108),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u102 Z1755 102),Z3540,Z5156⟩,⟨(R u52 Z1002 52),(R u102 Z2069 102),Z3875,Z5420⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5770 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1252 u84 84) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨Z389,(R (R Z7189 u16 16) u80 80),Z389,Z389⟩,(R u93 Z1535 93),(R (R u59 (R (R Z3023 u51 51) u57 57) 59) u60 60),Z4838⟩,⟨(R Z722 u77 77),(R u52 Z1828 52),Z3616,(R Z5206 u84 84)⟩,⟨Z1107,Z2180,(R (R Z4034 u56 56) u120 120),Z5493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5505 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1122,(R Z2187 u122 122),Z4138⟩,⟨⟨(R Z244 u77 77),Z5781,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u93 Z1287 93),(R (R Z2483 u80 80) u108 108),(R (R Z4575 u56 56) u120 120)⟩,⟨⟨(R Z403 u80 80),(R (R Z7295 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u29 Z1555 29),(R (R Z3235 u61 61) u64 64),(R (R Z4855 u56 56) u120 120)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z1840 u44 44),Z3635,(R (R Z5231 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5577 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1154,(R u109 Z2313 109),(R (R Z4239 u56 56) u120 120)⟩,⟨⟨(R u102 Z291 102),(R (R Z6716 u16 16) u80 80),(R u102 Z291 102),(R u102 Z291 102)⟩,(R u59 Z1376 59),(R u113 Z2521 113),(R (R Z4695 u56 56) u120 120)⟩,⟨⟨Z492,(R (R Z7425 u16 16) u80 80),Z492,Z492⟩,(R u93 Z1594 93),Z3335,Z5062⟩,⟨Z883,(R u102 Z1963 102),Z3759,(R (R Z5303 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5643 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1191,(R u109 Z2359 109),Z4364⟩,⟨⟨Z340,(R (R Z6811 u44 44) u108 108),Z340,Z340⟩,(R u29 Z1473 29),(R Z2731 u125 125),Z4766⟩,⟨⟨(R u12 Z522 12),(R (R Z7494 u44 44) u108 108),(R u12 Z522 12),(R u12 Z522 12)⟩,(R u113 (R u65 Z1695 65) 113),Z3460,Z5125⟩,⟨Z980,(R u39 Z1996 39),Z3843,(R (R (R Z5359 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z160,(R (R Z5713 u56 56) u120 120),Z160,Z160⟩,Z1212,(R u45 (R u39 Z2397 39) 45),Z4467⟩,⟨⟨Z369,(R (R Z7070 u16 16) u80 80),Z369,Z369⟩,(R u29 Z1506 29),(R (R Z2836 u103 103) u120 120),Z4800⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1800,Z3564,(R (R Z5179 u56 56) u120 120)⟩,⟨(R u29 Z1044 29),(R u45 Z2084 45),Z3882,Z5442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5528 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1134,(R u59 Z2209 59),Z4164⟩,⟨⟨Z275,(R (R Z5839 u56 56) u120 120),Z275,Z275⟩,Z1307,(R u113 Z2509 113),(R (R Z4659 u56 56) u120 120)⟩,⟨⟨(R u65 Z440 65),(R (R Z7336 u44 44) u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1565 29),(R u128 (R u124 Z3297 124) 128),(R (R Z4885 u56 56) u120 120)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R Z1865 u108 108) u116 116),Z3684,(R (R Z5254 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5596,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1161,(R u109 Z2319 109),(R Z4270 u84 84)⟩,⟨⟨Z300,(R (R Z6757 u44 44) u108 108),Z300,Z300⟩,(R u92 Z1392 92),(R (R Z2574 u116 116) u122 122),(R (R Z4715 u56 56) u120 120)⟩,⟨⟨Z504,(R (R Z7444 u16 16) u80 80),Z504,Z504⟩,(R (R Z1628 u28 28) u64 64),Z3375,Z5071⟩,⟨(R Z908 u50 50),(R u102 Z1968 102),Z3763,(R Z5313 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5661,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1196,(R u109 (R u102 Z2363 102) 109),Z4418⟩,⟨⟨(R Z349 u103 103),(R (R Z6856 u44 44) u108 108),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u93 Z1485 93),(R u102 Z2768 102),Z4773⟩,⟨⟨Z555,(R (R Z7645 u44 44) u108 108),Z555,Z555⟩,Z1712,Z3465,Z5137⟩,⟨Z988,Z2030,Z3852,(R (R (R Z5399 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z180,Z5738,Z180,Z180⟩,(R Z1224 u56 56),(R u109 Z2412 109),Z4510⟩,⟨⟨(R Z377 u16 16),(R (R Z7078 u16 16) u80 80),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u29 Z1510 29),(R (R (R Z2942 u122 122) u123 123) u125 125),(R (R Z4822 u56 56) u120 120)⟩,⟨(R (R Z694 u13 13) u16 16),(R Z1813 u103 103),Z3575,(R (R Z5189 u56 56) u120 120)⟩,⟨(R u93 Z1077 93),(R u109 Z2116 109),Z4002,Z5454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5538 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1143,(R (R Z2236 u108 108) u123 123),Z4184⟩,⟨⟨(R u102 Z283 102),(R (R Z5849 u56 56) u120 120),(R u102 Z283 102),(R u102 Z283 102)⟩,(R Z1328 u28 28),(R u113 Z2513 113),(R (R Z4677 u56 56) u120 120)⟩,⟨⟨(R Z455 u77 77),(R (R Z7402 u16 16) u80 80),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 Z1569 29),(R u128 Z3306 128),(R (R Z4894 u56 56) u120 120)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z1870 u108 108) u116 116),Z3706,Z5267⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5611,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1172,(R u45 Z2330 45),(R Z4310 u84 84)⟩,⟨⟨(R u39 Z315 39),(R (R Z6783 u16 16) u80 80),(R u39 Z315 39),(R u39 Z315 39)⟩,(R u92 Z1440 92),(R (R Z2626 u116 116) u123 123),(R (R Z4720 u56 56) u120 120)⟩,⟨⟨(R Z508 u76 76),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R Z508 u76 76),(R Z508 u76 76)⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z3433,Z5092⟩,⟨(R Z931 u84 84),(R u102 Z1973 102),Z3771,(R Z5321 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5694 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1200,(R u45 Z2383 45),Z4443⟩,⟨⟨Z353,(R (R Z6942 u16 16) u80 80),Z353,Z353⟩,(R u93 Z1493 93),(R u102 Z2780 102),Z4782⟩,⟨⟨(R Z559 u76 76),(R (R Z7734 u44 44) u108 108),(R Z559 u76 76),(R Z559 u76 76)⟩,(R u102 Z1750 102),Z3512,Z5147⟩,⟨(R u52 Z996 52),Z2048,Z3866,(R (R (R Z5413 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5748 u56 56) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1241,Z2435,Z4528⟩,⟨⟨Z382,(R (R Z7145 u44 44) u108 108),Z382,Z382⟩,(R u93 Z1532 93),(R (R u58 (R Z2972 u50 50) 58) u60 60),(R (R Z4834 u56 56) u120 120)⟩,⟨(R (R Z719 u77 77) u80 80),Z1818,Z3613,(R Z5197 u84 84)⟩,⟨Z1095,(R u58 Z2156 58),Z4027,(R (R Z5469 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5570,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1147,(R (R Z2240 u108 108) u123 123),Z4206⟩,⟨⟨Z287,Z5862,Z287,Z287⟩,(R u92 Z1345 92),(R u113 Z2517 113),Z4686⟩,⟨⟨(R u12 Z472 12),(R (R Z7411 u16 16) u80 80),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u93 Z1590 93),Z3326,(R Z5057 u84 84)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u102 Z1951 102),Z3733,Z5296⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5636,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1180,(R u45 Z2336 45),Z4346⟩,⟨⟨Z329,Z6794,Z329,Z329⟩,(R u92 (R (R Z1460 u76 76) u84 84) 92),(R u49 Z2682 49),Z4755⟩,⟨⟨(R u12 Z513 12),(R (R Z7464 u16 16) u80 80),(R u12 Z513 12),(R u12 Z513 12)⟩,(R u49 (R u1 Z1669 1) 49),Z3452,(R (R Z5111 u56 56) u120 120)⟩,⟨Z936,(R u39 Z1983 39),Z3813,(R (R (R Z5336 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5703 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1204,(R u45 (R u39 Z2393 39) 45),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨Z360,(R (R Z7053 u16 16) u80 80),Z360,Z360⟩,(R u29 Z1502 29),(R u39 Z2807 39),(R Z4792 u84 84)⟩,⟨⟨(R Z563 u76 76),(R (R Z7799 u44 44) u108 108),(R Z563 u76 76),(R Z563 u76 76)⟩,(R u102 Z1756 102),Z3542,Z5172⟩,⟨(R u52 Z1005 52),(R u102 Z2071 102),Z3878,(R (R Z5427 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5774,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1253 u84 84) u120 120),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z4539 u56 56) u120 120)⟩,⟨⟨Z391,(R (R Z7194 u16 16) u80 80),Z391,Z391⟩,(R u93 Z1536 93),Z3158,(R (R Z4845 u56 56) u120 120)⟩,⟨Z724,(R u52 Z1830 52),Z3617,Z5216⟩,⟨Z1108,(R (R Z2183 u108 108) u122 122),(R (R Z4035 u56 56) u120 120),(R (R Z5495 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5508,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1128,(R (R Z2188 u108 108) u122 122),Z4142⟩,⟨⟨Z247,Z5782,Z247,Z247⟩,(R u93 Z1292 93),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z4576 u56 56) u120 120)⟩,⟨⟨(R Z404 u80 80),(R (R Z7298 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u29 Z1556 29),(R (R Z3263 u123 123) u125 125),Z4857⟩,⟨(R Z750 u13 13),Z1845,Z3639,Z5234⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5582 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1155,(R u109 Z2314 109),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨(R u102 Z292 102),(R (R Z6733 u16 16) u80 80),(R u102 Z292 102),(R u102 Z292 102)⟩,(R Z1381 u28 28),(R u113 Z2554 113),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨Z495,(R (R Z7426 u16 16) u80 80),Z495,Z495⟩,(R u93 Z1595 93),Z3337,Z5063⟩,⟨Z894,(R u102 Z1964 102),Z3760,(R (R Z5308 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5648 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1193,(R u109 (R u102 Z2360 102) 109),Z4366⟩,⟨⟨Z343,(R (R Z6822 u44 44) u108 108),Z343,Z343⟩,(R u29 Z1477 29),Z2734,(R Z4768 u84 84)⟩,⟨⟨Z550,(R (R Z7505 u44 44) u108 108),Z550,Z550⟩,(R u113 (R u65 Z1701 65) 113),Z3462,Z5127⟩,⟨(R Z983 u84 84),(R u39 Z2001 39),Z3845,(R (R (R Z5369 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5732,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1213,(R u45 Z2398 45),Z4490⟩,⟨⟨Z372,(R (R Z7073 u16 16) u80 80),Z372,Z372⟩,(R u29 Z1507 29),(R (R Z2837 u103 103) u120 120),Z4802⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1801,Z3566,Z5181⟩,⟨(R u29 Z1051 29),(R Z2107 u57 57),Z3884,Z5447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5530,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1139,(R Z2211 u44 44),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R u102 Z277 102),Z5842,(R u102 Z277 102),(R u102 Z277 102)⟩,(R u58 Z1316 58),(R u113 Z2510 113),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨(R u65 Z441 65),(R (R Z7370 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u29 Z1566 29),(R u128 Z3300 128),Z4887⟩,⟨(R (R Z773 u77 77) u80 80),(R Z1866 u108 108),Z3688,Z5257⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5604 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1167,(R u109 Z2322 109),(R Z4290 u84 84)⟩,⟨⟨Z308,(R (R Z6779 u16 16) u80 80),Z308,Z308⟩,(R u92 Z1394 92),(R u113 Z2613 113),(R (R Z4716 u56 56) u120 120)⟩,⟨⟨Z505,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z505,Z505⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z3395,Z5072⟩,⟨Z926,(R u102 Z1969 102),Z3764,(R Z5314 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5667,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1197,(R u109 (R u102 Z2364 102) 109),Z4426⟩,⟨⟨(R Z350 u103 103),(R (R Z6934 u16 16) u80 80),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u93 Z1486 93),(R u102 Z2770 102),Z4774⟩,⟨⟨Z556,(R (R Z7653 u44 44) u108 108),Z556,Z556⟩,(R (R Z1735 u38 38) u50 50),Z3467,Z5141⟩,⟨Z990,(R u39 Z2035 39),Z3854,(R (R (R Z5404 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5739 u56 56) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1229,(R u109 Z2420 109),Z4511⟩,⟨⟨(R Z378 u16 16),(R (R Z7088 u44 44) u108 108),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u93 Z1528 93),(R u58 Z2965 58),Z4826⟩,⟨(R (R Z695 u13 13) u16 16),(R Z1814 u103 103),Z3589,Z5192⟩,⟨(R u93 Z1082 93),(R u109 Z2121 109),Z4022,(R (R Z5460 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5541,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1144,(R Z2237 u108 108),(R Z4190 u84 84)⟩,⟨⟨Z284,(R (R Z5853 u56 56) u120 120),Z284,Z284⟩,(R u92 Z1335 92),(R u113 Z2514 113),(R (R Z4678 u56 56) u120 120)⟩,⟨⟨Z459,(R (R Z7403 u16 16) u80 80),Z459,Z459⟩,(R u93 Z1580 93),(R u128 (R u124 Z3309 124) 128),(R (R Z4899 u56 56) u120 120)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 (R u39 Z1885 39) 45),Z3708,Z5272⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5612,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1175,(R u45 Z2332 45),Z4314⟩,⟨⟨(R u39 Z318 39),(R (R Z6784 u16 16) u80 80),(R u39 Z318 39),(R u39 Z318 39)⟩,(R u124 (R u92 Z1443 92) 124),(R (R (R u52 (R (R Z2649 u50 50) u51 51) 52) u56 56) u60 60),Z4730⟩,⟨⟨(R Z509 u76 76),(R (R Z7456 u16 16) u80 80),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u128 Z1641 128),Z3434,(R (R Z5098 u56 56) u120 120)⟩,⟨(R Z932 u84 84),(R u102 Z1974 102),Z3793,(R (R (R Z5323 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5697,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1201,(R u45 (R u39 Z2384 39) 45),Z4446⟩,⟨⟨Z356,(R (R Z6952 u44 44) u108 108),Z356,Z356⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z2782 u120 120),(R Z4785 u84 84)⟩,⟨⟨(R Z560 u76 76),(R (R Z7741 u44 44) u108 108),(R Z560 u76 76),(R Z560 u76 76)⟩,(R u102 Z1751 102),Z3528,(R (R Z5153 u56 56) u120 120)⟩,⟨(R u52 Z999 52),(R (R Z2056 u38 38) u56 56),Z3868,(R (R (R Z5414 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5749 u56 56) u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R (R Z1249 u84 84) u120 120),(R (R Z2457 u16 16) u44 44),Z4531⟩,⟨⟨Z383,(R (R Z7154 u44 44) u108 108),Z383,Z383⟩,(R u93 Z1533 93),(R u59 Z3018 59),Z4836⟩,⟨(R (R Z720 u77 77) u80 80),(R u52 Z1821 52),Z3614,(R Z5202 u84 84)⟩,⟨Z1098,(R Z2158 u44 44),Z4030,(R (R Z5490 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5571,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1148,(R u45 Z2297 45),Z4230⟩,⟨⟨(R u102 Z288 102),(R (R Z5864 u56 56) u120 120),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u92 Z1347 92),(R u113 Z2518 113),Z4690⟩,⟨⟨(R u12 Z475 12),(R (R Z7414 u16 16) u80 80),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u93 Z1591 93),Z3327,Z5059⟩,⟨(R u113 (R u65 Z872 65) 113),(R u102 Z1956 102),Z3735,Z5298⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5637,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1181,(R u45 Z2339 45),(R (R Z4353 u56 56) u120 120)⟩,⟨⟨Z331,(R (R Z6799 u44 44) u108 108),Z331,Z331⟩,(R u29 Z1468 29),(R u113 Z2708 113),Z4756⟩,⟨⟨(R u12 Z518 12),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u12 Z518 12),(R u12 Z518 12)⟩,(R u49 (R u1 Z1675 1) 49),Z3454,Z5113⟩,⟨Z941,(R u39 Z1984 39),Z3823,(R (R (R Z5348 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5704 u56 56) u120 120),Z141,Z141⟩,Z1206,(R u45 Z2394 45),(R (R Z4455 u56 56) u120 120)⟩,⟨⟨Z363,(R (R Z7061 u44 44) u108 108),Z363,Z363⟩,(R u29 Z1503 29),Z2828,(R (R (R Z4795 u56 56) u84 84) u120 120)⟩,⟨(R u12 Z567 12),Z1762,Z3543,(R (R Z5174 u56 56) u120 120)⟩,⟨(R u52 Z1008 52),Z2074,Z3879,Z5432⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5775 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1255 29),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨Z398,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z398,Z398⟩,Z1552,(R (R Z3182 u61 61) u64 64),Z4848⟩,⟨(R (R Z745 u13 13) u16 16),Z1831,Z3618,(R (R Z5218 u56 56) u120 120)⟩,⟨Z1111,(R Z2184 u108 108),(R (R Z4036 u56 56) u120 120),Z5498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5517 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1132,Z2189,Z4146⟩,⟨⟨Z261,(R (R Z5784 u56 56) u120 120),Z261,Z261⟩,(R u93 Z1293 93),(R u113 Z2506 113),Z4651⟩,⟨⟨(R Z405 u80 80),(R (R Z7299 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u29 Z1557 29),(R u128 (R u124 Z3291 124) 128),Z4863⟩,⟨Z767,Z1848,Z3656,(R (R Z5243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5583 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1158,(R u109 Z2315 109),Z4250⟩,⟨⟨(R u102 Z293 102),Z6735,(R u102 Z293 102),(R u102 Z293 102)⟩,(R u92 Z1388 92),(R u113 Z2555 113),Z4706⟩,⟨⟨Z502,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z502,Z502⟩,Z1606,Z3339,Z5066⟩,⟨(R Z906 u50 50),(R u102 Z1966 102),Z3761,(R (R Z5309 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5649 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1194,(R u109 Z2361 109),Z4398⟩,⟨⟨Z347,(R (R Z6841 u44 44) u108 108),Z347,Z347⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),Z2743,Z4770⟩,⟨⟨Z551,(R (R Z7547 u44 44) u108 108),Z551,Z551⟩,(R u113 (R u65 Z1704 65) 113),Z3463,(R (R Z5134 u56 56) u120 120)⟩,⟨(R Z985 u84 84),(R u39 Z2002 39),Z3847,(R Z5372 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5734 u56 56) u120 120),Z164,Z164⟩,Z1215,(R u109 Z2409 109),(R (R Z4498 u56 56) u120 120)⟩,⟨⟨(R Z374 u16 16),(R (R Z7074 u16 16) u80 80),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u29 Z1508 29),(R (R Z2838 u103 103) u120 120),(R (R Z4809 u56 56) u120 120)⟩,⟨Z671,Z1811,Z3572,(R (R Z5183 u56 56) u120 120)⟩,⟨(R u93 Z1070 93),(R u109 Z2110 109),Z3885,(R (R Z5450 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5531,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1140,Z2230,(R (R Z4175 u56 56) u120 120)⟩,⟨⟨Z281,(R (R Z5843 u56 56) u120 120),Z281,Z281⟩,(R u58 Z1317 58),(R u113 Z2511 113),Z4666⟩,⟨⟨(R u65 Z446 65),(R (R Z7398 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1567 29),(R u128 (R u124 Z3302 124) 128),Z4888⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z1868 u108 108) u116 116),Z3691,(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5606,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1169,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R (R Z4298 u56 56) u84 84) u120 120)⟩,⟨⟨(R u39 Z309 39),(R (R Z6780 u16 16) u80 80),(R u39 Z309 39),(R u39 Z309 39)⟩,Z1400,(R u113 Z2614 113),(R (R Z4718 u56 56) u120 120)⟩,⟨⟨(R Z506 u76 76),(R (R Z7449 u16 16) u80 80),(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R Z1630 u16 16) u64 64),Z3397,(R (R (R Z5084 u56 56) u84 84) u120 120)⟩,⟨Z927,(R u102 Z1971 102),Z3765,(R Z5316 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5668 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1198,(R u109 Z2365 109),Z4441⟩,⟨⟨(R Z351 u103 103),(R (R Z6937 u16 16) u80 80),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u93 Z1489 93),(R u102 Z2777 102),Z4777⟩,⟨⟨Z557,(R (R Z7660 u44 44) u108 108),Z557,Z557⟩,(R Z1736 u50 50),Z3489,(R (R Z5144 u56 56) u120 120)⟩,⟨Z992,(R u39 Z2037 39),Z3855,(R Z5407 u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5741,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1230,(R u109 Z2421 109),Z4526⟩,⟨⟨(R Z379 u16 16),Z7095,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u93 Z1529 93),(R (R u58 (R (R Z2967 u50 50) u57 57) 58) u60 60),Z4827⟩,⟨Z714,Z1815,Z3591,(R Z5194 u84 84)⟩,⟨(R u93 Z1083 93),(R u109 Z2122 109),Z4023,Z5462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5547 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1145,(R (R Z2238 u108 108) u123 123),Z4194⟩,⟨⟨Z285,(R (R Z5858 u56 56) u120 120),Z285,Z285⟩,(R u92 Z1336 92),(R u113 Z2515 113),(R (R Z4679 u56 56) u120 120)⟩,⟨⟨(R u12 Z470 12),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u12 Z470 12),(R u12 Z470 12)⟩,(R u93 Z1581 93),(R u128 (R Z3314 u120 120) 128),(R (R Z4900 u56 56) u120 120)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u109 (R u102 Z1905 102) 109),Z3716,(R (R Z5273 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5613 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1178,(R u45 Z2333 45),Z4322⟩,⟨⟨(R u39 Z320 39),(R (R Z6785 u16 16) u80 80),(R u39 Z320 39),(R u39 Z320 39)⟩,(R u124 (R u92 Z1446 92) 124),(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u56 56),Z4751⟩,⟨⟨(R Z511 u76 76),(R (R Z7457 u16 16) u80 80),(R Z511 u76 76),(R Z511 u76 76)⟩,(R u92 Z1643 92),Z3437,Z5100⟩,⟨(R Z933 u84 84),(R u102 Z1975 102),Z3794,(R Z5325 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5698 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1202,(R u45 Z2385 45),Z4450⟩,⟨⟨Z357,(R (R Z6975 u44 44) u108 108),Z357,Z357⟩,Z1500,Z2787,(R Z4786 u84 84)⟩,⟨⟨(R Z561 u76 76),(R (R Z7769 u44 44) u108 108),(R Z561 u76 76),(R Z561 u76 76)⟩,Z1753,Z3536,Z5155⟩,⟨Z1001,(R u102 Z2067 102),Z3874,(R Z5417 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5752,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R Z1251 u120 120),(R (R (R Z2458 u16 16) u44 44) u64 64),Z4534⟩,⟨⟨Z385,(R (R Z7188 u16 16) u80 80),Z385,Z385⟩,(R u93 Z1534 93),(R (R u59 (R (R Z3020 u51 51) u57 57) 59) u60 60),Z4837⟩,⟨(R (R Z721 u77 77) u80 80),(R u52 Z1824 52),Z3615,(R (R (R Z5204 u56 56) u84 84) u120 120)⟩,⟨Z1101,Z2171,(R (R Z4033 u56 56) u120 120),Z5492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5573 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1149,(R u45 Z2299 45),Z4234⟩,⟨⟨(R u102 Z289 102),(R (R Z5865 u56 56) u120 120),(R u102 Z289 102),(R u102 Z289 102)⟩,(R Z1358 u122 122),(R u113 Z2519 113),(R (R Z4693 u56 56) u120 120)⟩,⟨⟨Z478,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z478,Z478⟩,(R u93 Z1592 93),Z3331,Z5060⟩,⟨(R u113 (R u65 Z875 65) 113),(R u102 Z1957 102),Z3756,(R (R Z5299 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5638,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1187,(R u109 Z2356 109),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨Z332,Z6806,Z332,Z332⟩,(R u29 Z1469 29),(R u113 Z2719 113),Z4757⟩,⟨⟨(R u12 Z519 12),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u12 Z519 12),(R u12 Z519 12)⟩,(R u49 (R u1 Z1678 1) 49),Z3456,Z5114⟩,⟨(R Z959 u51 51),(R u39 Z1987 39),Z3830,(R Z5350 u84 84)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5707,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1207,(R u45 Z2395 45),(R (R Z4456 u56 56) u120 120)⟩,⟨⟨Z365,(R (R Z7068 u16 16) u80 80),Z365,Z365⟩,(R u29 Z1504 29),Z2831,(R Z4797 u84 84)⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u39 Z1770 39),Z3545,Z5176⟩,⟨(R Z1010 u28 28),(R (R Z2081 u103 103) u120 120),Z3880,(R (R Z5439 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5777,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1281 93),(R u128 Z2469 128),Z4551⟩,⟨⟨(R Z401 u80 80),(R (R Z7231 u44 44) u108 108),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1553,(R (R Z3209 u122 122) u125 125),Z4849⟩,⟨(R (R Z746 u13 13) u16 16),(R u52 Z1834 52),Z3619,Z5220⟩,⟨Z1114,(R (R Z2185 u108 108) u122 122),Z4046,(R (R Z5499 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19424 ok19424)
