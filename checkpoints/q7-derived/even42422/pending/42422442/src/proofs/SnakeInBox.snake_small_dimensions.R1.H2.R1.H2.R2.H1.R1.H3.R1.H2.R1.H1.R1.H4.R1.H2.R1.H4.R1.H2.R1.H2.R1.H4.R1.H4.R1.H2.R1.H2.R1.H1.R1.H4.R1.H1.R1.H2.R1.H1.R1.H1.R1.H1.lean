import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s18534 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 1071941932593037320) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 103915728511141) (lf 108861181181966) (lf 103915728511141) (lf 103915728511141)) (lf 1712209) (lf 3375405)) (node (node (lf 95117487743115) (lf 1044920335768289302) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025196665124454420) (lf 129753513033766) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6510321749) (lf 3473789)) (node (node (lf 117108257235077) (lf 1130531062973005892) (lf 117108257235077) (lf 117108257235077)) (lf 516123) (lf 16577798375) (lf 100066027552796)) (node (node (lf 4362280977) (lf 8560081958509419560968) (lf 4362280977) (lf 4362280977)) (lf 106115490054320) (lf 113039213249465437307715638) (lf 138550008840236))) (node (node (node (lf 10000375941) (lf 1044920335097200652) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 8707601875600417259542) (lf 61026049777679) (lf 61026049777679)) (lf 16309199059) (lf 3408193)) (node (node (lf 783705509597364358) (lf 828753601303609382) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002839869819446395028) (lf 129754184122416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510338135) (lf 85771570872336)) (node (node (lf 118207768879239) (lf 13959913552) (lf 118207768879239) (lf 118207768879239)) (lf 2056363) (lf 7449976939) (lf 117658213859356)) (node (node (lf 100067236438150) (lf 8707502790911056789516) (lf 100067236438150) (lf 100067236438150)) (lf 126458200129735) (lf 16510779624) (lf 9298113875234985246772))) (node (node (node (lf 13355835527) (lf 891797947900542990) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 96768029491236) (lf 35737416622125) (lf 35737416622125)) (lf 9003002017000365523092) (lf 3457359)) (node (node (lf 114908697059465) (lf 91269868027942) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968418967) (lf 134152767569976) (lf 135801968418967) (lf 135801968418967)) (lf 123709958095056) (lf 98965710602256)) (node (node (lf 1677893641) (lf 1130533264412213352) (lf 1677893641) (lf 1677893641)) (lf 16980123837) (lf 8523735087) (lf 138550545711156)) (node (node (lf 3288637449) (lf 107761535320076) (lf 3288637449) (lf 3288637449)) (lf 114912455614661) (lf 1139548161054703836) (lf 116561118134336))) (node (node (node (lf 110511187435657) (lf 792718756500865044) (lf 110511187435657) (lf 110511187435657)) (node (lf 105564995960976) (lf 11006902308) (lf 105564995960976) (lf 105564995960976)) (lf 1827037) (lf 3490145)) (node (node (lf 1220629) (lf 891813891691561016) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 114362497499206) (lf 4362543157) (lf 4362543157)) (lf 15906709733) (lf 123155503644696)) (node (node (lf 1286173) (lf 81372987424776) (lf 1286173) (lf 1286173)) (lf 17114341567) (lf 16980549875) (lf 1638472)) (node (node (lf 15771984011) (lf 6493992582353198022670) (lf 15771984011) (lf 15771984011)) (lf 15705137290) (lf 70927023841377) (lf 698134917183275016)))) (node (node (node (node (lf 1138823) (lf 1130481581190922252) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 1071934785230585870) (lf 130304007577741) (lf 130304007577741)) (lf 6510223377) (lf 3522861)) (node (node (lf 95118293082253) (lf 747687708499165220) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702322573477) (lf 8707908129171172032550) (lf 134702322573477) (lf 134702322573477)) (lf 761941) (lf 3383707)) (node (node (lf 117110136283269) (lf 936857584546742342) (lf 117110136283269) (lf 117110136283269)) (lf 1548467) (lf 16040911047) (lf 139648446742556)) (node (node (lf 1351717) (lf 107761266884616) (lf 1351717) (lf 1351717)) (lf 117111478853765) (lf 17114783975) (lf 100067235512366))) (node (node (node (lf 13221666949) (lf 1071941932861472780) (lf 13221666949) (lf 13221666949)) (node (lf 97318524477583) (lf 107762206408726) (lf 97318524477583) (lf 97318524477583)) (lf 1744981) (lf 3178821)) (node (node (lf 1187857) (lf 891803996086911014) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 11812208688) (lf 65424767508519) (lf 65424767508519)) (lf 8523604055) (lf 105562780467216)) (node (node (lf 963853893275631750) (lf 15570526312) (lf 963853893275631750) (lf 963853893275631750)) (lf 4362575917) (lf 16040943819) (lf 105564659515436)) (node (node (lf 1035927981531652230) (lf 82472767504396) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 126458200121478) (lf 16376463544) (lf 139650057355316))) (node (node (node (lf 7305658333200028598407) (lf 16845488142) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416622097) (lf 8707691955289546227748) (lf 35737416622097) (lf 35737416622097)) (lf 65426780905495) (lf 3359063)) (node (node (lf 114910844559501) (lf 891809493645049904) (lf 114910844559501) (lf 114910844559501)) (node (lf 9076653869361651925158) (lf 1044936277210497080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892581) (lf 116557896908816)) (node (node (lf 101715094462613) (lf 134150821511284) (lf 101715094462613) (lf 101715094462613)) (lf 12684992669) (lf 1144045712696983726) (lf 116560447045686)) (node (node (lf 7046733833) (lf 114358605185036) (lf 7046733833) (lf 7046733833)) (lf 114912455614601) (lf 9335178535360133824700) (lf 139650862661696))) (node (node (node (lf 900803498022609030) (lf 16845537300) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12282405043) (lf 8560081975002093977638) (lf 12282405043) (lf 12282405043)) (lf 1810587) (lf 3178857)) (node (node (lf 46732801155093) (lf 16845832248) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 134153707094086) (lf 106115288719541) (lf 106115288719541)) (lf 16443613413) (lf 7084360455804573614104)) (node (node (lf 121506572181645) (lf 6125057697579801018376) (lf 121506572181645) (lf 121506572181645)) (lf 1581121) (lf 16980549861) (lf 138552827412566)) (node (node (lf 26941055082509) (lf 6494001589552452780046) (lf 26941055082509) (lf 26941055082509)) (lf 7315431437) (lf 1729453183866765376) (lf 1130494775062216712)))) (node (node (node (node (lf 1089541) (lf 792718755963994124) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 90169885884436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 123709085524113) (lf 3473717)) (node (node (lf 774704907479523466) (lf 891802896575283236) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 101716973625493) (lf 8707691961886615994416) (lf 101716973625493) (lf 101716973625493)) (lf 8389369885) (lf 3539327)) (node (node (lf 7822230218758660702340) (lf 1130531063107223622) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1564851) (lf 15503777959) (lf 98966515908636)) (node (node (lf 125356406571173) (lf 127552476479496) (lf 125356406571173) (lf 125356406571173)) (lf 1026937276696404100) (lf 16577781943) (lf 116559910174766))) (node (node (node (lf 4764803079) (lf 747682759824424974) (lf 4764803079) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 10067378198) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12544308438262509879316) (lf 3211591)) (node (node (lf 3288473615) (lf 16845684774) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 8781532985775163473976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 17114587351) (lf 138548129792016)) (node (node (lf 963870385950048390) (lf 16846258284) (lf 963870385950048390) (lf 963870385950048390)) (lf 4094074909) (lf 139104127639725) (lf 109962840309806)) (node (node (lf 7046750245) (lf 90169349013516) (lf 7046750245) (lf 7046750245)) (lf 40136939708425) (lf 2089211) (lf 109963377180726))) (node (node (node (lf 4899151881) (lf 1071941932995690510) (lf 4899151881) (lf 4899151881)) (node (lf 4362477585) (lf 8781532974780047196196) (lf 4362477585) (lf 4362477585)) (lf 1108007568553951430) (lf 3440987)) (node (node (lf 7674638247921714299016) (lf 16845766704) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9076653868811560468630) (lf 9076689904751377694788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990887) (lf 139647641436176)) (node (node (lf 84122707067016) (lf 8781280757807751200776) (lf 84122707067016) (lf 84122707067016)) (lf 4362592311) (lf 7986913395) (lf 139650191573046)) (node (node (lf 7046897673) (lf 8707908114877520871436) (lf 7046897673) (lf 7046897673)) (lf 128106595131529) (lf 115457138711704186634616894) (lf 139651399532616))) (node (node (node (lf 13624254603) (lf 747682760361295894) (lf 13624254603) (lf 13624254603)) (node (lf 1089971177462849682) (lf 8707691956389057855526) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1826971) (lf 3309943)) (node (node (lf 99516071190675) (lf 1130534360702631992) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526455) (lf 129756331606096) (lf 12953526455) (lf 12953526455)) (lf 16443547813) (lf 105563317338136)) (node (node (lf 990895282651873420) (lf 8560027915313891016712) (lf 990895282651873420) (lf 990895282651873420)) (lf 8657575985) (lf 16443547829) (lf 139654889193596)) (node (node (lf 90673421238059478307651620) (lf 9002758783581515202574) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1495254456089575436) (lf 3449251) (lf 882790748243132424)))) (node (node (node (node (lf 9463472261) (lf 1130512367516958732) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 8781532965983954173972) (lf 1433647) (lf 1433647)) (lf 123159329702032) (lf 3359035)) (node (node (lf 96216999387275) (lf 1071946881670430756) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322458773) (lf 108863462883376) (lf 134702322458773) (lf 134702322458773)) (lf 16980353237) (lf 83572547584016)) (node (node (lf 47832447000599) (lf 1130537660177088582) (lf 47832447000599) (lf 47832447000599)) (lf 1466539) (lf 15638257865) (lf 105563585773596)) (node (node (lf 3691372583) (lf 9127854088) (lf 3691372583) (lf 3691372583)) (lf 12027736550504451858438) (lf 16577896681) (lf 7822284277342989189172))) (node (node (node (lf 11208302727) (lf 828747553117241358) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 8560036937906308562980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1098999269653364932) (lf 3440973)) (node (node (lf 79724190736521) (lf 1130534359494672422) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505339063) (lf 114361557975096) (lf 135802505339063) (lf 135802505339063)) (lf 12987084341976450695248) (lf 94567664025616)) (node (node (lf 31337759301653) (lf 16846323828) (lf 31337759301653) (lf 31337759301653)) (lf 8389107741) (lf 130307833233580) (lf 139649654702126)) (node (node (lf 3825524745) (lf 96766418878476) (lf 3825524745) (lf 3825524745)) (lf 57729796874309) (lf 70926889558125) (lf 9371909859828724056118))) (node (node (node (lf 110511187370119) (lf 1130538755930636302) (lf 110511187370119) (lf 110511187370119)) (node (lf 106114751766673) (lf 127554355527716) (lf 106114751766673) (lf 106114751766673)) (lf 1108007568553853078) (lf 3318163)) (node (node (lf 10134659219) (lf 1130534360165761072) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 130855037943876) (lf 31339772813337) (lf 31339772813337)) (lf 7047258181) (lf 7084252369413516525592)) (node (node (lf 237595) (lf 6789041405042750504968) (lf 237595) (lf 237595)) (lf 8523341879) (lf 16577880243) (lf 123158187999296)) (node (node (lf 11611234443) (lf 82472901722126) (lf 11611234443) (lf 11611234443)) (lf 1044945627757707400) (lf 1148555360443678910) (lf 139652339056726))) (node (node (node (lf 1946296333) (lf 891797948437413910) (lf 1946296333) (lf 1946296333)) (node (lf 64324987297813) (lf 108862791794726) (lf 64324987297813) (lf 64324987297813)) (lf 2056395) (lf 3375485)) (node (node (lf 86321931657349) (lf 1130517868833275972) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416622745) (lf 130857722298476) (lf 12416622745) (lf 12416622745)) (lf 7047274567) (lf 123155503644696)) (node (node (lf 6509797401) (lf 91268592222216) (lf 6509797401) (lf 6509797401)) (lf 869299194305118384) (lf 9298262528114529304756) (lf 105564659515436)) (node (node (lf 97318390292645) (lf 792711608333107214) (lf 97318390292645) (lf 97318390292645)) (lf 7449747471) (lf 3391773) (lf 10402988040))))) (node (node (node (node (node (lf 1106053) (lf 1130534357481406472) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 130851414065166) (lf 97318390243469) (lf 97318390243469)) (lf 663625) (lf 3440941)) (node (node (lf 95118293049483) (lf 1071941933532561430) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740197) (lf 130853024677926) (lf 101716973740197) (lf 101716973740197)) (lf 794717) (lf 3506557)) (node (node (lf 117110136316053) (lf 1130533261996294212) (lf 117110136316053) (lf 117110136316053)) (lf 417835) (lf 15638257863) (lf 105563585773596)) (node (node (lf 6509764625) (lf 101164197019656) (lf 6509764625) (lf 6509764625)) (lf 1613893) (lf 17114783987) (lf 139649520484396))) (node (node (node (lf 11074117765) (lf 1130531059214909452) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169894) (lf 96767089967126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14295916691) (lf 3506497)) (node (node (lf 95667176464522) (lf 1130504672680280102) (lf 95667176464522) (lf 95667176464522)) (node (lf 9002857884217955877012) (lf 130853695766576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 794719) (lf 94567664025616)) (node (node (lf 118209782161559) (lf 16846028880) (lf 118209782161559) (lf 118209782161559)) (lf 2056347) (lf 16040960235) (lf 138548935098396)) (node (node (lf 126456052433063) (lf 8781289767206029213708) (lf 126456052433063) (lf 126456052433063)) (lf 117661167575174) (lf 16510779576) (lf 117659824472116))) (node (node (node (lf 11208417415) (lf 1130512367651176462) (lf 11208417415) (lf 11208417415)) (node (lf 26941189365777) (lf 8560081973902582349860) (lf 26941189365777) (lf 26941189365777)) (lf 1098999269653250196) (lf 3375445)) (node (node (lf 114910844559503) (lf 828759098861748272) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015642742935) (lf 12349079608) (lf 105015642742935) (lf 105015642742935)) (lf 15101313232) (lf 9371765723749927010320)) (node (node (lf 3825410069) (lf 1071984265065775208) (lf 3825410069) (lf 3825410069)) (lf 12685058221) (lf 140203773485231) (lf 139650057355316)) (node (node (lf 7046832165) (lf 108861046964236) (lf 7046832165) (lf 7046832165)) (lf 128106595147973) (lf 1139548161054703804) (lf 117660629778496))) (node (node (node (lf 684626317392527492) (lf 1130512368053829652) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 105564995944592) (lf 8707908128071660404772) (lf 105564995944592) (lf 105564995944592)) (lf 1810643) (lf 3514795)) (node (node (lf 29139004465171) (lf 1130512370469748792) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542169) (lf 127556637229126) (lf 35737953542169) (lf 35737953542169)) (lf 16443580645) (lf 1245208)) (node (node (lf 1946329101) (lf 6789077433839769534472) (lf 1946329101) (lf 1946329101)) (lf 12819292335) (lf 16443662549) (lf 1736788)) (node (node (lf 1053937981860438154) (lf 6789140487533087719438) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 7315529797) (lf 70927023841345) (lf 1130480481410842632)))) (node (node (node (node (lf 1204359) (lf 738675560435449868) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 6789077440436839301140) (lf 130303739076749) (lf 130303739076749)) (lf 6510223433) (lf 3457327)) (node (node (lf 95118293049477) (lf 792723704772952100) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573461) (lf 1071947979370119206) (lf 134702322573461) (lf 134702322573461)) (lf 8389369941) (lf 3408255)) (node (node (lf 6641530511650192507012) (lf 13288824902) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1548459) (lf 16040911015) (lf 94568469331996)) (node (node (lf 3557138469) (lf 108860778528776) (lf 3557138469) (lf 3557138469)) (lf 125358554284229) (lf 17114783959) (lf 105564793733166))) (node (node (node (lf 13221798021) (lf 698140415144149006) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221927) (lf 114359276273686) (lf 131403519221927) (lf 131403519221927)) (lf 64327135043605) (lf 3195205)) (node (node (lf 9346855575561) (lf 1130512369261789222) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 1062946277673500720) (lf 65424767508503) (lf 65424767508503)) (lf 1040479) (lf 116557896908816)) (node (node (lf 963870386017198226) (lf 16846225512) (lf 963870386017198226) (lf 963870386017198226)) (lf 4362575901) (lf 9224444023324234301610) (lf 1409068)) (node (node (lf 3288653861) (lf 6493992581253686394892) (lf 3288653861) (lf 3288653861)) (lf 1646665) (lf 1024123) (lf 7379562420672666271798))) (node (node (node (lf 1122313) (lf 1044920335231418382) (lf 1122313) (lf 1122313)) (node (lf 4362477613) (lf 8781478931584518651940) (lf 4362477613) (lf 4362477613)) (lf 12618104422856248672326) (lf 3424599)) (node (node (lf 114910844559497) (lf 1130512369932877872) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076653869361651925142) (lf 1062950675720011832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925349) (lf 9371900831738748370960)) (node (node (lf 101715094462601) (lf 76974940848136) (lf 101715094462601) (lf 101715094462601)) (lf 16980091053) (lf 131407344877742) (lf 117659958689846)) (node (node (lf 3825606665) (lf 129751768203276) (lf 3825606665) (lf 3825606665)) (lf 128106595147913) (lf 2089087) (lf 116561655005256))) (node (node (node (lf 900803498022609028) (lf 1044920335634071572) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12148170899) (lf 792724802472640550) (lf 12148170899) (lf 12148170899)) (lf 1827027) (lf 3211625)) (node (node (lf 29139004465157) (lf 1044936279022436408) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107974297) (lf 13288603718) (lf 101717107974297) (lf 101717107974297)) (lf 15906676933) (lf 98966247473176)) (node (node (lf 846763051944411276) (lf 6493992579054663139336) (lf 846763051944411276) (lf 846763051944411276)) (lf 4362543153) (lf 16980549845) (lf 1835104)) (node (node (lf 59926672416805) (lf 6789149494732342476814) (lf 59926672416805) (lf 59926672416805)) (lf 1495254456089575492) (lf 3187075) (lf 792718755695558664)))) (node (node (node (node (lf 872488965) (lf 1130500272888872972) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486540) (lf 91269397528596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15034097864) (lf 3522869)) (node (node (lf 774704907278172292) (lf 1130512369127571492) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025317) (lf 7305793455477668479024) (lf 134702591025317) (lf 134702591025317)) (lf 15101305045) (lf 3211649)) (node (node (lf 7822230220957683957892) (lf 1130533262130511942) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1564843) (lf 9076870068535266164902) (lf 9297969746852769595420)) (node (node (lf 125355869642884) (lf 129751499767816) (lf 125355869642884) (lf 125355869642884)) (lf 125358554259588) (lf 16577650871) (lf 117659421818926))) (node (node (node (lf 4764917767) (lf 1130494775464869902) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651750) (lf 6494001601647080685604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 134704470319301) (lf 3293511)) (node (node (lf 1140957193) (lf 1044926383417786406) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 882806690624864312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 139653010940118) (lf 139647641436176)) (node (node (lf 1253401) (lf 15973179502) (lf 1253401) (lf 1253401)) (lf 8389107765) (lf 139104127590573) (lf 116559910174766)) (node (node (lf 3825606695) (lf 8707601870102859120652) (lf 3825606695) (lf 3825606695)) (lf 57729796874311) (lf 2056435) (lf 9371846809433940754486))) (node (node (node (lf 79791760533807327459983364) (lf 1130534357884059662) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 106114751783085) (lf 108862657576996) (lf 106114751783085) (lf 106114751783085)) (lf 999917328870719638) (lf 3473755)) (node (node (lf 936845489248256140) (lf 1044931880975925296) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1515577) (lf 114362363281476) (lf 1515577) (lf 1515577)) (lf 1990891) (lf 9372080975723843518480)) (node (node (lf 101165338640532) (lf 6051171642093026263048) (lf 101165338640532) (lf 101165338640532)) (lf 4362592303) (lf 16577896691) (lf 109964048269376)) (node (node (lf 3154485291) (lf 8781713105571002810380) (lf 3154485291) (lf 3154485291)) (lf 128107132035209) (lf 115457138711704186097745982) (lf 117661971955796))) (node (node (node (lf 11476787339) (lf 792718756635082774) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 8781478932684030279718) (lf 1482805) (lf 1482805)) (lf 1728715) (lf 3449251)) (node (node (lf 117108257235091) (lf 1107986673805738040) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639129) (lf 13959692368) (lf 12416639129) (lf 12416639129)) (lf 15369543845) (lf 109961363914776)) (node (node (lf 8117414155484147122316) (lf 8707601867903835865096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 96718788228421268288241712) (lf 16443416757) (lf 7084333445201925619756)) (node (node (lf 90673421238059478307651596) (lf 747675612059320334) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1495254456089477132) (lf 3514795) (lf 1130511267736879112)))) (node (node (node (node (lf 10000343173) (lf 936833944040112140) (lf 10000343173) (lf 10000343173)) (node (lf 26941189316623) (lf 108861583835156) (lf 26941189316623) (lf 26941189316623)) (lf 1728595) (lf 3440955)) (node (node (lf 96216999387271) (lf 90170356400164) (lf 96216999387271) (lf 96216999387271)) (node (lf 6936804533563976614036) (lf 8707755012281399296048) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14832803997) (lf 85771570872336)) (node (node (lf 100615582834835) (lf 1107994370387132486) (lf 100615582834835) (lf 100615582834835)) (lf 1466523) (lf 15638241481) (lf 109961632350236)) (node (node (lf 3691307015) (lf 8707908112678497615880) (lf 3691307015) (lf 3691307015)) (lf 118210990497927) (lf 16577896633) (lf 105565196386356))) (node (node (node (lf 13355786375) (lf 1130504671069667342) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 8707610890496253411364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 990909030104334484) (lf 3457357)) (node (node (lf 97316511015053) (lf 1130537658029604902) (lf 97316511015053) (lf 97316511015053)) (node (lf 101717107859607) (lf 127555697705016) (lf 101717107859607) (lf 101717107859607)) (lf 123709958095056) (lf 7084333429808762830864)) (node (node (lf 1677910025) (lf 16846340214) (lf 1677910025) (lf 1677910025)) (lf 12953559221) (lf 138554371817644) (lf 105565196386356)) (node (node (lf 7046897703) (lf 101164465455116) (lf 7046897703) (lf 7046897703)) (lf 44535120437257) (lf 114852675792889672658288700) (lf 139650191573046))) (node (node (node (lf 84122371432581) (lf 85221681659918) (lf 84122371432581) (lf 84122371432581)) (node (lf 105564995961004) (lf 129753378816036) (lf 105564995961004) (lf 105564995961004)) (lf 9076798001593970114710) (lf 3375457)) (node (node (lf 12013707411) (lf 1107982275759226928) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 134153572876356) (lf 4362543159) (lf 4362543159)) (lf 7315693637) (lf 95667712540696)) (node (node (lf 1286299) (lf 8707502788712033533960) (lf 1286299) (lf 1286299)) (lf 8523341871) (lf 9224480056519836713138) (lf 1572928)) (node (node (lf 15772000427) (lf 8707538820807587446798) (lf 15772000427) (lf 15772000427)) (lf 1044949476249747592) (lf 1148555360443547838) (lf 138553498501216))) (node (node (node (lf 3020038157) (lf 1130512368188047382) (lf 3020038157) (lf 3020038157)) (node (lf 93089501971846011145191444) (lf 8781541983078813581350) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1663131) (lf 3391869)) (node (node (lf 99516339658901) (lf 13154607172) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 134156257230956) (lf 12953526425) (lf 12953526425)) (lf 7986864231) (lf 138548666662936)) (node (node (lf 4362313745) (lf 8560036922513145774088) (lf 4362313745) (lf 4362313745)) (lf 106115624304824) (lf 2023543) (lf 109962706092076)) (node (node (lf 97318390292621) (lf 101164599672846) (lf 97318390292621) (lf 97318390292621)) (lf 7449665551) (lf 3473693) (lf 16845438984))))) (node (node (node (node (node (lf 1138821) (lf 1130537656016338952) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 135249460641806) (lf 130304007577765) (lf 130304007577765)) (lf 794705) (lf 3457325)) (node (node (lf 86321394720901) (lf 1130534358420930582) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716973740181) (lf 134151559610406) (lf 101716973740181) (lf 101716973740181)) (lf 8389402717) (lf 3539325)) (node (node (lf 117108525670533) (lf 1071964473856475204) (lf 117108525670533) (lf 117108525670533)) (lf 94905178124558540946620442) (lf 15638257831) (lf 123155772080156)) (node (node (lf 6510092313) (lf 8560117987306438590472) (lf 6510092313) (lf 6510092313)) (lf 5704851525) (lf 16577880279) (lf 98967723868206))) (node (node (node (lf 13221601413) (lf 1130533258238197772) (lf 13221601413) (lf 13221601413)) (node (lf 97318524510375) (lf 101165136543766) (lf 97318524510375) (lf 97318524510375)) (lf 14430134419) (lf 3522881)) (node (node (lf 95667176464518) (lf 882796796832153638) (lf 95667176464518) (lf 95667176464518)) (node (lf 9002857885867424645268) (lf 134152230699056) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8523620447) (lf 95667175669776)) (node (node (lf 118209782145159) (lf 1044949473161969744) (lf 118209782145159) (lf 118209782145159)) (lf 9224227824150015983770) (lf 15906726091) (lf 139648446742556)) (node (node (lf 126455515504774) (lf 5534689831825006821388) (lf 126455515504774) (lf 126455515504774)) (lf 126457260597382) (lf 135256306679992) (lf 123157382692916))) (node (node (node (lf 13355901063) (lf 936833944174329870) (lf 13355901063) (lf 13355901063)) (node (lf 4362477615) (lf 101166076067876) (lf 4362477615) (lf 4362477615)) (lf 1761367) (lf 3424597)) (node (node (lf 97316510998665) (lf 1130504673351368752) (lf 97316510998665) (lf 97316510998665)) (node (lf 135801968320663) (lf 8707908139066776682552) (lf 135801968320663) (lf 135801968320663)) (lf 15101296848) (lf 8265006115321614434320)) (node (node (lf 3825410057) (lf 1130534364192292972) (lf 3825410057) (lf 3825410057)) (lf 12685058205) (lf 140203773452463) (lf 105565330604086)) (node (node (lf 3825508361) (lf 8707754992490189996044) (lf 3825508361) (lf 3825508361)) (lf 110514274869385) (lf 1139548161054572732) (lf 123158187999296))) (node (node (node (lf 900799099506311300) (lf 936833944576983060) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 6789194543922755797030) (lf 1466419) (lf 1466419)) (lf 1810635) (lf 3162467)) (node (node (lf 29139004497941) (lf 936849887965347896) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 129755660517446) (lf 3825639449) (lf 3825639449)) (lf 15638241477) (lf 139648178307096)) (node (node (lf 85837127663780156267462668) (lf 82472499068936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 17114325175) (lf 16443662517) (lf 139652204838996)) (node (node (lf 1417261) (lf 90169483231246) (lf 1417261) (lf 1417261)) (lf 5436383245) (lf 70927023611969) (lf 1130481580922486792)))) (node (node (node (node (lf 1204363) (lf 747682759690207244) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 82473304375316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6510223377) (lf 3391797)) (node (node (lf 702640716170477700) (lf 828752501791981604) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916265447589) (lf 101166881374256) (lf 103916265447589) (lf 103916265447589)) (lf 1024093) (lf 3441023)) (node (node (lf 7822122132367603810436) (lf 16845946950) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1548443) (lf 16577781959) (lf 95667980976156)) (node (node (lf 125906229502117) (lf 114358336749576) (lf 125906229502117) (lf 125906229502117)) (lf 116561655931012) (lf 17114783927) (lf 109962840309806))) (node (node (node (lf 1105927) (lf 1130485979371716622) (lf 1105927) (lf 1105927)) (node (lf 131403519221903) (lf 130851950936086) (lf 131403519221903) (lf 131403519221903)) (lf 12544308438262509879364) (lf 3293509)) (node (node (lf 1140973581) (lf 936839992360697894) (lf 1140973581) (lf 1140973581)) (node (lf 30239992635415) (lf 1071953476928258096) (lf 30239992635415) (lf 30239992635415)) (lf 15101321431) (lf 123154966773776)) (node (node (lf 7896026202252887867526) (lf 15838576667) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8389140541) (lf 1941613) (lf 100067235512366)) (node (node (lf 3825524773) (lf 6789140486433576091660) (lf 3825524773) (lf 3825524773)) (lf 44535120453701) (lf 1040507) (lf 7822284278442500816950))) (node (node (node (lf 1677860873) (lf 1130531059349127182) (lf 1677860873) (lf 1677860873)) (node (lf 3288702993) (lf 7305793448880598712356) (lf 3288702993) (lf 3288702993)) (lf 12618104422856248672278) (lf 3359067)) (node (node (lf 792713258540826760) (lf 936845489918836784) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9076626847213796245654) (lf 108864805060676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1990885) (lf 117657408552976)) (node (node (lf 101715094446217) (lf 8559919828922833928200) (lf 101715094446217) (lf 101715094446217)) (lf 16980091037) (lf 139654017663150) (lf 1490998)) (node (node (lf 7046897713) (lf 135249326424076) (lf 7046897713) (lf 7046897713)) (lf 128107132035269) (lf 70927023792239) (lf 117661166649416))) (node (node (node (lf 9597722763) (lf 1130531059751780372) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 101166210285606) (lf 12282388627) (lf 12282388627)) (lf 1827019) (lf 3309929)) (node (node (lf 46732801187861) (lf 1130531062167699512) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 9076870049835984470086) (lf 12416639157) (lf 12416639157)) (lf 15906676901) (lf 100065759117336)) (node (node (lf 990878240020267148) (lf 6789140484234552836104) (lf 990878240020267148) (lf 990878240020267148)) (lf 70922862534705) (lf 16980549813) (lf 2064508)) (node (node (lf 59926672416781) (lf 91268994875406) (lf 59926672416781) (lf 59926672416781)) (lf 1495245659191148556) (lf 3195139) (lf 1130500272620437512)))) (node (node (node (node (lf 4630585349) (lf 882790748511567884) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 101165002326036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14027391120) (lf 3359031)) (node (node (lf 774704907479523460) (lf 11007123492) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134702591025301) (lf 107763951239216) (lf 134702591025301) (lf 134702591025301)) (lf 16980386013) (lf 83572547584016)) (node (node (lf 7822230220957885309060) (lf 1071965573368102982) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1564827) (lf 1908841) (lf 100066027552796)) (node (node (lf 125356406513796) (lf 130851011411976) (lf 125356406513796) (lf 125356406513796)) (lf 1630279) (lf 135805995245751) (lf 138550143057966))) (node (node (node (lf 9597689991) (lf 792718756098211854) (lf 9597689991) (lf 9597689991)) (node (lf 8781442908838841073806) (lf 6789149506826970382372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 134704470319253) (lf 3375437)) (node (node (lf 3288473613) (lf 1130531060959739942) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 108863999754296) (lf 101717107957911) (lf 101717107957911)) (lf 1843297) (lf 6420241635954756255760)) (node (node (lf 1677910037) (lf 16846274670) (lf 1677910037) (lf 1677910037)) (lf 4094009373) (lf 138554371817700) (lf 117659421818926)) (node (node (lf 3288653833) (lf 6789194529629104635916) (lf 3288653833) (lf 3288653833)) (lf 44535120453641) (lf 2056427) (lf 116560447045686))) (node (node (node (lf 84122371432583) (lf 1098963530759962638) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318524526737) (lf 8707755005684329529380) (lf 97318524526737) (lf 97318524526737)) (lf 1108007568553951382) (lf 3490139)) (node (node (lf 936845489248256136) (lf 1130531061630828592) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35737953558581) (lf 127556503011396) (lf 35737953558581) (lf 35737953558581)) (lf 133056612319460) (lf 85772107743256)) (node (node (lf 101165338640520) (lf 6124958618387998687240) (lf 101165338640520) (lf 101165338640520)) (lf 8523358271) (lf 16443662515) (lf 116561118134336)) (node (node (lf 3020251147) (lf 5534689832924518449166) (lf 3020251147) (lf 3020251147)) (lf 1044949476249747652) (lf 115457101795695841518534718) (lf 138552693194836))) (node (node (node (lf 7453250302387237781643) (lf 828747553654112278) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 107763280150566) (lf 64324987412517) (lf 64324987412517)) (lf 2056403) (lf 3187075)) (node (node (lf 117108525670547) (lf 891820488761327684) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288703129) (lf 129757942218856) (lf 106115288703129) (lf 106115288703129)) (lf 1892455) (lf 116558433779736)) (node (node (lf 1946361873) (lf 6494001586253917896712) (lf 1946361873) (lf 1946361873)) (lf 106115691389105) (lf 139104664461493) (lf 95669054717996)) (node (node (lf 90673421238057828838834188) (lf 96766553096206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 7449747527) (lf 3547567) (lf 891797947497889800)))) (node (node (node (node (lf 11074084997) (lf 10403020812) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060967) (lf 114359142055956) (lf 61026184060967) (lf 61026184060967)) (lf 5839167571) (lf 3473723)) (node (node (lf 783705509597364358) (lf 792724804284579878) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 114361021104176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16980353181) (lf 6420169578360718196752)) (node (node (lf 118207768879251) (lf 1130538759688732742) (lf 118207768879251) (lf 118207768879251)) (lf 2056371) (lf 128108541542600) (lf 116558702215196)) (node (node (lf 100617059360903) (lf 5534662810227242549260) (lf 100617059360903) (lf 100617059360903)) (lf 127007083520135) (lf 16577798329) (lf 109963242962996))) (node (node (node (lf 10134610055) (lf 882790748645785614) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 6789194542823244169252) (lf 1450033) (lf 1450033)) (lf 1098999269653364884) (lf 3490125)) (node (node (lf 114908697059469) (lf 1107976778201088038) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 129754720993336) (lf 135802102669479) (lf 135802102669479)) (lf 123709958095056) (lf 7822203192758487072784)) (node (node (lf 3825410071) (lf 1269888) (lf 3825410071) (lf 3825410071)) (lf 12953559213) (lf 138554371768492) (lf 116560312827956)) (node (node (lf 7046750217) (lf 8707691942095406694412) (lf 7046750217) (lf 7046750217)) (lf 57729259970569) (lf 114852675792889672121417788) (lf 109964048269376))) (node (node (node (lf 110510650499205) (lf 747682760227078164) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318457409680) (lf 130852890460196) (lf 97318457409680) (lf 97318457409680)) (lf 778323) (lf 3408225)) (node (node (lf 14161191059) (lf 96767426166832) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 135253084520516) (lf 35737953558553) (lf 35737953558553)) (lf 7852564549) (lf 105563317338136)) (node (node (lf 1269907) (lf 8781289765007005958152) (lf 1269907) (lf 1269907)) (lf 12953575607) (lf 2007157) (lf 139650862661696)) (node (node (lf 11745452171) (lf 9002686725987477143566) (lf 11745452171) (lf 11745452171)) (lf 1044949476249731208) (lf 1148555359906676926) (lf 139653010145376))) (node (node (node (lf 3020136461) (lf 10403102742) (lf 3020136461) (lf 3020136461)) (node (lf 93091568025198314593337380) (lf 114360350015526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9224371956932425629850) (lf 3416479)) (node (node (lf 117108525703317) (lf 16845930564) (lf 117108525703317) (lf 117108525703317)) (node (lf 864792845495992472) (lf 15838740588) (lf 864792845495992472) (lf 864792845495992472)) (lf 7986798663) (lf 139648178307096)) (node (node (lf 6509797393) (lf 8707610875103090622472) (lf 6509797393) (lf 6509797393)) (lf 106115624304816) (lf 69826975260727) (lf 116559775957036)) (node (node (lf 130303739125925) (lf 8560117990604973473806) (lf 130303739125925) (lf 130303739125925)) (lf 1504262754990161990) (lf 3490077) (lf 1044920334828765192))))) (node (node (node (node (node (lf 1204357) (lf 698136016963354636) (lf 1204357) (lf 1204357)) (node (lf 103915728511117) (lf 8781695092272004923406) (lf 103915728511117) (lf 103915728511117)) (lf 663569) (lf 3506477)) (node (node (lf 95117487743109) (lf 85222218530838) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517816152213) (lf 11141120038) (lf 99517816152213) (lf 99517816152213)) (lf 6510321693) (lf 3359103)) (node (node (lf 117110136348821) (lf 1130534361507938372) (lf 117110136348821) (lf 117110136348821)) (lf 1564861) (lf 16577847527) (lf 1277980)) (node (node (lf 6510092305) (lf 8707691939896383438856) (lf 6510092305) (lf 6510092305)) (lf 11953940565910847266820) (lf 16577880247) (lf 7896026214343152943150))) (node (node (node (lf 11074183301) (lf 1071933684510318604) (lf 11074183301) (lf 11074183301)) (node (lf 105015240155303) (lf 8707691947592964833302) (lf 105015240155303) (lf 105015240155303)) (lf 1089988771796639890) (lf 3547567)) (node (node (lf 95667109314694) (lf 1130511269750145062) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 135251742343216) (lf 1499191) (lf 1499191)) (lf 778327) (lf 100065222246416)) (node (node (lf 819738705199775878) (lf 1071971070926241872) (lf 819738705199775878) (lf 819738705199775878)) (lf 4362575925) (lf 15906726059) (lf 95669054717996)) (node (node (lf 126456052375686) (lf 8707529812508821061644) (lf 126456052375686) (lf 126456052375686)) (lf 1035945575462789254) (lf 16510681272) (lf 138550545711156))) (node (node (node (lf 13356032135) (lf 10403037198) (lf 13356032135) (lf 13356032135)) (node (lf 3288719377) (lf 8560118002699601379364) (lf 3288719377) (lf 3288719377)) (lf 65426781003847) (lf 3539285)) (node (node (lf 114908697043081) (lf 1130511270421233712) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 8781695115361749106744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1594336947366314084) (lf 105562780467216)) (node (node (lf 84122774184073) (lf 1108016360619688046) (lf 84122774184073) (lf 84122774184073)) (lf 16980091061) (lf 139654017663206) (lf 109963377180726)) (node (node (lf 7046897701) (lf 9076689873965052117004) (lf 7046897701) (lf 7046897701)) (lf 128107132035271) (lf 1139548160517701820) (lf 138551351017536))) (node (node (node (lf 900803497552822404) (lf 10403086356) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3691421747) (lf 96768163708966) (lf 3691421747) (lf 3691421747)) (lf 2056413) (lf 3195235)) (node (node (lf 46731190542357) (lf 12349300792) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543129) (lf 130855172161606) (lf 4362543129) (lf 4362543129)) (lf 15638241445) (lf 94568200896536)) (node (node (lf 103914386137229) (lf 8707538817509052563464) (lf 103914386137229) (lf 103914386137229)) (lf 17114325167) (lf 139104664576181) (lf 1753174)) (node (node (lf 24741897609229) (lf 8781388847497343172622) (lf 24741897609229) (lf 24741897609229)) (lf 7315529741) (lf 70926889394241) (lf 1130484879457419272)))) (node (node (node (node (lf 80273610948740) (lf 1130494775330652172) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707709976289488486564) (lf 6789140490831622602772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53331750363153) (lf 3424565)) (node (node (lf 774698310208405636) (lf 882795697320525860) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916265447573) (lf 8560118009296671146032) (lf 103916265447573) (lf 103916265447573)) (lf 761885) (lf 3473791)) (node (node (lf 7822230220957885309074) (lf 1044943975603830854) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 2056381) (lf 16577781927) (lf 7084360458003596869660)) (node (node (lf 98967590576260) (lf 8707800026287440527368) (lf 98967590576260) (lf 98967590576260)) (lf 125357748953220) (lf 16577781975) (lf 9371846805035894243374))) (node (node (node (lf 1006706695) (lf 738675560569667598) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 134150485868566) (lf 131403384938639) (lf 131403384938639)) (lf 12544200348022960848916) (lf 3162439)) (node (node (lf 1140973577) (lf 11141341222) (lf 1140973577) (lf 1140973577)) (node (lf 65424633159703) (lf 107764488110136) (lf 65424633159703) (lf 65424633159703)) (lf 17114603743) (lf 1179664)) (node (node (lf 963870386017198214) (lf 15838961772) (lf 963870386017198214) (lf 963870386017198214)) (lf 4094074925) (lf 8389500973) (lf 105564793733166)) (node (node (lf 2617548809) (lf 7305649320498383061004) (lf 2617548809) (lf 2617548809)) (lf 57729259987013) (lf 2072827) (lf 105565330604086))) (node (node (node (lf 4899086345) (lf 1130533258372415502) (lf 4899086345) (lf 4899086345)) (node (lf 35737416605713) (lf 107763145932836) (lf 35737416605713) (lf 35737416605713)) (lf 135804116066455) (lf 3391835)) (node (node (lf 936828446616682632) (lf 11812429872) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651826838) (lf 8781541999571487998020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925351) (lf 138548129792016)) (node (node (lf 828746454143238280) (lf 8707493781512778776584) (lf 828746454143238280) (lf 828746454143238280)) (lf 1564735) (lf 139654017630382) (lf 138550679928886)) (node (node (lf 7046832137) (lf 9396289548) (lf 7046832137) (lf 7046832137)) (lf 114912455598217) (lf 115457138711704186634747998) (lf 138551887888456))) (node (node (node (lf 11476770955) (lf 738675561106538518) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 8560118003799113007142) (lf 16308953267) (lf 16308953267)) (lf 2056415) (lf 3482023)) (node (node (lf 86321931657363) (lf 1071957876786708536) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719513) (lf 127557308317776) (lf 106115288719513) (lf 106115288719513)) (lf 16443547845) (lf 7822284261949826400280)) (node (node (lf 990895282651873428) (lf 90169080578056) (lf 990895282651873428) (lf 990895282651873428)) (lf 8657575993) (lf 16443547861) (lf 2080894)) (node (node (lf 59926403915789) (lf 8707610878401625505806) (lf 59926403915789) (lf 59926403915789)) (lf 1495254455284170764) (lf 3219847) (lf 1130504670667014152)))) (node (node (node (node (lf 4630683653) (lf 891797947766325260) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 107762072190996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15034097808) (lf 3424567)) (node (node (lf 3154255887) (lf 1044925283906158628) (lf 3154255887) (lf 3154255887)) (node (lf 134702859460757) (lf 8781532981377116962864) (lf 134702859460757) (lf 134702859460757)) (lf 15101304989) (lf 6420151563962208682000)) (node (node (lf 1237015) (lf 1130534361642156102) (lf 1237015) (lf 1237015)) (lf 2056383) (lf 1621353597059760200) (lf 7822284264148849655836)) (node (node (lf 1026919682631049348) (lf 134149546344456) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 5839069255) (lf 9372058511608756486326) (lf 100067638165556))) (node (node (node (lf 10134560903) (lf 1130500273023090702) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715651726) (lf 91270471270436) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 134704470204565) (lf 3391821)) (node (node (lf 3288473609) (lf 1071947981182058534) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669491) (lf 891813889879621688) (lf 135802102669491) (lf 135802102669491)) (lf 8657838161) (lf 7084324422609508073488)) (node (node (lf 13745439023113) (lf 16375832692) (lf 13745439023113) (lf 13745439023113)) (lf 8389107757) (lf 1135037413930598572) (lf 1425454)) (node (node (lf 7046832167) (lf 7305703363693911605260) (lf 7046832167) (lf 7046832167)) (lf 57729259986953) (lf 2072701) (lf 117659958689846))) (node (node (node (lf 110510650499207) (lf 1107970730014720014) (lf 110510650499207) (lf 110510650499207)) (node (lf 106114751783057) (lf 114360215797796) (lf 106114751783057) (lf 106114751783057)) (lf 1108003719927611542) (lf 3539291)) (node (node (lf 936845489248239752) (lf 1071953478740197424) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3825655861) (lf 129755526299716) (lf 3825655861) (lf 3825655861)) (lf 7315726437) (lf 6420169582758764707864)) (node (node (lf 101165338624136) (lf 6493893499862860808200) (lf 101165338624136) (lf 101165338624136)) (lf 4228309039) (lf 16577880275) (lf 117660629778496)) (node (node (lf 11745468587) (lf 81373390077966) (lf 11745468587) (lf 11745468587)) (lf 936859236700815496) (lf 1148555360443678942) (lf 139652204838996))) (node (node (node (lf 1155085) (lf 882790749182656534) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 8781532975879558823974) (lf 64325255864357) (lf 64325255864357)) (lf 1728667) (lf 3219847)) (node (node (lf 117110136283283) (lf 1130512371275055172) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 15570305128) (lf 12953526453) (lf 12953526453)) (lf 7449944167) (lf 117657945423896)) (node (node (lf 4362313753) (lf 6789149491433807593480) (lf 4362313753) (lf 4362313753)) (lf 869299194305118384) (lf 134705544077493) (lf 100067101294636)) (node (node (lf 90673421238059478307602444) (lf 8781442890692871716878) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 5436399631) (lf 3211529) (lf 1130512367248523272)))) (node (node (node (node (lf 13221568645) (lf 16845471756) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060943) (lf 127553281785876) (lf 61026184060943) (lf 61026184060943)) (lf 14430150867) (lf 3375425)) (node (node (lf 79174434898054) (lf 1130500274633703462) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002857885867424759956) (lf 127555160834096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1826911) (lf 8264843985735028801552)) (node (node (lf 100615582834823) (lf 108862054072390) (lf 100615582834823) (lf 100615582834823)) (lf 1400987) (lf 1925227) (lf 9298113862040845713436)) (node (node (lf 127005875364007) (lf 78074720927756) (lf 127005875364007) (lf 127005875364007)) (lf 127008023044231) (lf 16443580601) (lf 116560312827956))) (node (node (node (lf 11208351879) (lf 1130511268139532302) (lf 11208351879) (lf 11208351879)) (node (lf 3288719405) (lf 7305703376888051138596) (lf 3288719405) (lf 3288719405)) (lf 1098995421161226388) (lf 3539277)) (node (node (lf 97316511015049) (lf 1130538757541249062) (lf 97316511015049) (lf 97316511015049)) (node (lf 100617327796375) (lf 130854232637496) (lf 100617327796375) (lf 100617327796375)) (lf 15101313244) (lf 6715425569931664982032)) (node (node (lf 31337759301641) (lf 2056320) (lf 31337759301641) (lf 31337759301641)) (lf 12953559197) (lf 1957999) (lf 1474612)) (node (node (lf 3825606693) (lf 828739305840508940) (lf 3825606693) (lf 3825606693)) (lf 57729796874249) (lf 114852565098911132447113276) (lf 9371846814931498893376))) (node (node (node (lf 110511187370117) (lf 1130494775867523092) (lf 110511187370117) (lf 110511187370117)) (node (lf 864788446912544912) (lf 134151425392676) (lf 864788446912544912) (lf 864788446912544912)) (lf 12765696389844770111514) (lf 3473761)) (node (node (lf 7748434236364146507923) (lf 882806692436803640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655833) (lf 13154385988) (lf 3825655833) (lf 3825655833)) (lf 7852564517) (lf 117657945423896)) (node (node (lf 1269899) (lf 6789068426640514777096) (lf 1269899) (lf 1269899)) (lf 12953575599) (lf 68727329169461) (lf 117661166649416)) (node (node (lf 15772016811) (lf 6125057700878335901710) (lf 15772016811) (lf 15772016811)) (lf 15772246155) (lf 9408965512754617893054) (lf 139654889193596))) (node (node (node (lf 86321394720907) (lf 16845553686) (lf 86321394720907) (lf 86321394720907)) (node (lf 93091568025198314593337364) (lf 127554489745446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810525) (lf 3441021)) (node (node (lf 99516071190661) (lf 1044942876092203076) (lf 99516071190661) (lf 99516071190661)) (node (lf 516139) (lf 16375611508) (lf 516139) (lf 516139)) (lf 16040927463) (lf 95667980976156)) (node (node (lf 6510092317) (lf 96766150443016) (lf 6510092317) (lf 6510092317)) (lf 106115624272048) (lf 69826975031351) (lf 117659287601196)) (node (node (lf 130303739125901) (lf 107761669537806) (lf 130303739125901) (lf 130303739125901)) (lf 1504262754990161934) (lf 3522845) (lf 1130531058946473992))))))
set_option maxRecDepth 524288 in
private def p18534 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8a449c891112611f2590c36316412f9e270851c960f2c1c1bc45538b52154c2d34be589d60e3a5f1cb29177d2f8603f800e969313fc5a44bd5892e0d140b84b01892e05b2344c46b087919f633e8a43036628e233ec1bb039a28ca339c22b0cdf142c0d245ef896e17ba331c511074d198628183a68b0300cc2c04609866e182232bc5b51601189e01a8bd48b8f16ac2e34115822a2dc22dfc5ab0b7d05960ac81648bab16b42ea45d18b5a17422e7c5ad0b9d16ee2d585ba8b7b16ac2de45d38b5a174a2ffc6270bfd193e331864e8cab198c330463d8cc618f231dc66f0c75183e339860e8c3719f430d46378cfa18da326c6890c991856344861488bf195c22f46518ca2117a329c65308bd1936326845e8c9f195422f461b8c9e117a182c61b0609187630e83049767056c5d94bdf8a120e82210c5b308412c961af8b2496cb010c5b24bdd8a0a2d9a2fec15b0bf9037e0ae80de8ab716cc2ad45d78b62175a2edc5b10bb517762d885dc82d7056c0b5416d82b605b20b9c15b02e514ae2da852a8b8b16bc2e245c38b5e170a2e0c5af0b8117262d785c88d230ce43484b4580862d125d1c04317452cf60238b3c97b70c6418982c897b3107c2284bd785160c9210bc03904520692108c2110616085a5eac0bf00c52f4e28483a497a3148c29a4bcf89d60a3a588c2611622098a589c36316252f3601c8ba88c5b118c228445988b218b25e5c5070a461352050c063000a02825a2c2c516890af615e8bc98a1e068a5e3c047167d06a602182c50351192e22f864b0ce619425e2c2bb166d2f0e02083a89753143c5d44bc180760e925dfc4ff0a392ef600680a6898312bc26046198d1218641824bbb89c22eaa5dcc4d30a952ede28183cb07490b362c982cc8887006c031443f887e118c2214bb58b26115a5d9c49b02d92ec6265854a8cef0c64118428f804a0e3a142c28f050a0c92338c12302a9199e29186598a8e18ce2c184d487870f0c28e44c78cee199c263458189fa0b3c22486330b0219643384baf8b260ea2315c62b00a52eb600680929757148c29c4ba9857a069a5d3c5230a952de60ef83248c572de43154ba582ce044a5d1c50516c9081e10381fb064919b631984598a2e1964336445788ae11ac22c4ba1808e2d1a1ccc41f08a90b3e27e844907310b361668311059d2e7e00c80b917192e760038003024d2e6e0018128854b01041d242a1854a0c241504b9989262e5e25684bc966f011c59b412f81fa126c21e412b825e002c0954b638b1a2d8a5cac023031d2e4e06c810a8a7b124c25e453b8a7a132c29d46098b56123403d85c70a5e07cc34086058cde181215cc6270c110ade15c82b706492e461b182c6971f03640944b8d80da023a5b7c6e303061daa0d4c50f03511f6e38381750dc51c161af8b6e83031d6c0c086e2898b1f6c38244c3898a11842614b8b85661d6634686178ce6185a382c6e102ea1c1236ec7591716061c36e4b8b8dc21d660c181810eb12e2616285a482e3056c0b84b8782be056c04644218842156a5c2c06d013d2e0e0ec800e97030c3418f820c96ff142c26a4b7d81a601a25bdc03501a52de633b85f696ef075c1184b758cfe191633986448aaf13542d9855708f92dce5b987068ceb0d4c1b9462f8cea18ba5b9c17b02ea1bc2505c14102760514505486b90d6050409a87fd006e220204ac0d90219024604880050129171e19b852f0b7904562d88361095e176c2838341092a171c291811496e312bc3ee4b6f83ae094c11b4b6d890212e23eec5b106c217723edc18302fa1b522f7c7c50fba178c3ed41158b5e17142e3855309d21352087c10f000e04521c0c01d09e20dfe149819480d70e04183837e80d301ac00180688bdb00a41c64001800217bc2f6444f808a113a5b5c6870cb52c961298b24889f113c28683a896d313941c54b6789ce14725b2c2bb034d2d8e1b285d896c314140d24b5f84de0c925aec5730b492d6e13482c88bbf16c42ef4b598056003a5abc3c3169d2d560eb820c90a3214c428847c96a713cc015838e96a30f1c5a7c50307492d3606d832480eb057c03a4b4b844e0894192468f80f201ec3854289851213c42aa85788c831a3c3204b498a46151a5a3c51107492d1628781a69687036409345fd892e17f2082c34902dd03d608280f5001d2d060798101001d05be24d816e967f14441d44b3d8a2206a259ac33f06f9184e0ad8b348beb17d43094b3b8b5e171a59cc6770c552cde28881a68c931a2432445f18be2192a598c15b16612cd619f81709663127459845d98b621762599c15f013d2cc61a68170965f183c339867e965b075c1194b2b89a2134c2a34b298992132c2a34b278d0e19e2592c33d06ed2c8e17a8b0496430b4458fc31904752c760eb82128d2316ac34845f98cfa17e258dcb0f06e52c66310860d8cfa183258bc41d0861113620e844c962b142402283a4962709a4588c1d706860c92587c67b0c412c361a280fb16051a4624885ba8a9f040c0ab454d89de0e42052c54d099e153a051c0a300120292332c69106e618962fa86248bd717ac33284c68d1f19bc3474b0b823e0552305c66f0c152c2606c800e8cf719f433d46878d121a1a583c30905912c1619d83768bfb0d240b845f38be617f20b7c15b01fa05ba581c15b02dd2c06295831f08f9) (ReplayFast.packedGroup 6 0xff23a3cb2f04fd1c5620f8438841f0c4c10746f587061bd429683ea8deb0e0c5a983ed00ee0842349c36106f9192e1c180e1087518fe32085d48573041c581400180020cec15c8493082212fc23582f706f60c442b9829d16a610e215cc00106760a0415c8497092a14ec17b806b06f603241b080a50ede1db4395852f13962be403e85410e1917ee297872286070bdc03542b980020ae43b685e908222534000833b05020ae429d82f700d60dec064836118b602943b785fb0efa1e4429783028bf71e9c24685ab0c7e14bc3bb877b0efe12ac2fd463f891a16ac3d384ab06061e243c9878d0bf710743258274860715044d989d285730cec071c56d0b8900064a68411000212541a085c5167613a429c84cf0a46045414080e30f621eec3c485410ad61ed41c583850bd20e843db8397159d038e2088001092a0d042e28b3b022a14b420080e30fa215ac2ae87d709120e142f483eb0fb218e420e86450859038e0008341050210444a684950b8a2cec274853909a6045429184cf0bf60e2c2f483a10b2e038c03582fb060615fc15c43038efe1e4c2a0823f15450ae615c863f06061e4231fc38515b90ae609582b881c7000424a83410b8a2cec2748539022a253426984cf0bf617a42cb841107420a04291852d0802032462d851d0b4e0bec071857f0c7d038e3bf87cd0f461f4c07187208c7f18fc095830305730ae43798747145918fe3c887750f0a1e3438680e380fa038a2fdc001068212541f7c56b0b890c0e2a0839715d90ae62a0878c8503095c13cc35f06f909d625583970afe107422541e7892e2fd2000c0010ed907562bf85d080031cac000873f066e14bc246894d0822100418181d504ea16fc33c867f0d02183c31d83f107d601f41c187150e4a1c74133835909260cdc2d580eb08d610ec3d380e10c32079c1404275866e157413a825700d60b4c13c87150e3a124c25f869308d618e40c5843d0c1e0384133827a84f30cdc297848d00fa0fc431f85ff02ca039417d82790de909d62ae83370a5e123413a81d30e1a1e4403e8279892603ac23583ee84eb0cdc297848d04ea17ec03e83f10c7e17fc15c816504f207d22fdc71506ae1c3213ac3370a5e12342d587a70e0e01f41f886350bf609d430c47a782b21c1a349c52f091a0fc41f5807d07061c74329c49301d611ac21c45fb866e14bc31f82b9136607d2181c3370a5e12342008497067e05c45818077019203841f886390c7e18ec30782b90d0216fc03585fb060609d40fa45fb85a6062c13d45e9895a12fa1f7c439087a0e0c0708c6907dd038e1c2819b0bf60fba000c0e306c212bc2ed857b0b961cac4a68369082212d4200858b01d617a43ea87b50e3a00043cf45e9891207543ce87110f4e1e8c1c281590b5614bc253841d0ca60faa0eac489065e0754297855f0b7e1a04341863b0be60fac0cd83850e35075624487cf0e460e1403e819b0bf60fb20cdc32f091201f4076816481d7124c25f40e386c2125c19f817101920df2000c18b05ae14bc246832f04ce01f41f886350c7218fc31d86150c1e0ae4340827b03ea171c07580e305fe07542f482b10d26066c0004c6982ca17ee31d85fa98cf00740334c658a1a2f02631c63d0d053186044817098bf10f421c8c5980522f92582c35d05d22c124e8c027031d25364a682f100d526ce395807d0e0d25361ae8411019609640648c5b0e0e1d84395894d05e20dec19d834118ba14ec4d9876c929b1cac62d870700fa0d744a682f106f60d0429d8c590ed92536395894d00a21b8c17783410a7627443b649b380fa14bc4a789b3038a26f262ec4e70321316e24b861293a314bc4e84c598a5e26f40e8894e98af125c0b84c55808a0e8a177c35d05de0dea629c147171d31462738c4f803a064a0b4c0210226056c0b4847c961300f45844c4d81b609c25dec03d177a04c2625c4af0bb531260208bd2988f13fc5b3438788560e1a293c03f0a4d2ee62688bb8988b008c0c943c389ca0f0a61dc4f3187530d60138c348aab15541384ba580422e92621c02709e20a640ca4c41804a0e3261fc4f300560e4a61ec35d164530ee0158390987313941e6828e8a9b00a42a64c3787e2194e31d8652986b139c619c291032930c60228b4e985b140c6164c2f84d20b2a616c3c7054930ae281851c98530f1c28e4c278a220692328c4310c8a1942612c4f10329308e2308454984313241d24c1f823a037a589c01d00722c4a60ec4e70325306e23584bc983300dc0314c178ae610fa60ac14700c52c9e59385d29627141427381a7034a06545898192982713cc0ca4c11867a0ddc607c3130425303600f83cf00c9302e2798192981300dc0a58062980f00740c74bb780760f2c032466f80762eda293c22f0cdd07fe177837680df07fc293806e980b09a414d4c038a1e06920efc1df09a910de21b839283c7133c29a406f80de078a600c57308712fae27f8ba694bb11ac21d49e593ca29745f54bff9656165a5fec4950b8119b626b866c97f70c2c0b84a5d93ca00ec52b83f90752142452e475f892610ea26ec49308f90e1e26e83868e8f1d7c08c874697f3007c5fbc4e5071d2fd619f8b0297e709b406f467d8cfa291c51a81b714792fc623684bc97df00e43394beb97d6295a5f6c03900c92fae1fb8a528a9b10dc2a64be98076)) (q (ReplayFast.packedGroup 6 0xf9440b87810fe908be47a83f507ee241441e852309fe152c11781b5114920063f888cf002633e433087fd06da11ec18f815d061a11c4234847702be2d641068bbb10020704449480187ea070444c47f59042205a3f8c8cf19f2004c33087fd06da0c7c0ae830d02be1f843fa83e50fe22d641068bbb07ea2002410c3f510511e061fb8781100d1ff641087fd124a05740af83e511fe2d641bc466199f2198449448158ac2156a330cc29002611c423b8b57102a2f145d4845519a2198240ac8cf102a1fe2614cc290ff130b6270831b08ee148c26a859f0b3a156a614c8cf036a22ba446c5610b8917de45683e511490f0e28183c2802733e4009892880a7072c47540138ff2233c00986590bee141428180528bef233c009831f0cb20c5411b836d09c230a40d28053836a00c645b88a907f620c2009c30d063e22341068659062a004c1d58bdd002b08cc66e4013985a057c0ae830d063e22341068b5900261964467831519ba08cc00a803111f6141402985f7167224dc67f8c35102b072c47340158a0a069c0ae8471062a0c6c23b859f0b32310c165845102ae04a2009c013002a2052029c0b700a6072c09d887d16ca239a680c2410d7122361b6830d08d214ec44685c499ff0e1c433488d86da14ec3fc8659119e0c7c18a8cff19ba08cc62e859f111900c6018890a911b07040e5888c99ff03342388469097e105a62ec30d0636141462e8cd9034e15b401382ed053d19661b685230cb2340467f4d039922151a680c4e10a6e13fc1868471062a11a42a385c50b32176a67fccf91251065e01381968cb333e432c892899eb13fc2a3465989fe0db42918471062a33d41b68523061a0c7c10684ed09fe196267ec8fb0762242a67dc3bd11f533e646781cf0ff133de06b8b3299eb176c2a34cf380522e4a678c15d02b6009c0864cef8a462dfa676c1b1111533ae15d8131178a1142674c4cf0a71339667288c899cf0f4c28e4ce5919a0fdc41a436d919e24bc66c836d103a0fa400f88fa86db1fe41b6881c8f03057c053822f036a20321b6ccd906da073c1f488ff00560de60e0889686db11a4186836d0b9207b418f8213126e24f42dc878086db07b4186831f04260c542cf837911ce24f41b6877899c72f145d48455167d338615d8b9c99b7057c66d4cdf99be087c10d88b699bf11ec238846908ee20c410e885099bb057c053488999ba070c0db888899bb225c0d588b299b7030404e4cd982ba057c0074cd78526064260bc109182d3356598802119610a6620f843a832f0a640cb4cd383ba08da2bac48307e1159e2b3857509a933461ee83d70a060ea2239c47308da1152381c6a902fa1c0a5bac49b0ad6333a2dfc48b0abe16fc5ba8b16999f0d342e24c85893a3212658c49d1961333607d82a09997134c2bc419789e2065a65ac49d196933261b382398b1612c42ed423584720c4c11a4cc781fa2eca64bc345192d171e24187770b8d331620e864c99870fa45594cc181fa10ea65fc4970bd132f60908154997712bc65cc3670bb932de24b8b0c996b03ec6584cb3892a1302658c34d160532be1b08c9a995b125459d4609847e07da121c1d304861822655c0fb02ad32a60358ca786be0972652c34105dd328e1af8ca185f6322a64fc3411675327624b8c6899370cec17a837a98fb31f433f427d8c1e09f264cc36106f5325e07d816a992b13b40c94c8986be3222643c3350336157c2ff8685190d324e06484c28ab31564626460186760dea0f8c6190c0207c2301c2f706f507de197826705ae062c13d860303ed32462c685da991f0cfc31f4c8d892617a2645c33f06f5322612b8b22990f14bc24685be990b0d3459d4c83891a171a640c34d02dd180e307860298ff157c3a34bab89d22eaa63ec64508612e460ce8b9098f70d542e84c7985c219d20ffc35d03fd31de199855f0b7531d619e87d50f1131ce1a4808902d603bc07c8c6108ca01540078b8315ba02fc03a4c71810e02040074c6f89d60e42323cb1b0b7517d613f85f50c8d2c3e1b98b0f0b7931b61a584950b8931ae081843c98cf125c6334c69895e12fa633c5fd1606008404180ef001d1d1e19987470b752ffe277838e9687142c0d14af986922be2211c42301bd2cbe0d78a6895f3125c6304add811205ac109820d01f213b40ca4a1986c20cf44e9c2fb06f525361b0833d06fa1f56598849d04122cea13cc33d04a609e23e6c41f08a51eee0448b308f63066415847a78002130a3c8c4950bd11e36081829e8f130bec0354785882a130a3bbc6830caa12e237ac0d301ae083401a8c668c9301145a1461d8a0e2ffa305c35d05e20dda111c2670332187430582228c7f0d74178837a87fb0d0414042758a1a0e82000c94d0e9a000419e863f18c209d437a83fd0c911bd6244848f0e3909d613a876300020cf41fe863f0c930fbc3b6427580020cf412c86930ede000419e863f07fa1044200876d0ec22cec1c2852d07d618d432482750bd21d9a31fc3fd092a1db21fec001067a0964349894d082210041fe847f0926125c14080a500d61dbc3a687370a820bdc38383390ec21d8c1c282d30e7e099c2af80ed04fe184431d82fb0dea043c50c45d38a82174a1fec001067a0964349894d08221004140876f067a0df41a785e90e9a1d8439b8767072e12ac2a0857f0c7e) (ReplayFast.packedGroup 6 0x189c43743cb915206cc464422f839a06dc450411787aa0192018c47108ee045c0a58031045e2ea43fe845507961af433186588dab017c00743cb8a0a0bcc0d3422f806208bc59980b9017e004a117c031022e08bc1e586bd80be33621e5c3cb00b633621e5c4e1063e0c54032801900262efc11d82fb04c108be01887f1045d00c608b80590ec2045c0a58059006a00e401d8031000605342348477114a10a435e8c6f070210f2018c47108ee114c18a831b0fc2167416882bb0062242c1e58947055e11243a543cb87f6211a15dc82b079621e208bc11705761b8401a8039007600dc4388873105621e40db86d48dc30aec36bc0130032336215dc627112a0aec08b8035007200ec01b882b10e221e40d886d591021f841e5c3fb11050aee08b83cb0daa1b5c37082bb0de91b862388477110206c440888708daf05742388477024e22040d8887117522cdc22d46d582ba04a444081b110e22fbc4418b3f10f21b5c0d082290da91b5e3fe887717de220c43c83af0ec21b5c10b86d48daf21e4441815f19b2067c02e809d0dab0fec41543cb82ba16741e5812910f9189e00e8b58879711c423b83cb0f7e11421e5c47108ee0f2c2284117822e11c423484bf00060064009801b0dae01a43b080cb0c4e1b84432813502b61b5440d46e188161b823dfc4e118551b5e00d805d0bde189e09a88668bdf056c2628694845f23fc457411799b217bc23881170c4e1b5c01d8039045e0c7c18a84690d7a1f8411d84bd04ba22bc10487bf1036211449380ad0fe91efe18f8315007208ec01d815b098a20041fb87be9003210448a87f584421a9235ec7f50d7a20041fb88911151200642581b110611fd6238847b08d211dc52b87f5112517be01d8039022e189c11786d708f611c4234847700ae17bc4008a571126225c1d9876090031af43b08851100206c41d988a88deb24a40d888ae8d7b22b40d889248bdf0c34238831508d213843f0859d0a3a177c2cf84cf0b8a14dc12c846908e212f449085ef1279045e11786d719b2045c2388477006a00e401d84410fc2167422d89e50d7a06ac456882110611af646688211069110644488d319da2272117c6d709da0e040ca8b5903260a4410580b5002600e411784410d7a1a5442e813510c11af65bd80128d3b202c41a46978a0e152a220c46908ee0f4421e8c6e845f082c009803500760c5418f8039046202d4148838102b611a423b8441111e21ac3f086f519be015c34e86bd0d2e20f4117486b911e004c01c80b516fa015c34a885d90d604d40db885c96fb004c01a8b7c911f004c01a803b19c91bd618f830d0dea01a236bc0151776031c065801300ae00e401d888f09da065414886d6911f0c342348b81111e138428e859f099e171429b488f91121d84469889d111e0ebc44846d79776031c06580130072030436b46d582c61b5236bc315063e08c40ad88af10ce233c423881d0436058c09a86d6977701a403183d3007222bc47f8b59125206dc46748ff912a06c44944891921e06c4448488f911e06c447f4b59840a32525abc0cb08292426063801900c924160ae815f008e003a116c22d0145201e114880686ff0dfc0ca88f5852210f246ec003014d201e0af803f014d1b160ad88070d890ce624883390b79230646e81b5118122ce46b81b5116d229600a803b0851214642583b3108120f641087be8cc305740af86609053011c613482187f20fdc48a4817808e338a408cba908a91efe23d847108d211dc422885107ea210234fc15b0d8a1efc34f480d836a20c445b83f911591efe46684b711b91a7e3df869e9017212c0db8830900f1a6c3dfc17f0d591b160ad86c48f671ecc44e81cf11651ece0da81bd11a51e3e3c787bf048a22740cc87b28fd7072c45047e189fe30b2381c5c50a7502de291850b062a0c6c2708c2d16fe161c16540b5802602d440880b3015a1fac01a8834816b02dc05a80b10fc200d440346c58e061b1232cc761085323ec49483af12150db644c83fb105d0056275801f079e0e3a009c01319b2007400a88cf0386225200ac929002a004c467836d063e0c3418a84e107a6147427f850519b208cc00e8cdb041a337c18f831504661dd4186831504960df43c5422f8852039c6788864802b0db400a822f0a1619640d3480187ee243a32cc50b0a4611c418a8d02845f196400988cf02ba057c1178925001e00740e18a568cc319843b0422f802605740af822f119e004c32c87fd103a0f9447f81c3111d1fc600e8cd88f0314145f34659863e0c5400a85050026069411b815d02be027c32c866180ba003a32cc0150a0a2f9c1b645bf81d216fa2fbc01b02a5005600987fd119e196400a8661002611ec238846908ee22242fb83cb0f0222a22fbc88908f611c42348477169e17dc3c0c1ab1125196633088cf101a06ac40540158cb200543c080150cb2004c3fe83e50fe11fd61fb882e802b198446780150fea22223fec15d02be007c00747f586da0c3418f8661041a2eea00ac31f062a00523f8c3f710791e061fb88068cc3057c0ae822f002519664568013119e05740af81ab14ae08be00e800e80270c7c18a815f0026198411789090cb2249c3c08233014e0fec4224781919e004c67c87fd0a0a196418f8315034a33dc11b422f8fe2233c67c80130cc21ff41b68801045e))) (q (q (ReplayFast.packedGroup 6 0x13522dfc1db0a550ae61a282b88b03040c21f457d89aa156c0cf82c88aeb0c6410a455b8b0e164426a45558c0a07ca2a5c3451605147e1178c72889b128422644fb866616fa26fc34113a5131e20f8cc0891310142ba447186961f520eac35903a9034e1a380d2813b00ec04e436d81920db222fc48b18ed0e1e1a08c98802f005c1c34441806e314a167c34918c10ae624d82b885171254634403380660b3a055c28b0155014e2778052886f00ac6054429868232b21eac49d199d0f2e1e88bf8808f011c331437986c21f745e585da86ef05c466a808e83ab12a40ea4315895e0d942ed42bb8ae610f2153c34918cd08be0448c968453207c40e847c8417122422f41678ae631aa069c56d0b8502de2c48632816b00840b38bad174902ae06d8554813b0f244844053805210da01ec9550356254a018c9e113d206bc4ab402d8a12151a008c92f002200b41bb87b3007a01740098047005a0ddc01e84ed00ba004c0018031032a0a4c3d9803f013a073c425890f09da0c3423483fb00a6250a04ec02d06ee1ecc01e805d002600fc276800300620654149830d08d2232441a83fb11ae014e29185c50a6900f601e88d30392222a01ec1cf06f100c601881d1039e230a018c05311a500b6270803d0a02199c01887f9015600b446b81cb11dd00b6018802d00ba1fe40558013013a011c05b803f07f602d205bc8c90396238205ac839039620d2055c59d007b00f4016805d0026000c270819500621fe405588db039606d447988bd0fc2141417680b6807b00c4016805d0ff2004c0218045007a02743f088b3016a0fec46481b5115102d641a81b5106102ae018802d00ba1fe400980ab10e6072c0da887510e21f84023803f057502ae055831b062a1414168847109fe177c01684e100ba004c001819500621fe4282809d052630d427f88b3063e0c54119850308d211dc28c82f7087a31bc4608cfd0b9a1e3a055c02d00ba004c00184e1032a00c43fc8471062a11dc22a80ab0fc2176c5f382ed05ee02dc45988c10b9a02d402088af036a0abc46484490f7102d63fc80b5002611c42348049078e12ec068880d0d3d02de18f8315007e08dc0d140ab89c200b402e80130006065401887f9063e0c5418d84770596027401f81a3046e148c26a85650ab5027604e87eb113902760da81b911850176011820a805b0ddc44a81c1119d0046497801106ee00b402e88af035e225202ec30d08d2081438184e1040a06442b6853a805b00b449985050ce608ac02180b7034500b60168b5900060172016c505100e0ddc016859d013a011c5d78b36813b11ec238846908ee08a2016c781100e11ec238846908ee00b441780d3105e0f1c1fc8a56805b11c42828781100e0ddc23b81c5005a011c59b83c70752241422a812319c220e41fc88e4805b0ddc0e28807005a2e8c055402d92160ddc403878107560714055859f005a0fec42b885b105621542e685510b0100b6282880706ee0a9c59b81a70346000c1158b59005a0274117885707f6246a117c3770a0a0a9c0d1822b034e000c5ac802d013a11c423b8b37100e11ec234859d045302ac0e2882f01a70fec44940ab90720fec470409d9132251c0e2859d11dd00b64038471054e14140d1822b034e000c5ac87810756138418a857b0bbe24cc28282a7034e010c0168b37013a17342be888709f615ec155891f059e18c41178505063611dc2cf855b1136252426a84df0a3e131a04ec47108ee114c055809d121502ae41583fb10f1027622487d8805f00ac5ac4011925e00c400887f9125206f44574011925e034c2768205013a335c5ac802b004e004401180310452201c3fc887d108e00bc49488fb103a219c49b8cfb015604dc3158cfe81a700c406987f886ef00c43fc40d381a624a21b6c209012108a60ae847108ee010c5a28cea81a7072444a409d80621fe449481d111cd01761028c5d0a7500c6018876100ba1e0401c87fd168e10a202ec8af01a60ddc11e81ad0cb100c61bb80d30c4e00c445781ad112900c61bb847108d200c41e48905097a006c02e805f0bde050c433403181a62fbc01c83ab06ee189c01883cb0cc2027423884690d8a0db41e984bc806300c4186831506f502760af822901390db61b681c71096243c1fd894286db11ec238846908ee0db444943cb807205740ad815f0daa2dca1bbc03111cd08be1fd883881a700c418f83150dae00d401c823101a6015411788c310722284058821b0d4908be36b80d300aa00c418d83150d7a00e41638003061a0ddc1178b87016908be35482db0d4d034e36b803b007200d4018844101a61a7411783cb07f622dc0dd8942845f23ac11788c281a71b5c01d8035088200c4069883911c20fec47740d388e21af436b803b08ee034c1e98be70a02116c1ea87608883148c18a8031061a0ddc0ad8b730dae00d418f8039046200ec35e847108d211dc2a58697014a13fc22d84410ec2015c63486c488831b5c0698015007600c41ea88eb11c20ebc46f43d58dae00ec01c86bd07960f541cb813d0dbd034e18a86d7006a0c7c01c82310076000c01886e100d2034c10584410dea2fac41e46f5915a23940d988cc841713b410581928dc30c54018830d06ee11c436b815b16e611a402b84bd0d891af601b86d68cb3233c313889487ab21c40d981ad10e6) (ReplayFast.packedGroup 6 0x1be41728a5a8df31e74375805112150b96172818b0dcd0b961728abc8de7245412b82591252130c49e8abd0df2250c17286e70de6062c2058a5692871e742058af08df31be43d2493d80aa300c49bca5b157a06b4540493382aa2d14497c92f12e6261c0d6897c925f24bc0e281b9147524be52481af14e124a6065806a924b247c4928920924f2aa42dc8aa4924b071448545f78072300c12b85f69243297c2dc8a60923f2b0c2dc8ac092372a1c2dc8a848bef146c2ce8b450bee2fb2119c00b0465245619d88db06f5243e56d8adf0b722b5a485c993133216e44cb490591b6326a38ac4930e2923fe1a085c290d7099c43548fb85aa0dca479c3670bb123be28183a08eb3117c2af8c7c8ba70d2c3ac431f86b6174a008c31f002214b4186821284470d5c11148eb86922b72473c59308a103de2b9838901ee10f235ac98907722642352c6a513da280c10e89f48d4b1ad43528a6691cb048c5da48e18e8a07543ae470385f21c0a049c0090006024a135c0f104d5237e0218b8e8a23144426a48bd968a11420f0c1e10a5515d62ba838c884b10944c488bd1321233e4678991036e25e21d3c4c9074d236e18883070539023e0068007011d037606e810c8fdf12742e442838fde0a0c46a87ed0fab06f444f47bf8faa1efa083c345020d235e1de8ad28fab1f540e581cf11d910962128ad507622b8a45ec3af131510961db83bd159909ae212826a8d4722f435148d396a60e2c2f684ef05410dde24e8b3100da0dda467c1b5039e29fa2bac02b0ae91a5625a84c50d2a05e434d4567868e159c2e448cd85f2055a135c26b183d03de07b800e8c670d0c31948c995c22bbc1db898c918b09143f7472789d60e2a318c4eb0c611af600d86bd00cd08fe393823e9187046c3f547fd80760a3600e806485070a3414147738ee6231446181b103921ff2462c77303a206ec3fe48c392da06f451a47738ee6230c0d681c50ff9230e53781af13091dce5238a39037225c235bc6b70ee606c40e489788ee725bc0de8a368d6f29644c881af14fd15d61a18025005215d2354c6a90d6d1aee01d80d48d6f1adc3b9824d0d751ad610f821b15051aa612886b48d4b088455142478d4a094412346a58d4a09143544247848e1cba11fc72f047e1ca2460c9b903de2902158c351056122f664186b090df2a34536821d157d1ec61ab87b08dbb12d436e8695030a1aa2393c24504961c9a35acd0104961ad235bc247047e1ada24dc49b059d210600580030225158e2b188408933126443748b787aa2eac64248b389d214e2457c25916691be617286f8915b13a4665853491532e544e8816a898f126c263480d867e3262045c08b01f205aa04fc035101a027a452c0050006027a450c9eb13c606c44fe47598a6615a42e143ff8956025c1ff457d86b215fc2be87590f6122760d0862b0086053a332c66503a91e362b9878c91372e144084899867a18fa44bcca706f522561a083ee84ff0884535425f864e09fa104c20904bd16f619685bc91272cc466a8377171a334a23ec42501be0c7423e45578a1a155a448c0e9162d0ffe2a083fe911f12cc23e488d99623354088488b8b26168a444c34b1119221e276853485670b6415948838042042a440c26f059121f61ac857d0afe04645c5456f887610f42b7838e90f30034003808c90ef003404647478abe122c07487468afb12a42be43ef89320fba1ffc40707fd10d621a810e8a9313242a4486b823221aa13ec27d060921d6296855d0b9121ce28184d490e30c24165486f8ad61702435c3590afe2e2c0ea485d841a13b442e486784da0c92432c4e7032910861378563084121861128bda90bb00740ca485b8b26048c166882908ad215e273821090ab15742d148518ade16a2425c49101da31fa423c5890a3921160158c1280c7001c0058062908315bc26a483d8046309241cc3c908a520d61a380e28f1f0d1c3c7837a90630d1c30145df8a86177a417c32903e508ce001810c807f08dc119803f170920ae0048003011d20861a2880a8bab175400e829a901703ec4058c96903f0e5c55a481d952228f40f789b48bab0a6c40381928a6f13b429b457d8afe17522b2c2690ae215942be481b8b6a2de2408c2370462142c0d3480d800a018a3c7c78f07a9202e4038c4505350d961b28c90900f0a6c278829e8c7b15b41ea4607853a13b434f43f183e6181c31e83f09003071c53447fd92ee25a40e3897a8ff31fac60182ca8feb11d4233843a8f1f0a5465840198fba00643c747ef8fde290c59789808fdf1fbc0de81c914651fc608f8b908fdf25ac0d889748fd709a416347e18cf21a1c0ea47dd8032018a3eac7bf0fde07343ff47bf8fda23140e888d48f732e7460c40a1806a02823d9c039034d1e3e004808c820f126c083478197922cf40d0804308ad1d2e19685ba8e0715cc37ac10305411b8627f84d48dbf118c22945d38956174a1cdc1210736115a36bc343031a15c414e46d5806a0192097c41f025d06260c4829a850f0d0c18c828704191b162648bb08d7b03c4007469f853a0a7c34ec0270325199e135800e8cc713a427085a48cb32c0c32c817083bf077c19246618046307232cc021011d15d62ba82a28c670c940ed84d48c6300941c9462b80720682141c2830649041e08381728bdf0a4410845df8a8a)) (q (ReplayFast.packedGroup 6 0x208a123c6f31201058e1dc816307561f2a0c6c3f510a5058e0b38035006e00e41dc83ab06420c3c0c68069018e032c1238163075e05c421b8015042505c645381b7118d058e1dc8167006a00e401b818d075601a406380cb10fe091c2da85b302c622d441984e709aa13fc1fd88b882c7091c18b8321046216d42d9846f063a11d40b1884d106e139c26a850109fe0b4422d88590ef6214a0b1c5b50b66058c10d822111aa236427386e082c7091c18b832104621b6c0b188d5027a0aaa0b1c467061e05c437f81b30556208c3548163052221b2155c5b1062e11bc39c85b50b660c7423a84e709aa1404168845b0e5a1cd41fd82ad10f9091e233830f02e20c5c1908231108622ac43d88191196086c37f86db02c604f40db886311c630d4488418d862e059c01a803700720ee42da83210b660c740c68843115621ec155891109ce091c26a82311196140410d82d1123a0abc39642ab82ce0ee401c88ab03760aaa0c6c1670072063415581bb11610aae1dc83ab08ce11d437988e918760e0447a418d831a24ac123c16700aa00e401a83ab06420c3c18b84e7177e08ec4e98260831b059c02a8317006a11bc01b803907720c8423a8231031a091c28084ff08b60be415588d907f620da155c317063a0b44155888507f620b2155c2ab106606cc41d42ab8d7a228c45f88b908920aac10f87868d7b0fec0d988f0848f0c5c190823111aa1aa417a82468d5322d40d988ec831b0c5c1908167006a00e411880550b6a16cc26a84e7031a235459186a882cf0eac00e8065064211e435e81671212030403a46bd803a0eac033806506420c5c18e8475001e1f4c0b3890901821ef435e80df0296046c408889d11a223a40d988b082cf0eac00e80670772119c23a87c5108a059c61d47d387720eac06587cb96a61f1647e890d075a248a3dec321061e063c0ca84ed04251ebe3cf84f30a2222d40da88d487730ee41d58b5311f91ea64818537118d0ee63d283bd0f520eac1dc87af0ff51ed63f481b70fd91ebe28887fd1246032c46881b711611ea63d283bd0756308401d87fa813b0c8423c830f0ffa027403380cb00ea084c007826b031d1e96495879f89ce1e7a288c5b50b6614423cfc5b50b6621ca3cec023040602ee05d8b8c8a6f16d42d78536805b16d42d8802c8a6f081429b479792560edc3fd477b855e11243bd477d8ff624341d888fc8ef708743c346f98b1e1142379c90d075e23f2376c5b50b6613cc26a46eb83d626c2146c03905191b9e0868c9b022519862f28c7a8bf314bc36745f7867e05aa1a3c2911729038e1a3849501c5103e1b085da861b0a4c41e42e785ce2baa13bc04f04ed0b9e4cc83b115bd0b9610184368543080c33042778a02147205ac04f0a02339a028c59d1585013e28d87610b32167428d84e709c2139402780b50eda243c1c285990b3a146c27384e109ca013c05a876d04ee1be4028832d054203842bd82e5199a1c0c38e849105b61ed42c9858d04d21f4c3eb86d70bc612a43be877b15fa31ec0f7868b0bf20592172c5990b3a146c27384e109ca013c05a876d04ee1be402888db05b60b942c682690dae0a74186830f05ce1bf437385e304961dec57e8aa903de249458880c5139d0b9617386ec80a3236c3e08703182e1bc402882df0f5e242c033803700721faa13bc59909ca013c13b879b05ca1be421f82e70dd603f4388817f0ca61e92172c277009e16642ce851b09ce138427280b50eda1e74172890e84ef16642ce851b09ce1384272804f016a1db413b86f30f7909de2cc859d0a36139c27084e5009e02d43b6840f0f3e1ea43cb85f704ee296a3cbc59d09ce138427285990a36013c05a876d0b721e5a3d4c5f705ae1ebc2c687c915fe178432987c48f3f16642ce84e10a36139c272804f016a1bcc3b647978ef609dc2fb477b89ce298237cc5990b3a138428d84e709ca013c05a85f70ed9103e2cc859d0a36139c27084e5009e02d43b6840f0f821bce17085f7923e2af2207c385121d02d664280d30932174c2e185c1092a02d43cd87790f7a1f041c2818b149d02d6207871b0f3a1f2c3bd82e101da062c03e8a0f016a26b2207c40f05c20b6c3d2879705ca163456f85e50f51103e5578a4505ca062c1c2877c85cb0e143cf41a587c60fa455c80c71375013e027859909c223fc3b6404f89c2139c2ce85990a02013c49282e5123e24840d681bf123600e40d28257124d0b962cc859d0a36139c270804f124a01a43c485990b3a139c28d84e1009e2494034891f124206b42fb891a820305f4383404f89c2139c28d859d0b320b94027833d0de604043c2840f0ec5040628d806909ca13342ce85990a0210fc0808147176e1be43e6841f08c210e2207c59909c2103c57d46f986f618fc1b08596881f16642ce84e70de6146c27082e500d224142af840e8de7167427384e100d6013c129833d125e18fc5e44419895a1f32027c04f0b3216742738914809f16642ce851b09ce138417286f9009e24dc379404f89ca166432984e109ce146c499876b0832013c49bc18b14b5013e3bd86b9081a013c4c7493389ca166421f84e109ce146c2ce801b17da24da37cc5990b3a146c27384e105ca1e14207c5990b3a146c27384e105ca1b043ce87a5081e106457846f38efa157c57d42e580d6096448a86f31266) (q (ReplayFast.packedGroup 6 0xbe0178a9882e312b42294167953628fc0f789b682c70d7c5bb4117892e12fa083c449135103de56c83fb13fd01764fa805787f62a8a025c3af152900e60f489ca806b0cec1be40338bfe082a017caa70892288a016c4c919d100ae29185490a69005e0158923002e21140168573005d00b600b802d09e60aec2338475087a30fa016c8e9002e063c1e683cf125607443fd402b802e00ac37685070a1a00d4262845b122500ae015802f005a145408b8016805700bc015801709e6119c23a8381007100be61f8016805b00ac00b818f07a224aa015c02d002e00ac61f402d805a005c2798057005e1fdc3cf8162805f015c0168017005e1ebc46581cb11c500be02b822c805b00d420080170dda0e540168b53005e116c27f83da805b0e5420080170dda2114279846708ea00b428283db18761efc1498038805b005c37680330096235427f802c8097005c376803300ba012c27f81b51169012e0da804a80bb1ffc27f805c80970fd445c40338a2a005c42280330f6900d600b84f30096015c07b803502c6041c3fb41638fda1ffc2888162820f015c02580f7006a1ffc3f6810702c706dc3f44107809600d400b84f30b6a16cc5bf805c806b005c21b852d06420c3c02b8213020e00d410b4107802e10dc2968321061e015c1098163006a041a0b1c16702c6245a0b3c017078a2d4a0b1c0570a5a005c21b8321061e084c00b818f078a0fe44218035806a02e45c240f7802e012c376879f09fe0f2c07b410787ee063202bc04b002e1bb45a9805707a21e7c27f80f78fee01761fa880280af005c2008c3f05ca2d4c422832108f2119c23a805d020e0f6c05f805700ea03da083c40108de119c25e8017108a0b9461f8107061e0c74015878d02c5045e5ae884480bb005c61f884509e616d423c832308de119c2ab805c8097005c2008c3f00562d4c08b86ed09e6146402583db0a220b4208bc18f08de005c27984670b6a11e4191804b080214541ed8557108a30fc02ecb5d0057005c279802b08ce11d41bf4039857610f2019c04b06420c8c18b87bf039e0a0a016c3f511b1005e00b8033005a1e7c47b84c507c6244a016c033121a00b44958039120613b429b851102e100e600b83e508f211bc2338475045100b647e83e3002f00cc49184fd0a5a00b400b8039122201743ff403989ce1e7c3fb83d318a22efc0b38117122d005e01684fd006600e42da85b3032623dc48884db09ce088461a82ab10c6246400b862909aa13d427f8501122e247429085510bd50886019824704410a362da85b309a908865b388e30a0a06e44554193805a1e9204ec037182900b6019890d013a00b449a409d9246027411081930ff6074447442218442064c27b84fd00720a343358b3905220aac157830d0fe620141f480170fc60ab43f3430d85562ce427e8039037a229c45d83e9002e203c42f82ad84060d1a155c5b30b5e0aaa148c7ed055e1f52146c4fd09ae0eaa110c19309ee13f426b8033007223dc46587f70442116401c83e91032080c1868b9512320a4400b8862844307444714193806601744864117803a14fc01c8321062e0a3436a88ab108608ec110873080bb00e402e409d924613f42968117055a007401d83c90ffa03040b3809d074e064a157c46f08ea205a156c1cf0ff508b628a87be822f00cc486405d87921d82019c4d90b6a16c428b8cf5045a0f8c1f28033128201744114033855e145c11683e5022e00cc02e82ac8067145c157822d07ca00ca157c22d07c60f9429b88250f3a0aba10bc5b506420c5c2d88547014a142c1184033822e0fdc27c8039109e18bc41b850b039e07343f2883b179a2d9442c882d0cda00ca08bc217072a149c33480230d2a227c0e781170fd11a560118217072a06f40db87ed022f00d405c81168cd3204c0db880e8c5f213441b81b71065145e1fa822d098a0f8c4a2422d842e23e428b822d1202139c2da85b30dc108b610b88f907ea0fdc483883f0a4e229c0de81b70fe6231c05f822c8a2f0fd448342299262017411444fd898a24c226cc217124513162da85af110d116e1fa8944855f0fdc42742ad87ee2022155c4f118860a4c3fa8578842f0abc15582ad11d224ec0e881bb039a1fec45888d10a1e2fbc10b893507f62122155c2af05560e54495893b09f2166c49c847508ce10e447e892b09b200e449f845b10d2116400b445b807216bc15d829113a213b449885b90f9e0f640b3801d052205341dcc06302210eae01c8516855f0aac157892a85a322d40dc88ec855f0abc49a84fd007216d42d885470a160b4433483ab114e136428b43ab89fa00e40db851709b2135c3d442d1807218bc01988b1036e06ec0de87fb003a21fc46888e901963022157c39505560aba15dc02718650abe2bd80390b6224fc2e687d107b216841c085a6855b24ac155c18f048f139c2da85b30a3213520c7c0390ec1059e190830f02cd00e60c782ab0dda141442283ab187600e41238c350ff623a40dc88b0855700e41dc877c848f119c23a82ba831f063c01c83b90f2e24420c7c3b900721fec1db890c82c7131434a86ac80730ee400e816310ca211401c86f31221059e06380cb042500e60b18845003a21940b38039031e091c0b88900848f0ebc495418f8772058c422801d10ca0654276818f0406091c1d7894107d2) (ReplayFast.packedGroup 6 0x138442b40df8632037c5c141d983b201d23d4c01f003610ea39cc03700761f320d4c1a908a5049e5ce808d024d06360c68a4114ce06c454f45c3812e1ce222ac7ad08a9049e43b812689ef170c27b85a2835f06bc3d481c5037228da0d7c1af14d90fde2c783f68f5f2ae40d68a7c8f5b30c422843398eda0ce438341e38992078a3d5cc2b08ad154e0ae8b4c831f154c0c747a9835e25e21ebc3db07ae013c1c94137943a263409b8a2a8c93118c3bd864908a117862f085e50bce1f7a2f0c7c90bc21f1a3d2c41f18011e7e3d683850f551cbe04b872e8f3b2e7404a4437871613bc21b479786aa0d443a8478d88aa11440908bd28f0f30ec10846bf803e00a40a842db85c20b6c35f477d96a613943b946978a360e4a265c4cb0bb6177634b85dc84e309c426881a6859b23945d082cc8ef7118c61142958b420a542d34777970601d22c2c5190a36135227bc58509ed1d665d08c4916591cd6090873488e3166c1ea43ff8d5e040435786f90d5e0ffc36a84708e8f102c5b64735823a003a1ffc3ff0e631be435743ff8a220ffc1578c750e5b1dbc381c5e10ed90ffe1ff86ae8df312d45b743ff8a220abc1ff45ff801e13f465e43ff8e6e0ffc3b7451188e21aba244c58b0a22115a238c1870eb5087e16c821e858f0b1c244430f8f1211c418745eb815631342f584cd0bfd01c6038888e8de7002c00181108773006c1dc439d8a320e722e9c34b07dd02de2e980b68ddb02dc47945df8dda1f0a2c4c5d309f222242ef858911e514ce2c185de89ef14cc27b46ed8bca1f62370c5a304ee16a236dc08d1709022e1a4808a8dab0bec5924201812e1cd20fcc1f904020c9235ec0fb02a51ae606f800e8c8331042f68b0087ff0ffc320831e8c070d84301430d861a237c19046ad98c612221cec39d07b11aa6277838a848f15cc123469584ae1e22137c26f10291a262c785a28d0b2c6412f451189ae321428484d70a461442275c0fb04d6325c1f3812100aa0542163c2c70971136608d811f07cd03d607a8bb282e70d3424e84d902e600a4029839309d617aa1bfc3ed06fe10ba33ec495097d19b61d083a30992000c1c7442d8c8610b2008c255002106de04b8736831b06340db466b869a127444945c9892a1722334c3e717f601d2330c0ef07cd197e010887702190dde1a683768c8f14b4642463983ba01d20d7c639130606bc5224639835a06e44b74631804e2192317c26718fd14961888b1e83831eec0168c84836b13a429284d4807b00f40da81c113bd18a6242877708bd1896013843e8baf2cdc45e42c396862f242eb42bf85860afc1924601811e22322ffc4d30a7117e61e989088bdf013c42845eb869a1fba2ecc4e309c21702096c007000604b21f1c0e102c900461b181d7046206742d7834b002231c40ae886680230d2c2d7836303ae00445af83e28acb0bb42b245d1845e23aa2e7c2d910d50b3617982cc813b006c04e432186ba0c822bac017162515961b18564886f1c9c2ba42af86c208e210ec703086e0aba10dc23d043a282410d8a8a84bf0b54133825e8b6b0bcc42d427f8bc2075210fc2670e8d05ce24e8172843b14fc13f821f043a27ca0dbca37036e29622d9ca49152207a44de41418282260c0a18960828305140a08a148b030bc40934135826a04ec0a08a0c826b258409a896487cb282c1f2813d12c90bfe0a2813b144907be34086850c0a189441782ff06e5073e0f781ce8aaf032c2614551892631a2159c57f056515261cb8760859b048c16642b384ce0aca2a3c5f90d7102360048003011914de1578b530e0514c6249856b0b82136c62c8652853f09a4175829e816702cc18f45218b12151447943f58b5a0fd430d868b0b9d0f8e0eb833304aa08c458e83e30419145e17c8152881f12bc2074515887a33cc21c4347868e187a288c49d190a0f5427c88b28a17106c21e4507895e029227ec05f00b2003a036c06d00422c2227cc34b1112174c59d84f78a62135218ac58d062913d602083a289e712b45ec44ed895a107c37c44db8d1203aa26cc0250c620e4c1f0c4ef0b9101c6292807107c1135e258858b0bad131606086d489470bb45ad4481883a122c3ac4479803e0e32165cc030596068222dc3470cf111666328452882f14143d943fb833e151a1fcc31906160a6a1fbc04f0a390f9e0428be087cb282c4af813512c50f8e2768cee8757001c5cd43a7874e0eac4e483e313810eae1f383e915a50e9e57889cb07ca2b5a1bfc6450c710c0625485ad083a120425c865b0d0e1744180864c868f1a1c18f433383ae095411b4323895e175a186c35d06190c861748b5a84ff27e413f8aac861b0ba461741c38cfa0c340df81c3035629ba186c30d035a200218ec89700d50c5e1b085d8861f137c17d8ca883ff0cfc0ff430d94ca06c4547424d849a062c4d5416384a6058a172c41715e50b461b08ca0858f18ec32f42bb80ee1222157c5730b010ab60c5824b14790aae2f78c1082e70d340b942478676091a148c32d0c8d0a0e1998b1b08bd091e13482e9053d08b613482e906ba0b1a114c4a3080a171a110c2f70c01085e17c80611955082e252866081672dac25c40af8166254405789a2816702cc056895c83df02b4057894e839f256c05989a0839710442614193895a11420c7c5790b5106360e181ab14fd))))) (q (q (q (ReplayFast.packedGroup 6 0xb9210bc1d50e99034e12180d30b6e0a7c644814f088a128410e82ab0956085c3958761099a102c25c421d853e322439b80d3043a30f411e872b03a60c6210ec29f043a12ac644814f09421c1c3b7876306021d3218cc3370b6e181c340852f1366155214fc0d3053e136439b429f84ca12ac07d85f7161a118423180d30b6e0bd419d835f053e10f440581570a2e0c645cf85d7047614fc3b7874d0c0e12941ac8b2681a7034c3b644cd8cb61974343867b19061d3c3b881d50ed1113602a86670ba90a7e07d834502b609a41b1835b053d10f617c80fb0bee20ac047843d0262180a155c2eb0555112e0128bfe87bf2cdc1ef81a687c7069c11a4297852e2f5a1efc50f08ad0ed61da8ae286b7206c2b2433585ee1134069424381661b8a0c4c4cd0992165a0a7c76708961cdc01582f50ada0f7c01582f50486053c19d82af0e0e1cac0c4835706b616d43a8418982b21cb424181d300fa0cd4303876d0d0616ac2f983e303110f7e1ef802a848709941ff802b196a13ac121418999060cdc29781888adb11341ff44eb85ea32d4406872c84871abc39582430ed9136635782430e55053e13580fb192e01fc04283e70e6a01540a7444d84b201aa1efc2f50ada0f7c06942658e0e05f60be86ae83eb016c226406d80da05520c4c6790d0218643028265031207d2243c75b0bce1db2225c7670eb600ac22584eb08cf061c357444b82fe1c1a1fac4090d5d0aae134834501f6325c26c82aa83ff2c3423380fb02b60bd419d835d04d207fc0fc8c04845b0b2c116430183aa15fc34685f1090e056420e830107ea112a210c5870841006e010801b019917d602d814d0d7117962dc89f08bb7001c00181308ba317442ed81c7035a2a222edca63037628ea2e8cac5149206c453841bd837a17440dd81d112f9174654481b9133507262e881c9038a071c4cd41c9930e072456245d19492298c0e88972837b2b144c381bd14e1173e35a898c8b8f00a41c7448d97721b142bc4005800a2372171c32d05c61232096c12d172508563938214875b0eb43b0458980860552211c2590f110aae2ea814e84db0aac1d240f384da03cc21140d385ee0d04418856d01a5151617986708a87107c28a4305899e1514376424185ba13da111c2670b5a088c18285cd0c2e1ec20f9c25f03a6090430886050c8e07ca29ac25503ae1742291c08118e21cd402a815489ef0d5433244d585e613640aa43df86960f7a24dccc701fa13640a9448d891a2c3a22dc37108b511462288aaa88b70dbc548445186d62b2a226c055001d10f6134882087fb2744603815687bf1a2427b40b786ce02da078c0f101fe003a1b2cba716c502de2c484611972176c2a180b684df0d942c68b6305e611ac23085450a8609bc26a85690cc617020cdc4a7198900ce0ac819b083a00ca1c3c49308790cbe638821083bb0c2c0ee865885b30b641d04215987e0852152c3a5054a1aea16cc4f505550ace36c86ef01da1ba2155c509174208d20c2c58b064502ce0c28483005602cc35e82b3069a32141ea855d09d20aac36e8cb10eae1eec07087290a72148c31e83ef16c61cec3aa8745065e224416c82670be90aae1b0806f129a0aaa037c3610f1e01ba159c0b30d7a1d6c1b0802b067e0dec178812b05ee1d9c3b687310e7e1d3445781190a761cac454852f03162882140c33f050102ce3b780b30d7a087c01583870ece120c1ea855d069a18f444a873f0ec6224432186150c7e0acc3a643878e5a02ca18bc3610b1a18fc178887081a7114406940b3830a02ca0bcc24b0e5502ce0c181790eb602cc25580b30d7a0c5c03783de862f00ac3b3872b080a12842e3876c856f0464353406f867e0d840ad85b1190a32c459883fd070e07045d3806f062e0c9415b855882f31d6c0598179089a1cc20bcc1790d42096419e8692889b0d8445740b3830a02ca1f5c24f0f0502ce05983ea863f196c343831f0f2902ce3b7875b0d7a02cc015874d0ece07542bf85cf02321a3439f85f1057211343b140b38d7a0cfc22d84a501661cda22dc2570c1502ce241840501650fc637e85e50de100ae371802b07d7060c35743df869a12745988cd519620fbc1ef42df8e5614bc3b642ab912a20c4300402b830a00aa143c0990136003a114c38507d5087e3ad85e50edd00ae3ad802b06be095c59a86bc84371cac114876c80571eb4157802a834314bc356402b8e6e1b8c3b781830f5a1c9419f802b0e0632141ea8cb116621abc296856d0c7e038403b87bb0e7e1d34304872a8057060c357872500562cc403f87ad0f7601dc658849d067e120c39581d3112a18f464f863f0e7e1bcc05280a70a5a0684197840504360fc2015c1830d5e00ac22d860680571db43d68725067e0964044849b0c1617dc3b1874d043e1cfc17b82ab050e1b5c0158535099e068c16f886e8e4b1b8c35ec1790e0d1ace2a0876e8c0f1db4641872a88a30c4430341a9835211422e1c70d0a821c9223ec5c30d6500f60ae847c806300f4018460385ea1af2159c359056509be2c3826e89570cec30143f589560fd20f7c32903dd0ace08c82b289b7124c26d435386a61cda312c08704222d4c312479981ce1e623d6c75b030a1b8a1efc835011e04420f0c3df03c118063008b308f0316d43c045958b2a2202289c58f0a2504fe09f8a2a89c3) (ReplayFast.packedGroup 6 0x1362080c08900ee021464e814f02021cda0a7c5e30edd0406044807702d6188433d80fb88be1d8a059c2830ec9022639b80850eb6327419f876f05de1acc07d874c80ef1db439b834d00ee0da40428c570112172c3578249190a082408b850701461acc0db89f68113021464e876e810b00ac3b540778eb60c3c3b6402b848601dc0c3802b01121aba03bc085016601da042c08500ed02ce0b08724810b00ac044817c80ef090c03b802b0112099203bc75b00ee0404206802b010a04143b1802b090a022404283ff0ece128425c865b0d0e074c059873f03fe087c3b74101880a01dc0158085020a04043ad808907fe1d9c25084850972196c34381f30316092a080c02b011202141ff876703a61b2203bc14f03de01dc0c186fb094a00ac24187c703ee102418f84b880ef053c0808077029e088c37c4077829e07bc38c81830de232c40708b3100ee335405484a50056021408280ef07fe020c2068767090600ac05981a10972196c34388e105e605e20a7c1f1029e1a820f8c1f1029e1b3a0f8c1f10446090a125c02b042d07c60a786c683df02cc3ef80b30e1207bc0f881830166088c37241ef829e07ba111c02b18ea021210fc27f0e9907de01586d5010907ce015808903dd07c605987c883df1b44059c02b053202cc28841d3894200ac314416d82da1aaa04bc69b012e1bfa0e0c24f0e5502ce0158299016600ac13c80850e6102ce0a780b30e61062e0ff86c081672864059414f80560a62059c361005602cc19f837d05320972059c02b010a1c92015c0b3043e092c0a786f9005505fe074871c805700ac34c414f805605fc187814e82ff02cc396407b80f60932059c0b3030e1d6c059814f05a21be20b6c0970e65053e0158264825300dc09440b380561aba037cb9513a205b2015c17f005605fc059806f0f120bec12c8257029e1e041fe84b7035e032c3d78a5682ff01bc3b340b3843e02cc243829f093a0b3c0f740b3890e01bc059818b0f4618f40bf40b380de177c243818b038202cc37b41c1838205fe0bf8720838309bc24e83d5190a0b3c3c981c10aba0d943bf81f30f6d062e3e1806f80de1c940c586950501062e0c5806f0e49062e140818b03a60bbc1a0872c83a7062c14081d30e5a0cd439f41d385021e2412c823d031601bc39684df069e1cdc383815906621dbc395874d03a60b5c111418b85020d8464d82b302b21cdc39f833106c2326c39f878905f6137c11e825906f61db43958309031607dc3a6418b8316074c2d5835704ce0b5c0f885b904f90ace0378706850301bc14f41b58bb60b920b4c2b30f3202de07280e90e2d01c65f483a300830104066406f84860a0464283d509d202dc3dd853909a612745fa861300de16bc0ad8445096a3204077842700e102de12182810f7602dc6408cb503820aec1ea8c850ac206d465880ef166216bc222842702d212d425942bb990a0f542ae83650eb61d3439b872b0e7e07ce1938b31196201dc07081f28503090c39682d1090d077e2d5855f0ca102de15d8281190a0f54274834d06ce16c40ad863d0a4202dc2b081df116e23cc5b18559196109be29a8cb504dd0a0614084868237046c5f94229833618d411442bb8502178464283d5069a12742d7824b0502056c22284b507e205bc2b081c1196206d4077835885570d1c0b542998112090a12fc6b30e6d03461b181d704aa0184079825f01a208c40ce8c7084bf026c04c8061168203cc143838919a210fc1ee8123053216643bd42458a821e2a117c0cd0422016c0ca42158b161e3426b416b864e091463c4089810a108c042829f0a3e1eec044822f069205ac08280e104be1e6c3e087c709021f0c10a82d70019097e14f808501120d240b580e1020a08bc3dd851f0e7e1db43b1845f0abe120433f87670c1e097c10ac5450e9903ee13380fa83f3310410a400d891618ba004c0090019005e00b81f8849704cc059420b88c21922006c00d0cd10216042872a82f313f4585800e810b0aac0bc82fb010a0ff41054039807223040f686ea8073296c01c8aa080db01b40ab421b85ae1d32105c18b14c107de2c68b63062e0b2408f867283431d540fb875282f31d6c395846704360a7c6588b310cc201540bc807f190202140d041f78906102c1c281f70cba12e422e837e83ef18dc1f641a199aa1cd45988077196203840b9834d093a12240aa82bb05e61e5c169832904161d841638749049607dc43a81a0858f102c25a838508262b4a15dc4710735082e19487430e7a129412583730c3e188c343865504161d1c18c41ef916e135a0d0c68506a105e614f82c701fa2ecc03b818716ea05e435881a10d4505e614f82c701fa2ecc03b808505762dd419b876d0c0e1d3429782d502f207ba15dcb750e82320c340863b0a5e03f415d8bb2860b1984658426f893a0d342e285690ac216c40ad826f06ce0c140ef85eb19610b1e3b382c70a761284241876d0ec6181c2d5852f083a19e4496864c86a30d4447d42c7853e2cc403b8c850a5a12842418405058d0d66213888e866f0bcc24d43198af60e6c3b0430182aa0b9606c811281e7046c07942ad85c20ab2155c0850e7d087629787c681f70b5c2be40d3864e0b5427b40858906090c10e80d3192e021403f80fb068a0be42268caa81a7034c14fc70702fe1d6a10ec4b507ea)) (q (ReplayFast.packedGroup 6 0x1c3a0bfc73f01ca05fa121c9c315ca0fa456642239436088c50f423787161c9c1f0404b953e012c54c4223875e285a10fc62d097d07e6030841101ad06e60dc80a483ef0ecc4c841d1877e0ed2028c051010906c656381b114e507160188847064506e6362816f80622efa028c05104b22be407d416b848a1f220a2c25f027b2afc09e8a2c8287118c60d411382de050c0b5405180a21b8a07dc1610e0d03b609e814512cd014604281cb04b21d6c0fb8763037207dc07d81ef010a03b457c823d0ec2088c089876d05a601420dcc0fb03de07dc0428af90e360be4089c385086e2abc4c481b903a2071453a8ad517ba293a07dc1f70ec6095411e81ef03ee021457c80ed01f620a40fc83530e7e044c16982830e6e1db4155828b0edd044e0ab815501b2044c013877283f3095411e81ef03ee021457c80ed020a03ee3b080fb16d20b9a07dc76106a610942f6838b0e4e055c27782d317fa1db439f832706e6188433d80fa81db09540f781f7010a2be411180ed029e1db2076c0ed0ec104165a78c310016000c0aa815105f2044a076c4af043e31a4362810503f2118c5df8425042a03b2114c4ef0b91088e24a80e30bd201f210fc4af06460614082827704ea10940fcc1f907160c1c2654217991a02120fbc1f70206021407e825903ca124c634875b191a01ea0fbc1f701920826261808483ef07dc0f78255010a10440ab81511732033c1798bbc83ef07fc0fb8007000602140f7815702a20bcc646813083ff124c04241f7810a12fc235856e81f703ec39f41f388ca2fc20f8c77b172d07be2ab808483bf015402d80c701821ddc0fa419b833610b20edc45b08a10416257831303ae076c2ee8c4a81db0e8413a8509064501460bb86e305f2124419580510e6e0d4c33a82910c42157433d81050b5101460bb86e305f202140ef876f01da0d9c625857100a216a20efc1770dc6077c195835509222c3c0bd86af0b6e095416f41df85f22a320eaccb70dc505fe0bf873e81731c9c3c3406d817201b20e9c7b30b12069a0e0c35f067609a41ad829c8357089415f41a3801a32fc3b341a18a5e1dd20cec5fb0e15066608c874c831701f417e418783c62f9a0c1c14b0be905f61968b0e82f30f4c5ab417387a2007c1c8416f943e284c0d88a1082d7291455d8165836229b20b0c1770eb504be57b8adf075e2baa082c05110aa1d2a018c03103961aba018c3150a32146c07681a3015204bc0b080e3020a0454659826303220f4c39780a30061058628d80ed0e6e058409783150a32146c07681a3015203b43ad876d16e2103c0cc8bd10b32028c0db89f30bca27ba0b0c3150e9904be28d80ed025e05ec64e870c825f146c076825101520da413083150a32068c0db80a313d206643a640ed81da03ca082c49509f103ce1b38c4a81db14cc65d40d3860e303a068c23d0b6607ac0f689ac805700ac29d80e30ed5022e24b854a80fb00ac3b58033806601f4634849308fe0a2c0ac876d0ece1d8c39f84a7083a03b40ef407d806631a424984c3082202cc14587210e221c8c38d871d070a0e5c2af8acd0d522ba2019c07b00fa125426184bf082211ac24f808b0e0e1dbc2d687670ec600cc39f407d8ede01ec3838767095216b4194876d0e7e178c3b6849102b207943038c870d061d8c3278493083601f203dc07b0ecd02ce62a83a317d221040a84089818e217203dc70700f61dbc2d68088811715ac62f849881131cac2618411080212542e9834b167614b43b0876302b2123c114407b8ede1c1c059807b0e7e12a42d6832b02b21db4395849101161d3416a82670afe034c0ea808910961a2c346855d0ec6183430b8493056206ac13d80e10a16186a045c2e105e6095404584110ec20b6440f408b85c209543b68491095216b40ac808b0cf21a1c0cd864d18f61d8c22380d105b22ad2045c2550eda0ce4348845f0a5a15743b180f301a2189404540b380f61cfc1558736811709540eb828702c231c4045800e80fb124403e8c830a5e1a04341863b0be60fcc3258164810704bc663844b098d01de2e7807715de0eec56a4077877e235a037c0ef023a054202cc00d0ece00fe65f8084801b00ac0068cb70ed5003639f80771946021424b803f00ee00340ee816f010a00fc006817d0eb6327402c807b02d501663b8814f02f100363ad8085092e1e1401f8c9d06920a9c0828b0300b203840b9806f00f6003416a874c80df01bc3cb80830fbe1d3412880b282df05bc66383071056098c44d417d80ee2cc464288b706ee20ac016826307c505ce24b84f902e60e720bcc75d0f2e1dc4368874d07d602ce16a80b282d71db40bc816a801b1db43a6800d0ec505ae0b5821682f31d340e080d281071b0c16d86d3001a1b2a01fc085092e0bcc08b84c308d600fc07e8105198e10ec0ab882b181901ee2f1876c80df053c3b8403f810a130c1798077193a125c3c2808303ba05e40378263007e01ec156872a80f7098c363807b0ef100fe179836310562e1401f823116562ca40c785790bf2168c162815482f301dc1b188b704c619aa0b5c68b0cf6117c364408b86c601d411882370a520fea041c2a70bfa022c041800b02f105861b1819d0cee1fc2080c325189a09c4595852480ef021403b8cb70e7d02263f085ba80ef022403b8101010a1cdc64e814f020a) (q (ReplayFast.packedGroup 6 0x32c028853b0379010e0428c9303de010a067c0ef1601010e04286e302aa176c13180db046e036414380cf0822010a0cbc30b165208ea021c051046e1b840cb815501b204c402181b50a7602da0dac08501c6130c0e580cb019214c40aa8237166206d20dec2df037909b613180fa84c3098c028821d843a1de2072c71f01ca039e3d080e70e25035e620847901ad096e176857311150946230846304dd06060c086ae847325fc0d98a9484572a7c54a81b11531088e25688e6843f28144ec8449140108565a283de801b00343b3417b8eb605ec383420b800a0e3a03dc411010901b6036807a840b05f424587628127024c06741fd86760bd418e41f78d2e33420c1c3630945057e17d803282bb1dec2f4414d82be057427e4059895a130c25f83c90dbd00ce02c8707006605ec3ad403380661aba0a5c4ad03ed00f6249856e8067021402c82f9007a00cc3ad403d80620184042814b03d607f40308085029a12b402a814b01960304632826d08e61dec01e81df030507f604284ad029607de22984630bd107b61a1821283d712b40a1845903e1079623282508307097c06d80a5047e2a8a02cc08500b201fe0a6849716060c2458080c700fe050c0c141dd877a1d820e7c4030ec107061db876083670ec43b041b1875e1d820d7c2e903ed06160eb81dc802f072c00b40b9988202e20b9c0a900b105be122856682d313940b940e381c6021209fc0870a4504be1468632825b133c2648187002214e2085c4e50b8d02be1d58b928063021466481850062162c64685e90986037c3bd804516a216843c8848c806300c4042409d827e2ae2018c4b10b160c5405782950062027425d8143042a082a04ec58b015e0a54018809d082902be1578cc9015e036e12d805104c102be11c83070622332418a84b1015e0a8c14d859f05860632057c239060e0c440c2858b015e201c0b785a6815f0a4c2d08031188d02760c2858b0bd2037c0e58b150ef500d6273869c802f005c04e8035015e014c1ec40af81b2113c02285a705f6160201ac5a905f60bc417b808901b5005e0188035002e1e242cc859d013a042c64d891506be0a8405180ae821716745a2809d0c6206ba057c0a5015d005e28d859d0b3200c4044812d0b260b042ad83ab06ba0364085833b160a0a7434f8205164a005c052847b0b7d04b604480db02561e742498b99079a1e92044ccbf191e04aa01ac03505f60bc417b859f01b632fc04440db821e04b42498542806b04bc1af8c8b164a02442d1809d0a32036401a84df01b622943578b250a760b7c0e74035825e0d7c6458089036202540978b2506be322c04481b1021e038c29d80350b4612b46218003114a2e740b48565038219cc23b846908f6195a0d8cb99078e13ca0b4c5190a360a344408b5b0592161408784350636149429484dc81130eac044414592b2254c0d68954825f027401880d9098601ac1e380a504ba0cf431f80a301be1d9c098812f015f02bc357412f80420224006808c81bf12b410f40af84be02ba06dc78918860d7c5928ca109be274c29d86e7061603ac2b1846d0a5608ac05bc2df125d022606c812b191e0c34085407b96a6234c37a84330aee0e3c3d4854e803706c45254011810a0824208801b00221e445f4401186960fbc008801b00961104042820905160d2c208827f0182031c131876115f2091402881e5045211b40ec8b3b016e01540a681df01e2036c044807b0626075c0b582cb0a0e1d541c28ab1152e06cc53b40b7810a004457c80e3021d012e3c88084802302143c881eb010a082400d828b0696104413f82630ec22be4122805103ca2cec2e284bf08d60044025814b016e075c0fe83f90a0e01ec0b58755070a2ac454b81bf14a102de00d8209010a09141a58b3b00a2038c044404b80aa016c0a980df03d900460428209003609141a585c516760a2c06080510dc602dc008804b082e167c0a28b490469012e04282090dc6006c1a581eb082209fc131876115f201440254011816e021410486e3003609141a585c503d60a2c208827f0182098c3b08af900a200440a2859f0097038c02540b7810a082400d841102d1012e0258223016e0dc40974169806e05a20a2c0a5028907ae042820900360d2c12281ea84ff007c0f441eb967612fc00a8a5c80370d2c1f7801a81ab0a1c11a401b83d6021457c834b046e006c071830101a908de0ab81410dc507ae0428c6d06960fbc11b401b80a2009c0f5801a846f0914042820908220d2c11b8af9045212b43b080e30b3e10941d18c550166095e1198256845319f4042420d82a2095a09dca2d027626520f6c051018e0e04106413f827e26320f5c051010e2d54002407780ee0f743b041e997ca08a41c740b7826602da0b3c16703d226bc0f589c483d307a40f68a5483a30f6c0e8427d884a1d8213dc3850ec109c62478c3684df11542d3426790f2220a132c7850109098e3d3808484b31544042424f87161c9c1274257826a1b8a12ac2b70d99094623684be849f15a45fe424d972e02120e8c1d10ec1092e0a18084849312f4042422d895a02120fbc26906ba08b2036c41100d9035606a86e2830701540c141d1919207440fb898a83f30e3c1c684ef09b50356087814080db07e4030806d01a9091624a808482d30eac03340d181a2207205bc169016e) (ReplayFast.packedGroup 6 0x1064042415d82ba02120b8c171010900f601e808482df1d7c042416b84460212036c06d0109005e00b808481130224042416783d602120b0c3870109056e0f2808481bf037c042415383e202120a8c6410109045e08b8084829f0c8c0424143881e021209ec4f3010904ce2838084825f1c54042411f83ce021208dc4290109045662d8084822317a404240eb81d60212000c0010109042657c808482032c0404240ff8a7a0212079c115010903be5b8808481db12bc04240c9897e0212014c4970109004e063805b00c2003c5fb80d900262a844db83e91525004e03080d9001e057c03580c700b613141b580130a6e219410881670ef1004e030800f02be01ac02d8bf70f82004c60e827b037e2932009c08500c20364014800f02be01ac02d8bf700aa004c270821101a608bc28e81c50aea0ccc064850102d62b3c53d8aed05521e7a06cc01117cd02ee0a9815f02a100b654a81dd12fd0046016801103c502c65cc80848157064c04240a9833a05d42a3408f945228bc2158a0c80d30f6413e40418a1200fe1d2800f00760102010c021010a05cc01f86e301521d9c0588069191e02240cc89648043021424b85e9010a316c04781fb04a605cc37181e700423274058833f02b602ec1ba811708de0a141038553022202ac15a812a8157130c64e825f014a079c09d83cf0ca6323c055408f991e023a05dc0a504be04f406c81291329023e054825d06be02140f38c5b0042125c64e833f02b6322c08b80bb011e20ac0c2846f050a0402071c147107102c604280a9009a068c371402f805e02c410f40e182f61aba004c00903e902fe21082f106ba0cec2b98269160a091c12d8109061a16a414e85910bde2d6460e80bf0ab62c9423d81b90b7d036e06d81790a32074c49740db831e17440e484c90f65035620e819a81972b2455981b1156d03261a1821301a6230c5c140c583ae1d6411840c3801e035205fc6d7025d02ce2a48ae28127003c546836f1551022e41481a8805313fc014407f89fe0214014c51d17c6013c0144077862a0212033cbc109922fa401d801d189e0654033826b03ca077a028cad715ea06c45724047860e083a021c1b315d500d656d8ae90366265a019c239153100a619180f30d89003e00780290ecd003e0428cbf001d00ae598853a801f09b40074029805600a4383876d010a324c59840298b6e00cc0078051047a00a416f803506aa178c171873e806b01442db803305be003c39f876f09f609643b1403384c61d6c071802b010a00cc01a8269062a1db40a7870701c6014404282b901160d145ea82df0ec6038406480c5083a122c2de867f0c8a10c4217855d07060a741508076806b00cc0718445001e04cc028812b006a1d3c16e811905be14ec5134035888a003c099812b01c60144042823d0e0e125c15c8bd505be14ec3b180c9018a122c2608797029e03b40be4033801e08f416982ed00660cb401a82b904b21c04384814f048100d60718051010a08f4383849718d20b7c3cb814f040900ce071876c8057003c13181608053098c3ad400f84c6021437180330056003c01a82090822032c06180db0a8a01f4014804700ea2e84021407584fa2f94085404784c6036c0428261051601d4023812d04f901d61b1804304fa0e3c0cb81e8808709d45ef8c55164100a600183a304fa00a41798236806b0214261808504c61044061827701b60d8c18a82f317c6218411d819f0a3a138c370400f810a098c24b803518ae2c04067830901f20bcc06d87f1050e003c0f28008806b135404280bf018a032c02d805518ae033c0f9800f061601d2015c0330dc600ac02a80cb018a02fc0428051028607cc01a81f501e2046a01ac2eb04d201d431c8313061617540a387f880571b8c01982eb010a07540aa82370a9e048c08f803500fe2f1c33980f101fe01440e8802b0a0a07840b7804303ee03ba03fc23700a202142088c550056038c02180ee806b0bac04281550246153c13180350822234c62a827d04ee060c06d403585d608dc07f854f04c600d40e880db06c62d6c1eb8276806b0bac0aa811f046e03fc091854f00a200d466881bd072500d60288092806700d404286e30066082420880c9018602145808c5706160c1c0288b310a76331c2f6807f092e098c06d80b30bd223bc16f80ee8167021424b827d174208ec2f48bde806702140e5808501661e440598035010a1b8c1318033191a062c13b810501bd062e0428c8d04c600cc028853b0316010c0da418b84c600cc028853b071a0e2c00184c9074a010c085caf515ca07044c940b3806a1b8c0f780b3010a082410a866d00a214ec065826305f2062c130810b03f203bc029822483f305442ed81f8844b15442d084db0312171a085c59f0216136c5b4421580a2082429d826301960be40c58261036a23bc05b40b383de0214059812d8a62093a059c0850dc600d40f78209019602cc24a827d0b3e176428e812d0b8102ce17c85310165024e1d184f5012507be0e58084837b13241d48bc3012506d64c98ad703ba2bd2077c5ed016f264c56b81b315c9010e02882de806b1b8c0218085098602143c884ad04c6036c0658155046e048401a81d3044e2cdc10a82250bae134426484ed0a0a169423a8477052e15e201ac085019608dc02887910a7603bc01a80b681df)))) (q (q (ReplayFast.packedGroup 6 0x4403086e300f62d4c000800b001e03ec084802b0045001e0028011004a000e03d80030dc600040058007005603ea008c00b00f600fa002c0050a1e01ec5d080110992009400180070716171c1c7813d003e0172003c07b00061b8c000800b006a0142002c00f0052001406086a4800b00940148219000a1b8c00884c9001601ec00780cd041600e2002c01109920004005807b001e000c0048071073e03340038005014e0e3c039802d03da08fa014c02500521cdc005800f0012033403d800300e20e7c003809901e22332014c01109920094000800b00f61b8c01480c10066026c04c8039071603d407d40398002002c03d81b5006b03ec59880648067030400884c90002002c03d878b006606d40bb870d02122cc401e403380f6082a014c011004a003c11a80330f26144c012807b001e06345a980288067002c03d800f0a9206345a982430053019c467802c804b009400885050a02140c005807b001e00a406083cb046a1a94121854901be1e4a014c001004a00a400885010a061324005807b001e00cc1c585c703fe08dc064846b00b500ce06f80b70086016401983710f921f0c2a485cd138e0fa456840298a02053a012c07b0a3a003c00584e109ce01ec06c800b001e008e01c872a801701ec00780c7004a002c116802911de00cc011804280530094063807b001e00b4036802386e200043ad400b819207fc0148025018e01ec0058023006a010a011c0010192002c0ff8029018e01ec0118035969e30c408282568047008c00581ff0052091423f8025018e01ec0078033016e0dc43e381850e321d8c2d585b902b200d406a859f0b3209443e140238016091403d8186801707fc0148245004a031c03d806900da008c008853b07420e94043800b008a0834086884105f204fa036c99915ee077456f402380f6009406381b5001e00b40ff8029048a11fc1b88001030a1c6410e87c70f82056404380810b5616e407d80d50dc61f0c39a802280b32b9c02c8ad880cb0b7c08480fa8047055417c8023000d009661c807b1882019403086e3051e07fc5e7802509de031c03a800101f6170408482de80cb310410b866c80c301ec001404395be010c4cc402d805a2a7a02ec3ab041900ae084802a80b7167c0b040598366265202bc00d01c101560078264802708b40098264806f06dc357401d806e0074104403b84ba080c0ec4037845a00dc01d817108c6032200ec15f00aa017c00e82cd00ae291402c8ab5166e059202ccabb0cde2ad202bc05500be0b3400e8057166e19bc02c81c7035a29fa02cca370376296202bc01d14a6017c1668057082e06b453c4057803a015c5714055845a004c03283c907a60164571815f156a01540dd8a7880ab08b400980650246057c55a814d168a1ecc31584c900aa015e0e38a5280ab057c02a8ab5121a015c62781950686073402585a515320a245a54059845a004c02c806480af08b400981ff0162107c39c87a902de038c0324055845a004c02a80b10e72303202acc3f045a004c02a8a53045a004c02a815f156a08b4009805502d2071c5714055803e00ec1e28064809f0fdc00a87aa8093101c3574047883e05ba011c22d024202ec08b8840800f000c11680131742003c0118bd3000e0e94084805500de020c00883e702a2045408081b5043a03e406188c5007b06843ca4007800e085c01e4023800608b4009800f004500f608e8003008a0024007803d00472e841d284c9002206540c88023019a034c0628004807b0e942648011071606d401e804b05bd00f6007832e800f001c00183a50a1a0572003c1210176210405d800f01fa040c10b807d0f121d6a001c003001204b40344003801201a4001823702aa171c2a684c90efa2e240e9400380ae00f4007800900d202e410b8075000e000c35f82f3026100f6007800900d2015c05c80eb01da11ac5a981d10a5a084402380bd051e009404084ef165200f402783330292012415e85a080af002429d82df021501561828b30809f2d0401e40098412004c2368461009e031c02d8061098a033c004404f809e057c009892900aa018411683a308c2003c3ad807d00da08ac1b8836b0195013e0af8929018e016c030800f17ee03643ad81db01260dc41b58cc3137d0056271804f0b45004e0af806100aa003c009801516a22e8403381c2802b004c030800f01fe035c00a83a700c2003c02b4015801e0184009805b00aa19bc5d08bc1002a13240408c4f0319015e00882a4802b0e8c39a81668027057c007806b00b601840c184c502be003c0098a99151a27d400a807f00ad00561158a9f16a6071c520401380b6018402e817d0306031c66381ff002a0dac05987c30a92004a00ac0c702be018400780f7002a2d4c03680d1042201f43bc40b386d61f0c0e680b280bb01840af847901ee02fc02e40f7956a2abc0d88abb01b2069455e405d80c211e4007805d045603dc0e68ad481ef018423c800f00ba062c115405d80c211e40c1805b098a003c009807f01ee01740c5c36b0309060e0af8061001e03fc06b818b00d6060a0c5cab515720eb45574183801e035c0c1836b039e2b4c0c2c27b0f81060e54c8a9d075a2a520bec17b083e051c01e40bf801e1e22042c0bf0109033e067808480cf019c042412d825a021202cc0590109052e0a5808482f7) (ReplayFast.packedGroup 5 0x4c001814107a60822001c009000200740098117000a005c11984430092000c1e3809c80070024000801d002e006c0098005022e08cc221800d0a32003c0d3865f0006009c452804d0012000408b8145006e2c944d9894a80370024000801d002e004c00281170466110c00787670332259400e801705fe004a00ac0090451003e00d85930b4e0054007851d0a0a0154011400f8012000400d85930b4e00b409280150b460d7403b81170a320a3401780ff0492003c125846902d600941e18579115a1654595808b003e0e9a017c01b0b26169c1e380de804b0cec5828025064100b622b8153078e013a00dc02d0012000400d8013022e0014048808d164a06bc3ee826707c900b644c8009022e08a429d89b30059006e009802f0282001400d402f801200141d58117015e021404a4021800200ea004c009000a00343ed8001007a00340048209007200d4009800508c211ac010811f011201ac181813b003a00cc04f83cf077200bc2cd8438807b0034004800501da097c1af87db001a00f4004403980021abc004813306be00e401ec021166900e600480050fb500d61168766806708b41e48be8801300041168057001100a600086e3009204da00dc00100c604a2001c00302e1004e00286e2801b0004357400980020602002c20900661e240098029001200340af8401006a00f41148ca502360d0424f862706da0dec1af862b02f20d041bd835f04be028c052811b0a5a006c44a87630072001423e80ad012e10742d6882704e100e60528039038e279a01ec033002600a4004800d007a0cf434780910a7600b201ec0350052057c0048789063a094c05180a504be00ee01b8a028073029412f8a06806b1e24014815f01de050c0798caf19322fbc05a833d0a76301c16f85d0806700a400486ae805b0b7c4e5402583562d82009c013003b00041324013802607bc17d80248027012c0148009003a0e540af821704121e244728013005a14ec0fe8c0705be036a016c0290026017c0af801d072a04442318171023a17fc0a3878911ca169c2c787b302b6002419e8b2513a6028c188803b0536028c01b88a104361cfa009c01300530bec014402b878202aa014c15502ae00041048017082900963c48209082a05e40ab801702a9008e1ae8b06803f1b6c38280908023273408389c2801f091412640078b72001a005c6c501de0622003c0e704e603a4072400584021b32001c41f01b900061048003000201ec002801f08f20e3c12c8b28800b0014000807b0016003c066800316a6149c35b4003800e000c002c0050001001e000800b00f60102002c07b00fd00060038025000a)) (q (ReplayFast.packedGroup 4 0x1c02003c0090002004400a858300060bc400e800f0026002c1bc859b04120f3c002809f022e0bdc087812b0dc6023c0b689d513ba001c4ed40158012000400980110006003c3b38005013e045c00c82f102561b8c30e8199001a00dc010899d00f2170a009c0090002000c0088bcd001e1d9c002809f022e006417b810f05e204ac3718163033226cc0bf89a480230024000800f0ece0824001801d0792001404f811700320bc4095821f002200dc13c89b2801f00240008005022e000c17b800f021e1b8c0098015045209e404889b3000214ec05489a6802b003c004800500060bdc08b817f0dc5004e000803700120004051800300620294002811705e2004c093800d1406170c03c899e80270024000800300620294002811705ee003c0878a030b861abc03c899f003200a40a5800900060074002811705ee003c08786e3079204d2007c0090006007407f800f073205ec2cd83c1025d003e004841f01fe07fc00182f7003a045c00280170a2a011c2cd802a8007002407580090002000c2d4800f022e0014009823300a6310c2218069166e1dca009c0130282000400780050f72000400280150026028401b89d913ae04e44fd4015800616a40098141002a13c40018013001e005426487b3022500561af8015000608840c74003803a) (q (ReplayFast.packedGroup 2 0x4001800700020012003c17301c100160c08003801203ac000800f000a000c178812b0dc6001c51882550012045c00182f1000a1b8c0078007025628c43b381190015001e0048005022e000c17b810f001e0bc409586e3026a002411480090002003c00280030dc60bc408b8767000e046415b800b82ea) (ReplayFast.packedGroup 0 0x1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18534 : (runProg 6 (evenMask 217) (s18534,get4 s18534 0) p18534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [12] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h44 h56 h79 h80 h84 h102 h103 h108 h120 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4237 u15 15) u56 56) u79 79) u120 120)
  have u81 := (R (R (R (R Z4238 u15 15) u56 56) u79 79) u120 120)
  have u33 := (R (R (R (R Z4239 u15 15) u56 56) u79 79) u120 120)
  have u97 := (R (R (R (R Z4240 u15 15) u56 56) u79 79) u120 120)
  have u20 := (R (R (R (R (R Z5204 u15 15) u56 56) u79 79) u84 84) u120 120)
  have u38 := (R (R (R (R (R Z5281 u15 15) u56 56) u79 79) u102 102) u120 120)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have good : Claims4 f s18534 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6014,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1132,(R (R Z7138 u44 44) u108 108),Z1132,Z1132⟩,Z2030,Z3527⟩,⟨⟨Z276,Z6270,Z276,Z276⟩,⟨Z1332,(R (R Z7613 u44 44) u108 108),Z1332,Z1332⟩,(R u45 Z2330 45),Z3877⟩,⟨⟨Z500,Z6548,Z500,Z500⟩,(R u29 Z1475 29),(R u113 Z2603 113),(R (R Z5061 u15 15) u79 79)⟩,⟨⟨(R u16 Z794 16),Z6823,(R u16 Z794 16),(R u16 Z794 16)⟩,(R (R Z1658 u80 80) u128 128),Z3025,(R (R Z5504 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6078,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z7315,Z1167,Z1167⟩,(R u109 Z2115 109),Z3615⟩,⟨⟨(R Z349 u103 103),Z6406,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1357,(R (R Z7668 u44 44) u108 108),Z1357,Z1357⟩,(R u45 Z2383 45),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨Z547,(R (R Z6602 u44 44) u108 108),Z547,Z547⟩,(R u93 Z1497 93),(R u49 Z2682 49),(R (R Z5179 u56 56) u120 120)⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6896,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R (R Z1812 u97 97) u103 103),(R (R u124 (R Z3099 u108 108) 124) u128 128),Z5636⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6134,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,(R (R Z7505 u44 44) u108 108),Z1203,Z1203⟩,Z2187,Z3684⟩,⟨⟨Z386,(R Z6446 u128 128),Z386,Z386⟩,⟨Z1402,(R (R Z7715 u44 44) u108 108),Z1402,Z1402⟩,(R (R Z2485 u80 80) u128 128),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨(R u16 Z576 16),Z6656,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u93 Z1530 93),(R u39 Z2807 39),(R (R Z5245 u15 15) u79 79)⟩,⟨⟨(R u20 Z1001 20),(R (R Z6994 u44 44) u108 108),(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1845,(R Z3205 u128 128),(R (R Z5734 u56 56) u120 120)⟩⟩,⟨⟨⟨Z185,Z6186,Z185,Z185⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R (R Z7551 u44 44) u108 108) u128 128),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,(R u109 Z2313 109),Z3762⟩,⟨⟨Z459,Z6498,Z459,Z459⟩,⟨(R u20 Z1424 20),(R (R Z7769 u44 44) u108 108),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u113 Z2549 113),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨Z671,(R (R Z6757 u44 44) u108 108),Z671,Z671⟩,(R u93 Z1583 93),(R u124 Z2973 124),(R (R (R (R Z5273 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u93 Z1088 93),Z7083,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R (R (R Z1920 u97 97) u102 102) u103 103),Z3267,Z5954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6032,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,(R Z7169 u128 128),Z1137,Z1137⟩,(R u39 Z2039 39),Z3534⟩,⟨⟨Z287,Z6350,Z287,Z287⟩,⟨Z1342,Z7618,Z1342,Z1342⟩,(R u45 (R u38 Z2334 38) 45),Z3881⟩,⟨⟨Z505,Z6570,Z505,Z505⟩,(R u93 Z1485 93),(R u113 Z2613 113),(R (R Z5072 u15 15) u79 79)⟩,⟨⟨Z883,(R (R Z6841 u44 44) u108 108),Z883,Z883⟩,Z1753,(R u124 Z3030 124),(R (R Z5528 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6086,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1180,(R (R Z7355 u44 44) u108 108),Z1180,Z1180⟩,Z2136,Z3632⟩,⟨⟨Z353,Z6414,Z353,Z353⟩,⟨Z1369,(R (R (R Z7672 u44 44) u108 108) u128 128),Z1369,Z1369⟩,(R u45 Z2394 45),(R (R Z4773 u15 15) u79 79)⟩,⟨⟨(R Z560 u79 79),(R (R Z6630 u44 44) u108 108),(R Z560 u79 79),(R Z560 u79 79)⟩,(R u29 Z1502 29),(R u113 Z2719 113),(R (R Z5211 u15 15) u79 79)⟩,⟨⟨(R Z988 u81 81),(R (R Z6925 u44 44) u108 108),(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R Z1817 u97 97) u103 103),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R Z5649 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z6144 u44 44) u108 108),Z139,Z139⟩,⟨Z1209,Z7517,Z1209,Z1209⟩,Z2209,Z3716⟩,⟨⟨Z395,Z6458,Z395,Z395⟩,⟨Z1408,(R Z7722 u128 128),Z1408,Z1408⟩,(R u113 Z2506 113),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨Z594,(R Z6706 u128 128),Z594,Z594⟩,(R u93 Z1534 93),(R Z2835 u120 120),(R (R Z5251 u15 15) u79 79)⟩,⟨⟨(R u20 Z1005 20),(R (R Z7009 u44 44) u108 108),(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1851,Z3209,(R (R Z5749 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z6208 u44 44) u108 108),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1281 93),Z7572,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2317 109),Z3793⟩,⟨⟨Z475,(R (R Z6508 u44 44) u108 108),Z475,Z475⟩,⟨Z1440,(R (R Z7779 u44 44) u108 108),Z1440,Z1440⟩,(R u113 Z2553 113),Z4980⟩,⟨⟨Z715,Z6793,Z715,Z715⟩,Z1606,(R u124 Z2983 124),(R (R Z5301 u15 15) u79 79)⟩,⟨⟨Z1107,Z7095,Z1107,Z1107⟩,(R u38 Z1943 38),(R (R Z3289 u56 56) u60 60),Z5980⟩⟩⟩,⟨⟨⟨⟨Z35,Z6054,Z35,Z35⟩,⟨Z1144,(R (R Z7208 u44 44) u108 108),Z1144,Z1144⟩,Z2074,Z3568⟩,⟨⟨(R Z297 u102 102),Z6366,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1347,Z7638,Z1347,Z1347⟩,(R u45 Z2339 45),Z3886⟩,⟨⟨Z509,Z6580,Z509,Z509⟩,(R u93 Z1489 93),(R u113 Z2617 113),(R (R Z5123 u56 56) u120 120)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z6863 u44 44) u108 108),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,(R Z1762 u97 97),(R u124 Z3034 124),(R (R Z5568 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6118,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1195,(R (R (R Z7382 u44 44) u108 108) u128 128),Z1195,Z1195⟩,(R Z2159 u44 44),Z3644⟩,⟨⟨(R u16 Z361 16),(R (R Z6424 u44 44) u108 108),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1382,Z7693,Z1382,Z1382⟩,(R u109 Z2420 109),(R (R Z4782 u15 15) u79 79)⟩,⟨⟨(R Z564 u79 79),(R (R Z6636 u44 44) u108 108),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u29 Z1506 29),Z2769,(R (R Z5225 u15 15) u79 79)⟩,⟨⟨(R u20 Z993 20),(R (R Z6952 u44 44) u108 108),(R u20 Z993 20),(R u20 Z993 20)⟩,Z1822,(R u109 (R u93 Z3147 93) 109),(R (R Z5668 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z6154,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1218 20),Z7527,(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R Z2236 u108 108),Z3737⟩,⟨⟨Z402,(R (R Z6468 u44 44) u108 108),Z402,Z402⟩,⟨Z1412,Z7739,Z1412,Z1412⟩,(R u113 Z2512 113),(R (R Z4900 u56 56) u120 120)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6727,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u29 Z1554 29),(R u49 Z2895 49),(R (R Z5257 u15 15) u79 79)⟩,⟨⟨(R u20 Z1009 20),Z7022,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1860,Z3234,(R (R Z5785 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6242,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1304 u81 81),Z7583,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2321 109),Z3856⟩,⟨⟨Z488,Z6520,Z488,Z488⟩,⟨(R u124 Z1446 124),(R (R Z7798 u44 44) u108 108),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2557 113),(R (R Z5008 u56 56) u120 120)⟩,⟨⟨(R Z721 u80 80),Z6800,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u16 Z1626 16),(R u124 Z2987 124),(R (R Z5312 u15 15) u79 79)⟩,⟨⟨Z1117,Z7104,Z1117,Z1117⟩,(R u38 (R Z1948 u37 37) 38),Z3333,Z5990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6068,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,Z7253,Z1148,Z1148⟩,(R (R Z2082 u102 102) u120 120),Z3589⟩,⟨⟨Z329,Z6386,Z329,Z329⟩,⟨Z1353,(R (R Z7653 u44 44) u108 108),Z1353,Z1353⟩,(R u109 Z2361 109),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨Z522,Z6592,Z522,Z522⟩,(R u93 Z1493 93),(R u124 Z2662 124),(R (R Z5144 u56 56) u120 120)⟩,⟨⟨(R u20 Z941 20),(R (R (R Z6868 u44 44) u108 108) u128 128),(R u20 Z941 20),(R u20 Z941 20)⟩,(R Z1789 u33 33),(R u124 Z3080 124),Z5601⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6126,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,Z7495,Z1199,Z1199⟩,(R Z2183 u108 108),Z3674⟩,⟨⟨Z380,Z6436,Z380,Z380⟩,⟨Z1393,(R (R Z7705 u44 44) u108 108),Z1393,Z1393⟩,(R Z2456 u44 44),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z568,(R (R Z6644 u44 44) u108 108),Z568,Z568⟩,(R u29 Z1510 29),(R (R Z2783 u102 102) u120 120),(R (R Z5234 u15 15) u79 79)⟩,⟨⟨(R u20 Z997 20),(R (R Z6975 u44 44) u108 108),(R u20 Z997 20),(R u20 Z997 20)⟩,Z1830,Z3169,Z5697⟩⟩,⟨⟨⟨Z176,Z6164,Z176,Z176⟩,⟨Z1241,(R (R Z7546 u44 44) u108 108),Z1241,Z1241⟩,(R Z2240 u108 108),Z3756⟩,⟨⟨(R u65 Z434 65),Z6480,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,(R (R Z7750 u44 44) u108 108),Z1416,Z1416⟩,(R u49 Z2525 49),Z4910⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6737,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u29 Z1566 29),(R u113 Z2934 113),(R (R Z5263 u15 15) u79 79)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7061 u44 44) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z1868 u108 108),(R Z3259 u128 128),(R (R Z5859 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u38 Z262 38),Z6258,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1327,(R (R Z7598 u44 44) u108 108),Z1327,Z1327⟩,(R u109 Z2325 109),Z3873⟩,⟨⟨Z496,Z6540,Z496,Z496⟩,⟨(R u124 Z1455 124),(R (R Z7823 u44 44) u108 108),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2578 49),(R (R Z5047 u56 56) u120 120)⟩,⟨⟨(R u16 Z790 16),(R (R Z6811 u44 44) u108 108),(R u16 Z790 16),(R u16 Z790 16)⟩,(R Z1654 u128 128),Z2997,(R (R Z5460 u56 56) u120 120)⟩,⟨⟨Z1122,(R Z7117 u128 128),Z1122,Z1122⟩,(R u39 Z1987 39),Z3452,(R (R Z6002 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6016,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1133,(R (R Z7154 u44 44) u108 108),Z1133,Z1133⟩,(R u39 (R u38 Z2031 38) 39),Z3530⟩,⟨⟨Z281,Z6278,Z281,Z281⟩,⟨Z1335,(R (R Z7614 u44 44) u108 108),Z1335,Z1335⟩,(R u45 (R u38 Z2331 38) 45),Z3878⟩,⟨⟨Z501,Z6552,Z501,Z501⟩,(R u29 Z1477 29),(R u113 Z2604 113),(R (R Z5062 u15 15) u79 79)⟩,⟨⟨(R u16 Z795 16),(R (R Z6832 u44 44) u108 108),(R u16 Z795 16),(R u16 Z795 16)⟩,Z1712,(R u124 Z3026 124),(R (R Z5505 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6080,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1170,(R (R Z7336 u44 44) u108 108),Z1170,Z1170⟩,(R u109 Z2116 109),Z3618⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z6408,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1358,(R (R Z7669 u44 44) u108 108),Z1358,Z1358⟩,(R u45 (R u39 Z2384 39) 45),(R (R Z4769 u15 15) u79 79)⟩,⟨⟨Z548,(R (R Z6604 u44 44) u108 108),Z548,Z548⟩,(R u93 Z1498 93),(R u113 Z2708 113),(R (R Z5188 u56 56) u120 120)⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6897,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R (R Z1813 u97 97) u103 103),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R Z5639 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6136,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1204,Z7506,Z1204,Z1204⟩,(R Z2188 u108 108),Z3707⟩,⟨⟨Z389,Z6450,Z389,Z389⟩,⟨Z1403,(R (R (R Z7717 u44 44) u108 108) u128 128),Z1403,Z1403⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z4848⟩,⟨⟨(R u16 Z577 16),Z6658,(R u16 Z577 16),(R u16 Z577 16)⟩,(R u93 Z1531 93),Z2828,(R (R Z5246 u15 15) u79 79)⟩,⟨⟨(R u20 Z1002 20),(R (R Z7002 u44 44) u108 108),(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1847,(R Z3206 u128 128),(R (R Z5739 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z6200,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1253 u84 84) u120 120),Z7552,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,(R u109 Z2314 109),Z3763⟩,⟨⟨Z465,Z6500,Z465,Z465⟩,⟨Z1425,(R (R Z7776 u44 44) u108 108),Z1425,Z1425⟩,(R u113 Z2550 113),(R (R (R (R Z4933 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u16 Z682 16),Z6768,(R u16 Z682 16),(R u16 Z682 16)⟩,(R u93 Z1590 93),(R u124 Z2975 124),(R (R (R (R Z5294 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R Z1091 u81 81),Z7084,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u38 Z1936 38),Z3268,Z5956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6046,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,Z7177,Z1140,Z1140⟩,(R u38 Z2041 38),Z3540⟩,⟨⟨Z290,Z6354,Z290,Z290⟩,⟨Z1343,(R Z7629 u128 128),Z1343,Z1343⟩,(R u45 Z2335 45),Z3882⟩,⟨⟨Z506,(R (R Z6574 u44 44) u108 108),Z506,Z506⟩,(R u93 Z1486 93),(R u113 Z2614 113),(R (R Z5098 u56 56) u120 120)⟩,⟨⟨(R u20 Z894 20),(R (R Z6849 u44 44) u108 108),(R u20 Z894 20),(R u20 Z894 20)⟩,(R (R Z1759 u97 97) u102 102),(R u124 Z3031 124),(R (R Z5538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6106,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1181,(R (R Z7370 u44 44) u108 108),Z1181,Z1181⟩,Z2156,Z3633⟩,⟨⟨Z354,Z6416,Z354,Z354⟩,⟨Z1370,(R Z7681 u128 128),Z1370,Z1370⟩,(R u45 (R u39 Z2396 39) 45),(R (R Z4777 u15 15) u79 79)⟩,⟨⟨(R Z561 u79 79),(R (R Z6632 u44 44) u108 108),(R Z561 u79 79),(R Z561 u79 79)⟩,(R u29 Z1503 29),Z2731,(R (R (R (R Z5218 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u20 Z990 20),Z6947,(R u20 Z990 20),(R u20 Z990 20)⟩,Z1818,(R u45 (R u29 Z3115 29) 45),Z5653⟩⟩,⟨⟨⟨Z141,Z6146,Z141,Z141⟩,⟨(R u20 Z1212 20),Z7518,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R Z2210 u44 44),Z3719⟩,⟨⟨Z398,Z6460,Z398,Z398⟩,⟨Z1409,(R Z7726 u128 128),Z1409,Z1409⟩,(R u113 Z2507 113),Z4888⟩,⟨⟨Z599,(R (R Z6724 u44 44) u108 108),Z599,Z599⟩,(R u93 Z1535 93),(R (R Z2836 u103 103) u120 120),(R (R Z5252 u15 15) u79 79)⟩,⟨⟨(R u20 Z1006 20),(R (R Z7017 u44 44) u108 108),(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z1854,Z3211,(R (R Z5770 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z193 u84 84),Z6210,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1286 93),(R Z7577 u128 128),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2318 109),Z3794⟩,⟨⟨Z476,Z6510,Z476,Z476⟩,⟨Z1442,(R (R (R Z7781 u44 44) u108 108) u128 128),Z1442,Z1442⟩,(R u113 Z2554 113),(R (R Z4987 u56 56) u120 120)⟩,⟨⟨(R Z718 u80 80),Z6794,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u16 Z1623 16),(R u124 Z2984 124),(R (R (R (R Z5303 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1108,Z7096,Z1108,Z1108⟩,(R u38 (R Z1945 u37 37) 38),Z3318,Z5982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6056,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1145,(R (R Z7220 u44 44) u108 108),Z1145,Z1145⟩,(R (R (R Z2077 u102 102) u103 103) u120 120),Z3570⟩,⟨⟨(R Z298 u102 102),Z6368,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1348,Z7643,Z1348,Z1348⟩,(R u109 Z2356 109),Z3888⟩,⟨⟨Z510,Z6584,Z510,Z510⟩,(R u93 Z1490 93),Z2626,Z5125⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z6864 u44 44) u108 108),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,(R (R Z1763 u97 97) u102 102),(R u124 Z3035 124),(R (R Z5573 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6120,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1196,Z7489,Z1196,Z1196⟩,Z2170,Z3649⟩,⟨⟨(R u16 Z364 16),Z6426,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1383,(R Z7696 u128 128),Z1383,Z1383⟩,(R (R Z2433 u79 79) u103 103),(R (R Z4783 u15 15) u79 79)⟩,⟨⟨Z565,(R (R Z6638 u44 44) u108 108),Z565,Z565⟩,(R u29 Z1507 29),Z2778,(R (R Z5228 u15 15) u79 79)⟩,⟨⟨(R u20 Z994 20),Z6954,(R u20 Z994 20),(R u20 Z994 20)⟩,Z1824,(R u109 (R u93 Z3150 93) 109),Z5671⟩⟩,⟨⟨⟨Z163,Z6156,Z163,Z163⟩,⟨Z1229,(R (R Z7532 u44 44) u108 108),Z1229,Z1229⟩,(R Z2237 u108 108),Z3738⟩,⟨⟨(R Z403 u80 80),Z6470,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1413,(R (R Z7741 u44 44) u108 108),Z1413,Z1413⟩,(R u113 Z2515 113),Z4903⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6734,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u29 Z1555 29),(R u113 Z2921 113),(R (R Z5258 u15 15) u79 79)⟩,⟨⟨(R u29 Z1044 29),Z7027,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1863,Z3235,(R (R Z5839 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6246,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,Z7584,Z1307,Z1307⟩,(R u109 Z2322 109),Z3861⟩,⟨⟨Z489,Z6526,Z489,Z489⟩,⟨(R u124 Z1449 124),(R (R (R Z7802 u44 44) u108 108) u128 128),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2558 113),(R (R Z5017 u56 56) u120 120)⟩,⟨⟨Z722,Z6801,Z722,Z722⟩,Z1628,(R u124 Z2988 124),Z5420⟩,⟨⟨Z1119,(R Z7106 u128 128),Z1119,Z1119⟩,(R u38 (R Z1949 u37 37) 38),Z3337,Z5992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6070,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1154,(R (R Z7258 u44 44) u108 108),Z1154,Z1154⟩,Z2083,Z3593⟩,⟨⟨Z332,(R Z6398 u128 128),Z332,Z332⟩,⟨Z1354,Z7655,Z1354,Z1354⟩,(R u109 Z2362 109),(R (R Z4751 u15 15) u79 79)⟩,⟨⟨Z541,Z6594,Z541,Z541⟩,(R u93 Z1494 93),(R u124 Z2668 124),(R (R Z5153 u56 56) u120 120)⟩,⟨⟨(R u20 Z944 20),Z6869,(R u20 Z944 20),(R u20 Z944 20)⟩,Z1800,(R u124 Z3082 124),(R (R Z5604 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6128,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,Z7496,Z1200,Z1200⟩,(R Z2184 u108 108),Z3675⟩,⟨⟨Z382,Z6440,Z382,Z382⟩,⟨Z1394,(R (R Z7712 u44 44) u108 108),Z1394,Z1394⟩,(R (R Z2482 u108 108) u128 128),Z4815⟩,⟨⟨(R u16 Z570 16),(R (R Z6648 u44 44) u108 108),(R u16 Z570 16),(R u16 Z570 16)⟩,(R u93 Z1527 93),(R (R Z2784 u102 102) u120 120),(R (R Z5236 u15 15) u79 79)⟩,⟨⟨(R u20 Z998 20),(R (R Z6985 u44 44) u108 108),(R u20 Z998 20),(R u20 Z998 20)⟩,Z1831,Z3181,(R (R Z5704 u56 56) u120 120)⟩⟩,⟨⟨⟨Z178,(R Z6166 u128 128),Z178,Z178⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z7547 u44 44) u108 108),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,Z2241,Z3758⟩,⟨⟨(R u65 Z440 65),Z6486,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1418 20),(R (R Z7751 u44 44) u108 108),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u49 Z2528 49),(R (R Z4923 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6743,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u29 Z1568 29),Z2942,(R (R (R (R Z5264 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u93 Z1077 93),Z7063,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z1869 u108 108),(R Z3260 u128 128),(R (R Z5864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u38 Z263 38),Z6260,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1328,Z7601,Z1328,Z1328⟩,(R u109 Z2326 109),Z3874⟩,⟨⟨Z497,(R (R Z6542 u44 44) u108 108),Z497,Z497⟩,⟨(R u124 Z1458 124),(R (R Z7824 u44 44) u108 108),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2586 49),(R (R Z5052 u56 56) u120 120)⟩,⟨⟨(R u16 Z791 16),Z6812,(R u16 Z791 16),(R u16 Z791 16)⟩,(R (R Z1655 u80 80) u128 128),Z2999,(R (R Z5469 u56 56) u120 120)⟩,⟨⟨Z1124,(R (R Z7121 u44 44) u108 108),Z1124,Z1124⟩,(R u39 Z1996 39),Z3455,(R (R Z6004 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6020,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1134,(R (R Z7156 u44 44) u108 108),Z1134,Z1134⟩,(R u39 (R u38 Z2032 38) 39),Z3531⟩,⟨⟨Z284,Z6280,Z284,Z284⟩,⟨Z1336,(R (R Z7615 u44 44) u108 108),Z1336,Z1336⟩,(R u45 Z2332 45),Z3879⟩,⟨⟨Z503,Z6554,Z503,Z503⟩,(R u29 Z1483 29),(R u113 Z2605 113),(R (R Z5068 u15 15) u79 79)⟩,⟨⟨(R u16 Z796 16),Z6833,(R u16 Z796 16),(R u16 Z796 16)⟩,(R u38 Z1723 38),(R u124 Z3028 124),(R (R Z5517 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6084,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1175,(R (R Z7346 u44 44) u108 108),Z1175,Z1175⟩,(R u109 Z2122 109),Z3619⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z6410,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1359,(R (R Z7670 u44 44) u108 108),Z1359,Z1359⟩,(R u45 Z2385 45),(R (R Z4770 u15 15) u79 79)⟩,⟨⟨Z558,Z6606,Z558,Z558⟩,(R u93 Z1499 93),(R u113 Z2713 113),(R (R Z5189 u56 56) u120 120)⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6901,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R (R Z1814 u97 97) u103 103),(R u124 (R Z3102 u108 108) 124),(R (R Z5643 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6138,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1206 20),(R (R Z7515 u44 44) u108 108),(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2189,Z3710⟩,⟨⟨Z391,Z6452,Z391,Z391⟩,⟨Z1406,Z7718,Z1406,Z1406⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z4854⟩,⟨⟨(R u16 Z582 16),Z6676,(R u16 Z582 16),(R u16 Z582 16)⟩,(R u93 Z1532 93),Z2831,(R (R Z5247 u15 15) u79 79)⟩,⟨⟨(R u20 Z1003 20),Z7004,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1848,(R Z3207 u128 128),(R (R Z5743 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6202,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1254,Z7567,Z1254,Z1254⟩,(R u109 Z2315 109),Z3765⟩,⟨⟨Z471,Z6502,Z471,Z471⟩,⟨(R u20 Z1427 20),(R (R Z7777 u44 44) u108 108),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u113 Z2551 113),(R (R Z4936 u15 15) u79 79)⟩,⟨⟨Z696,(R (R Z6772 u44 44) u108 108),Z696,Z696⟩,(R u93 Z1592 93),(R u124 Z2976 124),(R (R Z5297 u15 15) u79 79)⟩,⟨⟨Z1095,(R (R Z7088 u44 44) u108 108),Z1095,Z1095⟩,(R u38 Z1937 38),Z3274,Z5960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6050,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,(R (R Z7181 u44 44) u108 108),Z1142,Z1142⟩,(R u38 Z2045 38),Z3564⟩,⟨⟨(R Z295 u102 102),Z6358,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1344,(R (R Z7636 u44 44) u108 108),Z1344,Z1344⟩,(R u45 (R u38 Z2337 38) 45),Z3883⟩,⟨⟨Z507,(R (R Z6576 u44 44) u108 108),Z507,Z507⟩,(R u93 Z1487 93),(R u113 Z2615 113),(R (R Z5111 u56 56) u120 120)⟩,⟨⟨Z927,(R (R Z6856 u44 44) u108 108),Z927,Z927⟩,(R (R Z1760 u97 97) u102 102),(R u124 Z3032 124),(R (R Z5547 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,Z6108,Z88,Z88⟩,⟨Z1184,(R (R Z7379 u44 44) u108 108),Z1184,Z1184⟩,(R Z2157 u44 44),Z3639⟩,⟨⟨(R u16 Z355 16),Z6418,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1374,(R Z7684 u128 128),Z1374,Z1374⟩,(R u109 Z2409 109),(R (R Z4779 u15 15) u79 79)⟩,⟨⟨Z562,(R (R Z6633 u44 44) u108 108),Z562,Z562⟩,(R u29 Z1504 29),Z2734,(R (R Z5223 u15 15) u79 79)⟩,⟨⟨(R u20 Z991 20),Z6948,(R u20 Z991 20),(R u20 Z991 20)⟩,Z1819,(R u45 (R u29 Z3121 29) 45),Z5656⟩⟩,⟨⟨⟨(R u20 Z158 20),Z6148,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1213 20),Z7522,(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R Z2212 u44 44),Z3733⟩,⟨⟨(R Z400 u80 80),Z6462,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1410,(R (R Z7734 u44 44) u108 108),Z1410,Z1410⟩,(R u113 Z2508 113),(R (R Z4890 u56 56) u120 120)⟩,⟨⟨Z605,Z6725,Z605,Z605⟩,(R u93 Z1536 93),(R (R Z2837 u103 103) u120 120),(R (R (R (R Z5254 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u20 Z1007 20),(R (R Z7020 u44 44) u108 108),(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z1856,Z3216,(R (R Z5775 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6212,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R (R Z7581 u44 44) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2319 109),Z3799⟩,⟨⟨Z478,Z6512,Z478,Z478⟩,⟨(R u124 Z1443 124),Z7792,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2555 113),(R (R Z4998 u56 56) u120 120)⟩,⟨⟨(R Z719 u80 80),Z6795,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1624,(R u124 Z2985 124),(R (R (R (R Z5308 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1111,(R (R Z7100 u44 44) u108 108),Z1111,Z1111⟩,(R u38 (R Z1946 u37 37) 38),Z3319,Z5984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6062,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R (R Z7241 u44 44) u108 108),Z1146,Z1146⟩,(R (R (R Z2079 u102 102) u103 103) u120 120),Z3572⟩,⟨⟨(R Z299 u102 102),(R (R Z6374 u44 44) u108 108),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1349,(R (R Z7645 u44 44) u108 108),Z1349,Z1349⟩,(R u109 Z2358 109),(R (R Z4734 u15 15) u79 79)⟩,⟨⟨Z511,Z6586,Z511,Z511⟩,(R u93 Z1491 93),Z2628,(R (R Z5134 u56 56) u120 120)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z6865 u44 44) u108 108),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1765,Z3041,(R (R Z5582 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6122,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1197,Z7490,Z1197,Z1197⟩,Z2172,Z3671⟩,⟨⟨(R u16 Z367 16),Z6428,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1389,(R (R Z7698 u44 44) u108 108),Z1389,Z1389⟩,Z2435,Z4799⟩,⟨⟨(R u16 Z566 16),(R (R Z6640 u44 44) u108 108),(R u16 Z566 16),(R u16 Z566 16)⟩,(R u29 Z1508 29),(R (R Z2781 u102 102) u120 120),(R (R Z5229 u15 15) u79 79)⟩,⟨⟨(R u20 Z995 20),Z6971,(R u20 Z995 20),(R u20 Z995 20)⟩,Z1825,(R u109 (R u93 Z3151 93) 109),(R (R Z5689 u56 56) u120 120)⟩⟩,⟨⟨⟨Z172,Z6158,Z172,Z172⟩,⟨Z1230,Z7534,Z1230,Z1230⟩,(R Z2238 u108 108),Z3739⟩,⟨⟨(R Z404 u80 80),Z6472,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1414,(R (R Z7748 u44 44) u108 108),Z1414,Z1414⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4904 u15 15) u79 79)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6735,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u29 Z1557 29),(R u113 Z2928 113),(R (R Z5261 u15 15) u79 79)⟩,⟨⟨(R u29 Z1050 29),Z7037,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R Z1865 u108 108),Z3237,(R (R Z5848 u56 56) u120 120)⟩⟩,⟨⟨⟨Z244,Z6250,Z244,Z244⟩,⟨Z1316,(R (R Z7590 u44 44) u108 108),Z1316,Z1316⟩,(R u109 Z2323 109),Z3866⟩,⟨⟨Z492,Z6534,Z492,Z492⟩,⟨Z1451,(R (R Z7818 u44 44) u108 108),Z1451,Z1451⟩,Z2575,(R (R Z5038 u56 56) u120 120)⟩,⟨⟨(R u16 Z788 16),Z6806,(R u16 Z788 16),(R u16 Z788 16)⟩,Z1637,Z2990,(R (R Z5427 u56 56) u120 120)⟩,⟨⟨Z1120,(R (R Z7111 u44 44) u108 108),Z1120,Z1120⟩,(R u39 Z1983 39),Z3339,Z5994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z6074 u44 44) u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1155,(R (R Z7265 u44 44) u108 108),Z1155,Z1155⟩,(R u45 Z2084 45),Z3594⟩,⟨⟨(R Z347 u79 79),Z6402,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1355,(R (R Z7660 u44 44) u108 108),Z1355,Z1355⟩,(R u109 Z2365 109),Z4754⟩,⟨⟨Z542,Z6596,Z542,Z542⟩,(R u93 Z1495 93),(R (R Z2677 u84 84) u120 120),(R (R Z5174 u56 56) u120 120)⟩,⟨⟨Z979,Z6885,Z979,Z979⟩,Z1801,(R u124 Z3087 124),(R (R Z5613 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6130,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,Z7501,Z1201,Z1201⟩,(R Z2185 u108 108),Z3677⟩,⟨⟨Z383,Z6442,Z383,Z383⟩,⟨Z1395,(R (R Z7713 u44 44) u108 108),Z1395,Z1395⟩,(R (R Z2483 u80 80) u108 108),Z4819⟩,⟨⟨(R u16 Z571 16),(R (R (R Z6650 u44 44) u108 108) u128 128),(R u16 Z571 16),(R u16 Z571 16)⟩,(R u93 Z1528 93),(R (R Z2786 u102 102) u120 120),(R (R Z5240 u15 15) u79 79)⟩,⟨⟨(R u20 Z999 20),Z6987,(R u20 Z999 20),(R u20 Z999 20)⟩,Z1834,Z3182,(R (R Z5713 u56 56) u120 120)⟩⟩,⟨⟨⟨Z180,Z6182,Z180,Z180⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z7548 u44 44) u108 108),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,(R u45 Z2302 45),Z3759⟩,⟨⟨(R u65 Z441 65),(R Z6490 u128 128),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,(R (R Z7752 u44 44) u108 108),Z1419,Z1419⟩,(R u49 Z2530 49),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6744,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1580 93),Z2946,(R (R Z5267 u15 15) u79 79)⟩,⟨⟨(R u93 Z1082 93),Z7065,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z1870 u108 108),(R Z3261 u128 128),(R (R Z5865 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z6266 u44 44) u108 108),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1329,(R (R Z7605 u44 44) u108 108),Z1329,Z1329⟩,(R u109 Z2328 109),Z3875⟩,⟨⟨Z498,(R (R Z6544 u44 44) u108 108),Z498,Z498⟩,⟨(R Z1460 u84 84),(R (R (R Z7826 u44 44) u108 108) u128 128),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u49 Z2589 49),(R (R Z5053 u56 56) u120 120)⟩,⟨⟨(R u16 Z792 16),Z6813,(R u16 Z792 16),(R u16 Z792 16)⟩,(R (R Z1656 u80 80) u128 128),Z3012,(R (R Z5490 u56 56) u120 120)⟩,⟨⟨Z1128,Z7122,Z1128,Z1128⟩,(R u39 (R Z1998 u37 37) 39),Z3456,Z6006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6030,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1135,Z7159,Z1135,Z1135⟩,(R u39 (R u38 Z2034 38) 39),Z3533⟩,⟨⟨Z285,(R Z6290 u128 128),Z285,Z285⟩,⟨Z1341,(R (R (R Z7617 u44 44) u108 108) u128 128),Z1341,Z1341⟩,(R u45 Z2333 45),Z3880⟩,⟨⟨Z504,Z6556,Z504,Z504⟩,(R u93 Z1484 93),(R u113 Z2612 113),(R (R (R (R Z5069 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u16 Z797 16),Z6834,(R u16 Z797 16),(R u16 Z797 16)⟩,(R Z1736 u33 33),(R u124 Z3029 124),Z5526⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6085,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1179,Z7348,Z1179,Z1179⟩,(R Z2133 u97 97),Z3620⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z6412,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1360,(R (R Z7671 u44 44) u108 108),Z1360,Z1360⟩,(R u45 (R u39 Z2393 39) 45),(R (R Z4772 u15 15) u79 79)⟩,⟨⟨(R Z559 u79 79),Z6614,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u29 Z1501 29),(R u113 Z2714 113),(R (R Z5208 u15 15) u79 79)⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6912,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R Z1815 u97 97),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R Z5648 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6142 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1207 20),Z7516,(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2203,Z3715⟩,⟨⟨Z392,Z6456,Z392,Z392⟩,⟨Z1407,Z7719,Z1407,Z1407⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨Z593,Z6694,Z593,Z593⟩,(R u93 Z1533 93),(R (R Z2834 u103 103) u120 120),(R (R Z5248 u15 15) u79 79)⟩,⟨⟨(R u20 Z1004 20),Z7007,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1850,(R Z3208 u128 128),(R (R Z5748 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z6206 u44 44) u108 108),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u29 Z1255 29),(R (R Z7571 u44 44) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2316 109),Z3767⟩,⟨⟨Z472,(R (R Z6506 u44 44) u108 108),Z472,Z472⟩,⟨(R u20 Z1430 20),(R (R Z7778 u44 44) u108 108),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u113 Z2552 113),(R (R Z4962 u56 56) u120 120)⟩,⟨⟨Z714,Z6774,Z714,Z714⟩,(R u93 Z1594 93),Z2979,(R (R (R (R Z5299 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1101,Z7091,Z1101,Z1101⟩,(R u38 Z1940 38),Z3280,Z5964⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6052,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1143,Z7204,Z1143,Z1143⟩,Z2048,Z3566⟩,⟨⟨(R Z296 u102 102),Z6362,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1345,Z7637,Z1345,Z1345⟩,(R u45 (R u38 Z2338 38) 45),Z3884⟩,⟨⟨Z508,Z6578,Z508,Z508⟩,(R u93 Z1488 93),(R u113 Z2616 113),Z5116⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6858,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R (R Z1761 u97 97) u102 102),(R u124 Z3033 124),Z5550⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6114,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,(R (R Z7380 u44 44) u108 108),Z1193,Z1193⟩,(R Z2158 u44 44),Z3642⟩,⟨⟨(R u16 Z358 16),(R (R Z6422 u44 44) u108 108),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1380,(R (R Z7690 u44 44) u108 108),Z1380,Z1380⟩,(R u109 Z2411 109),(R (R (R (R Z4780 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R Z563 u79 79),(R (R Z6634 u44 44) u108 108),(R Z563 u79 79),(R Z563 u79 79)⟩,(R u29 Z1505 29),(R u38 Z2754 38),(R (R Z5224 u15 15) u79 79)⟩,⟨⟨(R u20 Z992 20),Z6950,(R u20 Z992 20),(R u20 Z992 20)⟩,Z1821,(R u109 (R u93 Z3141 93) 109),(R (R Z5659 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6152,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1215,(R (R Z7524 u44 44) u108 108),Z1215,Z1215⟩,Z2235,Z3735⟩,⟨⟨(R Z401 u80 80),(R (R Z6466 u44 44) u108 108),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1411,Z7737,Z1411,Z1411⟩,(R u113 Z2511 113),(R (R Z4899 u56 56) u120 120)⟩,⟨⟨(R Z612 u80 80),Z6726,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1553,(R (R Z2838 u103 103) u120 120),(R (R Z5256 u15 15) u79 79)⟩,⟨⟨(R u20 Z1008 20),(R (R (R Z7021 u44 44) u108 108) u128 128),(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z1857,Z3232,(R (R Z5784 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6238,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z7582,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2320 109),Z3830⟩,⟨⟨Z486,Z6518,Z486,Z486⟩,⟨Z1445,(R (R Z7797 u44 44) u108 108),Z1445,Z1445⟩,(R u113 Z2556 113),Z5005⟩,⟨⟨(R Z720 u80 80),(R (R Z6799 u44 44) u108 108),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u16 Z1625 16),(R u124 Z2986 124),(R (R (R (R Z5309 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1114,Z7102,Z1114,Z1114⟩,(R u38 (R Z1947 u37 37) 38),Z3320,Z5988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6066,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1147,(R (R Z7250 u44 44) u108 108),Z1147,Z1147⟩,(R (R (R Z2080 u102 102) u103 103) u120 120),Z3575⟩,⟨⟨(R u39 Z310 39),Z6378,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1352,Z7648,Z1352,Z1352⟩,(R u109 Z2359 109),Z4737⟩,⟨⟨Z512,Z6588,Z512,Z512⟩,(R u93 Z1492 93),(R (R Z2649 u56 56) u60 60),Z5141⟩,⟨⟨(R Z934 u81 81),(R (R Z6866 u44 44) u108 108),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u39 Z1770 39),Z3051,(R (R Z5594 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6124,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1198,(R (R Z7494 u44 44) u108 108),Z1198,Z1198⟩,Z2182,Z3672⟩,⟨⟨(R u16 Z370 16),Z6434,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1390,(R Z7704 u128 128),Z1390,Z1390⟩,(R u16 Z2455 16),Z4802⟩,⟨⟨Z567,(R (R Z6642 u44 44) u108 108),Z567,Z567⟩,(R u29 Z1509 29),(R Z2782 u120 120),(R (R (R (R Z5231 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u20 Z996 20),Z6973,(R u20 Z996 20),(R u20 Z996 20)⟩,Z1828,Z3158,(R (R Z5694 u56 56) u120 120)⟩⟩,⟨⟨⟨Z174,Z6162,Z174,Z174⟩,⟨Z1235,(R (R Z7539 u44 44) u108 108),Z1235,Z1235⟩,(R Z2239 u108 108),Z3741⟩,⟨⟨(R Z405 u80 80),Z6478,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u20 Z1415 20),(R (R Z7749 u44 44) u108 108),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u49 Z2523 49),Z4907⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6736,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u29 Z1564 29),(R u113 Z2933 113),(R (R Z5262 u15 15) u79 79)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7046 u44 44) u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z1866 u108 108),(R Z3258 u128 128),(R (R Z5849 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z6254,Z247,Z247⟩,⟨Z1322,Z7593,Z1322,Z1322⟩,(R u109 Z2324 109),Z3868⟩,⟨⟨Z495,Z6536,Z495,Z495⟩,⟨(R u124 Z1452 124),(R (R (R Z7822 u44 44) u108 108) u128 128),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u49 Z2576 49),(R (R Z5043 u56 56) u120 120)⟩,⟨⟨(R u16 Z789 16),Z6807,(R u16 Z789 16),(R u16 Z789 16)⟩,(R Z1653 u80 80),Z2992,(R (R Z5450 u56 56) u120 120)⟩,⟨⟨Z1121,Z7114,Z1121,Z1121⟩,(R u39 Z1984 39),Z3352,Z5996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z6076 u44 44) u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1158,(R (R Z7272 u44 44) u108 108),Z1158,Z1158⟩,(R u109 Z2110 109),Z3614⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z6404,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1356,(R (R Z7667 u44 44) u108 108),Z1356,Z1356⟩,Z2382,Z4763⟩,⟨⟨Z546,(R Z6598 u128 128),Z546,Z546⟩,(R u93 Z1496 93),Z2681,Z5176⟩,⟨⟨Z980,(R (R Z6894 u44 44) u108 108),Z980,Z980⟩,Z1811,(R u124 Z3093 124),(R (R Z5634 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6132,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1202 20),Z7503,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R Z2186 u108 108),Z3679⟩,⟨⟨Z385,Z6444,Z385,Z385⟩,⟨Z1400,(R (R Z7714 u44 44) u108 108),Z1400,Z1400⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z4826⟩,⟨⟨Z573,(R (R (R Z6652 u44 44) u108 108) u128 128),Z573,Z573⟩,(R u93 Z1529 93),Z2787,(R (R (R (R Z5243 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R u20 Z1000 20),(R Z6991 u128 128),(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1837,Z3183,Z5716⟩⟩,⟨⟨⟨Z182,Z6184,Z182,Z182⟩,⟨(R Z1251 u120 120),(R (R Z7549 u44 44) u108 108),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u45 (R Z2312 u37 37) 45),Z3761⟩,⟨⟨Z455,Z6494,Z455,Z455⟩,⟨(R u20 Z1421 20),(R (R (R Z7753 u44 44) u108 108) u128 128),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u49 Z2531 49),(R (R Z4931 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6753,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u93 Z1581 93),Z2965,(R (R Z5271 u15 15) u79 79)⟩,⟨⟨(R u93 Z1083 93),Z7082,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z1917 109),Z3263,(R (R Z5871 u56 56) u120 120)⟩⟩,⟨⟨⟨Z275,(R (R Z6268 u44 44) u108 108),Z275,Z275⟩,⟨Z1330,(R (R Z7612 u44 44) u108 108),Z1330,Z1330⟩,Z2329,Z3876⟩,⟨⟨Z499,Z6546,Z499,Z499⟩,⟨(R u29 Z1474 29),(R (R (R Z7831 u44 44) u108 108) u128 128),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2602 113),(R (R Z5059 u15 15) u79 79)⟩,⟨⟨(R u16 Z793 16),(R (R Z6822 u44 44) u108 108),(R u16 Z793 16),(R u16 Z793 16)⟩,(R (R Z1657 u80 80) u128 128),Z3018,(R (R Z5495 u56 56) u120 120)⟩,⟨⟨Z1131,(R (R Z7130 u44 44) u108 108),Z1131,Z1131⟩,(R u39 (R Z2001 u37 37) 39),Z3458,Z6008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18534 ok18534)
