import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s15301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15838920812) (lf 57349) (lf 57349)) (lf 9076626847213796245654) (lf 15101321375) (lf 3408255)) (node (lf 87420906365067) (lf 12819226783) (lf 9076870068535266164902) (lf 13691387980)) (node (lf 855771350710796430) (lf 630859) (lf 16577798329) (lf 7527091332868290822190)) (node (lf 97318390292621) (lf 1761367) (lf 3162407) (lf 116561923440716))) (node (node (node (lf 1089541) (lf 130855037943876) (lf 1089541) (lf 1089541)) (lf 1564851) (lf 106994141370981130044981282) (lf 1134996726765027356)) (node (lf 114358941237388) (lf 581699) (lf 68726792478797) (lf 100066027552796)) (node (lf 1351843) (lf 130305886871693) (lf 114852675792889672658288700) (lf 9371954891426951331886)) (node (lf 91277957943850287122169870) (lf 696393) (lf 3408183) (lf 10403020812))) (node (node (node (lf 13355835527) (lf 9445804899425009385484) (lf 13355835527) (lf 13355835527)) (lf 8389107765) (lf 7315726437) (lf 13087801408)) (node (lf 954862087519248530) (lf 7822338331541218279556) (lf 139654017630382) (lf 98966650126366)) (node (lf 10847144912192639614982) (lf 12322920488879407022094) (lf 9408965512754617893054) (lf 109963377180726)) (node (lf 12953460909) (lf 1728667) (lf 3408207) (lf 13154607172))) (node (node (node (lf 86321394720907) (lf 8781713142954398154832) (lf 86321394720907) (lf 86321394720907)) (lf 4362592303) (lf 7449944167) (lf 864776900026302492)) (node (lf 1286299) (lf 1646665) (lf 16443547861) (lf 9297969755648862617644)) (node (lf 127555698294948) (lf 14295916691) (lf 3293443) (lf 9371900858127027437632)) (node (lf 134702322573461) (lf 14832804045) (lf 3244397) (lf 17181925504)))) (node (node (node (node (lf 1138821) (lf 108863462883376) (lf 1138821) (lf 1138821)) (lf 12953526455) (lf 1843297) (lf 3539327)) (node (lf 96217938927759) (lf 8657575985) (lf 197919140266056) (lf 16912613500)) (node (lf 253981) (lf 1053954476615417994) (lf 17248886969) (lf 7822284274044454305838)) (node (lf 6936768500368374268044) (lf 135804116066455) (lf 3457325) (lf 138552156323916))) (node (node (node (lf 10000375941) (lf 127556637229126) (lf 10000375941) (lf 10000375941)) (lf 1466539) (lf 1876163) (lf 10603749406)) (node (lf 12013707411) (lf 1630403) (lf 1135037413930598604) (lf 109961632350236)) (node (lf 1351717) (lf 130305886822541) (lf 9445872513900345000124) (lf 105565196386356)) (node (lf 8781505959783715651750) (lf 778267) (lf 3391803) (lf 1269908))) (node (node (node (lf 1006739467) (lf 114361558548560) (lf 1006739467) (lf 1006739467)) (lf 12953559221) (lf 7315693637) (lf 13690830915)) (node (lf 100615985488019) (lf 1630279) (lf 16443662547) (lf 8265006123018195828766)) (node (lf 12416508069) (lf 6510223433) (lf 70927023611969) (lf 123157516910646)) (node (lf 864788446912544912) (lf 6510321741) (lf 3473755) (lf 13959913552))) (node (node (node (lf 86321394720901) (lf 9445804952201567518828) (lf 86321394720901) (lf 86321394720901)) (lf 4228309023) (lf 7449927719) (lf 864785696119324716)) (node (lf 1286173) (lf 7047028807) (lf 69826975031351) (lf 7527172396562072010796)) (node (lf 11611234443) (lf 7852433491) (lf 3547567) (lf 123158187999296)) (node (lf 9002857885867424759972) (lf 16980353181) (lf 3449251) (lf 882790748645785614)))) (node (node (node (node (lf 1204359) (lf 13154844740) (lf 1204359) (lf 1204359)) (lf 1515701) (lf 141302345474257) (lf 1179715)) (node (lf 711647915559436422) (lf 141300197695665) (lf 7449976939) (lf 7895918118056491204636)) (node (lf 794655) (lf 59928551661581) (lf 1040507) (lf 8265060175009817395246)) (node (lf 8707709974640019669132) (lf 1108003719927611542) (lf 3211569) (lf 138552693194836))) (node (node (node (lf 13221666949) (lf 140750776959046) (lf 13221666949) (lf 13221666949)) (lf 2056347) (lf 1892547) (lf 11677491246)) (node (lf 7748434236364146507923) (lf 46734412161093) (lf 1135037413527748780) (lf 123155772080156)) (node (lf 11611185285) (lf 8707854107422429315212) (lf 115457138711704186634747966) (lf 116560312827956)) (node (lf 1450033) (lf 1810635) (lf 3195205) (lf 11007123492))) (node (node (node (lf 11476787339) (lf 8707800048277673082928) (lf 11476787339) (lf 11476787339)) (lf 12685058221) (lf 15906709733) (lf 15033720928)) (node (lf 118209782210711) (lf 98531217821732469624815622) (lf 2007157) (lf 116558836432926)) (node (lf 15637880999) (lf 123709085524113) (lf 17249067233) (lf 9371846814931498893376)) (node (lf 12282388627) (lf 6241820701) (lf 3162467) (lf 15838961772))) (node (node (lf 112710479126669) (lf 8523341855) (lf 15638257863) (lf 11678122030)) (node (lf 121508719730837) (lf 114912455614661) (lf 17114783975) (lf 9298077842039919706156)) (node (lf 1417261) (lf 117112149942421) (lf 3408159) (lf 9372081002112122585152)) (node (lf 1396149973036711974) (lf 778327) (lf 3391869) (lf 107761669537806)))) (node (node (node (node (lf 1335435) (lf 108864805060676) (lf 1335435) (lf 1335435)) (lf 1548467) (lf 1153045214564942032) (lf 963859940924637212)) (node (lf 114908697059469) (lf 1153027620231151792) (lf 16040943819) (lf 94568469331996)) (node (lf 6510092317) (lf 100344827939109294114947084) (lf 2056427) (lf 116559910174766)) (node (lf 61026184060967) (lf 712789) (lf 3424565) (lf 139652339056726))) (node (node (node (lf 4764852231) (lf 140753058660456) (lf 4764852231) (lf 4764852231)) (lf 4362575917) (lf 1925283) (lf 900825483422752832)) (node (lf 117108525670533) (lf 117111478853765) (lf 139654017663206) (lf 94568603549726)) (node (lf 30239724199943) (lf 7449747471) (lf 141304358953199) (lf 139650057355316)) (node (lf 106114751783085) (lf 1827019) (lf 3293511) (lf 11812429872))) (node (node (node (lf 42333143932939) (lf 8560226106682844512324) (lf 42333143932939) (lf 42333143932939)) (lf 16980091053) (lf 16443547845) (lf 16912449603)) (node (lf 963870385950048390) (lf 963880284776317062) (lf 16443662549) (lf 139648580960286)) (node (lf 101166882275492) (lf 1728595) (lf 17249050817) (lf 112163071557696)) (node (lf 1387141674136125476) (lf 15101305045) (lf 3211625) (lf 16375832692))) (node (node (lf 7527046280383705464964) (lf 17114341567) (lf 16040911015) (lf 12886081600)) (node (lf 990895282651873420) (lf 127556839325892) (lf 17249001717) (lf 138550008840236)) (node (lf 59926672416781) (lf 990909030104334484) (lf 3195173) (lf 123158724870216)) (node (lf 135802102669463) (lf 778271) (lf 3506557) (lf 13288767558))))) (node (node (node (node (node (lf 548871) (lf 15973138542) (lf 548871) (lf 548871)) (lf 9076653869361651826838) (lf 17114587351) (lf 3441023)) (node (lf 96216999387275) (lf 17114325167) (lf 197919140266084) (lf 14228258900)) (node (lf 999886538786652302) (lf 876619) (lf 17248985321) (lf 8264961095818015064110)) (node (lf 103915728511117) (lf 7986667603) (lf 3227943) (lf 117661435084876))) (node (node (node (lf 2483134469) (lf 134153572876356) (lf 2483134469) (lf 2483134469)) (lf 1564843) (lf 1892581) (lf 864777994370547742)) (node (lf 114361021636750) (lf 614467) (lf 68726792429645) (lf 7896071240443822080028)) (node (lf 1368227) (lf 130306155323589) (lf 114852675792889672121417788) (lf 138550143057966)) (node (lf 131403384971407) (lf 794697) (lf 3424567) (lf 16845471756))) (node (node (node (lf 11208417415) (lf 7674638246268285353998) (lf 11208417415) (lf 11208417415)) (lf 4094009373) (lf 7852597349) (lf 13422362691)) (node (lf 954862087049461892) (lf 8412634141899923931268) (lf 1144045712696983726) (lf 100066161770526)) (node (lf 12282355879) (lf 1712209) (lf 2105473) (lf 112162400469046)) (node (lf 11879686289) (lf 1663131) (lf 3457359) (lf 16845930564))) (node (node (node (lf 95117487743115) (lf 9445795929609149972560) (lf 95117487743115) (lf 95117487743115)) (lf 4362592287) (lf 7986815079) (lf 10470162460)) (node (lf 1302683) (lf 4899528773) (lf 9298262528114529304756) (lf 100067101294636)) (node (lf 1400875) (lf 14430134419) (lf 3350935) (lf 8265105220901695832128)) (node (lf 103916265447573) (lf 16980353237) (lf 3482023) (lf 738675560435449868)))) (node (node (node (node (lf 1204357) (lf 114361021104176) (lf 1204357) (lf 1204357)) (lf 1515703) (lf 794705) (lf 89620667826204)) (node (lf 96217938911371) (lf 11806492703664705601584) (lf 197919140249672) (lf 17046831230)) (node (lf 4362330141) (lf 1679437) (lf 140753999134952) (lf 105564793733166)) (node (lf 8707709976289488486564) (lf 1108007568553951430) (lf 3506477) (lf 139651667968076))) (node (node (node (lf 11074117765) (lf 129755660517446) (lf 11074117765) (lf 11074117765)) (lf 1466523) (lf 1876131) (lf 11544059948)) (node (lf 14161191059) (lf 1663171) (lf 1135037413930598572) (lf 112160655638556)) (node (lf 10773348923200854310916) (lf 8117504253868195217548) (lf 9445872513899808129212) (lf 9371810779537410097204)) (node (lf 8781442908838841073806) (lf 104576584825608356753915930) (lf 3375425) (lf 2056340))) (node (node (node (lf 9597722763) (lf 9445804912619148918820) (lf 9597722763) (lf 9597722763)) (lf 12953559213) (lf 7315693605) (lf 13691805772)) (node (lf 118208171532435) (lf 5839069255) (lf 16443662515) (lf 105563719991326)) (node (lf 15637733541) (lf 123709085556937) (lf 70926889394241) (lf 138550679928886)) (node (lf 3691421747) (lf 8389402717) (lf 3490139) (lf 16846028880))) (node (node (lf 95117487743109) (lf 8523341879) (lf 7986798663) (lf 918828891647868972)) (node (lf 10478164998020038606860) (lf 5436416069) (lf 13798732086116386390102) (lf 109962706092076)) (node (lf 15772000427) (lf 7852433477) (lf 3244301) (lf 9298167925027583557696)) (node (lf 9002857885867424759956) (lf 1826911) (lf 3187075) (lf 1062939682415673380)))) (node (node (node (node (lf 1335431) (lf 13289062470) (lf 1335431) (lf 1335431)) (lf 1581241) (lf 1153045214564942032) (lf 900809546141335580)) (node (lf 783705509597364358) (lf 869299194305118384) (lf 16040960235) (lf 8264852999531353325596)) (node (lf 6510092319) (lf 100344827939109294114947140) (lf 2072827) (lf 112161863598126)) (node (lf 8707709976289488437388) (lf 1108007568553853078) (lf 3244337) (lf 139652204838996))) (node (node (node (lf 13221798021) (lf 127557308317776) (lf 13221798021) (lf 13221798021)) (lf 9224227824150015983770) (lf 1892515) (lf 13087653934)) (node (lf 99516339626131) (lf 97926681079912863791333380) (lf 1957999) (lf 138548935098396)) (node (lf 12148056197) (lf 8707854109071898083468) (lf 115457138711704186634616894) (lf 117659824472116)) (node (lf 35737416622125) (lf 2056413) (lf 3227973) (lf 16845668388))) (node (node (node (lf 13624270987) (lf 8781587024572645507120) (lf 13624270987) (lf 13624270987)) (lf 12685058205) (lf 15638241477) (lf 15033172035)) (node (lf 819742003734659206) (lf 127008023060679) (lf 64329148440629) (lf 117658348077086)) (node (lf 12416589989) (lf 123159329734856) (lf 17249067201) (lf 7822338327135587500096)) (node (lf 8929043885775664726162) (lf 8389369933) (lf 3195235) (lf 16846258284))) (node (node (lf 95118293049477) (lf 12953575607) (lf 15638257831) (lf 12080775220)) (node (lf 846763051944411276) (lf 128107132035271) (lf 17114783959) (lf 116559775957036)) (node (lf 59926403964965) (lf 134705007206597) (lf 3473695) (lf 112163608428616)) (node (lf 1396180759832092722) (lf 8523604055) (lf 3416479) (lf 130851414065166)))) (node (node (node (node (lf 1597579) (lf 114362363281476) (lf 1597579) (lf 1597579)) (lf 1548459) (lf 140752589668560) (lf 1008895937198424092)) (node (lf 114910844559503) (lf 1153027620231119024) (lf 16040943787) (lf 7527055294175667142684)) (node (lf 794689) (lf 100344827939109294114897932) (lf 2072701) (lf 117659421818926)) (node (lf 61026184060943) (lf 794711) (lf 3473717) (lf 138553498501216))) (node (node (node (lf 4765048839) (lf 130857722298476) (lf 4765048839) (lf 4765048839)) (lf 8389140541) (lf 1990851) (lf 963875879145463872)) (node (lf 117110136348821) (lf 125908377247941) (lf 1144045712696983726) (lf 7527055295275178770462)) (node (lf 56628540203047) (lf 7449665551) (lf 9445881521099734106334) (lf 8265006136212335362102)) (node (lf 12953460911) (lf 2056415) (lf 3457357) (lf 16845766704))) (node (node (node (lf 42333143932933) (lf 8560226107782356140102) (lf 42333143932933) (lf 42333143932933)) (lf 16980091037) (lf 16443547813) (lf 17046986878)) (node (lf 963870386419851398) (lf 1035937878814244998) (lf 16980549861) (lf 7895990184446622285868)) (node (lf 1044936280432230564) (lf 5839167571) (lf 17248821441) (lf 7896161332227578953792)) (node (lf 11363716799950764785700) (lf 15101305037) (lf 3228009) (lf 16846323828))) (node (node (lf 7527046286980775231620) (lf 12819292335) (lf 16577781959) (lf 1135012668878323776)) (node (lf 8117414155484147122316) (lf 127557309112518) (lf 16577896681) (lf 139649520484396)) (node (lf 59926403915789) (lf 1098999269653364884) (lf 3227941) (lf 138551887888456)) (node (lf 135801968418967) (lf 8523603999) (lf 3539325) (lf 15570468968))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107763280150566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 106115288719541) (lf 14967038111) (lf 3473791)) (node (lf 87420906365063) (lf 17114325151) (lf 1621353597059760200) (lf 14362476630)) (node (lf 999903581552459926) (lf 15772262603) (lf 17248985273) (lf 100067235512366)) (node (lf 130304007577741) (lf 7986667591) (lf 3309863) (lf 123158993305676))) (node (node (node (lf 4630618117) (lf 140750642741316) (lf 4630618117) (lf 4630618117)) (lf 1564827) (lf 1925349) (lf 1008895937332641822)) (node (lf 114361021636748) (lf 680003) (lf 68726792233005) (lf 8265006121918684200988)) (node (lf 1400995) (lf 114912724033677) (lf 114852565098911132447113276) (lf 139649654702126)) (node (lf 131403384938639) (lf 761931) (lf 3473719) (lf 10403037198))) (node (node (node (lf 13355901063) (lf 8781713106670514438158) (lf 13355901063) (lf 13355901063)) (lf 8389107757) (lf 7047258181) (lf 13423370312)) (node (lf 7822230220957683957892) (lf 8412670170696942895236) (lf 7986913395) (lf 7527136360068471586846)) (node (lf 11745419399) (lf 5436448841) (lf 70927023841377) (lf 116560447045686)) (node (lf 106114751766673) (lf 9224371956932425629850) (lf 3490133) (lf 13288824902))) (node (node (node (lf 112709673787531) (lf 9445804936808404729936) (lf 112709673787531) (lf 112709673787531)) (lf 8523358271) (lf 7047274567) (lf 864777999537930270)) (node (lf 1269907) (lf 57729259987013) (lf 2023543) (lf 7896071249239915102252)) (node (lf 3154485291) (lf 8929188018558074372242) (lf 3482023) (lf 117660629778496)) (node (lf 101716973625493) (lf 14832803997) (lf 3162487) (lf 1062934733606715404)))) (node (node (node (node (lf 1335429) (lf 127555160834096) (lf 1335429) (lf 1335429)) (lf 12953526453) (lf 1056865) (lf 105562780491840)) (node (lf 96217938911367) (lf 106115557171377) (lf 1908965) (lf 6641539521041959993372)) (node (lf 6509813789) (lf 44535388872717) (lf 140753999036600) (lf 109962840309806)) (node (lf 8707655931444491223180) (lf 999917328870719638) (lf 3359023) (lf 117661971955796))) (node (node (node (lf 13221601413) (lf 130855172161606) (lf 13221601413) (lf 13221601413)) (lf 1400987) (lf 1925351) (lf 13087637548)) (node (lf 12013723795) (lf 1728707) (lf 1067481769849749676) (lf 116558702215196)) (node (lf 10773348927598900822020) (lf 8707800064226900869260) (lf 9335178535360133824700) (lf 109963242962996)) (node (lf 8781505959783715651726) (lf 1827037) (lf 3408193) (lf 1269910))) (node (node (node (lf 11476770955) (lf 7674638259462424887334) (lf 11476770955) (lf 11476770955)) (lf 12953559197) (lf 7852564549) (lf 14227767363)) (node (lf 100615985488007) (lf 6912811079) (lf 16577880243) (lf 109961766567966)) (node (lf 12416589991) (lf 114912724066449) (lf 17249067261) (lf 139650191573046)) (node (lf 12282405043) (lf 6241820749) (lf 3318163) (lf 15570526312))) (node (node (lf 112709673787525) (lf 4228243487) (lf 6912794663) (lf 11543904300)) (node (lf 103914386137229) (lf 7047028805) (lf 13798700558169410289718) (lf 8265060173910305767468)) (node (lf 11745452171) (lf 12544308438262509879364) (lf 3391773) (lf 138551351017536)) (node (lf 1499191) (lf 794719) (lf 3219847) (lf 1130537657895387172)))) (node (node (node (node (lf 1597575) (lf 15839199340) (lf 1597575) (lf 1597575)) (lf 94905178124558540946620442) (lf 123709958095056) (lf 918820090991370268)) (node (lf 783713206178758790) (lf 9445602264933595545776) (lf 15906726091) (lf 86871887822876)) (node (lf 532509) (lf 100344237589254090412032012) (lf 2089211) (lf 9298077843139431333934)) (node (lf 1433647) (lf 6510272597) (lf 3375413) (lf 123159664394326))) (node (node (node (lf 1105927) (lf 129756331606096) (lf 1105927) (lf 1105927)) (lf 1548349) (lf 1990891) (lf 12080930868)) (node (lf 117108525670547) (lf 97926681115941660810297348) (lf 8523735147) (lf 139648446742556)) (node (lf 8412526040113556504708) (lf 7449747527) (lf 115457138711704186097745982) (lf 123157382692916)) (node (lf 167129056133164) (lf 1810587) (lf 3293509) (lf 11141341222))) (node (node (node (lf 7453250302387237781643) (lf 7674737355146901635140) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16980091061) (lf 16443613413) (lf 15033983072)) (node (lf 963857191810515078) (lf 118210990497927) (lf 68727329169461) (lf 123155906297886)) (node (lf 15637880997) (lf 114912656949392) (lf 141304358772929) (lf 7896125303430559924288)) (node (lf 1482805) (lf 6241755165) (lf 3309923) (lf 15973179502))) (node (node (lf 112710479093893) (lf 12953575599) (lf 16577847527) (lf 12214992950)) (node (lf 990878240020267148) (lf 128107132035269) (lf 17114783927) (lf 117659287601196)) (node (lf 26941055082509) (lf 121510330671253) (lf 3490079) (lf 8265096218100487585864)) (node (lf 101717107859607) (lf 6376054815) (lf 3441021) (lf 1228948)))) (node (node (node (node (lf 1335443) (lf 127556503011396) (lf 1335443) (lf 1335443)) (lf 1548443) (lf 140752589652176) (lf 10940022812)) (node (lf 114910844559501) (lf 1153027620096901296) (lf 9224444023324234301610) (lf 95667980976156)) (node (lf 303139) (lf 114912724082885) (lf 70926889558125) (lf 9371909855430677545006)) (node (lf 61026049777679) (lf 712777) (lf 3506485) (lf 139653010145376))) (node (node (node (lf 10134610055) (lf 140753461313646) (lf 10134610055) (lf 10134610055)) (lf 4094074925) (lf 1990819) (lf 12886237248)) (node (lf 810733704834072708) (lf 117111747289221) (lf 131407344877742) (lf 95668115193886)) (node (lf 10847144912193109418018) (lf 12322920488879407054918) (lf 9445881521099733975230) (lf 105565330604086)) (node (lf 11879702673) (lf 1826971) (lf 3490125) (lf 1507483))) (node (node (node (lf 42334217805837) (lf 8781713137456840015942) (lf 42334217805837) (lf 42334217805837)) (lf 9298023808193998979228) (lf 15369543845) (lf 17046683715)) (node (lf 237595) (lf 8486466154191170060422) (lf 16980549845) (lf 95669054717996)) (node (lf 127555161342116) (lf 5704933395) (lf 1157564759124213952) (lf 8265096213702441074752)) (node (lf 1387172460931489842) (lf 16980386013) (lf 3342697) (lf 16510050422))) (node (node (lf 1171471) (lf 12819292319) (lf 16577781927) (lf 1144019868133081152)) (node (lf 10551960982613777399822) (lf 127557309112516) (lf 17249001705) (lf 7527082325669036064814)) (node (lf 90673421238059478307651620) (lf 1098995421161226388) (lf 3309861) (lf 139651399532616)) (node (lf 7010591510958326464662) (lf 15101321431) (lf 3359103) (lf 1507478))))) (node (node (node (node (node (lf 1106053) (lf 107763951239216) (lf 1106053) (lf 1106053)) (lf 12953526455) (lf 17114587295) (lf 3506559)) (node (lf 96216999387271) (lf 1581121) (lf 1621353597059760200) (lf 15033565280)) (node (lf 999903581552459918) (lf 13758980235) (lf 16443580601) (lf 7379562416274619760686)) (node (lf 130303739076749) (lf 118211661586583) (lf 3391789) (lf 9298167931624653324364))) (node (node (node (lf 4630814725) (lf 114362497499206) (lf 4630814725) (lf 4630814725)) (lf 2056383) (lf 1990885) (lf 10940039198)) (node (lf 10134659219) (lf 1614019) (lf 13429720636300764741676) (lf 105563585773596)) (node (lf 1466531) (lf 130306155323533) (lf 9445872513900345131228) (lf 8265006135112823734324)) (node (lf 7010555477762724118670) (lf 761883) (lf 3359035) (lf 16845488142))) (node (node (node (lf 13356032135) (lf 108864000409670) (lf 13356032135) (lf 13356032135)) (lf 8389107741) (lf 7047258149) (lf 13691543628)) (node (lf 954862087519248516) (lf 8412670172895966150788) (lf 16577896691) (lf 7896071241543333707806)) (node (lf 8486322024707295297670) (lf 6510223437) (lf 70927023841345) (lf 117659958689846)) (node (lf 12953460881) (lf 1810525) (lf 3391835) (lf 16845946950))) (node (node (node (lf 112710479093899) (lf 9445795942803289505896) (lf 112710479093899) (lf 112710479093899)) (lf 4228309039) (lf 7047274535) (lf 10604380190)) (node (lf 1269899) (lf 5436416071) (lf 69826975260727) (lf 105564659515436)) (node (lf 11745468587) (lf 1744981) (lf 3514795) (lf 9298122889031309770816)) (node (lf 134702591025301) (lf 14832738461) (lf 3252619) (lf 85222084427790)))) (node (node (node (node (lf 1138823) (lf 129754184122416) (lf 1138823) (lf 1138823)) (lf 12953526453) (lf 141302345490641) (lf 1335440)) (node (lf 6420178585566483398790) (lf 141300197728441) (lf 1908937) (lf 7084261378811794538524)) (node (lf 532511) (lf 59928820162573) (lf 1024123) (lf 7822338317239982850094)) (node (lf 8707709976289488486540) (lf 1108007568553951382) (lf 3457327) (lf 123159530176596))) (node (node (node (lf 11074183301) (lf 134153707094086) (lf 11074183301) (lf 11074183301)) (lf 2056363) (lf 1990887) (lf 11678277678)) (node (lf 14161207443) (lf 1613893) (lf 1135037413930401964) (lf 117658213859356)) (node (lf 12148121765) (lf 8707854109071898132620) (lf 70927023792239) (lf 112162266251316)) (node (lf 8781505959783715618958) (lf 1810643) (lf 3522881) (lf 2056342))) (node (node (node (lf 13624254603) (lf 1071957878195994672) (lf 13624254603) (lf 13624254603)) (lf 16980123837) (lf 6778560549) (lf 14362001475)) (node (lf 118208171532423) (lf 4899528711) (lf 9224480056519836713138) (lf 112160789856286)) (node (lf 15637815463) (lf 123709085556881) (lf 141304359002337) (lf 109964048269376)) (node (lf 12148170899) (lf 8389369941) (lf 3514795) (lf 16846225512))) (node (node (lf 95118293082253) (lf 8523341871) (lf 16040927463) (lf 918829991159496750)) (node (lf 121506572181645) (lf 7047094345) (lf 17114783987) (lf 112161729380396)) (node (lf 8633859947400709554314) (lf 134704470319301) (lf 3490077) (lf 139650862661696)) (node (lf 65424633258023) (lf 8523620447) (lf 3375485) (lf 140749837656192)))) (node (node (node (node (lf 1204363) (lf 17181376640) (lf 1204363) (lf 1204363)) (lf 1564861) (lf 140752589668572) (lf 954852741669879836)) (node (lf 97316511015053) (lf 1153027620231151800) (lf 15906726059) (lf 7527046286976412385308)) (node (lf 794653) (lf 100344827885064449117683724) (lf 2056435) (lf 9371864819434403758126)) (node (lf 26941189316623) (lf 5839167561) (lf 3391797) (lf 138552827412566))) (node (node (node (lf 2617368583) (lf 129757942218856) (lf 2617368583) (lf 2617368583)) (lf 4362575925) (lf 1925315) (lf 12215148598)) (node (lf 99516339626117) (lf 112713432342661) (lf 8523735087) (lf 7527046288075924013086)) (node (lf 1368103) (lf 5436399631) (lf 115457101795695841518534718) (lf 138550545711156)) (node (lf 11879702701) (lf 1827027) (lf 3162439) (lf 16845684774))) (node (node (node (lf 1155085) (lf 8560181070686570725444) (lf 1155085) (lf 1155085)) (lf 12684992669) (lf 15906676933) (lf 16912769148)) (node (lf 963870386419851410) (lf 1035945575462789314) (lf 16980549875) (lf 138549069316126)) (node (lf 15637881009) (lf 123159329734800) (lf 17249050849) (lf 8265060184905422045248)) (node (lf 64324987412517) (lf 8389369885) (lf 3178857) (lf 16846274670))) (node (node (lf 112711552966797) (lf 12953575583) (lf 16040911047) (lf 954868683783176256)) (node (lf 990895282651873428) (lf 114362699792580) (lf 9372058511608756486326) (lf 123156845821996)) (node (lf 59926672416805) (lf 1098999269653364932) (lf 3178789) (lf 8265105225299742343240)) (node (lf 135802102669479) (lf 1040479) (lf 3473789) (lf 1507476)))) (node (node (node (node (lf 7158066364012550996100) (lf 129755526299716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 2056381) (lf 843877) (lf 10469531676)) (node (lf 96766755192972) (lf 565315) (lf 1941613) (lf 98966515908636)) (node (lf 319523) (lf 114912724082829) (lf 114852675792889672658419772) (lf 123156980039726)) (node (lf 91277957943850287122169894) (lf 794709) (lf 3359031) (lf 139654889193596))) (node (node (node (lf 11208351879) (lf 8781713105571002810380) (lf 11208351879) (lf 11208351879)) (lf 4094074909) (lf 8929278100447367282850) (lf 12885450816)) (node (lf 954848892909928580) (lf 8412670172896167502018) (lf 139654017663150) (lf 7084360459103108497438)) (node (lf 10847144907794593103878) (lf 12322920488879407054862) (lf 9445881521099197104318) (lf 9371810780636921724982)) (node (lf 106114751783057) (lf 1728715) (lf 3359055) (lf 2056376))) (node (node (node (lf 9887797121270128132100) (lf 9445795924111591833670) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 4362592311) (lf 1892455) (lf 711654512695427100)) (node (lf 253979) (lf 1035945575395639430) (lf 16980549813) (lf 98967589650476)) (node (lf 127555698294950) (lf 14430150867) (lf 3187075) (lf 116561118134336)) (node (lf 101716973740181) (lf 15101304989) (lf 3195245) (lf 16846340214))) (node (node (lf 3154370575) (lf 17114325175) (lf 15503777959) (lf 13422952520)) (node (lf 105014031999119) (lf 1663051) (lf 17249001657) (lf 98967723868206)) (node (lf 90673421238059478307651596) (lf 1098999269653250196) (lf 3326245) (lf 9372081006510169096264)) (node (lf 9076653869361651925158) (lf 17114603743) (lf 3383707) (lf 15570485352))))))
set_option maxRecDepth 524288 in
private def p15301 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2c220fc48b083e122248fc40102052476183805491af235c48e4911806e244248ec4450909246e22b82c291df018400f48d9880221ba440c3df04a603e22ffc551083517ce1ef80f48bc70edc1bd45d58882120a2e7c5030535173643e88ee8b97119c46c45c988ce1222192c2a706490e9628783a48a4b143c292412d823a04b2075c0dd01d503f606f80fc85a30a84168413f823e04fa09ec11f0279171e14088808a63144429845378a2214da299c5110a65148628785208a47143c29145358a2214d22d4c5cf0b5117162e785c48b7b173c2de40058b9a00122dcc5cd0b7116ee2f185ba8ac317cc2b042158be608522cfc5ff0b3d10862ea8420875717241d545a98b960eaa2b0c5c7075508562d48214800b1584002490781c2241a48cc47705ad245e1ef88de91ff00ec47f42db85520b6a0a3c123028d04d609081348257112c09548c38556230a462c2a71189222e13a888a86e70a9c1b940b181ca02c2267c517099d05be092816e8a77145429d453d8a2a14f229fc5150a7d0c26155830881e7038407940f581c203d207dc0e101f50b0615382c0858f0a9c163449d8a321272294c5130a51149e289852683a7049c0e94365855a0d92081c0e30205040607181008a5b144c29645d1848e1742161c2a705850afe15382be85bb11ec16e452b8a2a14aa450c047114122ce15388b2864b0c94161491586be0e2a0c9c081003d06360c6821b032522ee23b88ac8b6f124c254414188ca050445d88f483c7115c0f14581875e0e2a0a0c11f054216042db814105a207b41c080d891b3047c0cc88d89137100c44d48ef89920f14057836486eb0dd447742b5853e0ad2489c4751201113608f844c9223119c47e490f809e0f12486c0411145242e24a83c485bb0aa4022838905b917b61f0837a8bbf17b42ef44a782f2112418884a68b4f17fc2d3821491fb047c47e490988a2240a1bfc43509790df61be83af06fd0b1615382c4920f0f9407a4905884a12f22f5c3bf07720e2a0f1c2a7005a17aa0efc1e303be08ca253c491094d17ae19482c289df13bc21f45d38bda174c21045e58bd61792481c4930959240624984bc91ff047c236814091fb065c09f446b854211ac1c282d091f70a140c1c407020906060c18181046511360cc813e87270a7c226836b05690e461c883b707250886023887484070d7c1c742018402088410142d785520b5a16dc04105b523e61ec86e187fa105206dc23b046e08e437040d781b6004406b48f7814e02f2258c3d9082912be2588425095d16262f1858891eb119424348f389f20dea478c165034104d622e813491df0dc41e24107843a085c2008106828f09f4140814683fb09ec0fe48ed814e0352475c515097d21ce0d0851110e504ae08e802302f604aa474c0a70185158e2328487023a05ec011856291cf012c03c487f81c621fc1e248e3816a238a472c55b08350c6e13a831a883b084c14d441b883a0eb420d45e983e6180c2d1c5e90b45238e1f280f681f3038407c48e184260a4a46fc40108292376025809082d304940b4801e91b7048c23c843e8bcf176c2c9c5e70b252366242813f11af13042eb48d582ce069a469c2610515234611d851e85670a7c15948cf8bd616da466c3b507860caa465c74f021e1b32464c11d0255147e287851e8993145c26483c4918f111417684868a57101c142853e874b09142528522820b038c082431b82ce06e40d64317862e0e9418d44c78a260f8c26e852c853b1da43ce85470f35031e28985290a56131c22a843e8183030400580c685370a7410b829a918b00c416048c389320c2216fc04505bd222e0dc888a85bf0aa41c4847b05bd226e141854086e7114c15f436f86de0dcc1e240038006000444d48c185520bcc23882dc917f00c406148bd802e035245dc5eb0bad22e605380d88a8314542a048b7854e0484019801e916b0d7c1e248b388ba00cc16145798bda15e2458c2f30bbb11c4456457f815208ca2b1c5dd0256158c2bf405581ce015244dc445090e226c15a42d985520b62456c2a905b511fe23b847f035121d615488ac8ae715942b945c390ea170a457c493097122b623f82da9157048c0a348a9814e034a453c34b0829229605c80b5003d228e15482de913b038444e48a1824611fc0a3476b8aa2154c2a6876a8b6716cc2b5c5e70ad516d607085b48b7f17fc2df45e18bce178244fc5130a5516c62f685b08acb15942e145878be6161a44bc0e1112d22761f385b5849a03e22bec5b50b9a15f203bc3e700ed225e1f48896913716c42f685d89133038c0738090912f096c07c4895911e17d624984aa8b3316642f485f49127059c0d44891885e10d425c488f8846109425c488d8bfa17ba445c24b0525222609281270465174628785d0910f097c43b456d8be615b2442c8790515220e097825103112206046810690ff02bc08245978be6165a43ec2ab055a0f1243dc2a908ee011416d48798be216b243bc1cb03e517461eb85208b5f15dc260c5eb0b0112fe25f842d098115a62b485ae8abf157c2e8842090e721cc29a48758bc61812439c6050b1f178c2c7458d8bfe1632438c0a7003d21be071810690db0d7c1bd45f18be617c2435c6070aeb173c2ba45fd8bfe17f22b7c20d04920a4a03bc0e100ee095c07c45678ace15ba07bc0e101ed) (q (ReplayFast.packedGroup 6 0xa9c10e83b504560f0417288da861f008c3e6848f0bb90b9626b84cf09fa14a2012c023004a1f32167c6710cf206cc3364025804a1f54116822502a206a43f187a5067622c43e2415182a21ef20bac5090a0e14a2012c021092600940ba8451095611bc10e83bd044a0ed425c854d0a5213ec29e417580461f32024c2f90d990096011821d045a062401287cd091e0122098c131003d009607380e5116e0b8445d87c505c61f02011c021045a039410e80e7004605d416782e5116e062401242e585c222ec3e282e50f810b3e01182ef0f9105d60ba87b90f421f543d88461088e235c4a241758046039407388b705da1f02012c4570049008e3dc80e501ce008c3d087c1116e05d43d841f7806223da0bac9450af224a2012c3231205008e3dc87a10f7a008c22f846308ce1f743da81f7115605240ca87b102ea179a011c025088a039407084870bb21ea42d88579056a0e4c01183670fb21ec40f3802f01890b3624988da82b70484091815a82ef0a9c15482f880bf115c02f4091885a12b202fc323058500863dc80210fa1012607186cc80430874116818f0c5a05dc3d08179059e22ec3e28021062217843e0844b006204ac2bc85d900921f3423282e90909012618583b507820dcc253837a804305dc316821d045a063c3d082cf11761f140bc802101ce038c18785e1025615ec2b580490f4a0b3404840498092017a187c3c3076a0abc17183310dd10b3e31687a1059e0f0c1da832f055e0c44198830e865f0b842f087c108960bd417887cd0ac61f12187c21d045a063c3d082cf02f20c3c04f866a861f038c35b80e10d2e039c0488351021a1bb2167c179043a08b40c783c3076a0cbc3e4830f098d0b3645d87c501c61b3404f87e3032a069416782cd0f6a04fc2d7812a898f029433544a786160dcc10e83bd044a140c28384fb098e0a5429e87ef0df21b9c2a386fa85670c44159417782ee065431687d50f4205e40da85910bbe15e4253812b0bc31f0401987b082ef1f943d887a10fca1f540bb812b0af617842c987eb094e039c07187e7012a1fa23f3c62d0062039c07180950fcd1fae0cd81b48fcb18b401787a882ef1fac0bb87e48fd705d40bc87ea8fc7039c07180948c5b1ee43e8862d02f21e82316c21d045a063c07280e70c5618b400f417782ee1f8a4edc45708aa0dda092c1250246069a4ecc3e500a6012c1e2821f01f1275e44b80291381275606580cf003d034613e840501a204124e9c2fd05ee11c445149d184fa033408049cf877e0ee41c749cd87ca155c26e88ca9393125418448cb84b614a2366c6cd119526b61f489ac93830fa44e045a9847206cc4e443a58b520e924e5c283035f13cc201853c835706bc11181aa939305940bf45a9860216a2100c1430401271e1ff8551050614fa4e2c071112d270e2ab841a9383096c07b49bf80e203d24dec559052d03f61fd827109d203f22aac3df0aaa26e24ddc27107f614d24dcc3ff082d26de13a81bf052521ae04e841a81fb14dc43580fc8d9b1b344db855b02221de24dbc95d0cfd26d6107829692bb084c4ae49b387b2258a2c5c58b1363159c075489d80e222724d7c1bb053126b612d889e93570ffc2a8841693530f4c1d249a787fa1062210c55712e500160028420934b090426a852093470d3c1ed841480c701ac031801e8b5316a42fc49a1910a14824cfc28b10f2148a4cec2590aae266e1ee852893330ffc2a78416932f09042cc8520932b095c4ca436187fe1052058c361016126561ef8956931b0fe44c64185912e0fa40c2889e932704bc0f44969849606e44b4438d86be0e324c8c06f112d263e1ee8962886b0c0419f4427884e10d24c6c07f01f9262e13c89898aa60a62454c045115115ce2b9833e930f09cc1048292930b09cc104829692c30a044b049838b860cf24c0c3f7060225f24bfc4b70a6925de4bb833c8b3316640ee497d8a6a170c19f497b8452062a4bcc35f06ed25de2e18536817702ec07b4975841e25724b9c4df0a5125c630083590ac125be2d4860692db1374294496b837e25a613a82988a6713a429949678ab6257a4b2c3d912be0edc1bb496387fa105a4b0c08911b1257e1ec841692bb071c14d495b838e156c20e4959811206b22dec5bd0bf1255e03780f882d706240b584a892ab00c448d4435886a12a24a9c3df01f1254602282d88047113c01140ef8052031407080ef078921c601e8870929f11b409f44978152074a01fc03f092d2536202810492970ffc29e48c7808222ea217c467118d0dfe217837e927f117449f4949880a21ba265c4cb03a5251e01682c0928b111c0114943809e230a4a0c49b02dd24fe01982c4927b0bc4192446988a60bd4192c02d06490eae2dd83aa889b11a4226493b808a177249bc471126d24e623882da926f0bcc16d4023804605d446445e7836a179c20f4935875a0e3a476c3b7082915f622788c90afa0ad246bc5790bb2120a2d0c46711ad0cce2d081f2865b0cb41d88332892f069423c88aa8327029c0c988ec809b125c026493384e60a52498c42d09510136026816e8b6709dc14c444988de2402159c449009200940bc805f0b660aca497c3dd0a4d24b610d80f8925711dc45148d791ae2442494c5d9083d249e1428925880e21ba491c4530585248612680f6891709dc0804489839e) (ReplayFast.packedGroup 6 0xf44075459190f2234a0c2c18503ad161e127857683a308dc0ee417183a205c22c2c23b0a4507062cc81c08a4b203417488088533059411e821483af09342d941c1848214920b8c20b02e101364e089d7018500de4d6813504b6144c070827708c2225c4e08299040e00dc0dd81c1009905f62c3821503ae05f225dc5f5092612ea2c1c88f0b6d15f61098296894f1e6c25386f683b7072c0ed448584d6121427485e88af713541e78996890b0fcc242457787c625b22b5c79d096e1c7a25dc4230975158e0e082770496238229ec20b03fd14ce13a89ae852b09cc10382948a63137429343a987520682118c48f02bd068e0d1823089e309ac27485e902a113be270843e899f09544b944cb84aa083c4de44c7800e02fa25cc3170b7a26a2253c4a50f09019e0b68067123905ce0b9851e890b13a429b40cd819a032400f446f87c222d21e0c007012508c60288940839b0fa407089ad0782124c2954147808a036209dc1cd046101360268232827309bc2c68146800b04ec09c800481a700f4069446d8aa61122235c27710dd06de0b381b7031511961fb897c8783144c09b852b080e11d41e0446184ee0a5a227c52b09fe0bca225c105007a21ba128c251016e01cc079444989ea04da222c0cf02050f0e11d8520878321f406343bd87ee25fa1dac02d06f1067e09381ce828f051c0cf43a9850a01f449240e7893e13440734339811a0ce217bc86f00960bda1b3c0b3016e007a19dc423120908a6114821b03d10ce6045801e865f041443f80d886571954328843e865313cc44d41cf839e007a187c02d05f90c36130825f0e050bde082886f007a024a17ac01701b10bce20382850a8105d61f2817485e301f4437423184fa08ca115c5890b5102ee12980ba844b094c07b41fd81c227620a2c2770289061612c818482a309ac0a841ef8076253a0f0c3cf134906b612b895681770f9405d419b87ba26620cbc27711b1061e07185c6806f078401b413587d2232a019c033026905de200841682eb03dc07c804b114905c60a181fc82a30fcc299414b87fe09fc29e41478bfa14d429883a903de169a0a2c1c5053104de20382850a79049643786cc81cf094407340ef84a2084409780e792f6264a054c3e701f1012627884ee808f051c08240378152132a01ac477097100ae19184a8804b00f404a40218fa208b4112822b0f4a00843e4802500561f142388035034e0ce448087d4806b0544012402b80421f24115832e804b00843e4822b0f4a112c01087c90f9a0bbc3dc822b0f4a00943e880e101ce0aa401580470f6a065c2d089110f82160c194859308c100ae3e487cd05de1ee40128007005a1f0417e85a1061d00861158025045a089401081a7006e00d43e6822b044a0084092802b004a038c16482e901de00b402440ef81ca039c071801f02ee1b3201ac7d1045608b41128021035a124c0d3802b004a0c9c11883c301ca0ef41e08451029611a4458890909521ec43e087c502e2009c171857d06ce0dac3ec87a909be03ba010c02104561e9401280350faa0cec01bc7c505521194023403580420cac3e84021805608ac3d287b90fa21ed40cb803700421f144a785850b7200d43e682e9067611ac3ea89130fb900d63e8802b04561e943da803700421f1419d84490fa900863da8025064e1ee417881370f821f5401a80210f9900d622282ed0b95008615480e501ce1144010830d003e12a40908174805700943e8832704561ee411680e1044a039c00a8007006a01ec0b881870f62051417081e30f820b8c176844f0f8a1f342bb804709821ed40d3844d00561f520a2c0250fa2001c073832701c201ec0c3801501c61b340a287c5008e0bcc0ae4145845608b411281450fa21ee411587a5033600d43d680430f6a0cec4a787d50b0a124c2dc82f508d61f720cdc1950336065c3ea832b0f6908ae115802501c6237401283bd076a038c04c87c9082a102c24287c105d61b3417b82a901c6102c07280e101ce11b4237448581ca038407380e3054e00b4237c01f0c360424312446d804a119601487a8889f009c22788c888c306d403d402b88e22402010c007004200ac07283bd0782038c46081590a02082c069838e85e3115c49e4137845a089409b81a7013222620dac171036905160a281a680bf0bc402f445f864622ca225c3370f890cbe19b87a4865711e4480430f90ea1ed2186c0e501ce10dc21c801e85eb11d425e404781ca039c0918047003d0b96003809485670f5c1238522804b008401287a5045700f43d64025804200943e280450f5904de23b8900826322cc191818e804b00843d680430f6a01f40108137044a08b40d387b9032e11b43d0803511fa16142608337067616e42eb87c90faa04c423587dd004a17243e6402588ea0094386413185921e843dc822d043a0ef41e082e905961f3423784bf1202063c3e881790db613cc1c5402585ea1f0448082b30fa1008e2ac8298804300943e481310616008c18787cd004208b4072821d01ce1e843e2830d0f8222dc0c4890905c904c60108023004a0c3c3e683c301ca0ed4073822b0f6222dc195832f1212048407280e70c9604c2197c2e50f8908ae18787c504560b9619a87d48457087411681290312008401180250f9a11442498909095623341158175843a0ed40ba81588457))) (q (ReplayFast.packedGroup 6 0xe20a5c4f502950c0e02082d885a313241b784e2859b0ff448a429f87b60d3c20c41cf8bc6257a0cfc4590a59064e24a804f0611005600a887082a700540a94175802a16f20b4c0150b65053600a819e828300540e7413f802a0d9a09ec01509b1033600a80cc825b005419c412b802a05d2024c0150091049600a82cc823b00544ea40c7802a2292031c01500c5017e00a8192807700540b44039802a031a01ac015087d007e00a801e806722b42168308805710dc2f7402786462552001c7370dbe129439740018f7e117c3e780270002117c23d400180060d0c3f0800109fe08843d987df0f8e04742238463054200cc28288f50fb617642eb84c5070a233c2f285d309da13ac168826b007212d41818464804f1eec3f08003027a04b428284ff027e009c23385190a261f6c3ef84c505d20bb43e387c3006a1f5c01d85790bb217543e98457005500ee233811d0f5600c402f87d3025612442ea87a30bb2027430885d2804f005423383bb044e145424385d90bae049421086cd007a1f6c3d580a702821f1c01a82db0fae10cc013803b0f8600c419c413f829a1eda09ec0010f6504b6282813c80071f8422f8003025a11e209ec001088e110c3f64003800605343dd412d87760ecc2898515052204f2001c45f025a06c4000815d0f96000c3e3412d88be00040d8822102b9009e0138579025a16c409f811d053e144c28a845b09a61dfc25a855e88f706c423cc00102b9117e28487e088bb1c6c25b8798807700ec386445b804e16c42bc813f09aa04b2226c0ab10fe085c07b406d802a01940364441802a01a4477443b8b7210ea1a4c3490ee510ee3ae83990ec510de2fe83bc88630a044ac442f880a06d2214c3ff0a7506162ac8184837706ec1494023849e008a102c249040906d604481b4837316644dd41a583720692149c24d0525107e044892687270b2c19e436b850a06ba19bc4df0ab204d215ac0a913220ad2117c927045e14aa19ac99109590b861f3807101f50ad625689ac840b081449942ad87ce26fa155c23b13410aa6120888503c10a9e13b89b4845f022425e419986a217fa00ac015033219120fac86110ba0cdc42241ed87fa0e2a0d4c2771291069613a88d482ab10040a7c3df082d006e17182e91039005600a83a302a9005600a82a703da0b8c15485af034a1f040d4866b0036201c1448640803707b417182a705d220740ab8810802b07b417182a705d2207415485af034a1f040d4895d04260a6c0a781bb100a10dc2188015054e006c04984bd0fe220840ce863283df0bb441441ed834a0a9c15485af0f8a06a433581ed03de107432041ef85520a9c40c82ed10520aa40ab881283db0aa4153881905da20a4144862502ae20220dac28110dd06a615582ad081e10441e241a585520a9c0d2881905ce206a0d2c2eb05c6209a0ccc2a9054e123c17c4155886e10c4214843b06550246211809082a709340ba413f804e0ad209ec4150ab904c6005800703ea036201dc4b70ef900ce17487c6800300040a487be80070cd43eb84790a32145419b84c3034a1e9a000c7b7083e175c26087bf02a61eec00087c7007611343eb869303dd00060aa841f0bae130423385190a2e04841548131000211dc35286db087e06543e1845b027e000c1b587da8003055423387bf02a61eec20f85d7098204f40f685170a2a1ebc000847b0fbd00063eb80010fc21efc0a987bb033208bc11381a90a2a14bc39240018f7e054c3dd841f0bae130422680010332084409885db0b2617642d885050fb60e4c3e181b5006504c63df815302aa0844170822f043e0bb417787c30f96117449e8131006504f609e88ff032a06643e386a50fad107e0aa841f085e1f0c0aa846705c2120c22087d308be0bbc3e5442f885e0552352c5190a2a1ba2349c19511d505563df81550f9d00d628c8515006916be3e182e30f8d13de2d784f7021e042435244f78d920454349447b88f60e2427b46e988ee130a36dc5190a2e0484153845d087d011e0fa80468d6f1a2425286808d2f09340794421820a1b3212ac25507ba1082347c40104ee0412335c83105c62092334c4fd0a02205a330c221034d19561ed89aa8c970f6c4b1462d900e0b8c404462590220b8c409461b837e0a6a0fdc24d03f517a637984a50f01179e1db8412898f004426345e187b225e22efc3d910d912a64ed84a90a32242a278c1cb09e1161e2ac85868b9711c416b4461849a11821dec26f077905161258144828300ec0a04193807a064a03dc00f000e01ea2e4c9a90cd101e600b800b00f1171e1f4852c80a30144119413b81c604ea2dec36701ed0b1622982c48b730e7c1cd875a8b67094c0cf81eb03d204841b3415982420562036c06d003d0b76179828505ba04122a0c2170a81056609181588b5f044408d81170d1d16a622b82be8b43046c08b8660839f094c0708889039e08ca054c071015114c6088811b0cc90bd600782f489df0f940d644d989b213ba1f1c3e30a6106060c081d68b33223429144cd83960a620fdc3e501f1010e02188aa81a707ec119408f811e034a0e6c28501c2145412d8889039907ee0fd84cc830304dc1268461050a101c08281f90896249c29580e10a2a133411981a3030203cc0d788b8878300241e0408f802e004404744cd815a13340e943d1847e) (q (ReplayFast.packedGroup 6 0xd9a21cc405035209dc44b89c1086f04ac082443380c202a2215c9a90366164220ec40506450eae1b180cb0166122213ac275071b0214040801e86df0d2413e83e5020221bc06483b90232056c1954349810a274219ac097130d0a7e14f89268657024c483429f810a0a7a191c24d04ee048218ac2a703010c2e0ba8652854b23ec44b89c10256249a150c55702ed05d60ba863f12b61842127c927118e093a14fc08101260ab20bac1750c2109fe2a8829e82eb0a8413f84df054a05d408a8614854b0a841ef88df04ff05d41a78648800300041e2417584fe11ec13f855102e90a3e16b82d90846001c161417582ea0f644dc827e82eb05d4321861f0c9a0a3c1cb864e851f09fc1bd828e85470b0c2f0427f84fe0a860878628851f042c314427f880209fc1ec830b02ea12c420b854306aa0d0c15082a312c218c432e83bd096e0fdc4c1427f8c9a05d41d0864283d323ec15a82f5118506862a8852a82eb18441a885ff0c220d4415282a302ea10040da841b11be245c32e86310a860f1c30f851107ee0ef406e896e82eb05d4314418387560c520bac1750836156c087863e82f70f7c20a417586a218420b8c3db114d05a6202838c82b70464496805482b30c8c2d4415381c211341e2413f893e150c4d6413d84ae03e2047c551085100d622a849500690036006808e80f3003403c412d801a060a095c00d06dd00e60068038824700342214121801a117a08ec00d08ad0466006844080db00340364015801a0052089c00d02a50436006817481ff003409f40cd801a0332074c00d0259031e006812a8093003402440a9801a0472049c00d018d018e006806280bf003402f4035801a00d200fc00d003d007627982f2803309bc439400d801a00640ac863c803300340ad401384a602a2006c60f038e18f414785170c7a024c30781b1087210cc0e181bd0c5612f4317816504c203fc006841d003a196c27584b70c0a163c0d0807d002609fc08380a8802718f409081130aba01c4425817b1081003630781bd087210cc25e842b038612ac049801d0c5e18f432b823b001a004c00c865b09d612dc30088690be21574074851f04fe04642688168803b03fc47d84390866183c0de84bd05e6004c00e812309e6036207fc63d021e189a049c0930c1e071c07f85170669024e086860f038e150c0498419099103fe21c8433085610f40f4832a812710e4219842b087a0cac276863c811f04f41f280c710d902362ab892e80f30234045801f019a05c2026c0790099014601e808f012603fc0284339894a12e2197c25b0b8d09d60818101075a0ce2005c00b000e03620ddc27503750c861a38348854f0924153412389ea048a16ec40508b5064e21086a0829715440a5417d8642064a08fc23d02f9001608f8004856b112c19741398a2204e20bac25302e9093e20382dc835f09e42a981ae8307060c2338926845f0a0c1194119842210da089c65102321872086c543022612b431e824f098a0ad4313810d0c39044e21c8433085610f408985170655044e143854303d2183c11781130c4d08be21c8433045d0ad6307843908560ad20e8c1cb03a112b628b84ac83d307a431e451784aa10da262c0e30a261312276c54b0cad13ae1de862e89bf0f6c46f44d98802268a074c0e90ab909fe08a861c82b313641088158824f072c2bd41238246049c13f853c89b3056c074828f82361942106c3ef0a6907a62a4865a82b7049c090828f042e083410781e90b9e056a106c28f04ee083431340fd896e01fc07e420d822210dc256415b841a056a20ec41d0c55134e1a884b0883b195c2528646851f1074470828f02b1131613b824f111112b621c8433085610f419544378c1e256c074432786a22392074c4c90c7a043c1938635046e0f7c4d580e90c1e131431384ad0cb6258431781b3086d132630e81150c790cd631e83350cad12b62008543095a053c3104437886e234a262c9950c55130e1ec89aa895b150c19a84190c390dee2a8836a866b151c32d43278aae0f741bd825b135a106c07c83270c1e155c4d6843908560cd21bdc4c30212007400680bd06f6155c1ee860b098a185a1bdc55707ba13741bd84ad0bcd13161d083990c2618641a889a6895b155c2628557095913161f184dd06460df2256c439085615dc1f182590959130e1ee855702ee189a260c557131d12d635b866c8927006c40c44918a1e0f3c2b0429f88020a7a243c28111b1118e13282610e9a107c382442188421d24231811b0e79120e1408089020110862108674888f06cc469442187be10844d5874c88430f7c231873d0906111c3a384210d86245c1a8839d0e81111e231873d07be120c2ab874b090e265437186e1069e1d0c4d485ef0bfa0ef43828961088d121e1ef84630e7a150c241c4170802111a23dc551083111e62ab841688eb00ac4d4446388c61b0c088867512b61d22231c63708ae118a233c0810029115e12683df12a6115c07b44638e9209dc1268637073e1d1422f840507361d1a22fc86f089604aa0ddc2130375116e1b180cb071d115e347836f032d07de1bd81f706ed10de21b85aa86270ac41894447821e1b0a221c40111b20054082443f87fa053a210c55b021e1cf220cc3df13710e161a8841a86df012c014801486cf21bc19cc21701f100e623a889f0926) (ReplayFast.packedGroup 6 0x26a437a4125873600ac22640738112092c445831b034a22444478125029206da026c27d02020d240648119013d00ae01583a30d0100ae20482c900e600ac0d483a30a8601342d041a98a860dac14e402b80560b2420281b5035210e408b8662835306bc01582c9080a06d425c807386ae0b2401583a300e606bc24b83290966046c493832300fa06a21abc347059200ac0748117074601cc20483570cc6275c25784b510c606ec2ae43a3859210140da802a86c71ae425286d686a7161c26584fe8647172433d42f782220bda164c11b02220b2200fc083010e007a118c20b037a050c11842f78d96152436c42c98d9600ac0dd846283f709340fd88e30231010e08886948057010c0d7802a83530d8c2f7402b808600ac16481a9022e044434d86bb0cde10e413a840501a21c5437e844306461c04093870e859300ac3c541a980561a0417b802b0086045c0d485450f1210e435541a9822e0bdc02181a904ee101408280cb071a01f4225826f07de00ac3558119096e1a5c29a80310c0a15940e382770812075c14980a50a120d0c1a982c905f1006603f801885ef00ac08886ce805700ac392802b0ce200ac021811702221a7435e840508720344191827508861c8c3828719024e1bfa015c043091200ac17b840506460e8a17bc43905ee150c25681c703ad00ae08886d9008600ac2a1895d01ed00ae07b802b0932010a015c0f70222133401583c0899b044436b8043091209340e2806f09de261c3688421024e1b0410782930993088c44144898912010a17bc1a900fa0bda24cc55912b9122608b8463035201f433181170d6a0bdc2a1895c88c70444223c1170d29110e2a28722888312943cf443584de1444266442b849607144c343ed8d1226a433643c5896e1b621e0c6d713521ae21b1c5bf06c50eae0e3856e87470e7c3c9438f8d3a12dc35a4389847208ec378434b8a860d2a1b1c34707d9077611f81dc853b132414e435d849211020e7c3d9039d0cbe12f8462825f0984132871681cf04bc10881c301cd010e08d8042843f08e422341fd880a0d7c1ae81fd010a02641954153847610aa021c1c909be054c20480d1043e010c197855c86bb0f94202844300d20d9a197c405050a249c47d844b0102032c08c832b0681087e0a984df06d60d741b5832f0712087c1b183a30e0d0e261b1839f0e110d8e25b84bf10790d760a984c8865f034433e873f0ee209d4264872b024e1d8410f83a30ea109d620283ab04ea01a4030838d0152040a13ac40507560c8413a80a9071a077a0c7c063031d054e0a981c982221b2a0a9c513080a034426f83e9112e275c026804300c210cc054815306c605f419784f9071d013644b825b07d20724267857700e60132002c35d00090c8612980b701e507262028513135a0fa444b89d702fa054c2194043808601cc1e088e70b42225c0e441df90de088c0ef836685a714140af4043808614c20cec40505a60e1c1c483c505e6126425e40438642249c204835700e612240ce88a100860bea0e4c40906ae0724244843486430c84204835700e60724167880a833b12fc204835703920b3c421884d10a6067433844ff809a225a21ac4af059e12d442843ed87da10d227ac1110d8113ae275838e89db15143c444eb92760e2a0c6c42312610396072857e82d705ac0c642298452220a239c3af050222a41c54043914213f42398043072107760e581dc89c30bb440d44c9899215242a5879e89bf045c35344c98ede15143b64341873e1d7a101c35f0716011410142c985920d02262c93f0319125e2a6836a89130d1c340422f8a2a059c117443788460b1a1bcc499052f014c1844281875e24d20f5c4f909fe07aa0f3c50b03ce14320efc3b100a9064611088c7112503a6202828110de041406580e880e701cc07b41818db2151436b40f78222199a039c0e3080a0344244825700ee03dc140816710de04140458437015201cc12880f3027a00bc1d981910466109c24b40f78912095c07b843904ee0de42a1829703be060425cc68b095b1514344437986f206bc3454379835201f403b86710d020bde137837883bf101413b81050196112c071825100760bdc2da86970766077a07bc11b0cf103b612b83e5027a03b407b44ab896e2602244c5630b41119e1cf878c806f156401b445b88b61d92033c0670199116e2a4879886970f6c207834b00010cb6132845a856f0adc19641758a8e1e62002c1750009117e4a388c50be5047e2f8850f0b0a23441d3811e88b7098438e445784ce21da22ac54b0ec9113608b86ae888309e42a989b4862b154c18a4437938204ac44b441d849a26221bcc4b7068e2602185c55702a90b562ad898482eb05d408b830a85a30e34437416984ee101421b81a881db03b405c84430256031c020816885730334080417582ea194c30f82d1057219642c3825b07ca0e6c08d811113ae238c31d862308661832096c28502590ae615c839b0c9d0ae61d1839f05721932168c39f0c990ae608882b9083a18a215cc51b0882087c08d8638843f101405d835f07ca038416a886d01ee0de407a84e1042e087c15c82d1020a013c05442d5880a0d7c05a80b9088607f4054801f05aa05a2221c40506be0f94070810310de0d9c0548227121d110608d8622887b01f40b28018886710141c681030866)))) (q (q (ReplayFast.packedGroup 6 0x20c183806500a9006e249801b03dd01460808111088e01441ae802302222274333405182360444204853103a6014436241db8c0217c424883690ba1074e00984f6820304040ed822f03a508d636f872f13521cda080c1d30202076c11a889d004508d608b869e83b7040433941d38202046c394416984ee0a4a080c1d3023605a41ae81db0202137a0edc35d04ea137a0e9c11b022e05a40b9802300261a9a0b4c11b022e19e412480d90cc602ec0b481c78d0a068e1cc8682805700ac0b4c3e7124205a407c417384ee0eaa0abc331049e17aa080c0c7020104fe1a68085071a01b415b41358396099c14c8332825f09b44c6411f839608f42d6811f0b2e076a08fc50f0b5616b42d385f102e5034e0e380d281e3240421185f481a71da439a80a90f3606f416480f101a606c409a82370e3e098446982a90b561e3c2fe829f077a1e72078c73501520a742a181b1038606f415c852b026e112425984e5061a1bdc38f874902ca221c2d2858f0751034e0e38735037a034c0d881c30152129c14e80f10dda1e1c3ab83890e2204bc09f8165023e16b2078c0a9094e0a743cd824107a6148c2fd8569027e1da2069c0a9038609e406980a9094e2052069c1c306520c8c0ce825711f606c406981bd02ae03c20cec09b124d03c6054844f0346082c09b8543094e0a14071851506fe0ad417d8477008a12f4451849b033a0b741e381d3046608d412e80f1120e0bd4186899f0f35068e05484a705be0c52069c8fb050a038c28a8291051a249c09b852b0346034a194c0a904f10c8e0e382c886430c84270883286430bac177881c807b00f445e8024863720cc1748826863300c4161431585f60ad615a877885eb150c3b587270e76049c3ae42e586fe0cec27142c98ed20ae608786d4856b20d41a28784801300241724279838612ba115c23b0455095e04b8926815302a413c89910ab2051412b86b0817b001c05e42798ed204d44c880a884b7050445640a9815212643b4425782121b520fbc35f03ed074613e82b8827f0a2c46982650e4102a60548135822a1ac2054c6f704720fa412d810f0daa270444b89d700ae09e43a480a90a8604d4267857709a21cd447481d1090604fc38f40a984f21d2408786d5054a1e74054879509e21cd405d83990f1d02a644b806113ae1bdc217840501521c7c08183f7096e095c21e4279821e1b5405880d10f1e0e643ca425783661bda0c2c5c3030904fe0b281b30b36165c2c485ad02fe04fc10f4251897e21a2115c3d3133d07ae2e0833e83d3150c4b1418786be0f642008187090e022c0748093076a0caa0e6c4a5135208ac2fb418f91b2041c48f8223019e032c0c741198296046200cc3fb02ca12dc00c418587e20c041a2839282b710044b3414982920b5a0a6c2db01450526181814188ee08840d5412184ae048208cc5510a560dec1ef8118825b15444e5412589e6023a08cc407050a14540f4410184a61454142840700be23ec225892705ea002c0a6814101fe068c29581eb05e5036616481cd00461454028802b02b60a14203812511f6249c225800b01b204b4057811b062a04041f282b506f214ac47982f282031d541cc8752818f23ec1a4892701920464190838c804701443c580510046046c3ac4023829201440ad8277018e270444b89d70b0e061419b802306a623a404b810082930144276802b039a031c3c1874309e21cbc05d8148839b00ac028815b018e1e0c34080b102930e643c040c7822e1aaa028c11b00a2150c01580c7063205240e682508293014413c802b0736052218cc4df04f3031c02882790a86084c230427980a2045c2a1895d0cc5031e0638463039209e40288543049a15f217bc24d12d5052622a8766818f014417b802b018e05240888587052b0e64368425187360e7c22d85870f1906061248984818f0144088818081630d241b78081018e0cac049821900d2046406680b0821b0e3404f40518236014202fc25700de017a028c10d022e056c1288051054a1a9a028c05102b60944086802b052a0e6c20382850896249c1e484090d0a1b943b38081094a26a42fb8301068e16ec18c843b00ae0caa14ac11707361a8a128c39b00560434342822f8aa625720adc02b0736052608886d2827717a43c8405180a20444086802b09be095c09d86850cca0a142038121073219da09dc4ef06810146086802b0276092c13c851502b603840a480f7080e249c47d844b01b202b4117805082b7045c33181c502b504ee086825102760c5407b4251821a044408b813b08da197a09dc13b0219017e47d89270016017c079415b8496262a0a4c279038a107209ec1c5052504ee12581c50aa60a52086c11b029102ce04481b50692120c1d683b90192056c086403b80de095c128813d01e60d241d980b3007604ea0a4c149059300ac157c39b0d0905260a4802b07361e620dbc3990ebd05260a4802b034b0e6c3b24149824a00ac08881a5029206da0fdc27700de06b434b83ad089622e40824149873610841358277049a0d1c0a481bf036a120c039896b136e008c1db83ad00161bd410785050f2e24842da88e906ee015c157833882930fbc22e84670a6a13bc2c381490c0106de01584210da613c427a80bb072a1b420d2c111024a00ac0d2834903f60e6c23341a587361b4a0a4c7970be2) (q (ReplayFast.packedGroup 6 0x19a40af406180b21a1405d81a280b3016400180770cc602ec03083cf0d0501de00281150cf1018602c8003006e0614333837b0d16042c05b80e90ce20ef40c2866700b2000c01b810b016e03a4002867906f61a2c132823b0c0218242f885690786148c14584d1093e06c407782ce80b3061433380d10cea0164093868280b3001433c81850cce0164076805a80b3001433c8061059e0162030c1850cce00dc0c3805b822a198a02cc66d06be00dc0c28667080212c44af80050cf2034433a837b0d16099428d80e304ae01dc2d684d10be217841f68681063a0d2a002c1850cce00dc0ad8683000a19d406880f2800b044c0018037030a199c0ad868309aa156c00a8663048e0f5c28d8061039607742ca859d0b3e17142b3839907a21a141b589630d160f6c1358681096a07cc0f884a109460c4402d805912d2139c1b680050ce1044e0c28667022600da0c2c1b9006e06143458555038d06160e381c10d0a061412681c90a86261433a81cb090a14cc0e941c9806e13c433a824d05a9070601b810f0cf2156c0e08036838f042433141c187fa04240a78662830b000c0c281b9821e19e20c2c0370ab6042433183df0176258c0e3417f82fe00742ac807482ff156c2ab876c82df16a426241518802134a0a3c55112bd047637a811d0d7205440a383990de602c4336415180f2047435c840102a2257c379841b0dea19b41a883970dd5054637186f500f2156c3738151022a1a620a8c54300f2154437d81510c06168c2ad86e704ca13a443b8399000602ec379411d80f2043c08e411984fe04620a3c1470d3105a608a86e6828f045403c811d8cda256c37341138ab60a9a07fc2430b1605fa07cc00d037103ce1cc868481cb1b742528712815b1bec220878a812f0d8c3674061839613540e04015802a0474030827501a602b2030c11d006d005608e8037049a005407280ff01f20eb4235809b130d005600a80610915005600a81fb113a0474030846b124e0eb449080a7028e025c04e80ad842605a204bc0a9014606fc25f800d04f212bc0fa4061913a0054030806903f604740448085012e0264089838d02d2075c056816f084a0b1c28489d3064208d41cc826c802b09dc12680f301f20eb423581050102002c00a40ff823a09341a480e501e603e41d6846b010203fc06980a481cb09340348061066a0742056c277049a0384072846b020a02b400a823307662482072c277049a0eb41dd80e5124103f60e581d880cb1c6407e819280070194001873707ba07dc15086c0800701940fb86c10802000c39981c907b219cc4b088df09b21bfc4af89ab06a21cbc2a18739096e1cb40c283bc8393000c39983990e61000e0f08003022a1a7a001c20100ca07dc36081c90d3e0f7c37080030e6207f4339400383921a7c28d85430ce601941ef81f70d8210040d680028393019408a81c883c31ca40f0806485330d3c20d400d801a15aa069c00d01a502a600680a884f30034253426d801a1dd211ac00d0eed08be0068794844b00343c2420d801a1d22101c00d0ef10806006843f0e6907de0068735021e1ca40f0c95b0ce507262ad87288007003439a8737079e268c20a872f046a000c1a18351060217dc39685bb0625033604580cc834b045408486ca82e31a9c087869482af1dec3a785470ef904fe0e180a4823f0ff40b8411b88a216da08bc3dd0aae104a088c2831295042e1ef82248203003435840fb877a181c2ba812e81ef0f5c02e89a9136217e2020c041125503c6368810b0d5903663af83970e9d01e600686f680ef090414582ab074e047a03ac00d0f350196006873480ab151c36c4051801a1b52021c00d0e3d00de0068686805700343c74023801a1e7200ec769001b046c08b8037003a00ac00680510d3d00363318023008610bc357840d073201942788193001a036428d80550d59008e0888023020209e2011c69d008601941cd8241001a008c02883cb081a0ef430085f103c2148426886af05321ab41f081f680571a9c00ec02b037600ac0e48679085e1d9402887290cf2072400e840d073213c43af80b10e7900ae03a82b500ee00ac1574077856a03da03ac01d0cf2072401b870b08160404206826f096e083430085f103c2003425f84090a361574432875f03fa069201bc0370d6600dc03a84990cc501d63538037806e01d415a868880eb1db401bc075006e09b407b407584da19e2033c27b07ce050c033853d00ea02e407d4067841601e4033820080cb003435a401d8ede0036028800d0202046c006822f02221afa006c00d045e0192006c11b03aa0adc06c807107ce0af420184f3001a0ae415281b511f6249c00e8077055a032c07888bf027e055a006c4f30806038428a835f08de0e2c18283070406003404984770a820b8215ec2b701b208bc20482b9053e10ea15cc22f03910ade33c822f845e06bc15742b5913a036214cc27712990a4614c8571025d0a3616c80738082027a036c00b11d1015603981bf036a0ee41d6848300aa0d244c380c9019a086c03682bd08622254198427980a21a32136c9c501b101ce20f807284cf0f1435e4261896e1c2a12bc23704ad00ae126802a82431004090425d875a11ca12bc25f051503ee10c80fa83df12943b641d3896e19c20b6c3bd0d39019608d84de80a30754028405582da) (ReplayFast.packedGroup 6 0x1d9207dc00d025a04942a880fb09e626cc4b185ff01d20a0402288b10a16130417240fd85d6017a07dc00d080613cc2a8814b06f603f407d825d082503ee279855101fa079c24780fb0c960d5207ec2110fed03ee092855109e6258c074819910f60a0207cc3a100bd03ce20d800c81d30ff408540c787b60032054c12b0fed006e12c80a900b2006c054899504aa030200dc0a900362672055c0ab015e1fd200dc0a904b2016409780a9018e0d4412c834f0226265407483fd00be141c00d82d912a203be26387f481d7155c05440e9815204bc23c405382fa0c24029809e81a70a240764095802e004404a40cb86420bf402f40c7938602a2059c3dd001902c6165805e811b0bec07d805e8117006c02f40618562017e02f806104050226275850c80f3156c006405f80be1d3a03ac95b001901b61af84a880cb130c006405f801a0a1c36680ef07be237c00686cd0cfe0a1c077830b0232055c3be877b00be10040da870d069e11d403a406383fa23e202fc9950dd5013615f85a90099016e1dc841680a31b1c08486a2804f155c26e83e3039e2594013841a809b136c04640438dc2003201dc0e9001900de20a800c80570ff400640238bfe003200ec9610019004e202808508890036044802300f2004c106801d00a209a406f800d009a072c287802b000a042408082f70522010a015c50f009a008c03c823d0026083400e805104d2037c00681cb0a8604240028101113a019c4d485ef0b4e05940dd80428047001400e80510046042408040238046150c015804c8047008c006401d801a007401b8005028a01e200ec01d0aa6003201bc01d001a005408080dd002608340268137000a139402d841f0a1e04d4021401d801a00742a1802392ba001200ec013041a008c1358511009a003400a8101047e037413b81cb03aa13c41178405003a010c1de86010b2e085421a80fd02c601e4094824b020a112c00280cb00c6034c0c4401d80460134009820d09e208bc2178004801b0134009820d001a010c00280f9003a008c01b84f1085e08ba00ec00d0086001420f80f8801b0074006810f00a2017c01b80050076013202fc00d003a013402f8005015206a401dc1150075017e002801300be03ca006c013003a01340ea8079021e0144032800d0116001405481a9022a040447d82ad053e01b2045c01d0026083402680790366043c028800d050a101c12f821f0b5616342cf845709ca0bcc25982f111e1003600e8013041a01340d98165032a08dc0118037043e16ac0068138806f00dc054829c8113016c0024065803a01e40d9804d03aa00140548279095e0222026c003009a007408a8101000a043c0288275011608ba026c003000a01940b9805080770404015c05b0026083427781270055004e0028013003a0454087810101620142009c00500b6004c001824101a6050c139829b0856154c09082930a8601e4011804302020f5c25f800d077a18042b685f101d60acc0bc884e802702a40a3801d022a043c0808051018e004c026803b053a02ca0a3c273075501960848065113a04020a1c0050286082400e8115020202c605880d100560e641174143841203e209ec47f1159030606087f682430484103861a8243081c0a18121037e13f40af412f87ba02a2090c20904f626dc10c814303fd00c615185e10062177a089c2bf0b52067a085c581082d02ce13c84af0aba0034128408981a6203a026c0890166034c02640fb86360bbc173882881f30074087805081e7045408040ef8d5204543a740ed84c21dba074c3af11d903360d2817080ab015436b40b78e161b2c07d876e80ef01fc2b9812e80df0a043704065821e0014037806512ea0072032c06f00ca0014087810912b61a9c21f876480df0194087810900ce150c03786a7003a1d9405d825312a61d7c02b80770a3605fa03bc10f000a007408486a7132a1b9c1ef876d03de26a42fb85bb00ee0d0c1a8831705621d3a03bc6e1003901be03280050212156c2a1822f0202083c03b813d038a01bc2644077835e008c124820f136e019c02d83d3015209e403c824501f10196002810f0212019c03280770202022e05d8399005501de2ad854307ea037c353801d017626543af86e706b60f340bf850f07490196002810f0212022c03b8064811702ec080895b0d4d0196015875f0d5a1554124818112d601943c94077800a043c03b801d072e0e143a7407792ea0012033c067000a01d611280750f16043c36789610e2604543558155132a150c37783bd047206cc304856911a501d61128075023204543554075821e1b3a033c2250eb201864ad800480b702a403a40598aae15da002c0050d1200dc2ab8037000a1a241ee818502ee199a002c037000a19e402c85470d16195401b80590a86106c01b81850cce001433c80590a8e1a2c2a1847b0cc60374340837b0d0a10044af868306b6249c03e82850a7e12cc1a183f1060212440f54059800a19e402d80590d0a001433c8037030a199c200806100060e64341895f028e1a2c13283f309e219d413e88d908960414033853503a6022c066832b012600b43fb850506f9019e02c868500c2000c1cc8683030a199c01b8401028e1a2c278867504fa048433680050cf2099411d851b0c0218242f8856907da087c14586810ce206c403381430416))) (q (q (ReplayFast.packedGroup 6 0x4860be828f024104be04b810f02e101fe03f87f281e313ec28180e880bf03c4097805e81e303c409b80fd10ad03c642c813510b5017e09c805f10a901b6015817300d90396072872280c303c43af400d8ebe018403340018002003200ac01500190136026800c828b051400641a19336003202dc05b001903a6074800c806300c4006406f80de00320bdc17b0019067e0d0800c82a305440064111822200320cec9c70019066e185800c829f053c006408f811e00320ccc4290019065e193800c83231064006418f859a00320c4c1970019061e4af800c830b26540064183923e00320c0c5f3001905fe48b800c82fb23e4006417991be00320b9c3d9001905a61ff800c82cf153c0064165880200320b1c5570019057e2a8800c828f105c006414188220032092c40f0019047e1ef800c8233017c40340918122006c0c64053892a014a020c041014503de238822105b606aa06ec1ed0019018e08c800d01ba054407b8063136603ac3b640f7824a0376006875f0ede007438583f7036e1d9407b8351023e1b8420d806707ba0f7c2a183010eda1a9c1de80dd03b503de00681b70eca03dc260876c824b00343b28151028503de03180f90ebd018e006801d0e161dbc137851b0802038c1ec88f913660d7c03181e906860d3c00086a701da019c25482ff048e119407b807d024a1b9a08cc0fb023104f60cd800c824700b44e9411d9356003208cc00d0eca06640a14069801a2654373834f00ce0d4400c8069010e026404185f3112e254c04981ef095e085c10d845f027a0172034c00d132a1b9c1a7806706a2006404f80690232117c23481e305860134261888f03de06ac110809a8233003400c809f00ae007436583f901be265437383df069e019c1808351068626ac07a822104b605240a081ab008a130445781ef100103d600683df13561dbc28889950dce019c04581190ebe27340f780f4823300341ef83cd00c2060c1ac835b002a0ff41c584fd12c5022e17c808a822f11dc039c8ad003201ca084c1631011041e00c80a282030b14016c019005903fe09b80fd103103d6257805c805b00b405240db82ce06440d340b9869e003205ac019014902b64188135104900d64118135105d009e40d8135104d00062a184110001005605686d306160f7c0d686f5015a1b4c00a8765003a1c6c0d9847b065a00d43c687970232009c1548002804f11ec05686d3002a04643cb876507be06b437a8027110102b64ad8100806b0f7c0d686f508f627343cb895b0eca046401380f5016a02e406d8953042e0f7c07a8401071a077c091402780ae01c403381cd0e36043c00e86d2803300640138035015a036e08786d2815b009c03a80190ec90146028810f022a1a4200cc00d003203fc1ef81e8803303ec03a80ad0ede070c37380350d9606c400c81bd0e1502b605d80fb001a0ff401a81c3036203fc1ef89a303d202b408786d6815b036c36c80ad04c6047206dc265023a043c04b40bb8982003205bc9b300190286066803d912e12ba013c0bb021e009c03a80da804f06f405d800d00ea009c0878381006a0f7c01e810702e60d3c14c83610a8602da01ec00d07be070c257834f00e20d8425d803500ea0284076803d1005041e006847b037a02ec087807501da12fc41d40ff806a05d206dc1090d4d009e006855701b60f8c07f8385004d03fe0af800c81b7036c1cc80750ebd036e08780bb822e02ec06d80350dae00342ab886b112d036e01a86948177045c01a86950a3602ec01a81c3036203fc06d8097020e09942a3811d8456019a083c0350db20e6403286d081b700341ef8035069e0d8436c800d0532150c1ef834f06c2070c28d80ff01b606c413283f3051616ac2fe81070a6902ee08b80350d2a00d405d8294822f00d403a81150d95009e00681c3004e12ba083c1bd006a099a07fc03500ea1b2a062c08b1236026a04ac09501890136013804c813b207c02f8836813720ac09c883680bb20ac09a881e80b322c427e838a806b05bc0338075003a01640068401038603fc04e809b033a12fc48f810710de089c08a86e701da01740bc8035023903fe02c800d0802051c08b811500b205bc033805d07aa007403a81b10e1605cc0b280fe828f016403a81c302d104760e1816f095e007425f807501da05cc41f40598386016434c8147001a0f7c370811c80b3003420089a3003a01640bf869d0d6a01d43538067001a05f426086b30a8e054a0bec17d02fe050c357417f801a051c48b417d801a0d44200801d00ea106c26c8917022e150c033869d0d4e054c3594059801a06742ff40358802038c1ee855700b2227c294809109ae00d42e641798386003426084af02e620ea0bbc42505760c220bac075019905ce03a81c302e31b9c0f7806681130eb41d7808882df13640064163826a201a0afc34f1385056e41c805f1049055e027831f0611002600482c282ab0d44006414b8606028a0a3c00d07be100404e809b06cd05161fe83d9082e177c28287f6823304643b2405b8762016a02ac0550d95017e176805e82870e7402f413f872e017a09cc2e900bd04de173805e826b0b8c02f412f85de017a03bc3f900ed04b64a3816e825301ac09f41258386063a090c5cb019504660ba87968227114c18c40bd802202f2085c05f0c5a0dcc2924101821e) (ReplayFast.packedGroup 6 0x19406c40078002004c00c80090022001c07d809f003e12fa004c0b900ce01d4031800900020054007875f079a055400683010d960fe406f84b3001602ec07d80f10eda1dbc2878271005203a427285370c0215841b48822805300ac2a1805912e214d200ac01302aa045a007c0b7031e13f40054009800202e40aa8009001e0c644628423111e02dc0148539031d003e03a806300260604066400982aa01d40194001817201d40078015001200a401781550002150c0268031016e00ce0a18764806302e40aa8019025a05640b8809a801f0024014802f0172055400080750032013400782890215003e2a1818700ca05940878054800302e40aa802f1166002400a801900520004018801d001d00c600a80090052002a007c16502ba058402388aa800302e40aa80750026001c160800106e20604066800700220064086400182aa02e400382c102e6003c161817708b2246c03a806f0002049405e88670272217a017c00900520054045400b817201d4009800b007a0332014c01302aa01ca005c15500ea004c018809a801305540048221002a02e423e842300160afc045400b82aa088405c818f01160c6416187f502621fda004c0150052065405c80910846004c0aa8019013e002c07180090065002e05c842d0026006404f8297002a108c0aa80350902022c15f8319058600bc3fa87f703f2002a01ac0b9085a004c00c809f052e01f400a80290122108c03a806702aa0d0c146802f057e01ac01980f9049e018c068832f0f260a24255402f805605cc1af8000805302e40488423002a01d40098155005200bc00e8087010600cc15f832b019900ce03a801302aa0274018c0cd112e030a017c0b9012201d400981550e1600bc04e81150d3a061444b80e4805f02e40aa801911660572014c0190356108c03a870b002a02e40aa801901f2050c38c871b006200ac08a869d05a6053a00ac0130172006400a816902be067c0cc819d0a7e140427d848d0092085c11181910342019402d849d095e220c0b5809f0fee00bc04a4015802a01d405c8067068600a403186cb01da1c2c18080768053123405c81550052008615f831905861fd43fb8145004100a608a801902aa02e403a8013013e24dc08480c5051202bc1c780ad010a02040c2819b007a0cac284881501f204ea00ac01d00ea0304009801902aa005407b801d00ea02e406680a1021e060444b80970226017200ac07500d200740ba4013817205541a1801900ae014400983eb02ca00ac09280150b960424056828900ea019c36580df060203d4066401580260494015816502d2014404c8155003201ac045815b051224640a480750d961c2c076807e8027004c0a08173023e01440aa8015005200d4056402980ea00cc009801502e6047c0aa8029006b177449d80ee805300a400a814102e6047c059805102aa0064084805d05121db4030851d006a04fc28384fb01121d92019c013002a014404c8155003200744938103031212fc49d8032805300540598051013202e40aa8019023601d4014801d124e017c019c10901a60312014c075023e033200ac14100a205540ad815500a20064035811f051201d403180cc8027005405c89430032014c1df805102aa016c009808b00ba031427e80dd00ea023c07580c3003a050c22e401380b6055c21680b912860064029804f00a202640aa803304420b5c02281ab139e004c27e809d100601d4061813d015d00560aa80a7028e142400a893b0ff9005603d80bf014e051c28487f7005201e4075811d015601440aa805d019e032407680c3022a050c1c784330029033e0aa805100f203ac06284bf0193007406140c5905a04d441040c3817204bc060c1850199029e05f807b00a2026405c8155003202740a3808b0182254448c81490306200c03a80af019a059c05340c182aa01440458221015600641af83870fea00a406187fd0fea07940ae40bf8172055400b814680f70554000814700f201ba000c001028d01be07180e1019901460aa83250172251c00c807b00a210940ab806e817b01d405c8165024a033429380a7830a04ba037c07502aa04e40a187c50f8e1fe41ba8165005601ba028c155017211a400c807b128e0c94212815710521f343e781430ff61ffc1ba80a702ca00ac09280d701aa00540288205017901ee192842502ae108c0f188b3128e22b4147802b016e0d7c00080e1043a08b40c5807a815f03b4087826680a302c4028406f802a0142036c27d01920b42035c1191019017e04882db05ae22b40678182807b061401e401782c6063402f87f712aa005c065802709fa0b5c49d806e802f005c1aa405f802e14241aa808d019604842d4401782c6127c07f812900d6005c28480c50043082c005401782c6109c02f849f003200840928053000204a400b806b06ca03fc3fb8371015e204a035c05f093e00640108129002e058c07f84af00da16a404585090a0601aa057c135102101ae3fb8185003202fc060806b026608a200bc125002e02bc4e480008253058c0af8583095e0614094807902be200c0a1845d003a0142094c16301fe127c00c802100da0e442d484fd011503fe24f8019004212bc0c2818d05ae22b4036804501dd017e0b18019031a053409480ff00bd04a6016891a81ff058c257845102520b0c013c0ff004d)) (q (ReplayFast.packedGroup 4 0x64020400382de004c0008015078e02cc01180f30a8600240038197002e00740a8806700c6004408a816d0d661ab40c986010476049c2f8800302a6148c1e180e70d31005e00e869d022a018a004c00700020d2400480d1024500560008178802700040bf400d82be0032004c1650011004635a81150edd003e24780068017000408f8071008610dc486400984fa01b40824007800200640518009000200b405a800b000e02344918101007603cc28485030bda04ac42381371091002e0b980c7128d002600080f3001e1424000800b001202d405488488017003c005800101fa009c49c87f0801f0004065400d800203ca005c07d0013000408340078002006401b802b02950006004800102aa02e40098019013e001c459815d02c2082c01f4009800e02e40aa84530041001e004800b02aa001a004c1550016003400e80eb001201d4061805c801b000425f81550016057c003c007003202b41448108801700540004009800202e40aa8019002e024448088af003a0a0c0888009121212bc05980390436002c46386608013055405c8001012224044578283003a006400d811b0016088406d400780ea018c36583f9068602e40338301000212cc0aa80070eca02c419e85c101be00243b784bf0a2209c44bb806907061a9c1ea85608013) (ReplayFast.packedGroup 2 0x1400180010022047c0218009001e0232001c007032e006400080a3014a012c001800b004a003405788028017002c11880068017001c24780750002000c005802b02f60332005c075003200040518087014a000c00380d7011a032c18787f5019a006400080a3014a012c049800a8023000c0ba40098002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15301 : (runProg 6 (evenMask 217) (s15301,get4 s15301 0) p15301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h39 h44 h56 h68 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u11 := (R u44 (R u16 (R u12 Z572 12) 16) 44)
  have u10 := (R u44 (R u16 (R u12 Z578 12) 16) 44)
  have u4 := (R u44 (R u16 (R u12 Z583 12) 16) 44)
  have u28 := (R u44 (R u16 (R u12 Z584 12) 16) 44)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s15301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z6774 u4 4) u11 11) u68 68),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1410,(R u109 Z2412 109),Z3882⟩,⟨Z328,(R u93 Z1593 93),Z2626,(R (R (R Z4872 u8 8) u56 56) u120 120)⟩,⟨(R Z771 u80 80),(R u45 (R u39 Z1873 39) 45),(R u124 Z3087 124),Z5523⟩,⟨Z1124,Z2189,Z3498,(R (R Z5798 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z6844 u4 4) u68 68),Z35,Z35⟩,(R u93 Z1489 93),(R u49 Z2505 49),Z4182⟩,⟨(R (R Z401 u68 68) u80 80),(R u49 (R u1 Z1675 1) 49),Z2742,(R (R Z5134 u56 56) u120 120)⟩,⟨(R u113 (R u65 Z866 65) 113),Z1960,Z3181,Z5580⟩,⟨Z1172,(R u44 (R u12 Z2257 12) 44),Z3574,(R (R Z5954 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7033,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1507 29),(R u49 Z2523 49),(R (R Z4540 u56 56) u120 120)⟩,⟨(R Z508 u76 76),Z1760,(R (R Z2838 u103 103) u120 120),(R (R Z5243 u56 56) u120 120)⟩,⟨(R Z960 u20 20),(R u39 Z2002 39),Z3263,(R (R Z5668 u56 56) u120 120)⟩,⟨(R u84 Z1238 84),(R u109 Z2324 109),Z3682,(R (R Z5990 u4 4) u68 68)⟩⟩,⟨⟨⟨Z275,Z7808,Z275,Z275⟩,(R u29 Z1555 29),(R u49 Z2576 49),(R Z4757 u8 8)⟩,⟨(R u109 (R u93 Z654 93) 109),Z1818,(R u124 Z2986 124),Z5441⟩,⟨(R u84 (R Z1041 u68 68) 84),(R u109 Z2116 109),Z3325,Z5737⟩,⟨Z1343,(R u109 Z2360 109),Z3813,(R (R Z6028 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6820 u4 4) u68 68),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u124 Z1446 124),Z2435,Z3886⟩,⟨Z334,(R u16 Z1626 16),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z4899 u8 8) u56 56) u120 120)⟩,⟨(R u16 (R u12 Z778 12) 16),(R Z1920 u103 103),(R u124 Z3096 124),Z5535⟩,⟨Z1142,Z2235,Z3531,(R (R Z5812 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6850 u4 4) u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u93 Z1493 93),(R u113 Z2509 113),(R (R Z4239 u56 56) u120 120)⟩,⟨(R u65 Z440 65),(R u113 (R u65 Z1701 65) 113),(R Z2781 u120 120),(R (R Z5153 u56 56) u120 120)⟩,⟨Z883,Z1969,Z3207,(R (R Z5604 u56 56) u120 120)⟩,⟨Z1196,(R u45 Z2305 45),Z3591,(R (R (R Z5962 u4 4) u10 10) u68 68)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7345 u11 11) u28 28),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1527 93),(R u49 Z2528 49),(R (R Z4607 u56 56) u120 120)⟩,⟨Z550,Z1765,(R u113 Z2927 113),Z5263⟩,⟨(R u84 Z1017 84),(R u39 Z2035 39),Z3274,(R (R Z5698 u56 56) u120 120)⟩,⟨(R Z1251 u120 120),(R u45 Z2331 45),Z3738,(R (R Z5998 u4 4) u68 68)⟩⟩,⟨⟨⟨Z284,Z7845,Z284,Z284⟩,(R u29 Z1565 29),(R u49 Z2588 49),(R Z4802 u8 8)⟩,⟨Z671,(R u44 Z1826 44),Z3018,Z5464⟩,⟨(R u93 Z1076 93),(R u44 Z2139 44),Z3339,(R (R Z5743 u56 56) u120 120)⟩,⟨Z1355,(R u109 Z2365 109),Z3861,Z6130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u124 (R u84 Z1454 84) 124),Z2475,(R (R (R Z4035 u8 8) u56 56) u120 120)⟩,⟨(R Z348 u103 103),Z1650,(R u49 Z2682 49),Z5067⟩,⟨(R u16 (R u12 Z784 12) 16),Z1943,(R u45 (R u29 Z3121 29) 45),Z5554⟩,⟨Z1146,(R Z2239 u108 108),Z3546,(R (R Z5848 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6855 u4 4) u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1498 93),(R u113 Z2513 113),(R (R Z4407 u56 56) u120 120)⟩,⟨Z455,Z1723,(R Z2786 u120 120),(R (R Z5183 u56 56) u120 120)⟩,⟨(R u84 Z921 84),Z1975,Z3233,(R (R Z5634 u56 56) u120 120)⟩,⟨Z1201,(R u109 Z2315 109),Z3633,(R (R Z5974 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7662,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1531 93),(R u113 Z2549 113),(R (R Z4694 u56 56) u120 120)⟩,⟨Z557,Z1789,Z2946,(R (R Z5294 u56 56) u120 120)⟩,⟨(R u84 Z1024 84),Z2074,(R u124 Z3296 124),Z5716⟩,⟨(R u93 Z1292 93),(R u45 Z2336 45),Z3765,(R (R Z6010 u4 4) u68 68)⟩⟩,⟨⟨Z288,(R u29 Z1569 29),(R u113 Z2604 113),(R (R (R Z4822 u8 8) u56 56) u120 120)⟩,⟨Z716,Z1845,(R u124 Z3030 124),Z5479⟩,⟨Z1095,Z2171,Z3462,Z5752⟩,⟨(R (R Z1381 u11 11) u28 28),(R u45 (R u39 Z2393 39) 45),Z3874,(R (R Z6738 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6839 u4 4) u68 68),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 Z1485 93),(R Z2485 u80 80),Z4166⟩,⟨Z383,(R Z1656 u80 80),(R u113 Z2719 113),(R (R Z5098 u56 56) u120 120)⟩,⟨(R u16 Z793 16),Z1948,(R u109 (R u93 Z3151 93) 109),(R (R Z5568 u56 56) u120 120)⟩,⟨Z1155,(R u44 (R u12 Z2246 12) 44),Z3566,(R (R Z5859 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6873 u4 4) u68 68),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u29 Z1502 29),(R u113 Z2517 113),Z4515⟩,⟨Z503,Z1753,(R (R Z2834 u103 103) u120 120),(R (R Z5218 u56 56) u120 120)⟩,⟨Z953,(R u39 Z1987 39),Z3242,(R (R Z5649 u56 56) u120 120)⟩,⟨Z1229,(R u109 Z2319 109),Z3649,(R (R Z5982 u4 4) u68 68)⟩⟩,⟨⟨⟨Z256,Z7742,Z256,Z256⟩,(R u93 Z1535 93),(R u113 Z2556 113),(R (R Z4715 u56 56) u120 120)⟩,⟨(R Z562 u76 76),(R Z1813 u103 103),(R u124 Z2975 124),(R (R Z5309 u56 56) u120 120)⟩,⟨(R u84 (R Z1036 u68 68) 84),Z2083,(R u124 Z3303 124),(R (R Z5721 u56 56) u120 120)⟩,⟨(R (R Z1328 u10 10) u28 28),(R u109 Z2356 109),Z3794,(R (R Z6018 u4 4) u68 68)⟩⟩,⟨⟨Z296,(R u93 Z1583 93),(R u113 Z2614 113),(R (R (R Z4855 u8 8) u56 56) u120 120)⟩,⟨(R Z721 u80 80),(R (R Z1868 u68 68) u108 108),(R u124 Z3079 124),(R (R Z5504 u56 56) u120 120)⟩,⟨Z1111,(R Z2184 u108 108),Z3489,(R (R Z5779 u56 56) u120 120)⟩,⟨Z1396,(R u45 (R u39 Z2397 39) 45),Z3878,(R (R (R Z6755 u4 4) u10 10) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z6775 u4 4) u11 11) u68 68),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1411,(R u109 Z2420 109),Z3883⟩,⟨Z329,(R u93 Z1594 93),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z4885 u8 8) u56 56) u120 120)⟩,⟨(R Z772 u80 80),(R u45 (R u39 Z1885 39) 45),(R u124 Z3089 124),Z5527⟩,⟨Z1135,(R u44 Z2192 44),Z3501,(R (R Z5803 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6845 u4 4) u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u93 Z1490 93),(R u113 Z2506 113),Z4211⟩,⟨(R (R Z404 u68 68) u80 80),(R u49 (R u1 Z1678 1) 49),Z2751,Z5142⟩,⟨(R u113 (R u65 Z872 65) 113),Z1962,Z3182,(R (R Z5582 u56 56) u120 120)⟩,⟨Z1190,(R u44 (R u12 Z2260 12) 44),Z3575,(R (R Z5956 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7110,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1508 29),(R u49 Z2524 49),(R (R Z4575 u56 56) u120 120)⟩,⟨(R Z509 u76 76),Z1761,(R Z2839 u103 103),(R (R Z5254 u56 56) u120 120)⟩,⟨(R u84 Z967 84),Z2030,Z3264,(R (R Z5676 u56 56) u120 120)⟩,⟨(R u84 Z1239 84),(R u109 Z2326 109),Z3684,(R (R Z5992 u4 4) u68 68)⟩⟩,⟨⟨⟨Z276,Z7811,Z276,Z276⟩,(R u29 Z1556 29),(R u49 Z2577 49),(R (R (R Z4764 u8 8) u56 56) u120 120)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u44 Z1820 44),Z2997,(R (R Z5450 u56 56) u120 120)⟩,⟨Z1042,(R u109 Z2122 109),Z3328,Z5738⟩,⟨Z1345,(R u109 Z2361 109),Z3830,Z6046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6821 u4 4) u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u124 (R u84 Z1448 84) 124),(R u44 (R u16 Z2453 16) 44),(R Z3978 u8 8)⟩,⟨Z340,(R Z1628 u28 28),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z4900 u8 8) u56 56) u120 120)⟩,⟨(R u16 Z780 16),Z1924,(R u124 (R Z3099 u108 108) 124),(R (R Z5538 u56 56) u120 120)⟩,⟨Z1143,(R Z2236 u108 108),Z3533,(R (R Z5813 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6851 u4 4) u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1494 93),(R u113 Z2510 113),(R (R Z4354 u56 56) u120 120)⟩,⟨(R u65 Z441 65),(R u113 (R u65 Z1704 65) 113),(R Z2782 u120 120),(R (R Z5161 u56 56) u120 120)⟩,⟨(R Z906 u20 20),Z1972,Z3208,Z5607⟩,⟨Z1197,(R u45 Z2312 45),Z3614,(R (R (R Z5964 u4 4) u10 10) u68 68)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7563,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1528 93),(R u49 Z2529 49),(R (R Z4608 u56 56) u120 120)⟩,⟨Z551,(R u39 Z1770 39),(R u113 Z2928 113),(R (R Z5264 u56 56) u120 120)⟩,⟨(R u84 Z1019 84),Z2067,Z3280,(R (R Z5703 u56 56) u120 120)⟩,⟨(R u29 Z1255 29),(R u45 Z2332 45),Z3739,(R (R Z6000 u4 4) u68 68)⟩⟩,⟨⟨Z285,(R u29 Z1566 29),(R u49 Z2589 49),(R Z4804 u8 8)⟩,⟨(R Z696 u10 10),(R u44 Z1829 44),(R Z3020 u60 60),(R (R Z5469 u56 56) u120 120)⟩,⟨(R u93 Z1077 93),(R u44 Z2150 44),Z3375,Z5745⟩,⟨Z1356,Z2382,Z3866,Z6382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z6830 u4 4) u28 28) u68 68),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u124 (R u84 Z1457 84) 124),(R Z2482 u108 108),Z4150⟩,⟨(R Z349 u103 103),(R Z1653 u80 80),(R u113 Z2708 113),Z5068⟩,⟨(R u16 Z787 16),Z1945,(R u109 (R u93 Z3141 93) 109),(R (R Z5555 u56 56) u120 120)⟩,⟨Z1147,(R Z2240 u108 108),Z3547,(R (R Z5849 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6857 u4 4) u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1499 93),(R u113 Z2514 113),(R (R Z4408 u56 56) u120 120)⟩,⟨Z491,Z1735,Z2787,(R (R Z5188 u56 56) u120 120)⟩,⟨(R u84 Z923 84),Z1976,Z3234,(R (R Z5639 u56 56) u120 120)⟩,⟨Z1203,(R u109 Z2316 109),Z3635,(R (R Z5976 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7663,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1532 93),(R u113 Z2551 113),(R (R Z4695 u56 56) u120 120)⟩,⟨(R Z559 u76 76),Z1799,Z2956,(R (R Z5299 u56 56) u120 120)⟩,⟨(R u84 Z1026 84),(R (R Z2077 u103 103) u120 120),(R u124 Z3297 124),Z5718⟩,⟨Z1304,(R u45 Z2337 45),Z3767,(R (R Z6012 u4 4) u68 68)⟩⟩,⟨⟨Z290,(R u93 Z1580 93),(R u113 Z2605 113),(R (R (R Z4834 u8 8) u56 56) u120 120)⟩,⟨(R Z718 u80 80),Z1850,(R u124 Z3031 124),(R (R Z5490 u56 56) u120 120)⟩,⟨Z1102,Z2179,Z3464,(R (R Z5757 u56 56) u120 120)⟩,⟨(R (R Z1383 u11 11) u28 28),(R u45 Z2394 45),Z3875,(R (R Z6744 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6840 u4 4) u68 68),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1486 93),(R (R Z2486 u80 80) u108 108),Z4170⟩,⟨Z389,(R Z1657 u80 80),(R u113 Z2720 113),Z5106⟩,⟨(R u16 (R u12 Z796 12) 16),Z1950,Z3158,(R (R Z5573 u56 56) u120 120)⟩,⟨Z1158,(R u44 (R u12 Z2249 12) 44),Z3568,(R (R Z5864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6874 u4 4) u68 68),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1504 29),(R u113 Z2518 113),Z4531⟩,⟨Z504,Z1755,(R Z2835 u120 120),Z5226⟩,⟨Z954,(R u39 Z1996 39),Z3258,Z5658⟩,⟨(R u84 Z1232 84),(R u109 Z2320 109),Z3675,(R (R Z5984 u4 4) u68 68)⟩⟩,⟨⟨⟨Z265,Z7770,Z265,Z265⟩,(R u93 Z1536 93),(R u113 Z2557 113),(R (R Z4718 u56 56) u120 120)⟩,⟨(R Z563 u76 76),(R Z1814 u103 103),(R u124 Z2983 124),Z5425⟩,⟨(R u84 Z1037 84),(R u45 Z2084 45),(R u124 Z3309 124),Z5732⟩,⟨(R Z1329 u28 28),(R u109 Z2357 109),Z3795,(R (R Z6020 u4 4) u68 68)⟩⟩,⟨⟨Z298,(R u93 Z1590 93),(R u113 Z2615 113),(R Z4857 u8 8)⟩,⟨Z722,(R (R Z1869 u68 68) u108 108),(R u124 Z3080 124),(R (R Z5505 u56 56) u120 120)⟩,⟨Z1114,(R Z2185 u108 108),Z3491,(R (R Z5784 u56 56) u120 120)⟩,⟨Z1402,(R u45 Z2398 45),Z3879,(R (R (R Z6758 u4 4) u10 10) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6808 u4 4) u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1440,(R u109 Z2421 109),Z3884⟩,⟨Z331,(R u93 Z1595 93),(R (R Z2651 u20 20) u56 56),(R (R (R Z4890 u8 8) u56 56) u120 120)⟩,⟨(R Z773 u80 80),(R u109 Z1905 109),(R u124 Z3091 124),(R (R Z5528 u56 56) u120 120)⟩,⟨Z1137,(R u44 Z2197 44),Z3505,(R (R Z5807 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6847 u4 4) u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1491 93),(R u113 Z2507 113),Z4234⟩,⟨(R (R Z405 u68 68) u80 80),(R u49 (R u1 Z1679 1) 49),Z2754,Z5143⟩,⟨(R u113 (R u65 Z875 65) 113),Z1963,Z3183,(R (R Z5583 u56 56) u120 120)⟩,⟨Z1193,(R u45 Z2299 45),Z3577,(R (R Z5958 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7163,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1509 29),(R u49 Z2525 49),(R (R Z4576 u56 56) u120 120)⟩,⟨Z510,Z1762,(R u49 Z2895 49),Z5259⟩,⟨(R u84 Z968 84),(R u39 Z2031 39),Z3267,(R (R Z5689 u56 56) u120 120)⟩,⟨Z1241,(R u109 Z2328 109),Z3713,(R (R Z5994 u4 4) u68 68)⟩⟩,⟨⟨⟨Z277,Z7814,Z277,Z277⟩,(R u29 Z1557 29),(R u49 Z2578 49),(R Z4773 u8 8)⟩,⟨(R u109 (R u93 Z663 93) 109),Z1821,Z2999,Z5458⟩,⟨(R u29 Z1044 29),Z2133,Z3335,(R (R Z5739 u56 56) u120 120)⟩,⟨Z1347,(R u109 Z2362 109),Z3850,Z6082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6823 u4 4) u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1450 84),(R u44 (R u16 Z2454 16) 44),(R Z4007 u8 8)⟩,⟨Z343,Z1643,(R u124 (R u84 Z2669 84) 124),Z5060⟩,⟨(R u16 Z781 16),Z1937,(R u124 (R Z3103 u108 108) 124),(R (R Z5547 u56 56) u120 120)⟩,⟨Z1144,(R Z2237 u108 108),Z3536,(R (R Z5839 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6852 u4 4) u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1496 93),(R u113 Z2511 113),(R (R Z4356 u56 56) u120 120)⟩,⟨(R u65 Z446 65),(R u113 (R u65 Z1705 65) 113),(R Z2783 u120 120),(R (R Z5174 u56 56) u120 120)⟩,⟨(R Z907 u20 20),Z1973,Z3209,(R (R Z5613 u56 56) u120 120)⟩,⟨Z1198,(R u109 Z2313 109),Z3615,(R (R (R Z5966 u4 4) u11 11) u68 68)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7570,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1529 93),(R u49 Z2530 49),(R (R Z4659 u56 56) u120 120)⟩,⟨Z555,(R u39 Z1771 39),(R u113 Z2934 113),(R (R Z5273 u56 56) u120 120)⟩,⟨(R u84 Z1020 84),Z2069,(R u124 Z3291 124),(R (R Z5704 u56 56) u120 120)⟩,⟨(R u93 Z1281 93),(R u45 Z2334 45),Z3756,(R (R Z6006 u4 4) u68 68)⟩⟩,⟨⟨Z286,(R u29 Z1567 29),(R u49 Z2591 49),(R (R (R Z4809 u8 8) u56 56) u120 120)⟩,⟨Z714,(R u44 Z1832 44),(R Z3023 u60 60),Z5476⟩,⟨(R u93 Z1082 93),(R Z2161 u10 10),Z3452,(R (R Z5748 u56 56) u120 120)⟩,⟨Z1360,(R u45 (R u39 Z2384 39) 45),Z3868,Z6392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z6834 u4 4) u28 28) u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 Z1483 29),(R (R Z2483 u80 80) u108 108),Z4155⟩,⟨(R Z352 u103 103),Z1654,(R u113 Z2713 113),(R (R Z5069 u56 56) u120 120)⟩,⟨(R u16 (R u12 Z789 12) 16),Z1946,(R u109 (R u93 Z3147 93) 109),Z5557⟩,⟨Z1148,(R u44 Z2243 44),Z3563,(R (R Z5853 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z6858 u4 4) u68 68),Z88,Z88⟩,Z1500,(R u113 Z2515 113),(R (R Z4454 u56 56) u120 120)⟩,⟨Z492,Z1736,(R u39 Z2801 39),(R (R Z5189 u56 56) u120 120)⟩,⟨Z934,(R u39 Z1983 39),Z3235,(R (R Z5643 u56 56) u120 120)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R u109 Z2317 109),Z3639,(R (R Z5978 u4 4) u68 68)⟩⟩,⟨⟨⟨Z244,Z7733,Z244,Z244⟩,(R u93 Z1533 93),(R u113 Z2553 113),(R (R Z4696 u56 56) u120 120)⟩,⟨(R Z560 u76 76),Z1800,Z2965,(R (R Z5303 u56 56) u120 120)⟩,⟨(R u84 Z1030 84),(R (R Z2079 u103 103) u120 120),Z3300,Z5719⟩,⟨Z1307,(R u45 Z2338 45),Z3773,(R (R Z6014 u4 4) u68 68)⟩⟩,⟨⟨Z291,(R u93 Z1581 93),(R u113 Z2612 113),(R (R (R Z4845 u8 8) u56 56) u120 120)⟩,⟨(R Z719 u80 80),Z1856,(R u124 Z3032 124),(R (R Z5495 u56 56) u120 120)⟩,⟨Z1107,Z2180,Z3465,Z5769⟩,⟨Z1394,(R u45 Z2395 45),Z3876,(R (R (R (R Z6748 u4 4) u10 10) u11 11) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6842 u4 4) u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1487 93),(R (R Z2487 u80 80) u108 108),(R (R Z4174 u56 56) u120 120)⟩,⟨Z395,(R Z1658 u80 80),Z2731,(R (R Z5111 u56 56) u120 120)⟩,⟨(R u49 (R u1 Z840 1) 49),Z1951,Z3169,Z5576⟩,⟨Z1167,(R u44 (R u12 Z2251 12) 44),Z3569,(R (R Z5865 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6880 u4 4) u68 68),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u29 Z1505 29),(R u113 Z2519 113),(R (R Z4538 u56 56) u120 120)⟩,⟨(R Z506 u76 76),Z1756,(R (R Z2836 u103 103) u120 120),(R (R Z5231 u56 56) u120 120)⟩,⟨(R Z958 u20 20),(R u39 Z1998 39),Z3260,(R (R Z5659 u56 56) u120 120)⟩,⟨(R u84 Z1233 84),(R u109 Z2321 109),Z3677,(R (R (R Z5986 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨Z267,Z7787,Z267,Z267⟩,Z1552,(R u113 Z2558 113),(R (R Z4719 u56 56) u120 120)⟩,⟨(R u45 (R u29 Z628 29) 45),Z1815,(R u124 Z2984 124),(R (R Z5427 u56 56) u120 120)⟩,⟨(R u84 (R Z1038 u68 68) 84),(R u45 Z2090 45),(R Z3314 u120 120),Z5733⟩,⟨(R (R Z1330 u10 10) u28 28),(R u109 Z2358 109),Z3800,(R (R Z6022 u4 4) u68 68)⟩⟩,⟨⟨Z300,(R u93 Z1591 93),(R u113 Z2616 113),(R Z4858 u8 8)⟩,⟨(R Z750 u11 11),(R (R Z1870 u68 68) u108 108),(R u124 Z3083 124),Z5512⟩,⟨Z1117,(R Z2186 u108 108),Z3495,(R (R Z5785 u56 56) u120 120)⟩,⟨Z1407,(R u109 Z2409 109),Z3880,(R (R (R (R Z6768 u4 4) u11 11) u28 28) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6819 u4 4) u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z1444 84),(R u109 Z2424 109),Z3885⟩,⟨Z332,Z1606,(R (R Z2652 u20 20) u60 60),(R (R (R Z4894 u8 8) u56 56) u120 120)⟩,⟨(R Z774 u80 80),(R u109 Z1906 109),(R u124 Z3093 124),Z5532⟩,⟨Z1140,Z2230,Z3528,Z5809⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6848 u4 4) u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1492 93),(R u113 Z2508 113),(R (R Z4238 u56 56) u120 120)⟩,⟨(R u65 Z434 65),(R u113 (R u65 Z1695 65) 113),(R Z2757 u56 56),(R (R Z5144 u56 56) u120 120)⟩,⟨(R u113 (R u65 Z876 65) 113),Z1966,Z3205,Z5603⟩,⟨Z1195,(R u45 Z2301 45),Z3589,(R (R Z5960 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7344 u11 11) u28 28),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1510 29),(R u49 Z2526 49),(R (R Z4606 u56 56) u120 120)⟩,⟨(R Z511 u76 76),Z1763,(R u113 Z2921 113),Z5262⟩,⟨Z988,(R u39 Z2032 39),Z3268,(R (R Z5694 u56 56) u120 120)⟩,⟨(R u84 Z1244 84),Z2329,Z3735,(R (R Z5996 u4 4) u68 68)⟩⟩,⟨⟨⟨Z282,Z7836,Z282,Z282⟩,(R u29 Z1564 29),(R u49 Z2579 49),(R (R (R Z4780 u8 8) u56 56) u120 120)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u44 Z1823 44),Z3012,(R (R Z5460 u56 56) u120 120)⟩,⟨(R u93 Z1070 93),Z2136,Z3337,Z5741⟩,⟨Z1349,(R u109 Z2364 109),Z3854,(R Z6102 u10 10)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6824 u4 4) u68 68),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u124 Z1452 124),Z2469,(R (R (R Z4034 u8 8) u56 56) u120 120)⟩,⟨Z347,Z1645,(R u124 (R u84 Z2674 84) 124),Z5062⟩,⟨(R u16 (R u12 Z783 12) 16),Z1940,(R u45 (R u29 Z3115 29) 45),Z5552⟩,⟨Z1145,(R Z2238 u108 108),Z3540,(R (R Z5843 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6853 u4 4) u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1497 93),(R u113 Z2512 113),(R (R Z4406 u56 56) u120 120)⟩,⟨(R u65 Z447 65),Z1712,(R Z2784 u120 120),(R (R Z5179 u56 56) u120 120)⟩,⟨(R u84 Z920 84),Z1974,Z3216,(R (R Z5621 u56 56) u120 120)⟩,⟨Z1199,(R u109 Z2314 109),Z3619,(R (R (R Z5968 u4 4) u11 11) u68 68)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7639 u28 28),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1530 93),(R u49 Z2532 49),(R (R Z4679 u56 56) u120 120)⟩,⟨Z556,(R u39 Z1772 39),Z2942,(R (R Z5281 u56 56) u120 120)⟩,⟨(R u84 Z1022 84),Z2071,Z3293,(R (R Z5713 u56 56) u120 120)⟩,⟨(R u93 Z1286 93),(R u45 Z2335 45),Z3763,(R (R Z6008 u4 4) u68 68)⟩⟩,⟨⟨Z287,(R u29 Z1568 29),(R u113 Z2602 113),(R Z4817 u8 8)⟩,⟨Z715,(R u44 Z1835 44),(R u124 Z3026 124),(R (R Z5477 u56 56) u120 120)⟩,⟨Z1091,Z2170,Z3456,(R (R Z5749 u56 56) u120 120)⟩,⟨Z1375,(R u45 Z2385 45),Z3873,(R Z6530 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z6838 u4 4) u28 28) u68 68),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1484 93),(R (R Z2484 u80 80) u108 108),Z4162⟩,⟨Z382,(R Z1655 u80 80),(R u113 Z2714 113),Z5093⟩,⟨(R u16 (R u12 Z790 12) 16),Z1947,(R u109 (R u93 Z3150 93) 109),Z5558⟩,⟨Z1154,(R u44 Z2244 44),Z3564,(R (R Z5858 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6869 u4 4) u68 68),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u29 Z1501 29),(R u113 Z2516 113),(R (R Z4498 u56 56) u120 120)⟩,⟨Z502,Z1751,(R u39 Z2807 39),Z5213⟩,⟨Z936,(R u39 Z1984 39),Z3237,(R (R Z5648 u56 56) u120 120)⟩,⟨(R u84 Z1228 84),(R u109 Z2318 109),Z3642,(R (R Z5980 u4 4) u68 68)⟩⟩,⟨⟨⟨Z247,Z7735,Z247,Z247⟩,(R u93 Z1534 93),(R u113 Z2554 113),(R (R Z4714 u56 56) u120 120)⟩,⟨(R Z561 u76 76),(R Z1812 u103 103),(R u124 Z2973 124),(R (R Z5308 u56 56) u120 120)⟩,⟨(R u84 Z1033 84),(R (R Z2080 u103 103) u120 120),(R u124 Z3302 124),Z5720⟩,⟨Z1316,(R u45 Z2339 45),Z3793,(R (R Z6016 u4 4) u68 68)⟩⟩,⟨⟨Z293,(R u93 Z1582 93),(R u113 Z2613 113),(R Z4852 u8 8)⟩,⟨(R Z720 u80 80),(R (R Z1866 u68 68) u108 108),Z3051,(R (R Z5499 u56 56) u120 120)⟩,⟨Z1108,(R Z2183 u108 108),Z3488,Z5774⟩,⟨Z1395,(R u45 (R u39 Z2396 39) 45),Z3877,(R (R (R (R Z6753 u4 4) u10 10) u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6843 u4 4) u68 68),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u93 Z1488 93),(R u49 Z2490 49),(R (R Z4175 u56 56) u120 120)⟩,⟨(R (R Z400 u68 68) u80 80),(R u49 (R u1 Z1669 1) 49),Z2734,(R (R Z5123 u56 56) u120 120)⟩,⟨(R u49 (R u1 Z846 1) 49),Z1954,Z3180,(R (R Z5577 u56 56) u120 120)⟩,⟨Z1170,(R u44 (R u12 Z2255 12) 44),Z3572,(R (R Z5871 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7027,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1506 29),(R u113 Z2521 113),(R (R Z4539 u56 56) u120 120)⟩,⟨(R Z507 u76 76),Z1759,(R (R Z2837 u103 103) u120 120),Z5236⟩,⟨(R Z959 u20 20),(R u39 Z2001 39),Z3261,Z5662⟩,⟨Z1235,(R u109 Z2322 109),Z3680,(R (R (R Z5988 u4 4) u28 28) u68 68)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z7790,(R Z270 u8 8),(R Z270 u8 8)⟩,(R u29 Z1554 29),Z2575,(R Z4751 u8 8)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z1817 u103 103),(R u124 Z2985 124),(R (R Z5439 u56 56) u120 120)⟩,⟨(R u84 (R Z1040 u68 68) 84),(R u109 Z2110 109),Z3318,(R (R Z5734 u56 56) u120 120)⟩,⟨Z1336,(R u109 Z2359 109),Z3811,(R (R Z6024 u4 4) u68 68)⟩⟩,⟨⟨(R u39 Z320 39),(R u93 Z1592 93),(R u113 Z2617 113),(R (R (R Z4864 u8 8) u56 56) u120 120)⟩,⟨Z767,Z1871,(R u124 Z3085 124),(R (R Z5517 u56 56) u120 120)⟩,⟨Z1119,(R Z2188 u108 108),Z3496,Z5788⟩,⟨Z1408,(R u109 Z2411 109),Z3881,(R (R (R Z6773 u4 4) u11 11) u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15301 ok15301)
