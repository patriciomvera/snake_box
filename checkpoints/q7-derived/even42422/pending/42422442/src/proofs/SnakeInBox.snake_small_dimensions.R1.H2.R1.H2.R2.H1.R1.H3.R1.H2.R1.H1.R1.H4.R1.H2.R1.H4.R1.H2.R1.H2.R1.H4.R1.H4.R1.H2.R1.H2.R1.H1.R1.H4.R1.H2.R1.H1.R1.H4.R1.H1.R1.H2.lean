import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s33321 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 135253084520516) (lf 57349)) (node (lf 157234323701774) (lf 17046683683) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953559221) (lf 123158993305676) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 1130537660042870852) (lf 15101305045) (lf 15101305045))) (node (node (lf 13745036271623) (lf 3539291) (lf 8707755023276515573828) (lf 13745036271623)) (node (lf 1044936280432230564) (lf 6420241640352802766872) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1035945575462789314) (lf 1062934733606715404) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 96766150443016) (lf 7047274567) (lf 7047274567))) (node (node (lf 122887) (lf 734172511369134104) (lf 122887) (lf 122887)) (node (lf 4362477615) (lf 7896125283639350624284) (lf 4362477615) (lf 4362477615)) (node (lf 130305886822541) (lf 792718756635082774) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385143260282928) (lf 127552879132686) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 99516071190661) (lf 11677491246) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 139649654702126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803989) (lf 1130500274633703462) (lf 14832803989) (lf 14832803989)) (node (lf 2056435) (lf 6789194535126662774806) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335435) (lf 3391797) (lf 17181769832) (lf 1335435)) (node (lf 10773348923200854310916) (lf 6346382602065745772560) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341871) (lf 698134917183275016) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 1130538759688732742) (lf 15101321425) (lf 15101321425))) (node (node (lf 13490004101) (lf 3342697) (lf 8781587036667273412678) (lf 13490004101)) (node (lf 59926672416781) (lf 8264961083723387158552) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101424440460528091144) (lf 1130494775464869902) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9076870068535266164902) (lf 7674674271766769500168) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398543) (lf 1143997876692082712) (lf 44533509398543) (lf 44533509398543)) (node (lf 864788446912544912) (lf 7822230229749414133804) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1504262754050555918) (lf 1130537656955863062) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16443547861) (lf 1153035863346249742) (lf 16443547861) (lf 16443547861))) (node (node (lf 3691175955) (lf 1144021519816441908) (lf 3691175955) (lf 3691175955)) (node (lf 12416639157) (lf 9371909858729212428340) (lf 12416639157) (lf 12416639157)) (node (lf 16577650887) (lf 1130538757541249062) (lf 16577650887) (lf 16577650887)) (node (lf 17249067233) (lf 1153035863883120662) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 1153018272770555942) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 7084333429808762830864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197744817) (lf 891797947497889800) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990887) (lf 1130534363923857512) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3342711) (lf 1153051260938453072) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 117657945423896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595131529) (lf 1130534357884059662) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307497500845) (lf 1153035862943596552) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697043081) (lf 10940022812) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 7896161321232462676012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448785) (lf 13288824902) (lf 5436448785) (lf 5436448785)) (node (lf 17114783959) (lf 130851816718356) (lf 17114783959) (lf 17114783959))) (node (node (lf 963870386017198214) (lf 12886237248) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1515673) (lf 9371909859828724056118) (lf 1515673) (lf 1515673)) (node (lf 14295834777) (lf 1071953476592713776) (lf 14295834777) (lf 14295834777)) (node (lf 3178761) (lf 96768163708966) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3408207) (lf 1153051258790969392) (lf 2617368583)) (node (lf 12416589991) (lf 9371810759746200797200) (lf 12416589991) (lf 12416589991)) (node (lf 1613893) (lf 1130485979237498892) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 140754334695542) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049477) (lf 774698305241579536) (lf 95118293049477) (lf 95118293049477)) (node (lf 131404458762415) (lf 8264952078723155656732) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132458639373) (lf 936833944576983060) (lf 51132458639373) (lf 51132458639373)) (node (lf 139654017663206) (lf 135249326424076) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161207443) (lf 954857684640038947) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 7527136368864564609070) (lf 1499191) (lf 1499191)) (node (lf 7718232147) (lf 16846340214) (lf 7718232147) (lf 7718232147)) (node (lf 2023609) (lf 1153051256911921172) (lf 2023609) (lf 2023609))) (node (node (lf 12416393365) (lf 13691543628) (lf 12416393365) (lf 12416393365)) (node (lf 1564827) (lf 9371909865326282195008) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 1098979474550980664) (lf 1827019) (lf 1827019)) (node (lf 3326231) (lf 135251742343216) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548871) (lf 3211559) (lf 129755660517446) (lf 548871)) (node (lf 157234323701774) (lf 5756068777307456864272) (lf 157234323701774) (lf 157234323701774)) (node (lf 12685058205) (lf 123159530176596) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 140754334285892) (lf 14832803997) (lf 14832803997))) (node (node (lf 9740205138888510980100) (lf 3440993) (lf 8707800059272789360708) (lf 9740205138888510980100)) (node (lf 1044936280432214152) (lf 7895981166252251250712) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1035945575395639430) (lf 1130537656284774412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 114358336749576) (lf 7986798663) (lf 7986798663))) (node (node (lf 783705509597364358) (lf 810731500307120152) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3288702993) (lf 117658213859356) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132620) (lf 882790749182656534) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662547) (lf 135249460641806) (lf 16443662547) (lf 16443662547))) (node (node (lf 6641530511650192507012) (lf 819754091852234787) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 9371765743541136310324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 891803996086911014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884832141374) (lf 7674674279463350894614) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 135255903092846) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 7084252365015470014480) (lf 11611185285) (lf 11611185285)) (node (lf 17114341567) (lf 1130484879457419272) (lf 17114341567) (lf 17114341567)) (node (lf 17248821457) (lf 1130531063778312272) (lf 17248821457) (lf 17248821457))) (node (node (lf 7379382255801213173892) (lf 3482023) (lf 8781695123058330501190) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 7896071238244798824472) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 1130504671069667342) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 8707745983091911983112) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398537) (lf 878296495806578716) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308936883) (lf 100067101294636) (lf 16308936883) (lf 16308936883)) (node (lf 663629) (lf 11007123492) (lf 663629) (lf 663629)) (node (lf 2023543) (lf 82473304375316) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 963877534855512118) (lf 5838921751) (lf 5838921751)) (node (lf 12416639129) (lf 7896071254737473241142) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 1130504673351368752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304291655872) (lf 1153052356557783062) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 1153022671488221232) (lf 10000375941)) (node (lf 11745419399) (lf 95667175669776) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620231151800) (lf 1130531058946473992) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1130538761970434152) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 1153052362329145452) (lf 81000834017446539126980612)) (node (lf 61026184060943) (lf 6641602571436743295004) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560226109437932765320) (lf 1130485979774369812) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307833036972) (lf 1153049057083326472) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 936828446616682632) (lf 1144000075715338268) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103916265447589) (lf 9371909854331165917228) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223377) (lf 16846028880) (lf 6510223377) (lf 6510223377)) (node (lf 16577650871) (lf 1153018271562596372) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301653) (lf 1144021520621748288) (lf 31337759301653) (lf 31337759301653)) (node (lf 1007677) (lf 8265042170506912530496) (lf 1007677) (lf 1007677)) (node (lf 1843353) (lf 1130538758212337712) (lf 1843353) (lf 1843353)) (node (lf 3326217) (lf 114360350015526) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 7305793459875714990136) (lf 9597689991)) (node (lf 15637880999) (lf 9371846788543219826704) (lf 15637880999) (lf 15637880999)) (node (lf 97926681079912863791333380) (lf 738675560435449868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 7305577260705321746440) (lf 16443580645) (lf 16443580645))) (node (node (lf 6346382602072256233604) (lf 819744752043212816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 7896026204447548293148) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 1062934734143586324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654017630382) (lf 8707908114877520871436) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 29139004497941) (lf 11543273516) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508503) (lf 105564793733166) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 792723704772952100) (lf 16309215443) (lf 16309215443)) (node (lf 2007273) (lf 101165136543766) (lf 2007273) (lf 2007273))) (node (node (lf 1269907) (lf 963886881576763476) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 9371864833728054919240) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 140754334187576) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 114361557975096) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 127557308317776) (lf 1204357)) (node (lf 417827) (lf 6715299469142098378768) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 139653010145376) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 1130531063107223622) (lf 17114587351) (lf 17114587351))) (node (node (lf 84122371432583) (lf 3539297) (lf 8707908145663846449220) (lf 84122371432583)) (node (lf 15772000427) (lf 95667712540696) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 698139315632504846) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 134149546344456) (lf 15638257863) (lf 15638257863))) (node (node (lf 95667176464518) (lf 878307490654584856) (lf 95667176464518) (lf 95667176464518)) (node (lf 97318524526737) (lf 6715398563727063498796) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436399631) (lf 936833944711200790) (lf 5436399631) (lf 5436399631)) (node (lf 9224480056519836713138) (lf 7674593210272011567118) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957683957892) (lf 900827139937992756) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558553) (lf 7822320306140008218676) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426781003799) (lf 1044926383417786406) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304358953151) (lf 8560172038198548529174) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 17181884534) (lf 2483101701)) (node (lf 15369281669) (lf 6420241635954756255760) (lf 15369281669) (lf 15369281669)) (node (lf 1144019871287656622) (lf 738675560167014408) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 843843) (lf 1130534362313244752) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3277173) (lf 1153052359779008582) (lf 9597722763)) (node (lf 130304007577741) (lf 7822320290746845429784) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012103) (lf 936833944174329870) (lf 15638012103) (lf 15638012103)) (node (lf 7449960523) (lf 7674737322161552801800) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389090457605734408) (lf 810737553593761820) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929043885775664726162) (lf 8265006130714777223212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436416017) (lf 16845684774) (lf 5436416017) (lf 5436416017)) (node (lf 13798732086116386390070) (lf 91269397528596) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 100615582834823) (lf 13087719478) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 7896107283534492270646) (lf 106115288703129) (lf 106115288703129)) (node (lf 14430150809) (lf 1130512369932877872) (lf 14430150809) (lf 14430150809)) (node (lf 3219847) (lf 101166076067876) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 8560226095687728234544) (lf 13221666949)) (node (lf 15503515783) (lf 98965710602256) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 1130537656016338952) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1099008061853302892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 3441023) (lf 95118293049483) (lf 95118293049483)) (node (lf 91276186993368266130636814) (lf 7822194192156302082076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 1130493676355878932) (lf 13758980235) (lf 13758980235)) (node (lf 909415) (lf 81373255860236) (lf 909415) (lf 909415))) (node (node (lf 936845489248239752) (lf 810742494416699427) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103915996881045) (lf 7379508373079091216430) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085524113) (lf 15838699628) (lf 123709085524113) (lf 123709085524113)) (node (lf 9372058511608756486326) (lf 7674728321559367811092) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1261038683667218452) (lf 13422362659) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11585104751533025017898) (lf 8265060184905422045248) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 680011) (lf 1130511270958104632) (lf 680011) (lf 680011)) (node (lf 3244301) (lf 17181229094) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 7674737348549831868472) (lf 10134610055)) (node (lf 15637815461) (lf 123154966773776) (lf 15637815461) (lf 15637815461)) (node (lf 8412670172896167502018) (lf 1130504670935449612) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 82472499068936) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980775231620) (lf 900809545336029200) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651726) (lf 7527136358968959959068) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 1098963531162615828) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976881) (lf 6789077437138304417806) (lf 7449976881) (lf 7449976881))) (node (node (lf 46732801187861) (lf 810743601377476654) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 109962840309806) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158341) (lf 891802896575283236) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105529) (lf 127553416003606) (lf 2105529) (lf 2105529))) (node (node (lf 1279072875734867988) (lf 14362632278) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 9224227824150015983770) (lf 123158724870216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 1130517868833275972) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408159) (lf 134152767569976) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 135253889826896) (lf 1204359)) (node (lf 1466531) (lf 7822104113566684741648) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 107762542403652) (lf 4228309039) (lf 4228309039)) (node (lf 193520556802128) (lf 1130534361642156102) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 13490004103) (lf 3178857) (lf 1153051260133146692) (lf 13490004103)) (node (lf 26941055131685) (lf 7896017195049270280216) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 10403037198) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 7305658325498614562824) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854093) (lf 954852741401444376) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460909) (lf 95669054717996) (lf 12953460909) (lf 12953460909)) (node (lf 7449665551) (lf 1130533258909286422) (lf 7449665551) (lf 7449665551)) (node (lf 13724904574675183108148) (lf 9076626824669780443150) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1677910023) (lf 12080930868) (lf 1677910023) (lf 1677910023)) (node (lf 1405158271937314840) (lf 7896161325630509187124) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1540295949585891350) (lf 1071947981182058534) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9445881521099734106302) (lf 8781541974282720559126) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 1153030367264423972) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 7379472327789397770256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 1130500272620437512) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 1130538760359821392) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3211639) (lf 9076843033735778336848) (lf 1155085)) (node (lf 8707709976289488486564) (lf 7822338305145354944536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035269) (lf 1062934733740933134) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 1153030365385375752) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015049) (lf 954852741669879836) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638464533) (lf 7896107278036934131756) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 16845832248) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783987) (lf 108861583835156) (lf 17114783987) (lf 17114783987))) (node (node (lf 819738705199775878) (lf 918841539252813888) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622745) (lf 9371864823832450269238) (lf 12416622745) (lf 12416622745)) (node (lf 1761433) (lf 1130531061630828592) (lf 1761433) (lf 1761433)) (node (lf 3350935) (lf 130852890460196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3391821) (lf 8707908134668730171440) (lf 1543577607)) (node (lf 11879637157) (lf 7379562399781945344016) (lf 11879637157) (lf 11879637157)) (node (lf 1614019) (lf 1130481581190922252) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1130538762373087342) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787525) (lf 734170311808974864) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524510375) (lf 95667980976156) (lf 97318524510375) (lf 97318524510375)) (node (lf 42336231399437) (lf 882790749048438804) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960495) (lf 108861046964236) (lf 7449960495) (lf 7449960495))) (node (node (lf 10134659219) (lf 900814494413422636) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 8264961095818015064110) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329734800) (lf 16375832692) (lf 123159329734800) (lf 123159329734800)) (node (lf 17249001705) (lf 8560226080294565445652) (lf 17249001705) (lf 17249001705))) (node (node (lf 10268893333) (lf 1144024264971190339) (lf 10268893333) (lf 10268893333)) (node (lf 1548443) (lf 8265096213702441074752) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 1130517868027969592) (lf 1810635) (lf 1810635)) (node (lf 3522833) (lf 127555160834096) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 8707800052675719594040) (lf 13355901063)) (node (lf 12416589961) (lf 7379400274593406222360) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 1130512367516958732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 7674521149379438624776) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154255887) (lf 10939924496) (lf 3154255887) (lf 3154255887)) (node (lf 35737416622125) (lf 105563585773596) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 16845553686) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 96766553096206) (lf 7315726417) (lf 7315726417))) (node (node (lf 99516339626131) (lf 918829992434565166) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 117659421818926) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509879316) (lf 1071946881670430756) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1040507) (lf 17181098006) (lf 1040507) (lf 1040507))) (node (node (lf 990878240020267148) (lf 1144031966183538774) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575901) (lf 116561923440716) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 1130533261996294212) (lf 6510321693) (lf 6510321693)) (node (lf 3522847) (lf 114362363281476) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 17181474884) (lf 155653)) (node (lf 19193315342) (lf 17046986878) (lf 19193315342) (lf 19193315342)) (node (lf 12953559213) (lf 139651667968076) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1107993270875504708) (lf 15101305037) (lf 15101305037))) (node (node (lf 40133315338247) (lf 3318163) (lf 8781541999571487998020) (lf 40133315338247)) (node (lf 1044931881714614408) (lf 6715389545532692463640) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 963880284776317062) (lf 1130533258238197772) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 101164197019656) (lf 7047274535) (lf 7047274535))) (node (node (lf 385039) (lf 702645109250031640) (lf 385039) (lf 385039)) (node (lf 3288719377) (lf 112160655638556) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 1130500273559961622) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986913395) (lf 129751902421006) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136316053) (lf 13087653934) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 7896026217641687826484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416773) (lf 1130504672680280102) (lf 16443416773) (lf 16443416773)) (node (lf 2056427) (lf 9076590800270807924758) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597579) (lf 3424567) (lf 130857722298476) (lf 1597579)) (node (lf 10773348927598900822020) (lf 6420169578360718196752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1040447) (lf 1130480481410842632) (lf 1040447) (lf 1040447)) (node (lf 17248821471) (lf 140750777180230) (lf 17248821471) (lf 17248821471))) (node (node (lf 10268844169) (lf 3285391) (lf 9076734941847163109446) (lf 10268844169)) (node (lf 59926403915789) (lf 100065759117336) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 792718756098211854) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 8560117987306438590472) (lf 1908841) (lf 1908841))) (node (node (lf 26939175837705) (lf 1144021517937393688) (lf 26939175837705) (lf 26939175837705)) (node (lf 3691421747) (lf 98967589650476) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 1107970730551590934) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 8707908115977032499214) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838659603) (lf 864791194952532022) (lf 5838659603) (lf 5838659603)) (node (lf 12953526455) (lf 123157382692916) (lf 12953526455) (lf 12953526455)) (node (lf 14430036119) (lf 140748629696550) (lf 14430036119) (lf 14430036119)) (node (lf 17249067201) (lf 8707908120375079010326) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 8707800042780114944038) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 7379481334988652527632) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197695665) (lf 1130512367248523272) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892547) (lf 1099005862830047336) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932933) (lf 3449251) (lf 8781713156148537688168) (lf 42333143932933)) (node (lf 1433647) (lf 123155503644696) (lf 1433647) (lf 1433647)) (node (lf 15638077641) (lf 1107970730014720014) (lf 15638077641) (lf 15638077641)) (node (lf 130307833233612) (lf 8707908112678497615880) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 114910844559501) (lf 10469531676) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973740197) (lf 116559775957036) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 13288562758) (lf 6510223433) (lf 6510223433)) (node (lf 17114783927) (lf 134150351650836) (lf 17114783927) (lf 17114783927))) (node (node (lf 963870385950048390) (lf 12885450816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516157) (lf 123157516910646) (lf 516157) (lf 516157)) (node (lf 1745049) (lf 1130534360165761072) (lf 1745049) (lf 1745049)) (node (lf 3211529) (lf 101166210285606) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 1153052358302613552) (lf 2617434119)) (node (lf 11879637129) (lf 7527172381168909221904) (lf 11879637129) (lf 11879637129)) (node (lf 46734412161093) (lf 10403020812) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 76974940848136) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093893) (lf 878296495001272336) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403519221903) (lf 98966515908636) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551661581) (lf 1130517865612050452) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 17181016076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 963864889196724268) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 7822284274044454305838) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839151123) (lf 2097307) (lf 5839151123) (lf 5839151123)) (node (lf 17248985321) (lf 1153055654958497812) (lf 17248985321) (lf 17248985321))) (node (node (lf 12416393353) (lf 13690830915) (lf 12416393353) (lf 12416393353)) (node (lf 2056383) (lf 123158187999296) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 1130537659237564472) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 17181311024) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 130855172161606) (lf 77978150488493595035746308)) (node (lf 303139) (lf 6346364587667236257808) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 139652204838996) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 936857584546742342) (lf 14832738461) (lf 14832738461))) (node (node (lf 9740205143286557491204) (lf 3473761) (lf 8781587035567761784900) (lf 9740205143286557491204)) (node (lf 3154485291) (lf 94568200896536) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 1107970729880502284) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 127552476479496) (lf 7986798631) (lf 7986798631))) (node (node (lf 79174434898054) (lf 819744752580083736) (lf 79174434898054) (lf 79174434898054)) (node (lf 4362477585) (lf 9371909845535072895004) (lf 4362477585) (lf 4362477585)) (node (lf 8707854107422429315212) (lf 1130511268676403222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 17181032462) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822122132367603810436) (lf 819754099167117364) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 7527136372163099492404) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1130512369261789222) (lf 1761367) (lf 1761367)) (node (lf 1720444884832075838) (lf 1153022669743390742) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1089541) (lf 3309881) (lf 17181818990) (lf 1089541)) (node (lf 15369347237) (lf 7379400270195359711248) (lf 15369347237) (lf 15369347237)) (node (lf 12819292335) (lf 1130485978969063432) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 1062963871671484496) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1138699) (lf 3424627) (lf 9076843028238220197958) (lf 1138699)) (node (lf 97318390243469) (lf 8265006119719660945432) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399367) (lf 882790748645785614) (lf 14027399367) (lf 14027399367)) (node (lf 1908965) (lf 8781532959386884407304) (lf 1908965) (lf 1908965))) (node (node (lf 10035244958226898321416) (lf 783715955829489692) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12282388627) (lf 9371765739143089799212) (lf 12282388627) (lf 12282388627)) (node (lf 5436448785) (lf 11006861348) (lf 5436448785) (lf 5436448785)) (node (lf 69826975260759) (lf 7674521155976508391444) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 84023517546404981246148614) (lf 12214255651) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515703) (lf 8265006136212335362102) (lf 1515703) (lf 1515703)) (node (lf 15101255893) (lf 882802294390292528) (lf 15101255893) (lf 15101255893)) (node (lf 3162371) (lf 1153055655092715542) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 7674728336952530599984) (lf 11074117765)) (node (lf 15503581351) (lf 9371729694952907980816) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231151792) (lf 1062934733338279944) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925283) (lf 140754334580840) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 3359103) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 6715389547731715719196) (lf 25841409253391) (lf 25841409253391)) (node (lf 630859) (lf 10403086356) (lf 630859) (lf 630859)) (node (lf 1067481769849749676) (lf 1153051256106614792) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7674638247921714299016) (lf 1144021518205829148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103916265447573) (lf 123156845821996) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 15570526312) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310421687) (lf 7674674278363839266836) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31337759301641) (lf 918844288233209928) (lf 31337759301641) (lf 31337759301641)) (node (lf 516139) (lf 109964048269376) (lf 516139) (lf 516139)) (node (lf 1646745) (lf 140749300785200) (lf 1646745) (lf 1646745)) (node (lf 3457291) (lf 130853024677926) (lf 3457291) (lf 3457291)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 7674728341350577111096) (lf 10134560903)) (node (lf 15637733513) (lf 112159850332176) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115941660810297348) (lf 747682759690207244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 7674512142180183867400) (lf 15638241477) (lf 15638241477))) (node (node (lf 7526974222789667537028) (lf 878301992559493136) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7010555477762724118670) (lf 8264961085922410414108) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082885) (lf 1130533258775068692) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696983726) (lf 81373390077966) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 9371810776238875213870) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 828752501791981604) (lf 14430134419) (lf 14430134419)) (node (lf 2007225) (lf 107762206408726) (lf 2007225) (lf 2007225))) (node (node (lf 1269899) (lf 14228414548) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 116561655005256) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 891820488761327684) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 127555697705016) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 129756331606096) (lf 1335429)) (node (lf 1351843) (lf 7084234350616960499728) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 85221547401228) (lf 4362592303) (lf 4362592303)) (node (lf 139653010940118) (lf 1062958374113345606) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 9731907719) (lf 3162467) (lf 8781695121958818873412) (lf 9731907719)) (node (lf 11745452171) (lf 9371729699350954491928) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 1130484879860072462) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 135249057988616) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 900803493190197272) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953460911) (lf 7084333445201925619756) (lf 12953460911) (lf 12953460911)) (node (lf 7449698375) (lf 1130517865746268182) (lf 7449698375) (lf 7449698375)) (node (lf 2007157) (lf 9076545759876487626766) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957885309060) (lf 954862087988478004) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953542169) (lf 109963242962996) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426780905495) (lf 1130531060959739942) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358887615) (lf 1153029266813255702) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 1153018272636338212) (lf 4630585349)) (node (lf 99517413499013) (lf 6641602564839673528336) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 1130493675550572552) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1098992668690514000) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3309941) (lf 1153055658313941062) (lf 13624254603)) (node (lf 130304812884133) (lf 7896107267041817853976) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512009) (lf 1130517865209397262) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 8707754990291166740488) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 864776894858919964) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 794705) (lf 11812429872) (lf 794705) (lf 794705)) (node (lf 13798732086116386258998) (lf 96766955749396) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118209782161559) (lf 1144014369366499382) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526453) (lf 109963377180726) (lf 12953526453) (lf 12953526453)) (node (lf 1843415) (lf 936845489918836784) (lf 1843415) (lf 1843415)) (node (lf 3285391) (lf 108862657576996) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 8707800048277673082928) (lf 13221798021)) (node (lf 100617059360903) (lf 7084369458605781860368) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 1130538755527983112) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1130537662727225452) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093899) (lf 3473791) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957943850287122169894) (lf 94568469331996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772246155) (lf 1130494775867523092) (lf 15772246155) (lf 15772246155)) (node (lf 1040495) (lf 90169349013516) (lf 1040495) (lf 1040495))) (node (node (lf 1204243) (lf 810742501865848876) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 98967723868206) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 16846258284) (lf 123159329734856) (lf 123159329734856)) (node (lf 17249001717) (lf 8560172037099036901396) (lf 17249001717) (lf 17249001717))) (node (node (lf 1261038683667202056) (lf 13423108168) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564861) (lf 112163071557696) (lf 1564861) (lf 1564861)) (node (lf 1558312547454173258) (lf 891813891691561016) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3375377) (lf 101166881374256) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3473751) (lf 8560181064089500958776) (lf 11208351879)) (node (lf 12416491657) (lf 139647641436176) (lf 12416491657) (lf 12416491657)) (node (lf 7822338331541218279556) (lf 882790748511567884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 6124994647185017716744) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582788) (lf 900827137522073616) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959783715618958) (lf 7822284264148849655836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 1130537656821645332) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 9076473702282449567758) (lf 7449944145) (lf 7449944145))) (node (node (lf 86321931657363) (lf 864786796906020910) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 9371846805035894243374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 1130512369127571492) (lf 64327135043605) (lf 64327135043605)) (node (lf 1908921) (lf 129752439291926) (lf 1908921) (lf 1908921))) (node (node (lf 1279072875734867980) (lf 14362001475) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1548349) (lf 9371954905720602493000) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1044942876092203076) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 135252279214136) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 17181573200) (lf 1335431)) (node (lf 1351717) (lf 7895891089861657165840) (lf 1351717) (lf 1351717)) (node (lf 516151) (lf 129752774959212) (lf 516151) (lf 516151)) (node (lf 23623114844) (lf 1098987171132375110) (lf 23623114844) (lf 23623114844))) (node (node (lf 9731907717) (lf 3211625) (lf 1153052359644790852) (lf 9731907717)) (node (lf 33538393350181) (lf 8264952076524132401176) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120437257) (lf 16845488142) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1153018270757289992) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 10939990040) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879686289) (lf 9371729710346070769708) (lf 11879686289) (lf 11879686289)) (node (lf 1504262754050588742) (lf 1071941933532561430) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1675403389523623988) (lf 7674737325460087685134) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 3691192343) (lf 12080144436) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719541) (lf 116560312827956) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430134471) (lf 1130534359494672422) (lf 14430134471) (lf 14430134471)) (node (lf 9445881521099733975230) (lf 1153030366324899862) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 8707908128071660404772) (lf 2483200005)) (node (lf 1368103) (lf 7527046280379342618640) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 1130504670667014152) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876163) (lf 1062977065811017832) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932939) (lf 3252619) (lf 1153049061915164752) (lf 42333143932939)) (node (lf 8707655931444491223180) (lf 112160387203096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455598217) (lf 1130533258372415502) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 8560226073697495678984) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 954870333855924252) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 109962706092076) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 13154607172) (lf 5436448841) (lf 5436448841)) (node (lf 16577880279) (lf 114359142055956) (lf 16577880279) (lf 16577880279))) (node (node (lf 963853893275631750) (lf 954870336271843392) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953526425) (lf 116560447045686) (lf 12953526425) (lf 12953526425)) (node (lf 1843413) (lf 1062946279485440048) (lf 1843413) (lf 1843413)) (node (lf 3449251) (lf 134151425392676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3440973) (lf 8781695110963702595632) (lf 2617319431)) (node (lf 12416508069) (lf 7527136352371890192400) (lf 12416508069) (lf 12416508069)) (node (lf 1630403) (lf 698139315498287116) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 140753461534830) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293082253) (lf 734172510832263184) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524510351) (lf 9371729701549977747484) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 1130511268542185492) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735087) (lf 114358605185036) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 900827139401121836) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 100067235512366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329702032) (lf 16846323828) (lf 123159329702032) (lf 123159329702032)) (node (lf 2105591) (lf 8707800032884510294036) (lf 2105591) (lf 2105591))) (node (node (lf 10268893321) (lf 1144024269602144328) (lf 10268893321) (lf 10268893321)) (node (lf 2056381) (lf 116561118134336) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 1130531062167699512) (lf 2056413) (lf 2056413)) (node (lf 3522835) (lf 129754184122416) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 1153035866164822072) (lf 13356032135)) (node (lf 15637815433) (lf 8264843990133075312664) (lf 15637815433) (lf 15637815433)) (node (lf 1630279) (lf 936833944040112140) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 8559964864919107715080) (lf 1892455) (lf 1892455))) (node (node (lf 139279) (lf 9664225296) (lf 139279) (lf 139279)) (node (lf 26941189365777) (lf 7822320292945868685340) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323533) (lf 738675561106538518) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315726385) (lf 101164599672846) (lf 7315726385) (lf 7315726385))) (node (node (lf 86321931657349) (lf 918841538044854318) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015642742935) (lf 9371909855430677545006) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916741) (lf 1130537657895387172) (lf 14295916741) (lf 14295916741)) (node (lf 1007731) (lf 1153011674626949142) (lf 1007731) (lf 1007731))) (node (node (lf 990895282651873428) (lf 15033720928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074925) (lf 9371900864724097204300) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1071964473856475204) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 127556503011396) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 114362497499206) (lf 90119)) (node (lf 19193643030) (lf 17046683715) (lf 19193643030) (lf 19193643030)) (node (lf 12953559197) (lf 117661971955796) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 1130538759554515012) (lf 15101304989) (lf 15101304989))) (node (node (lf 40133852274697) (lf 3375457) (lf 1153030369411907652) (lf 40133852274697)) (node (lf 1044936279761125512) (lf 7084324427007554584600) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1035937878814244998) (lf 1071941932861472780) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 107761266884616) (lf 7986864231) (lf 7986864231))) (node (node (lf 96216999387275) (lf 774708756306296856) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416605713) (lf 7896161312436369653788) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117504253868195217548) (lf 828747553654112278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111830139851395719213236274) (lf 130851414065166) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 99516339626117) (lf 1144009973803499566) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 8264961099116549947444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295802005) (lf 882796796832153638) (lf 14295802005) (lf 14295802005)) (node (lf 2089087) (lf 1153018271696814102) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3178809) (lf 135255768875116) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 6641530507245635469328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 698136016694919176) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 140754334302278) (lf 15101305041) (lf 15101305041))) (node (node (lf 110511187435657) (lf 3375473) (lf 1153035867104346182) (lf 110511187435657)) (node (lf 90673421238059478307651596) (lf 9371765728147973521432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512069) (lf 1130500273023090702) (lf 13490512069) (lf 13490512069)) (node (lf 1621353597059760200) (lf 1153022668803866632) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44531361882121) (lf 774708756574732316) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282405043) (lf 7896026213243641315372) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 1130538756467507222) (lf 5436448841) (lf 5436448841)) (node (lf 16443416757) (lf 1153049057485979662) (lf 16443416757) (lf 16443416757))) (node (node (lf 47832446984211) (lf 900819985864613942) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719513) (lf 139650057355316) (lf 106115288719513) (lf 106115288719513)) (node (lf 16577650839) (lf 140754334040102) (lf 16577650839) (lf 16577650839)) (node (lf 141304358772929) (lf 1153049058022850582) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 8707908129171172032550) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 7527055287578597376016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 869299194305118384) (lf 936833943771676680) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 1130537662458789992) (lf 1892515) (lf 1892515))) (node (node (lf 42334217805837) (lf 3187075) (lf 1153051262549065832) (lf 42334217805837)) (node (lf 26941189316623) (lf 139648178307096) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399305) (lf 1130538755930636302) (lf 14027399305) (lf 14027399305)) (node (lf 130307833233580) (lf 8781695088973470040072) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114910844559497) (lf 13087506460) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973740181) (lf 8265105209906579554348) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750363153) (lf 16845946950) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781975) (lf 135249863294996) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 13087801408) (lf 1253401) (lf 1253401)) (node (lf 499763) (lf 9371954895824997842998) (lf 499763) (lf 499763)) (node (lf 1843401) (lf 1130537658700693552) (lf 1843401) (lf 1843401)) (node (lf 3260681) (lf 107763280150566) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764917767) (lf 3539279) (lf 1153055656837546032) (lf 4764917767)) (node (lf 15637815463) (lf 8265042144118633463824) (lf 15637815463) (lf 15637815463)) (node (lf 55531042086981) (lf 9396248588) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 78074452492296) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 783715955024183312) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971431) (lf 9371756723147742019612) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 1044920335634071572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877742) (lf 7674584201973245181964) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 15944596496403) (lf 1008900885470511148) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 7896071250339426730030) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150867) (lf 2097403) (lf 14430150867) (lf 14430150867)) (node (lf 2105589) (lf 91269531746326) (lf 2105589) (lf 2105589))) (node (node (lf 828746454143238280) (lf 13691805772) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 139650862661696) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 1130538758749208632) (lf 1826971) (lf 1826971)) (node (lf 3522841) (lf 107764488110136) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 135253218738246) (lf 1106053)) (node (lf 319523) (lf 6420151563962208682000) (lf 319523) (lf 319523)) (node (lf 864795044384964764) (lf 123159664394326) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321431) (lf 1130517868967493702) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205143287027277830) (lf 3490145) (lf 9076734940747651481668) (lf 9740205143287027277830)) (node (lf 11745468587) (lf 7084333434206809341976) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 1130538755796418572) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 129751499767816) (lf 6912794663) (lf 6912794663))) (node (node (lf 783705509597364358) (lf 819738699561877528) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702701) (lf 123155772080156) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898083468) (lf 891797948437413910) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880275) (lf 8781388847497343172622) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957885309074) (lf 864790095440904244) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558581) (lf 8265006135112823734324) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003847) (lf 936839992360697894) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093884496544902529086) (lf 7305793441184017317910) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 872488965) (lf 3359035) (lf 135256305746036) (lf 872488965)) (node (lf 12148056197) (lf 7822122127965194256400) (lf 12148056197) (lf 12148056197)) (node (lf 17114325175) (lf 10402988040) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 1130533262801600592) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3178869) (lf 1153049061244076102) (lf 1006739467)) (node (lf 130304007577765) (lf 105563317338136) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 1130511268139532302) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908937) (lf 9076680864566774104072) (lf 1908937) (lf 1908937))) (node (node (lf 10035389090457605750796) (lf 783712101566103580) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16308953267) (lf 7822284272944942678060) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 16845668388) (lf 6510223433) (lf 6510223433)) (node (lf 69826975031351) (lf 1153003977911222292) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615582834835) (lf 12215148598) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 105565330604086) (lf 12416639129) (lf 12416639129)) (node (lf 14430150857) (lf 1130511270421233712) (lf 14430150857) (lf 14430150857)) (node (lf 3187075) (lf 91270471270436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 1153029268558086192) (lf 13221601413)) (node (lf 12282290311) (lf 7084360451406527102992) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231119024) (lf 1130533257969762312) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990851) (lf 1071986464089030764) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637770711055) (lf 7084324429206577840156) (lf 34637770711055) (lf 34637770711055)) (node (lf 614411) (lf 16845537300) (lf 614411) (lf 614411)) (node (lf 130307430383788) (lf 1153052355618258952) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 936845489248256140) (lf 783720904101576748) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973625493) (lf 9371954890327439704108) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724066449) (lf 16846225512) (lf 114912724066449) (lf 114912724066449)) (node (lf 140204310323383) (lf 1153022669609173012) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 31337759285257) (lf 963880277192015939) (lf 31337759285257) (lf 31337759285257)) (node (lf 1007679) (lf 7822338327135587500096) (lf 1007679) (lf 1007679)) (node (lf 761939) (lf 140754334122032) (lf 761939) (lf 761939)) (node (lf 3178765) (lf 134151559610406) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 8560172056890246201400) (lf 11208302727)) (node (lf 12416589989) (lf 116557896908816) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115943859833552900) (lf 1130494775330652172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 8559955857719852957704) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046280383705464964) (lf 864780748316999696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 100066027552796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323595) (lf 1071941933398343700) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976937) (lf 82472901722126) (lf 7449976937) (lf 7449976937))) (node (node (lf 46732801155093) (lf 1144008874291871788) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307581975) (lf 7896107279136445759534) (lf 34638307581975) (lf 34638307581975)) (node (lf 8929188018558074372242) (lf 1130504672546062372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2105577) (lf 108861718052886) (lf 2105577) (lf 2105577))) (node (node (lf 1286173) (lf 14227767363) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 117661166649416) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 1130512371275055172) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 129754720993336) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 130855843250256) (lf 1597573)) (node (lf 1368227) (lf 7379382255796850196496) (lf 1368227) (lf 1368227)) (node (lf 532543) (lf 90170356359204) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 1130533262130511942) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499207) (lf 3195235) (lf 9076843027138708570180) (lf 110510650499207)) (node (lf 15772016811) (lf 6715425574329711493144) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 698140415144149006) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 17180983304) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 900827138058944536) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 7379481350381815316524) (lf 11879702673) (lf 11879702673)) (node (lf 5033746447) (lf 1044920335768289302) (lf 5033746447) (lf 5033746447)) (node (lf 1675403390463279156) (lf 1153018271159943182) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1237015) (lf 954870335466537012) (lf 1237015) (lf 1237015)) (node (lf 1405154423445291032) (lf 9371846808334429126708) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1540295949585891398) (lf 1062940781927301158) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 140203773386943) (lf 7674737329858134196246) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 8707691955289546227748) (lf 1409392645)) (node (lf 125906229502117) (lf 6715389541134645952528) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 1130494775062216712) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 1130537660848177232) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3342709) (lf 8707908152260916215888) (lf 13624270987)) (node (lf 130303739076749) (lf 109961363914776) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 1044920335231418382) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 8781541966586139164680) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015053) (lf 900827138327379996) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339638579237) (lf 9371810775139363586092) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223377) (lf 16845766704) (lf 6510223377) (lf 6510223377)) (node (lf 13798700558169410289718) (lf 101165002326036) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145171) (lf 1144021519950659638) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 9371846809433940754486) (lf 12416622745) (lf 12416622745)) (node (lf 15101255833) (lf 1130517867491098672) (lf 15101255833) (lf 15101255833)) (node (lf 3293443) (lf 114360215797796) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3375433) (lf 8781587024572645507120) (lf 1105927)) (node (lf 127005875364007) (lf 7379517363785671557136) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 140754333794312) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1130537662861443182) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321394720901) (lf 3506559) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 9371720694350722990108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 792718756500865044) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523735087) (lf 96766418878476) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 819749701120606252) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 7084369475098456277038) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008921229187940496) (lf 15973179502) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577896681) (lf 7674737328758622568468) (lf 16577896681) (lf 16577896681))) (node (node (lf 84122774184073) (lf 13422362691) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 9371864829330008408128) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 1130512370469748792) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 108863462883376) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 1153030368606601272) (lf 13355835527)) (node (lf 15637880997) (lf 6715317487938654404632) (lf 15637880997) (lf 15637880997)) (node (lf 8412634141899923931268) (lf 1130511268005314572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 7231799291609604079624) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 918841536031588368) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 7896071240443822080028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 1130538756333289492) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449944113) (lf 90169483231246) (lf 7449944113) (lf 7449944113))) (node (node (lf 99516071190675) (lf 900815593925050414) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 112161863598126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544308438262509879364) (lf 1044925283906158628) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153056760913526968) (lf 130851950936086) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 103914386137229) (lf 14362894422) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575925) (lf 139651399532616) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 1130531062973005892) (lf 6510321749) (lf 6510321749)) (node (lf 3473695) (lf 17181376568) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3506479) (lf 129757942218856) (lf 1597575)) (node (lf 10773132750418740527108) (lf 83572547584016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341879) (lf 130852286586990) (lf 8523341879) (lf 8523341879)) (node (lf 193520556802128) (lf 1130537660177088582) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 110510650499205) (lf 3260777) (lf 8560226107782356140102) (lf 110510650499205)) (node (lf 26941055082509) (lf 98966247473176) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 738675560569667598) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 7231952413996934955016) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854089) (lf 10201096216) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 7084360466799689891884) (lf 106114751766673) (lf 106114751766673)) (node (lf 1504246260973486094) (lf 1130534358420930582) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16443662549) (lf 1153030365788028942) (lf 16443662549) (lf 16443662549))) (node (node (lf 5838675991) (lf 13087703092) (lf 5838675991) (lf 5838675991)) (node (lf 12416639157) (lf 8265105214304626065460) (lf 12416639157) (lf 12416639157)) (node (lf 14430134423) (lf 1130537658029604902) (lf 14430134423) (lf 14430134423)) (node (lf 9445881521099197104318) (lf 8560226081394077073430) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 6789194543922755797030) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 94567664025616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1441187619047669808) (lf 882790748243132424) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 1130533264412213352) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 3277175) (lf 8781713142954398154832) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 116558433779736) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 1071941932995690510) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 8707800026287440527368) (lf 7315497005) (lf 7315497005))) (node (node (lf 114910844559503) (lf 963856087936163868) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325255864341) (lf 7822338316140471222316) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 13154345028) (lf 6510223437) (lf 6510223437)) (node (lf 16577880247) (lf 127553281785876) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870386017198226) (lf 963877535526600768) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1581241) (lf 8265105215404137693238) (lf 1581241) (lf 1581241)) (node (lf 15101239449) (lf 1130533260654116912) (lf 15101239449) (lf 15101239449)) (node (lf 3482023) (lf 135250937036836) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 1153049059767681072) (lf 4764803079)) (node (lf 11208532105) (lf 7822284257551779889168) (lf 11208532105) (lf 11208532105)) (node (lf 1663171) (lf 1130484879725854732) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 140754334629998) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479126669) (lf 702640711203520528) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524477583) (lf 7379508363183486566428) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 891797948303196180) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 129751768203276) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 918828892922937388) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 9371765740242601426990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229187940496) (lf 16510050422) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249001657) (lf 1153035863748902932) (lf 17249001657) (lf 17249001657))) (node (node (lf 12416393367) (lf 954875276826345539) (lf 12416393367) (lf 12416393367)) (node (lf 1564851) (lf 8265105220901695832128) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 1130533261190987832) (lf 1810587) (lf 1810587)) (node (lf 3162391) (lf 130853695766576) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 1153051259327840312) (lf 7305658333200028598407)) (node (lf 15637880969) (lf 85772107743256) (lf 15637880969) (lf 15637880969)) (node (lf 5839069255) (lf 1044920335097200652) (lf 5839069255) (lf 5839069255)) (node (lf 7449944167) (lf 1153003977105915912) (lf 7449944167) (lf 7449944167))) (node (node (lf 3154255887) (lf 13087408144) (lf 3154255887) (lf 3154255887)) (node (lf 3288719405) (lf 109961632350236) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629957) (lf 747682760361295894) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315529777) (lf 108861181181966) (lf 7315529777) (lf 7315529777))) (node (node (lf 99516339658901) (lf 11677319203) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 123156980039726) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916693) (lf 140748495478820) (lf 14295916693) (lf 14295916693)) (node (lf 1007723) (lf 6494001593950499291158) (lf 1007723) (lf 1007723))) (node (node (lf 990895282651873420) (lf 15033172035) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 117661435084876) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1130534361507938372) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 129755526299716) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286727) (lf 3162407) (lf 127556637229126) (lf 286727)) (node (lf 19193643022) (lf 17047249022) (lf 19193643022) (lf 19193643022)) (node (lf 12685058221) (lf 9371909876321398472788) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 140750642962500) (lf 14832804045) (lf 14832804045))) (node (node (lf 9739988966106397196292) (lf 3408225) (lf 8560226106682844512324) (lf 9739988966106397196292)) (node (lf 1044936280432230536) (lf 7822194189957278826520) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8486466154191170060422) (lf 1098963530625744908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 108860778528776) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387271) (lf 810737553325326360) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362477613) (lf 116558702215196) (lf 4362477613) (lf 4362477613)) (node (lf 8707800064226900869260) (lf 1130504671606538262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577896691) (lf 134149948997646) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136348821) (lf 1144021519413788718) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 100067638165556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 1130511269750145062) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720444884832141422) (lf 7305739397988488773654) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1597587) (lf 3211577) (lf 17181802604) (lf 1597587)) (node (lf 12148121765) (lf 6715317483540607893520) (lf 12148121765) (lf 12148121765)) (node (lf 12953575599) (lf 1130481580922486792) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 1044949473161969744) (lf 17248821469) (lf 17248821469))) (node (node (lf 13490069641) (lf 3457393) (lf 8707908146763358076998) (lf 13490069641)) (node (lf 97318390292621) (lf 7379562404179991855128) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 828747553117241358) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908967) (lf 7674728314962298044424) (lf 1908967) (lf 1908967))) (node (node (lf 44533509398541) (lf 774704902311346204) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148170899) (lf 8264961094718503436332) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 140754333909014) (lf 6510223437) (lf 6510223437)) (node (lf 1103514964915290292) (lf 1153051256509267982) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5838659591) (lf 900827140072210486) (lf 5838659591) (lf 5838659591)) (node (lf 12953526455) (lf 7527136373262611120182) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 828759098861748272) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 1153051257046138902) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 9076626843361478115376) (lf 13221568645)) (node (lf 12282355879) (lf 7822203192758487072784) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595545776) (lf 1130517864806744072) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990891) (lf 1108013062084804712) (lf 1990891) (lf 1990891))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 1153052362060709992) (lf 80999653353768227677749252)) (node (lf 61026184060967) (lf 6420241642551826022428) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 140754333843470) (lf 128107132035209) (lf 128107132035209)) (node (lf 1067481769849749676) (lf 9076842994153359736840) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 792713258540826760) (lf 1144003926019784732) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 99517816152213) (lf 117659287601196) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436416017) (lf 13959913552) (lf 5436416017) (lf 5436416017)) (node (lf 16577781943) (lf 17181081620) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 1144019869408149568) (lf 13745439023113) (lf 13745439023113)) (node (lf 499755) (lf 139650191573046) (lf 499755) (lf 499755)) (node (lf 15101141145) (lf 1107982275759226928) (lf 15101141145) (lf 15101141145)) (node (lf 3293449) (lf 108862791794726) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 1153056756349190192) (lf 4765048839)) (node (lf 12416508041) (lf 109960827043856) (lf 12416508041) (lf 12416508041)) (node (lf 46734412128261) (lf 16845471756) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 81372987424776) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552966797) (lf 810737552788455440) (lf 112711552966797) (lf 112711552966797)) (node (lf 131404458746023) (lf 7084369465202851627036) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 1130531059751780372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654017663150) (lf 8781587004781436207116) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 29139004465171) (lf 11544059948) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508519) (lf 8265006131814288850990) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309199059) (lf 747687708499165220) (lf 16309199059) (lf 16309199059)) (node (lf 17248985273) (lf 96767089967126) (lf 17248985273) (lf 17248985273))) (node (node (lf 1286299) (lf 1144026463994478659) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 112163608428616) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 140749837656120) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 108863999754296) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 17181491270) (lf 1138821)) (node (lf 352291) (lf 6641512492847125954576) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 139652339056726) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 1044943975603830854) (lf 17114603743) (lf 17114603743))) (node (node (lf 9740205143287027277828) (lf 3514795) (lf 1153035866970128452) (lf 9740205143287027277828)) (node (lf 11611234443) (lf 7379481339386699038744) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 140747891376140) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 130851011411976) (lf 16040927463) (lf 16040927463))) (node (node (lf 95667176464522) (lf 864780748853870616) (lf 95667176464522) (lf 95667176464522)) (node (lf 106114751783085) (lf 139648446742556) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747527) (lf 1130512368188047382) (lf 7449747527) (lf 7449747527)) (node (lf 16577880243) (lf 6789149494732342476814) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230218758660702340) (lf 900818886352986164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813337) (lf 105565196386356) (lf 31339772813337) (lf 31339772813337)) (node (lf 47834326425623) (lf 1130517866820010022) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304358953199) (lf 7674728322658879438870) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 17181868148) (lf 1409359877)) (node (lf 15369412773) (lf 85771570872336) (lf 15369412773) (lf 15369412773)) (node (lf 17114325167) (lf 16845438984) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 1071971070926241872) (lf 942183) (lf 942183))) (node (node (lf 9814001136676590682123) (lf 3195253) (lf 1153051260267364422) (lf 9814001136676590682123)) (node (lf 103915728511117) (lf 9371810764144247308312) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614601) (lf 891797947900542990) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 1153029265873731592) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750792) (lf 878297595318222876) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308920467) (lf 7896071249239915102252) (lf 16308920467) (lf 16308920467)) (node (lf 663625) (lf 11141341222) (lf 663625) (lf 663625)) (node (lf 13798732086116386390102) (lf 90169885884436) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118207768879251) (lf 12214362166) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526453) (lf 9371810780636921724982) (lf 12953526453) (lf 12953526453)) (node (lf 1761493) (lf 891809493645049904) (lf 1761493) (lf 1761493)) (node (lf 3195139) (lf 96768029491236) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 1153030368069730352) (lf 11074183301)) (node (lf 15503646887) (lf 7822230214356251344912) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620096901296) (lf 1130534357481406472) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990819) (lf 1130534364192292972) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787531) (lf 3408255) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049777679) (lf 7527046286976412385308) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 738675560972320788) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 78074720927756) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256136) (lf 878297596391964716) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702591025317) (lf 139649520484396) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556881) (lf 15838961772) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204310192311) (lf 7305793440084505690132) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1261021641035644936) (lf 963880284506996808) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 417835) (lf 7896125303430559924288) (lf 417835) (lf 417835)) (node (lf 761931) (lf 882806692436803640) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 135251071254566) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 8707746009480191049784) (lf 13355786375)) (node (lf 11879620745) (lf 117657408552976) (lf 11879620745) (lf 11879620745)) (node (lf 117111747322053) (lf 792718755963994124) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1153002877594271752) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980976582794) (lf 878307490117713936) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781442908838841073806) (lf 9371765730346996776988) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 1130534358286712852) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976913) (lf 6124994650483552600078) (lf 7449976913) (lf 7449976913))) (node (node (lf 29139004465157) (lf 1144021519279570988) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 8265042160611307880494) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 882795697320525860) (lf 1744981) (lf 1744981)) (node (lf 17248886969) (lf 114359276273686) (lf 17248886969) (lf 17248886969))) (node (node (lf 1279072873654419468) (lf 14228676692) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 2056347) (lf 9371909869724328706120) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 936856485035114564) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 130854232637496) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 134154378182736) (lf 1138823)) (node (lf 1400995) (lf 7526956208386795044880) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 96767426125872) (lf 8523358271) (lf 8523358271)) (node (lf 193520556802128) (lf 1071965573368102982) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 10268778631) (lf 3309923) (lf 1153049061109858372) (lf 10268778631)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 1130485979371716622) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1153011673687425032) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 918841536568459288) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751783057) (lf 8264925065921484406828) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449698319) (lf 1130531059885998102) (lf 7449698319) (lf 7449698319)) (node (lf 1675403390463148084) (lf 7674674275065304383502) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1677910035) (lf 12080021539) (lf 1677910035) (lf 1677910035)) (node (lf 1405158271937331224) (lf 112162266251316) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1540278906820018198) (lf 1130533259983028262) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 9445881521099734106334) (lf 8560181045397803286550) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 1153029267752779812) (lf 2483134469)) (node (lf 125906229436549) (lf 7084324422609508073488) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 792718755695558664) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 1107999867945271376) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3162487) (lf 8781695128555888640080) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 9371846792941266337816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399365) (lf 1130531059349127182) (lf 14027399365) (lf 14027399365)) (node (lf 16040943819) (lf 9076689871766028861448) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059469) (lf 918841536836894748) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579221) (lf 7527172396562072010796) (lf 31339638579221) (lf 31339638579221)) (node (lf 663569) (lf 12349300792) (lf 663569) (lf 663569)) (node (lf 13798732086115580952630) (lf 107762072190996) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118209782145159) (lf 900827140743299136) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515701) (lf 112162400469046) (lf 1515701) (lf 1515701)) (node (lf 1761481) (lf 1044931880975925296) (lf 1761481) (lf 1761481)) (node (lf 3318163) (lf 129753378816036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 1153035865627951152) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 100065222246416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 698136016963354636) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1108016360619688046) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122137102) (lf 7084333436405832597532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 1130504671472320532) (lf 1679437) (lf 1679437)) (node (lf 909359) (lf 101164465455116) (lf 909359) (lf 909359))) (node (node (lf 10109185075051545919507) (lf 864785697394393132) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 9002857885867424759972) (lf 7379517380278345973806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912656949392) (lf 16846274670) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023669) (lf 8560181044298291658772) (lf 2023669) (lf 2023669))) (node (node (lf 101715094462613) (lf 13423370312) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 7896161332227578953792) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 936849887965347896) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 114361021104176) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 8560226100085774745656) (lf 11208417415)) (node (lf 15637717129) (lf 7084252369413516525592) (lf 15637717129) (lf 15637717129)) (node (lf 8412670170696942895236) (lf 891797947766325260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 7305586267904576503816) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973579) (lf 963877532305375248) (lf 1140973579) (lf 1140973579)) (node (lf 1450033) (lf 8265006121918684200988) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 10403102742) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449747505) (lf 91268994875406) (lf 7449747505) (lf 7449747505))) (node (node (lf 117108257235091) (lf 900827139535339566) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 116559910174766) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200348022960848916) (lf 1062939682415673380) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056315) (lf 135249997512726) (lf 2056315) (lf 2056315))) (node (node (lf 846763051944411276) (lf 1144031961552699459) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575917) (lf 7896161338824648720460) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 1062957274601717828) (lf 6510321741) (lf 6510321741)) (node (lf 3490079) (lf 108864805060676) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3522863) (lf 135255500439656) (lf 1204363)) (node (lf 10773348927599370608674) (lf 9371630615761105649680) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 516143) (lf 135250333098102) (lf 516143) (lf 516143)) (node (lf 23623114832) (lf 1107994370387132486) (lf 23623114832) (lf 23623114832))) (node (node (lf 10268778629) (lf 3309929) (lf 8707800060372300988486) (lf 10268778629)) (node (lf 59926672416805) (lf 7084369463003828371480) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 747682759824424974) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 7305739390291907379208) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 13087473688) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460881) (lf 7527082324569524437036) (lf 12953460881) (lf 12953460881)) (node (lf 1504262754050588686) (lf 1098963531296833558) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16443662517) (lf 9076734911060837531662) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832447000599) (lf 1144013272338382900) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 117659824472116) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967038151) (lf 1107976778201088038) (lf 14967038151) (lf 14967038151)) (node (lf 9408965512754617893054) (lf 8707800033984021921814) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 9076590809066900946982) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 6715398548333900709904) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1441187618913452080) (lf 1130511267736879112) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925351) (lf 1071984265065775208) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3309943) (lf 9003074071839315427408) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 8265105198911463276568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490495625) (lf 1071934784895041550) (lf 13490495625) (lf 13490495625)) (node (lf 130307900154029) (lf 9076734907762302648328) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316510998665) (lf 1008892084880957468) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987297813) (lf 112161729380396) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 16845930564) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783975) (lf 129752305074196) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026202252887867526) (lf 12885426211) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526425) (lf 117659958689846) (lf 12953526425) (lf 12953526425)) (node (lf 1745097) (lf 1071953478740197424) (lf 1745097) (lf 1745097)) (node (lf 3547567) (lf 17181212708) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3359055) (lf 8781713125362212110384) (lf 1543626759)) (node (lf 15637733541) (lf 105562780467216) (lf 15637733541) (lf 15637733541)) (node (lf 1728707) (lf 698140415009931276) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1130538762775740532) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552868493) (lf 774708755769425936) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 7896017197248293535772) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162573) (lf 1130512368053829652) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 134149814779916) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 918841537910636588) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 7379562416274619760686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 16509788278) (lf 5839167571) (lf 5839167571)) (node (lf 2023657) (lf 8707908119275567382548) (lf 2023657) (lf 2023657))) (node (node (lf 10268876937) (lf 954875284275494988) (lf 10268876937) (lf 10268876937)) (node (lf 1564843) (lf 117660629778496) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 1130534360702631992) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 134152230699056) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3473755) (lf 7674737355146901635140) (lf 1122313)) (node (lf 828759099600830600) (lf 9371648634557661675544) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821732469624815622) (lf 1130531059214909452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 90169080578056) (lf 7986815079) (lf 7986815079))) (node (node (lf 122891) (lf 1143993478645571600) (lf 122891) (lf 122891)) (node (lf 35737416622097) (lf 7822338307344378200092) (lf 35737416622097) (lf 35737416622097)) (node (lf 121509793800333) (lf 1130494776001740822) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047094321) (lf 114358739402766) (lf 7047094321) (lf 7047094321))) (node (node (lf 117108525703317) (lf 11678277678) (lf 117108525703317) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 9371954891426951331886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804037) (lf 792724804284579878) (lf 14832804037) (lf 14832804037)) (node (lf 2089211) (lf 7305658333195195957270) (lf 2089211) (lf 2089211))) (node (node (lf 8117414155484147122316) (lf 15033983072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 9371909871923351961676) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1098986071620747332) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 130855037943876) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p33321 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc37350f785aa1de487b51e58ce244ca110c20b006e0a8c11051e3816204228f0c0b101d9477e82990550dda41428bec42722f947761de844c906b235c1e888451069476e46888239186208a0fec1e703f947663c984270dc5475e05880eaa3ab07ac0f380ea8acf159c38848af918e22ba8e9c0b1021547463c786e0a39f085c1478028a39b0d9c12151cb884e11128e4c2c30dc9471e00d8650a38b0b7c37251c385c21e4c37151c188a6019c23f48b1914622c28dfc32507e146f61ec83eb056d46ee028818aa373085434c8650a36f090c8dad0fd0f8116760b0859d0ad946ce04487fd8ffa46c646387c2a35f43f444c51ad8112213c46287c0a357127c2498c4299e7378c19c8cf290d7230c43551a988b212fc8d3c04708ed469632887810e1a17c28d1c8870c3511a62288468a3432314427519f8bba17bc282519d841608828cdc2eb0dc9286e50d81a91421466612486e4a3271e048c9519788a2196424c8468a32b1f443ff51938e1217c28c8c3390cb600ec1114825872a201c4628824a31f463c09381191dfd463e76781211db546360ac818a81e7132c2fb84e681df03bc00780f2a303460430d518b8c0e11bc28251898efe18443a7879aa30f106c0cd8204a30b107c0818206a30718748c0c43b22ff223444788409fab183c7ea517d851a0c3c17851798bea185a7eac77f0f4a10a43ce444f8b32064e3dd87f2831b06340088192889b113c1e9844c9f8f014423947b1803e006408547af80161ec43d74f678d6e135277ec0b309de03b2244c0790911177e3bf87390f36177c388478b8c3a1e2c414d0e31109201618791268fc7230c3f1448988b6169c34d84888f6710bc3cf40838cd611c2003c05b00ba015c08a8123000e3bf47ea8fc700aa020a088c65b0441001e091811500b2016c02b8055000e3bb47b28f6701070b74088408188b62012003c123024a045402d805700aa001c8bc8fd71dfe0444004c0091dee0b8c7e5400985be0b7478240078012048c09280810106045402d805700aa001c00091791fae3bfc7e482dd04ca4524808837704b219f47f48fb50cb61a9444d889d0f621ecc3fe882904420e5c14b8433064145ee2168798a2ef0c941c0517380a2063a413d169104d402e46288989f8b05640df4fb387ee43623cfc77f0f3d095e45188288013048c02c805b00ae01541b0800922ee3bb47b28f6705ba4522004c36102460494041805b00ba015c02a80070002401477e8fd51f8e0b7410a82570c6a18fc33d86990d26096480590071f66196c00486a51f8a226c3d887fd04420a5c1519173201145e602a9166a2ef45dc02d8055024a3f248b3c45b22cd45de1b08123024a015c02a914922ee3f5c16e8efea2ef1a7c02a84ab22c145d622c821300a600a22b2c5650be145ce27b86c6916745bc35247b78f6e22ca8b8ccc1197a17c28b7d169113545b633c805308e945ae441884aa2d3231c3fe51678b4612ac2415165895a22863489160900b168c255848682b7056c1f840098cfa1964003800100121a9406088a104421ee63dc8804816f07ac05b516388b6120a8b0c45b0909455e34b869f05d9454622d91568f7f1fe430e87bf11211fbe8a887eea2bf1b3c178515d8a3a456e3de87f4a1f3221430e4863a1f2218a8acc77f04ae1a6434e879ea2af1a7c2424fc59fee45247e25155842a095a8a9c1590371434e30290d2a2a3233444241fb8c1207ea8a7c45b091145361dd8403063211128a5c45b0d3e122289fc1e7227d452610a869f04ad451e202844a91771e843d18be28fa322ec3e840098cfa002289ec1e72279217e466885ea28b180c2825143918e2122436c8cd10d945063f488868f7b1ef443148159192205243ac88f10e91eee3dd8870a27f182c89ec40503f944ee42588831005435630590d48f331dfc3cc40098012000432c846922731a9489bc849118e226a89ac1eb021544ce35986c4a24b0c4c89248cb91961c02898c6950dc144be14682eca25b0a34360822b057144ae32086470dc144a631a86370dc1232e46588cd1149229e3de88a68f0f1de43698786a24f100c222512587761112891c3b121b9448610b821907e1447e2e787d90a3e1efc43250d78ef2105c36990d70871447614682bca1b31de486c50d7a1ae1e2a86cc6d321b1446e26885f0a2331ef43eb812ca22f20ec3f4c8c90fd144561138407056d20864648820a227117422f85f091e323cc4788028a223157c2cc510f861610ea886c32522170a3420383f0a2130c1c1858a38a20f10240be843ea20b101c11382bea20707f40fc8409031d440633a8476a1ff1fec87ec8c5100d1ba686b843c8dcf1b9c31f86e8a1f703ec874410f821e005c08848438f7e210a40fc7bf103d224e3bc878a8f5b1eb44498632a1ef43dc3c550f99152234a87bc8d3103722a440d4817919a205a87ac159005143ce1168284a1d31de487450f18616105421d90ef840e43b641c90eb919a1fba874c6d308461e2c873c20721cb23543fbc88f0fed438e46688caa1c30f541c050df875e43762008444a1b7101c15c50d9882e1e2c21d90d79196233441c50d583ce039c869c40b03f91f5605e81f3025a1fa446487d4a1a314cc30e41fb83ce05fc0fd443f83ce07ea21ec43f078610f2867c5f907f207c2866c4150409432e1c884110879) (ReplayFast.packedGroup 6 0x18aa95bc405087d4ad63b6844ca567170c23b52b18c1607e2957c30721b14ab60aa8035015a1eba955c58722014aa60379162a54f134405b52a59ae235cc2f852a387ca0e22950c06b037549ee030927aa53f1a0c12052998d2e121a915d22b24694a268708446a4d713748cb525b8ce211d2928c42b0701490e0658028a4331e9c22652178c0a10240fe520b80d6076c05451f58c0a07e2786c5110a1e3c328acc65923e544b63b1844ca2071a7c24348cd8d22121a464c5f90c35231e02d920a918b125c90b48c383ce47d245ec1e722051f561ff87d491571a0c94448a980b6499a451c21522b1225e22c9298911f015c93d488d86ce4942441c05b24d5220602d92328e0f1164383487f80ce490a43ec453243121ee033925a8223082c08840f38a4e03ca10fc20b043d08961058224843b082c10e42238416088a236c45108d909161068244847b083411e447f88a611fa120c20d048108fe106823e8f1b1de43c647898ef21e22422c30d2259055e42281568ff321143fc47e5908a1f923ecc8450fb120de447888c8f9320dc3e447b591061ed2429c88310a502be45480ae90bb22a442e47d791521f5a382c8c30e091f6e46487da8f5723243d5485991922162417c8cd105d21e645188bc8f9f231c3e7400b918a002a382c8ab0e0918ce44b86328ba722042e9483390fa174a418c87f0ba520be43c85d28fb721ec2e943d190660f423e5c83107a11eae41783d082af1f6c0ab40af8f9602ba005c7ab00151ed63da800aa53b191c362524d83ce493294dc697090148d60339234a40b116c90251ef842647ba2b3c7810acd088632f82208b3b117c2ce4f6788ba3d9a7e3c4591f8d20162138804a2cf01e48b3408388b2020a040c0790101434e0f390d28e231e0438847978efe1e5a3cdc77f0f351e763bf879c89ab117426a41f783ce07da0fcc1e703f107fe0f381fe8473084c11c447388b211ca23cc45908f1121e22d848686630864198456d88be15b223ac45908e911c622c8470a4db1a6c9365189885a46228a4c07b229145b622c916ca53313e423a42c187ca0f7c1c042438d060834943824285770aec1eb82c0a52f12a48b0448388b6162c2415295803e03a2949c06f25231a5c8b043878966116c2d08386a0171acc36148078d02201c80591f2909719c4425510d88564432947c6990dc1213e199818e902320dc4084807841a114c403884f048611fc1b0858b037d4a3626885088fc31c0c2c9836f0fc14a2e00f810ca47f18443d947e183561cd491f87e090e3174c4388598a513023c943d1af0d494a16007810ca5071d6c22646cd8c161b32900c69b24014a062ba888710d32324434514b80f6452a235c45108d549fe1068242a48308343419240a4fb045c0445221841a4882438c871118621f293dc683246549e603a914ea4ef048c04452758aee21a446488870c2d49ce32b91f2a3a31acc8e85271a26e47ca258c079096149be2be85f0a4db116c03c85a7090d481e0319206890b1a4422d806f0909494602d868b24a149ae0e6833d24cd49a633085730e31499e1b38825011d499600f8112897b19ac25e48b590221c6441b88b4a4c7183c31544bd8b0a12f2416c8cd105a0f42919c20d24654986073818aa4bf199c046525d8c8e1b9292dc365246949660ef80430151495e35680a8a4ab10a486f525388b61a4425a8484a4a3023c3818735247e2042927c749070911de22c8476a49b18240fc524b8c6e1b92924c3d705d51f7646287dca4830d94121484b88b20134920434b90a6212c39a434586960d141f8408f841a023a908c155035512c6348845b09624842923c6430c8a00a2922c2c30219490e229836f243248d4915d22b10a54906280847489ff13fc27985f0a47f20dc4604895918e2254319484b910622fa3dbc7b7109522de46288b6a47b02c409a810ca39b083402d808f8d164732046c6b30d8d00060468001011d48ee228803308d546c635986e483af075c7e244bd88b212f2424c29507e11cde8d888488e671cdc3178732a4730834345836f048548de22d84b1090912f602884bca46b08343468242897b12f423b51b7841a072c1b291b7011948ce1628240a4630b0c089522f85c6043a916c89f0d4948261b2833d104a4822157c58503150a9e15782a707e148ae441880ea4530ac428080eca44f195435252258d2a1d4432386eaa447468444c5221858e09028d3c45b0952469a90fc07b22a11c1e38386750ca1487633a85832351440622c9100800701640d580030115486e1b792089dcb00c40168ee4a4331a242c9847ea42f47cc02e889f01161f1e44187c6870f1a6c0378486870b0e141ee8386a42b010409991e0a323082c8c85209841a4822909c2c30dcd48462d18486a41f004400681b8a41b00340dd520b841a09048da808aa4131a0c03182428903116c2405207841a05540e48365048606ac40687df91461f7a902c07509090d7e3a0874303790d6e1af83d506b5480e8728204a403168424051ff971e47f61fa83f7164507062ed85d5085a1e6a0dec1c1003206f28bdc74322f547ee8178fbf067e3d1a8fcce671d220cfc73f51f7882a4602366c01f01a6440a364c6cd0c6e1b228fac1f902b2440a8f9c6810d4947c614582d4a3df19e411c51ed88560dfa8f5c64f005147a60ac81baa3cf)) (q (ReplayFast.packedGroup 6 0x1b143238726a89719dc11c5449849209faa23c42f05e71d04308879a85df0bcc1ef82eea49b05fc926541d88125072a22c2470709510e2fd9328a883091ca1fc2c105d950f63368238a8770c1c35e8529280150e6217879ca86f1814883543581ba07e2a13c4290f4a509aa19c41f051650c607c90f78daa43da892c427224950be1df87a7089150b61df940aa857108c87b541b88461cb4a0d54298c0a101421f84290f4a0784224542788020ec422454258516040c16a54238daa50862118892a83f109c18b8444a83b05f40fb53958d7a14f49e4481f85aa207c28f5123884e448a386c70d0ad9498e302939524c54f2617e93c8a3b7476c3c6541b83521e348728208a4c71e94931515f81ea457aa0cd41305a9505e1d98448a82b0ef49cb54138fee2072a08c405276d503e2008826a81b10749eb540b880a1122a04c0dd227d501e189844aa2470c5c891540585160bf41525403899613a2a00c41727c94ffe11d872907094ff612991eca5d7109497553fb8a9e4e3a43ac8750b314fe6113832706a915e62af8578a7ef438c9f945798af2219c9fac4cb105d4fb606b93eca7e7108c9eb53f190724fbe87193d6a7db033401453eb8636089c13f45e18bc214229f4c4d10a1214149f3c67108ed4f9636988caa7c71cb41b993e1a3b61e229efc0df02a1139626584e4a7bb208c3f953db8c0a10fa9eac40b27a94f668718892a7af1b4c44953d58c0a4e329e9c53d0c2d4f460be8358a79f089c1ab53a188060c3c9d053cd8996147a9e5c07300514f2636a88caa70f18e49c353c7877e11329e2c06902254f0e0818208a78310a49dfc7a30895232e4658892a77b456c28f53bb884a0e9c22253b990360b4a9dbc425074e11229dac69b0901218e431851aa767132c9d653b1835211f48ae8208a75f05a40f853ad9126218c28f53ab87ca0ae29d4c4290f4a112a9d3c187087d4e961d9844ca7470c5c9d0c42708954e7e21382f0a73b181495b539b8e5a1e229ccc3bb272f0c7c22653958f4a10a4302840503fa050c2255393863e1e9c8ee481f903e21929c8c85d0fd921d643a88d4a71f13542f8538d81b607f29c5c2b727130a4436153878c8e1b0a86ec425073643729c2c3a708994e0e1d39218a703108c104878926ff06543948382a27b091c1754f7f8c0a44f274cc60503f939ce03c9162904f10941d284488f971f5c3fa47af8f5e1f2c03380651ce51f2e3d78e9900c639da3d7c05900b601747bf44cd8cca4c421b6c1d523d10dae991833b104d0a6e02b811d010d0a660e6930f0ffa0002057c20b08a61f0c3e0916921fa46848ce923508fe0a6c14c836d06d606943e587af099a02ba9bec15903b206fa932c58b24c943d603890f4a6f71a341205379a622048c8d9537780e64bba932c07124ca070a9b7c65b00621f0c3e0916921fa0444111929f07f60a2c9b753758062048c8d9934ca6e70ba408953718116001c000536f8d06016c94f927f0646106416a881b0f954db6307879aa6d701d4948536980960542960c57325814d9e01988c4a6cb450c02d820d006619643d7846b08d213349b1c5fb0a3e20c63de8830a4271a0c3524a0da4260902409c58b09010b360818a0c8597196c018868300ae1f0c3e0916921fa0444111888f253e49fc19183fb05960b344168813054947268e48240a4bb190492e5361893a4b3a9afc8390875087619c821ca67f19e499f535d8f8e0222286c6650a194d6e0a780eea6b318a42ac535790de16529aac04d08e54af625292bca6a7195c9a8c02f269f0734462534d8cb64c429a5c67900a611e29a4c42522454d1e019808aa68b17c40ae856ca687125c8f9527d805a015c93e53418b461294881533f80a611da99ec59f0b3617c2916c7c724594cee2518896a673071c04552ab896e4aaa99bc65926554cd62c28fc6a66719e425b8896a6631994234919d09ae0a5c8f0532f8cd612e444b532d80a24aaa44bc04d112d4cae23584690bf6157c994c4e910ba20c2910c66326211a1e3439220a64f1a1c440532386764c8a992c66508d112b634884aca6371a1c016811726354c8e3318222a6430c941c1531f8446209e4138394a63b1a1c02d811f26370b3c98cc089236a0902256c4ad24094c5e09e810ca62b4a14054531380d204cc0589244a62300dc14e919ca61f00f419c8222a61b018c1b2927ea617168c954530990d620ca981c03f091e4c0c11152f7a5ee226a983c32508560e0a982c40722394c0e8b4889b23e54c0642687b904454bfe0cb800aa5fb100c22292fb87be0af297cd1910cb622ca97bd16904454bd60379252a58f0d9496352f382fa4bc6204884f8c1610fa286c03f08d6088c2b7884e8a0f141c2ec850ca58b43f49229235003e4b12922c68d00ce43f49228240a5df0ba4976c69922a949be44d91430a56465a2c0c58124dd4bae1d28444a5d3186c3ed8886a5cf05648b952e5864a0d52971c8791139159e1968566a5c30a5432852df8b0e11e296ec63f0d854b6e37f8fb4a5b31a3c8d852d78c164ada96ac4db232d4b4e21683f0a5a31fa4867524180c64902967c6590d494b361b08242a59722648f952c98d661c1a963c65904854b161b081bea587195c352526b807249aa960c66108d52ec60ce819b17614afe0cf847ea57b161423b52bb808e19ac23a52b98bc2) (ReplayFast.packedGroup 6 0x1402b80c909be32026b5c65f2622200c3e387ff0fa2048c150937924fa001406484df12c632c470584a726d533c6258865f2622200c3e3897b018600ac0f5916519e24de493e805d00b632bc9b98d8899e30f643b4865f2622200c3e38123054200ac1f582bd19f6017424880871ad637fc0288cf10ee607346f04d6b8ee60f6410d83e706ae35ac19d8b229ad71db46f34cfb8eda388a640ccb126d6382a258c2a101860f641f582bd03d207ac2588c8122ea013c11682750ed232e62ee85ef0a162cfc2718dcf1bfe336419e8b22990301fc13f876f1af91cde2348737011112c64bd825f096212e60f59372896332e409182a100fe030c0158c9d190202b425887c30f9e03242718d6f097233ea258c05700560224258829a99f701fc26b81470aad32e612f82691ad532061ec83eb057a17bc2ee850902963ed426f8a3a983715cc19f8b2092f71bec3788e3f0eda396a4a7c377241d24a60f481c5039a071c6b58cfb06ee06e2258c1cd0396333c67d8051096235bc2488d7091c701640e3921090a707aca44465d822645c2061c1e903d6214c061821322ea19740148e1311c60a8449448e38bba17bc28583eb03ce0f846408e4d11c60bb46ca82c712f6031449748e384be1bd471d40c390a60f641f582bd03d20f840f58c1b233636ec4ae894f05da085401480c311c624a63788c8491c7138ca4340c39b76079c4948c811aee02fc06188e2929f36ec0f481eb290a520c4a78e4d1aee0b1c16480371b2a32e410a810900520454471494fa90a07ac08981e903d633a410a802908b2253aa43c4590de237eaa41d48503d63214164811318ad36ee6dd94831901466e60d885307b20fac15e85ef03d20f842ee81eb0a161164014821505da30dc67494851b76466c6404dbb853a0a846bb4ce999d20b241628d9899d317bc2f285dd0bd6327c1639170986f07ac0894c1b90a60f641f582bd0bde07a41f085dd03d636ec6378dbf1ad230dc151850b08b200a410a82ed1afe521416781131945214e1ec83eb057a17bc0f485dd03d6214c6dd8c6f0cba35a461b850b08b200a410a86451afe306c1108daf0ff61a3403390fd04820b0c0898103194530de6b482a303d207ac4ae84df09c636cc6d584590052085431e8ce908e919766378dbb07b20fac15e85ef03d2079c2ee81eb042645d4014850b1b56116c271865d007236bc4af8937017a23d4a4389cb08d2029c4268c370f92522aa43c48f092236dc13b8c36a46336141628caaa33731ac62b8c69058a0a7ca42485390a60f641f582bd290e07a40f58e13053e0a8463482130052466c37e8c7aa3370a8422d8c7703d607a414f8c6922ea31cc635919b00ce1a344308c2100661244728519b8c92190c1f583e1233539460f58113226a0b0c08a93189c5746d40444e1387b20fac15e81e903d6259c4b580289bef0fe4625c415087125760f481eb12ba257c014496392c6137c26d8c7292c731ec2718dee929f257c0818cab09c6315a430c13b2269214e1ec83eb057a521c0f485e507c207ac6408d9510a600a410986450c9635dc14e894f1bee306c7098c4b12b211f44308963101245a49a693111c76198c72886e10e821d8c3cd4c4b842632041ec83eb057a17bc2ee8c4b12ba1424674c4b909760a0a625c1e7124a084c05f88df014e0a0c25c85291c55306e8b084a9094e0a0a4a7c3d907d60af46ca82131aee320414e81e7124a19142f785dd08c2133428587fb12ba43f426e80bf1c56237c4308e1322c24594053828290c307ac346806710c1214e1ec83eb057a521c6ca8c810d9e07ac22c845b1bee384c01c868d00ce214c6bb829d0cca46744a787fa90a7365422d8e1300ce1a3422c8df7007218ec0f5823910a638ec13b8c4b0246124404487c1129f43f4430d233048248c465c48539b2a116c70980670d1a11646fb803918360fac0f383e1091e1964674948f22d6214c235846924d611fc2fd84d90abe1f6c430851f01ea0b14175892f018a253aa47c0670d1a07ac407927b04821bfc65c82c31c56522609d810899d311646fb845b1c26123c3518d9500ce00e4625828702460d341a7808919d239443e191432581521e2f781e90bba07ac10a802908b2116c2859487190237dc7098039291235dc12e825f189638ec091849d291b01743408659245a0222a44c4591bee00e40f3829d12be24a405f88e391c638ec22c8df70cca00e422d8e1304d6312c248948891c7238c22d8e1308b237dc247811112b6200c05387c71896522e02e8088a90f17742f784590a16521c14f896aa91301749bc548788b2521c150895f09c635bc12f86fb1be5521e634825f0df631f2a42c1e903d6253c4a68028a9070a7c6345481833a080aa3fc0c503e551f612383a9050d4e4629385f7018a07cc9c89470a8f7085c10a82eaa8f317e49d754778ef217e43ed547586a6512aa39c45908ba140aa38c5f7280543de14580fd21ed51be2fc9086a8db1474a35c7bd10e543de17d842121ed51a68a0861aa8cf14d4a32c5f9210e518e8a0861ca8c303ec29a820728bf1fbc30f47d98c3e04b43ec8890a8bb19d4996847728b7038c0ff5459840e515e3f7861aa10f0ffc05e81f29d77421c75d84912139515624d84991d91514e8478eaf093e425aa28c0f50299513e18a814ea89b05f41ad46478cde))) (q (q (ReplayFast.packedGroup 6 0x52248ba83e107d6522417585ef19e20f6447a82b71a8e059469985dd1e1a25d4282947509ba2574a47829d166e02744bd495da92625724bac3e107d60bac786812703d207ac0238c870052192c4ba86e519d1524e14e948f8a2232724bac8e5014e25d2786c1e903d61234a3a8047190e00a432586e519d2253414e8f0ca91333c41ec83eb11ea0adc6a381651a6600142f785dd291230dca46948f0a0a5244249848d1be5524609381e72922028404d8a2b94c628ac0628a38a923049c0f481eb292200a2a47c12703d207ac0238029291e5246a488d29053a029c46f549192b20a74694548f87b20f9c245849327ce35d42c18585053a390c672835d067e254aa46c00507b20fac47a82b725dd30de1f583e1186d522623d86ff18fa4bbc94c4cf187b20fac47a82b7000a17bc2ee84590c7619246785485853a35baa3ac511195545d62888c5691eb351c0f581e922ea17bc2ee850504260594022802926c634cc63181eb03d2084c022802922ea34ec09384dd091a23d405389caa6c7116c6a052ff856e1b1a94cd29918ed4bbe3339132a533143c642465d8bde0fac2f283e10bba17ac0f582ed0cb9491e2878dfaa42302248da868682cb05948cacc411a9545fe0f481e7009e0d340f081889dcb36646c48519193d355621c8c69a2fe434261bc2ed186d3116016803318e531063b68d62987b30f418082fd146d30f6518830714812d7e58a830716bd30c68ca80c8984b0e841ac4c21806200b463448e1809e51d20b2c00507d607a41ec81eb02ca35544708c2122ea0adc72b4c2189164a44610849d092e46b2610cc41091e30f2470c0051aaa1acc0b2848b1a660fac0f483d903d6396c3389175056e23846108c31188a0a7401b934d09261ffc62087d126d6309406184d70d9523861ec83eb03d607a40b28e5b22ea0adc6aa848b1a66127c24b924718f63b947da8e0b04160a749a6936b25321fec401814b1962168c3e388e1015a015c68892ff0535396e72d849d093e37ba72dcc45093230f26aacd551a65381e37a8dfa82cb34cc0f481eb185a5214977917502ca00b40918e072422388c340805d01121f0c3e091432342384c9b186f5028e396a9acc5191955396e6fd865908d2135c9ac8e5aa6c7148c07a86f5183a37ec32c846b08d2157c26c93629aab1bd46aa52119c0e30b4a4283eb07c207ac255921122c21a7c1768113028d47ae65e8ced1a36223c0aa81c71b3206ac1b091548103015c02c80811929388e37a8e169c0f52140f581e925de45d470391ad185a34cc0b28123005a0014711896323d619ec34c8d8900b639440448caf0f8243f444751eb8cb21acc37291d11c3e19fc916802d24fa0224657805b05d23622711c9631c4546b64b18dea9c0f30b4699948525de0594091802d03d607a48ba805d01121f1c44f91ad23e6195c6ff87651c0d46b66168d33290a4bbc0b28123005a52320b2c1eb03d245d469980050d7631cc019919b190a258c8f5816518ee1a0402e91ad1c250596019852312c647ac0b28c76a5df52142918d33185a001435d83eb07b20adc37a92ef18d23214018896318ee1a0402e91eb01121f048d08e1302ca31cc72bc6711cad059602e8c1301121f0c0b2914318ae145499b52ef9a661bd4a428c2d29124bbc02e93751a5152264b18d54a2a345441415487896e13dc2c18470a3d7045489a91eaa90b34cca41c6ff1a8d4dce37f86f51c5d4bbe35185ef0bca17742f592a526ea1bd402d805700b2385c6c48caf1a1a4bbc1bb8288a48f04a40918c7aa42344d42558d3307d60f641f083e705e247ac5218ce90d3e455488180810b420e0c12d83a3056e296417c8a38a3d704740918c56a3371bd46994e5789ee0232726d16f1af938ee71d86990d2a367a71dce570d3a3662709c05d08fd379e1a981909bc31acc8dc4dcf8ce233ea6ddc1e90b4606ea6cac6590cb636ac0298d689afb19fc3524d7784660ada326c1e903d619348f54d6b8ce212dc67dc4f708e933c628286c699730cec1b3898a990f07a40f592469903328c28c8dbe967b2cf46d74c1b9b5e143c6d94b3d9b6614446514a3b8ffa021a002c0051a6525ee09384dd147500160028d4e92c712ac94844df80b2071c04340c3815a0464064400587b20fac15e80c312f6001461684df008e34ec2ee85ef008e142c02180450542138c4b18b3d0dfa338259ec4e30bba17bc28583d907ce13149488b3719ba123c672876906ba1dcc65c4963959e13149488b3712c62c7e6a0848f1a952b3e04d8a3b024e351a4b1c047008a010c3b481e7159e0f642ee83e70bd60d742c48b1f02e22cf226fcc21008e01140218dbb0df631f426f8763191d137e62d8c6918e60f642ee83e70bd6321c1ae85891835001600286fb18fa1db4647416580ba07ac08982e918d61a347284005800a0592258c4e3093a11a20b2c6fb1a9502ee245849f26d6383a002c123054225ec061802b07b20fac15e85ef03ce17741f384b10436082c32f93110ff6200c3e3876919e21424002845300ba4de40438491092a37bc719805106ba338419f8ac9163e02ec0b2800a800b17bc2ee85090cbe4c4440187c70ffe1f443fd820b02460a8403f802b07b20fac15e8d6b0916001404384df02964dac67d44df8056079c51d8a2111c2137c4b180bb00a2002c0b28ce0800b) (ReplayFast.packedGroup 6 0x6843268d751b3228ac6409375166d36668d88d4e9aeb001403f828304a201dc04e80551842353c0d0864d01121f048d087c322d2006c6db8d7518fa32d468a84cd26f2146443e8df30cc638fc72392c91c8519368de8005001a19346cc84971b9f359c24a8e269b33383c24f849d1c1637ac72b8e229acf125c2488d6b1be532066408dae8343001403f807b03420a0a684c4a31b9d1e3e6db849d1b5506861f0800500ea0fac03d82eb00f2015404e807f1a9e0a1c0d08165193a1e3c6df8dab1afe328c6db8c6f093a4c6a3c7c78f1a1232f437a8cb49a13372c3e090fd19f6223c9938e3e99f73644672c6f51b31327625193628f1f353c2459363188a1e3c64e849d1b0a34248bf888f19b2203c3e384de993b1e3c6228c7d1a2a36446b38ce48f1f32d424e8caa834301fc002807b050e01d403c8055001a02743c78c9d034232d424f8cb08343122c03f8d4f19f6127c72d8d1118f636349f3802d015a0b142c281a119c21f0426f4cfb98fa34546c88d67005a339605681a10f8245fc26f8ce4993b01d403c807b00aa327463e8d15196a36446b38cfa993b015403d807900ea1bfc6588d1118f636346e5802d015a0b1464e4dcba4fa318a3c7c3e1000a01d41f5807b05d601e46a78d7f194636dc6378d011b6600b424f931d24fa36fc3e086b30d2e43f490d8dc70dc61e3c6e5536389ee45b29acc3a1077206f297fc051055d4a963a783888f6f1edc93452998d320b7c8d852478d3246c291bc4fb23a946ce89a8133027200128cfc18b06b925ee0f481eb12f545d60f481eb0c92192c0144f0d8a2232d26f3c6950dc9375e1618dd68b0f161c6f34dd7a1fa090267dc02d24fa02b464ec1a10f81321e16281cb06ca0a6c8da823c986f1ff48c84b5f83d207ac10a807b00512c7e332803f23664672318c69300f648da0d0c20d21fa090411e86310342002a2e3c5c70b6a1202567cc8722c102ee24a80ba91e30034089486180e6044a429d1850fff43b421c464d9b6e125c6d742af83d2079c15741658d2e46c204ec0051a66318c08c8123193201a46164005813a0594262800502ca027447a83eb07b20f8442987ff056e08ac11482270d7e084c13b8273190e1934328845b10c2111405081e903d623c44c889b71a6e028c1c9891490c300140b2809d11ea0f641f587ff056e08a4643822b0426193442986bf0ca2116c13982771a660f8422280a1061626da3ffc00502ca027447a8d3303d20f840f587ff042619cc022825d04ee08e4014845b10c2437c05089b7060a256a430c45b11ea07a40f58861014223c2430c3eb07c204ec64c82eb21be028469782c516bd1ffe0028165013a23d469d8d3302ca02744298c6309ae00e4694829d099a1ffc3e880c310c128ce01f8665248e1332430c8611931214e0b28853013a026c2ab485383d207ac429897b8c7618f40144853800a05941f581e907b207ac4bd80290c92214c13b92fe90a707ac0f4897b0052192400288530d8d28ae6bc85191939214e0f581e912f600a422d8c87000a059404e88f51a660fac1ec83e1056e09745158acf1bd628cc1768dfb10a64d62515c3eb07c228ac22d8e0f07d60f841768e3f10a6146465a4acf88b60fac1f08acf05da214c6748977091e388a567cc8714670fac1f08a2b90c20bac8d8497b800a0fac1ec82130c964bfa47ac671008e12ec67d40a1963e34ea04ec16511ea085478680a118f6001404e86b30bde17742828d3307d607a41ec81eb04ce097415b917512f600a431d86c692f73ed46eb83d903ce0f9c021809b19c20d545678339159202fc51940a18bde17740b288f5042a3c342828d3307d607a41ec81e707ce07ac8cf812704d6099c12e82b72532116c01480430136028404f8355145625ec24c8c3719b228845058169146525ee6f98d75053a25ea94cc6ff1be635d470784dd00720a74332919d091a491e89d8468a33f23d404e80050d6617bc2ee8165042a3c34282895d18fa321633386c292bb1bfc699409d9a66257404e8c7d166f1bd4642409d9a66059447a895d04ba2cdc923809d233e33c204ec5ef1a66059447a85dd042a3c34282895d07b20fac12e82b7166e491c002809d2549491e10a81e903d6116c34f80290142458259bce2f0dea389a04ed299248e13744bd809d166e123424c8e0ea48f491c6f552a583d207ac01492318c761924363519f853a143c6bc517598f60a747da4c37a90a31ca4bac7490705257647a826b02c923d64ba8c3712ea25740b288f51a8212a49b548f59a6605946a388f507b20fac15b895d291a17bc2ee850526c6318c69d8d4b09325242678c5ef0bca17742f58c77053a4a924bac95d07b20fac47a82b71a8e0594699800507c20bac678897519d24b644bc8037053a359c9a687ff10061f448b5917524d648c28bac1270ce2011c78688df014e11d426b80c3195e011c64392969acf32d41628d9092f3359c1628c9c92eb34cc67883e107d60bac4ae83d911ea0adc0b281e712ea19144a6892b053a03146b88979252e467a4bacd471a6633c409383e107d60bac4ae816503d207ac9b1897500513c360f481eb08b2011c0144cf187c20fac175895d1a8e05946998c7718d6315c09082c508b607a40f58975190e00a48b080a711c925d62f785dd008e141404d8a450a4a0284521495d9a8e)) (q (ReplayFast.packedGroup 6 0x3c46578297056a015c6b880890ffa044214ccd4f0d66003402487ad0532135c06c877d2286366437f87068f5b012c024800d052e035c3be9169022234a23bec77d03d21f0c4288089011604740e28d410d0211fc2c59135037632440e38c948efb07ac02e805b00ae3624657864d85d2042214cc04b0092013405c81e701de045432687c30112000402e805b00b207146f58cdd1ae2362468686590532253c6e9464d9a9e45a43268cd91ade196c11186c7067e19bc6ff464da28619641058cdd1ae20a649608dd30ed6386a105c65908a2017434080890f82468423f8a2b0ef61df460a820b0f590abe6a781e703d636bc02e82af0c9a02243e187c7228645a444f87b9166e03c46ca91f2966f135c27d85011b66465c6d547b99a9e0a5c15a81111ad119360f381eb0c990abe02e8d4f03ce07ac08a82af005600cc07585011b550abe08a8d4f03ce07ac15780eb246e03a426b85011b660a5c15a8dab232e35a4426865d8f720442157c1150d02305c05c81e7009a012c6ca8dab1ad20abc077829702221fec40191a122d611fc23484cb0a564cda157cd4f09f614dc6d940bb80fa353c05d8115055e36bc6df805d166e00ac32e4b379b7e48dc60d465d8d02305c05c8d4f03ce01340258dab1ad2143c6d984fb01de0a5c08887fb100646848b5847f0a264cda157c1151a9e17bc2f285dd0bd6047409486f522e238bc91b800d226902ee03e80bb0cba388c05c8d4f03ce07ac02e868101121f0c3e0914322d2468423f86f5183a2cdc5158dfb055e1404088829701e128ae32c86ff145611a259bcc1d017201340258dfb1af2196499286ff1457132c995470789f614046f7465d9a9e00ac01980310dea0abe0f381eb1bf60abc6bc40bb817601f46df865d19011936015864c8cbb01cc60d81a5826e44d205dc07d07d60f8417680bb1b5e36fc28c81a51945193601980311b5635a4157c501056a03c20d2cc1b034304dc08740bb8176016c03e80b90dea30740d0800d0056012c0448d79059619720d0c6f5183a016c05c8d4f03ce07ac9b984fb246e03c409b82b5197a35e401882cb011102ee6728d7e80fb001403e80730176068467d8d7e8343001403e80730176353c0d082af0c9a06940168b3718dd06960028055013a02243e090fd253e1b5c00280550d06027404487c121fa49fc8d087c307d60f8403982ed00e203d4006807f1a9e385c68d8c1d08a611fc2c781a5021e05442918d6b26ca37ea326c00500aa02746db8c7d1b2238fc0169210855f0014006864d055e373c70742af892e1c1a05dc1a1000a00346a780bb055e19346b387071c1d0abe03e8d4f0d66001403880730342015404e82af145631dc6c48d0d005a02243e090fd253e486c1618de71c3d28ae04e800500aa068403e807300e2353c35980bb055e00346098a2b0d2a47446474c139a9e1acc07a802d01121f0c3e087c721fa468444f8c1319fa4a7c1618de71a4649cc0478d1f0ed63412609c68108fe114c2918d4f0d661b3c43e858f18264a7c91a82c3034a379c60f93651ad6380a609c6cf1a9e38ec6cf91d11b450abe7078c7d1b223454016868d10fe022472387c11bae379a05dcd4f0d66001403e807100e6068405d8c13055e383c6c88d1510fe379c72342af834201f405d800500aa003404e8c21101e1f1c0448001188a00b401781c5055e316a610c1a100fa02ec6098d4f0d66001403880731bce30846c48d0d2436387a610c00500fa01c40398055013a28ac01680890f82468461086ff1b1a344443f8e369843340443e8dc69827001403980550586304c7078d8918424a7a609c00500aa02746098c7d1b2200b434693189827001402a809d1826308494f86ff1afd30860028055013a203c3e38089005a318a609cc7b1b1a00b4715929e817702ec71384971c1528ae63e8c5f18d6322c24b887e80fb0684515807d1c1e32bc6d78c771a9e1c1c93e87c121fa49ec6c480051842388a383c49f1c16122c24e93631bd501f66a78a2b0ce606840028055001a0274678849700fa304c01680890f821f1c8d0889f18ae328c38386f519791c1e03b8c9519461b3c37f870698af001403b8d4f0a2214643838c211a351c1e02a8d4f0ce6006c43e915918ae08ec71d8d4f1bde38bc71b86b30e0e49cc7194c57847638ec006801d1a9e35ac6fd8e030d661b8439c91b898271a0424b8d4f1826315c6e587c30f82450c8d0847f0a2a144463d8d6b188a4cdc639407d800a00346a7807d188a00b462b85111ad631ea03ec3e107d60bac03f800500fa1a0424b8055013a353c2f785e50bba17ac04487c121fa468423f858b1b4e328c64f8687246a45c41b086b3037a329c6f38cc2994f02243e090fd011e07746534da7892e1a040028055013a02243e091a108fe162c87e87c322860f841f582eb00fe01f40068d4f0a3237cc6df8d7f0d6648d41b08de7037a371c04781dd1b4d37ce24b85111a9e49ec7728d8d0d6635ac3618d8509ae366632c846899e3001402a800d013a353c6db8c7d196a00b46e780890f8243f46788d1500ee36446bac68d110133c665a8005034201fc0ca807d1a9e146471f8c218d321acc8cc4a2b8342001402a809d1a9e0fac1f08c210c9a02243e1916919e228ac12482ea99e3383c6d78cf1022235c2515c00500fe0a0c12880551a9e) (q (ReplayFast.packedGroup 6 0x1df6331877c99cb149ca3844df805e137a670c40927a133761fe93ae99b300b49b84cd5880e4f3a10ec03b0439333e02692288ef7018491947058ef61c12661c1c9241131ce1ff8c72997b10749cd4cb5807e4c92658c06726f532be03c8dba995700f4960436d80d60db2653c40b2719328e30493a6993f01449554c9580a24af2648c0792681323e22d920090fb019443e41fb880a07ea27ec67309f91ff633a87fc9917130495d4c8180f6440a63ec05323dd31ee9f9882921a131de2fb93d298e717fca3f4c6f8a664f92612c325030e3092635c24723d9318e307842d0f35317e238860b28b9316e2fe90868f1343ac871820506d21e224aec5ff12b9315e06d941c988b221430d4c4181ba4932610c19b2199307e3a18382983b14cc30f444f889e081260dc3df07a60c6c15c412f840e1f2c0974c19833a08123eac3090fa9305e3bc861d0f16221436790eb22fa03d41034c158c3620a43c44c13885644f25afc4170daa0c0446545d3899617ec2e94b3d85da0bc405893ca966f101c9d58356959f15040964a2b825a1f4c507d0eb040d282630581fc92f3156c77f495d817e07ca4a7c3cf082210d41b182d089fb012c15a823889e313c427e85f0925319bc6f048c58abe51b42cb488f8062196c462488180b64a7a286d14322d214323fec05125bd121626084848fbb00fc332846a8f7301ac0ac81d5037d1eb6359878f8d2e1b823bec33f0445197633894868bdf09b41ac437786ca090a157c4f70d850a66332829883c7199401f877c80fb17bc03e806f09660abc567409d81be1b0a04ac0a903c60a0203ec07d185a0ddc04a8d411a8e14448d98c98812b0ddc8ca865d012a1bfc705409580d2326404a919506ee19741f0806d07d601a4175806b00aa0abc6a781e703d61ee43d68093013a048442580e901d61e3c6f7829709ae3ed432c82988f73114c6a7848f092637bc6c68d110ce246a4425820d24f6161463d8809255a33823d6c0930206290a32ec06916790dde15780951882353c1f583e111ea19741bb800500da01a417587b90f5a34ca3dcc06919311eb603680a11a5e0b140498a42812b31042f784bf098a0abc04a8e0f1c4e1eb428891b319691eb60348f0c855f00340208004812b0abc04a87ac8f1f079c0f587b8812b02543c780048f5b353c0f381eb0f5a1ee615a80e8855f0abc3d6c09900090abe245878f055e079c0f580eb09ae03a414b87ad0cb20a6496d47ad8dfe37ba14cc03f05310abe6b48dab007e0aba3c7c13329062cf23bed2c1067e4c02383c68d00ce43f48e4465d828248da2f7c07d1859177601f866523390dde08a9237013901f6620807c859700748e342af9a9e079c0f580eb01d2135c14b82b51ad2199414cc46922764672105c665261d06960d28a0f02d628920d2c17102da282205dc77304fd02063fd87dd035501f603f8d4f00fa0204245884b0f1e352c24b849f093a396c3838deb0176003402591508177116c6a781e703d62d7c91b80f11b0a04dc14b82b50d0632ac6b78881006243fc08840819a9601f403f8d4f03ce07ac05d845b12ba02040158033006200bc5af8707041603c41bb82b51f6902064ae80bb00fa353c0408299055e069414c845b08f62d7c02691ad1bdd0abe03e80bb0102116c1578b5f009a381c6d542af80fa02ec4ae80810532353c15783771c5e1bd46d942af9b563614157805b1b5632ac08e82cb01110dde338933a859736ac67483768533353c38380b903ce07ac006805500f601d407891d50bba0ad408a8d091ade022460c8d85059632aa040c95d017601f46a783eb03ce0f840f580810532003402a807505d6177427d8165246e03c408a8297056a022458f8d6912f20dda2eecdb30bde363214cc08112ba02ec03e8d4f053206960d28d8d00b617720d2c3eb07c205940d282ea8bbb1a0c2ee45ef99620474715888e8bbb353c1f583e102ca394417542998102257405d845b00fa01fc14c8d7f1b66016c2ee804b050517766a784fb03d2079c0f59237005203c408a8213052e2c7c6b44299855e33a414c805706ee12e608e808886ef1f0487e929f19f50abe07a82998dea0aba040c95d017601f40408d33053201ec08e85dc853301ec25c89631b660474658408180fa02ec22d8b5f0096012403d895d1a9e020466a8ccf19c21bd427d8ced0972324402b8b1f052e1b22040c0bb08b62d7c03e804b0cb201ec4ae807f1a9e079c2f787c30f82450c8b490fd0fba1eb423580810972258c7da8111052e4d6a040c07b08b62d7c02586590532012403f83eb03ce0f8432e82f122920a241d48377010235a46d98223095605c453c40818d3e020403d86f51c5e47ac255858b2205197607a82af0dea06946d945ef8d3e01ec0448057010212e42eed19b055d020602b808119610abe2f785e50bba17ac8b881a51c5d0a66494816d0445082e6b78cd90ce60ad411c834d050d02ee03e8d4f01760abc105802b006600c401782990a0234ea14cc1e703d603c415a8d6f199e19c42c284788417353c0f381eb05321bfc105811501d648dc07487ad052e0ad4426865d1f69082e37f82991a9e1df402e80890f86450c10587ad89ae3664383420b80ba02243e191692286353c05c81e703d603c414b82b50222082c7da8d6b1add1df66a781e703d6382c27d9237026e) (ReplayFast.packedGroup 6 0x2d62904c32506fd48060cf8f76a3df3f0477c82cf1fb947ae1f282b6a3ab010405451d18f4611228e7c423197a06a490151c7883e35c28d6c0f91df50d1e1a383f0a3330c943a18380a2eb10a42244b59851a0bac89780f50d9e2d641034aeb846a2cda16bc2d717c60c6486e82d717c62f0c20d8aeb182235c45be9135884e0c6486f5105a1ca508a575c2d717c60c6492a4a7b85120a04494c06d25d90b5e1db843314f62df420989ff13f60264561892903ce101c16b839117860c9466a91030e3e2bac2168dff982235c636a8da316b34394a104aeba2161944688824f07010b5e219830b087a20e440b8a7b16fa104c11389ff13f60264561892903ce101c575832519aa440c1aa871f030a05e45ac807f010a2fc435682850476093412791cf0052194406884d30f0602dc1f880f5085a0b5c699c6d518212d66113840715d60c941aa816308660c2c21e883d0fc602640e98ac295d710cc185843d107243ac53d8b7d082602645754a7b88660c2c04c8ac31252079c1868fd313fe27ec1c8874d178528ae2178a2a830f18240c34929861624a23a6c325220644343c0874c925324a458683f921b124a6494838b22ea10f2494cc1112521dfc2178a7b064a443469985e50e861ecc16f838094f7026420a8dfb14f524a604c892907160e8421e8b591ae124a6203809918221dfc1138dff064a1d0c216910319aa0d541c183810e4a1c7c0ac8077031606ec00a861112521e7a6ffc415013229ec6b8c83921d62bae5618b7d1ae22f0a53dc43d08760fe453d839115d5374e193835698b71d3c3cf4979821e229607d8f0a825b1b9c8154099825a02645a5830507ee105c6ff4099861602623a6c325221a10ac3c18d2281330ee43a6817d0812372c60089ff13f604b420b8785022a1ea42a0822706aa0f9419388a516fa0c3482b91150aba034407086ad013200a2452cdcb1802150436a91ad0fa6229438086bb057e02e48e8483f878e10d20c1c72503060d6a3a6cb0d07f204b418590d8825b20fc1dc9199022a3044217812d064a1d343a18b0d070606c420a8d6f01f61fc462d910d226a3262096c11512f204b429b8b4b25e6300436485590d7a404a096c83f12f205f42048dcb18020a345e18411061615046b780fb0fea1f5c09680b9061a44524bccbc308222c344bc8c5b0fe235ba62dcb4b0fd2316c670c5c3181125e658683f91786104441f8c11085e0ee48cc81151c8e14dc1858d6f01f61fc409787e900fe471c0f285cb0b72070c038897894571b7c36e8dd2907f0ee441f832518222df4216874305fe104c1c0823b01f238ec3fa90eb103620e416883c7087520fe6708b5918222df417f883f16960fdc21d840902fa28ac41d8815280a4bcc35e8c00945702e406081ff0c16300241fcb7d05fe05f42048b590772372c7728c0101f247bc41f86c30d6628ac05c81ff0baa1e741ee91d4907f05f42048dcb18022df417f80f90a822f0c5ac83b9220a02e441f812ca20b10248f59104a3df0ee43b28227289947ae1f291d5844e0d528e8c0f902594726391822f06b533865ac8b7d05fe2c341fc843b107243ac67051c782c6060c0f885fd1811338671d8b7c8e9b0c940f38409085605f41cf835519c219dc60889ff0e9a46f61238380a36f14dc6b791b381f6395a515c541145520fe3e987d721d6205c41f8201087a10ec1b283c705a146b68758da29c5f38bc4ae519b8a6e04b28ccc77f182135f6728843a91af35f446b5197a4061e1a8cad0eb21c61e1c9bf8204a31f08646f7515fa842457c1034d339a6a34ca8bfcd631aca44328bec5371fad45d641c9159a1d636ea8a8c743032a0e0a89ec0b90d764c122f0c5d50bc134ce699910ca23317cc883510b8f060a441f85103880e08d439183569b97039c6e54f0d88fa4012772c2350e460d6a72dd0eb1c75395e88c87f49ca343b41024e4783d20c9c8854e439eda3dbc2878f749c7f0614a2d4e3b81f2107c1034e3782f206140144e3387ca0bb2717d117087538ae011810a9c4f20e4711d0eb2309387e31a924a9c37012493049298d320854494865105220fc415f804922e9385e1f283d707d6371a04cc24901320a12707c1a9157d382e1f283d706ad2ef6550819d17791c4619487109c0f094c8f447b78f6e32aa2efc3290e3e177a701c741247d37fe21d8dfb907237ce8758d6e9bdf0c9c0144deb86163f8a6ebc7230ee9374e203910b22420ca43284dcfa30a107ca0c4dcb8c1607fa3a6c42f0efe1d343a58dc69b6f10fc6db81fc9b8f448497083f09b7f0bfc1828b1696b3104c5ac4dbb882a35ba6dbc04901d936ce07d8efe9b5f463c76a8fd702363be25acc41116b136ae1658651004604326d3c32907e1368e07c82069a3f347c1ae4d9f821e03ec77c4d958ffe461a6c8d0ed0869363602684789b13007c0df434386860fc20c3c18703fd36161a682ba9aff1b7c3284d7d908610e26bcc0fb21e135c607c819b040135be07d82069ad3210c21d4d678ff2174a651c409194534be0d482049a47194468882550701347e1f282be9a370d1c15f4d15882a10ea688c73d0e8e1942686c409087d341611382889a03106c9d84cfd88424f223c5c7790f15321e02d8c8699f70ffc9c84cf18cca4c0a676c05b236d1b3600786cc984b1c946124c5f8cea317a674c6571af9))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc17981c1025e1e6416f82e3178603ec16d83c10b9604542ad85371e210b6e0de8e0f1dd904bea4881c126f652f421782f30e721cfc5e18f170ebe03ec2e5809926f60454240855b0a6e429485d8f2105b6106c19883f321e204bc24b8bc89e2f06f47078f789e233c7c78b83671e2152f6a488115064237ac08a810f059703eca5e41c1a6f61d0c1d594bf288a45ec6f59189038210b416f9199280e057c10c83d5065a0b2c0ec843e85971b7c36e81bb087e007400682cb031e1aac38e8774a97f04549bd917b245e52446f5832101f6435429b85591e4152f608a94bba1aa5272a48cdeb26f6101421494909c1f066c707544da89a2e8a8e4c3b72391415e37c9056a97303840bd81f6a96f003c006810aa87314dc77f4331885e1dfc17194390bca0fc43d88330a96b00840855289817a4a22387c70f066152ce211854101f652ca0fcc60b02f607e29e5c1ad279552ce36993b2a79306a49e44dcb8816372a993c41d264d368e2108da28e4310ac39054b18e9206eaa57c425088d52b61ea81fc83f3038c0fc54aba1c617ba8d2c69b23492f1620d8423178952a614583fb0f55529e007801f031d529637386a0a93316dc2ae4f0f8856091c2118c6b1e1e0e02a48c3bd0891521660086bd169545f61fc8d789cb715648be4deb822a37aca4c8e5b26f602648e98bc311762e8c20d94a5071a5212a46c229291937aea4c8e5b061a52446f58be2a94b0fd41fc8ae0a66f008400d9336a3a70c34217828d048e304ca3a87430756501c1c2821900e238ac8e954a3a1da4e9a8e9c30d085e0a341238c130756501c1c283d5065a01c46bf91d3045708ac15b54a186160c0c5b3549f899e379aa4ec5370ab23bfaa4dc02100360422a4ccb0d292202645d18b7d17c60ff4a4bc0f921e152563a1879ea9271e8c9db5491a6f6396ca47c40306324f02a46c0e5056d52261858434a90f43ac9d854859bf610e2a41c4231b2951fe1968380a8f70c34123842b16b151d61868247085644ba46bc41711ad476e20e91db06e951c62ad901aa8db1bec8105257a4ae09fa197c781065e0fc2a2ec6450c961b82a2dd0eb21c6457a567c303159d4c0618193009c5f0fe4717544d871a2f0aa1fc213042a0a02a18c4cb0a56147a5bfc6d30dae2dfa371c6350dc550663f687d72335501e1d58380a80b05c476853fd81f652029f2c427280d316e2168c5a888f0e8c22353e3817a46da98ec423236d4b0634886509cb72d2c96083091cb62f8c944c415236d396e5a5830925824f8c98e92c11696396c9448b7ca7c730445a583091cb62df49e9931da63a2f0a72dc3091cb54f763568286a513091c18983a325114f4e215824706260e8c9e987f711aa1e1ca1087290d9e50fa9e9c3a30626108c2c4820501ea06549e7d3cf18254f4621687430f461e6a944c4250f461d0c94453cf87ca31aa6ffcdff0fd54f2e1958c6aa79310749f153b1884635ba9d7c25305d50b6616c82c08e4343ac871917507ca457a38ec7210e3a35fa9d5c3fd0bfa05c40f853a7882210e28afc42322bd34be20d8d2ea7371fa40f8471b8042004c075404b809601241aa4717823e3a02316c71b0c5a1c5a2f7c41727ad0d762f7835c9aff1b746bf5391801a062a9c6c359009e0d5a9bfc2f105da01cc8e9531b802e00340764d9f804600540744789883a1e243f34975884608122c4c423040d0b5e303850b0bce162204cd37f17c6105416b8b4b060a0fdc04c838b1bf610d204ccd9f263610ac192937f17c60264561841505ae2d2c1828975107245424bacbe3082a43ac60c820512ea303298dd37f17c60264561841505ae2d2c18283f717860e4498d537f875e367c21384010866112445d937ba1f630424bac19512e94c6e21a931b10714dce0de8f68a6e30b7c8bd536586160c24598535b8d9e03d417753418cde1b1211bc185046e0d6a46bc8d711254cee10b821505d90dc69ee8370a1cf508421190e6a66f042ca3d532b8ce61b12993c72d0f194c9619287230e3e348a424c78310914c7607d85371cae4c1298dd0eb26094c3e31f86c4a60b106c6b74da78f02369a2b2c6070ac9367e1db8d9e9c7f182c2048e3e839f0da40e7515187ee10ea168d0eb102e0804168819504760dfa6dfc325085a45426cfc11505ae36fc1908b7d0606367a981c7f31bff1f8c0e84dbf9bfe1e8c6df4dffa32a107c6ff5195a1f62dfa8bac423232936fe16b91751b7e045419081151b3d4b861aa867706b14b6e03c81be87a30f446d14dbf9b7e4b845b352c98516373a8bad2db081245d416b92c916fa43dc6085301883e50c2964d2c9162d0f463fb83d08f971f2c09552ed8086062a970c2ff05f62cc272dc0f91cb5474621491d0a5bf1ea47f141318a8e04c26e7c6d71b9d283e20f8a0ea33703ec8cd52db85ae2df418180f92582396e72d87d323354b268e38b4ca5832d2c05e8b0ca57b445c21c52ab8aba406a8f1c5fd2555475e8f1800d23ad4aee20d812ea55b17f41fc92ab82d607c294fc5591fad49860d893fca497190c32486e0a47f0054013818aa46f1a64371519788460c941c092091e1f1ca40ca91969ddf02fc0f7473ba1aa2f42388cf0f06d23bba2b4c5690e761c7c38852338ab636ca227c55f089d48a607a90e8a407108c9019420a4233f441b38ff49d63123c7584b598846) (ReplayFast.packedGroup 6 0x499612e8d309b03097413782732aaa3294aa4889b2286360433d86832abe552a6c0c25d04de09ccaaa8ca521fa1e043bf955b1b0249ec120927f05860d8466292652abb1a6c2d38750a4cb468487e868724fe0d8412082c30f021dfc93287510d2a355a932c7830efe162c23f955c998b0d841398d392aaa43f48d0808f198a4c2c710926523813606aad825d04de09ccaaa8ca523420f8c1f4930b1b1611fc2c58d812aca558e1c09562aacb1e0c3bf9130aac7076c0de55618b4639caaafc3e907c6097413983870702116c3c18781042655443288d870cee36746558cd30b461ee2aaed5531c31556e12e930b1a8a019c69855599b1e019c7064d818dea366a681c6970dd5329687e8d811b5249046818ca51b920d9c91a8db1261712cc9854ca5a1fa36a49208d0321fa1dfc1c385a503b636c4658923505860d849128dc30a32143c6528db502764b12aaac26f04ba09dc44c95551b72360434192c31b8a1a9432c921d1b59555e3798db10d2e370aaaac89904ba09dcaa48d4caaa71a5437555518f061e0410984590cf21942aa6c2c30dd5552602287830f02084caa4845b2a9a19e432886970df61bd437f8e4f1a1238c2aa6c45b0f061e04109954d0ca219ec34b92cf2a9f1bd46fe554d8ce619dcaa686830df6365aaa6c6fb2586394aaa4d5492a964b0caa68e1d0eca3892aa6d2c32a6638043b28e08aa971a043418d8aaa9301143c187810426116433c86510cf61bec96184bf243a11d472984f70dfe38d2aa3c6f51c31551637f8e30aa87377447a8dd8aa8338446fa8491189154fe32c86571c0154f699f854b269554ee346877b21fe1772a9cc29f233954de7b385f0aa6b1af453555338cb2123c8f95531880a07da3dbc33d0f6d37fe0b58dff23c554be36a878aaa5b10548c152c982064b22515c77f145554ae07d853523a554a641b88c8aa4f450446455258336461c1c79302844b00ec3318224901704542ab47d18ef6030c3e8880a904b209491a5277805a49daa91c0310111548602d8088a45f04e491751c18d1a4702a8fc03f0449181e303850aaa3b32041bf551b827e141a531c5430a92298aa8cc14508994e4600c939088931004a798448aa2f066c20d90eeaa2b0c1c8a848a78632100c97547018e02229c44555139e362102a88c691090120a6414861ea77b040c9de48358ef20a2c41a94229b9f040c6e7550f87fa07c28ccc3a123313bbe2ff8eee8d9b079c3664209883608229e5c3a9279530962048c248efb00ec3be547987fa51e2a86c3eb00fa1aec1ec82bca67700c47da40af80ce02ba403c067100d305e2118c16a58b01c49625331807e4cc259ed33b16791f8603387e0a57b0fe495e432f83d20cba334c66915d54f669ec861aaa17168ca7b550986ae4cb41aa55078bf22512a82c3ff03e5540e1e98382aa03172c2dc848683070ee40c154ff802e003407852bda57a07caa7ec58306b144ee07c913aa9f7105460c54f980ee47a2a7bc079090d532e00b800d01d152fea5f861c9ccb1a7c3284d8d8a02363238bc717299639940948efe9a3f347c23954f58c6a121a9ecd3d9110953ce1ee83d306ad53c60ae818aa9c7084ca7154ef882e1e2a8e5c401239553b62fc8a2ea9d717e457e41878812061aa74d33f0556141aa73ce37087d53961fc81f2a9c7085c15c54e18d7601f2a6fc6690cda0d5a0c2c18508e553763358476a7c317d45ed4375883a4f841ba54dba1da454257fc5f90bee17d457f4d1f80a6347aa6cc5f70bea277aa6bc76506b506162048185009a07daa6ac409231e0d641ab82131c6d534e30585029db7084c76d54d18f7e080aa67d4cf11ca0be446f54cf860a0bfc4a640d981b200a2a66c325085a0dfaa2bd4570405532e38b811d02423a22a64c5f90bee2c0aa63c5f714d553162fc85f5160d530e5d68d2f17bd3b6e10a827e9d9f19c42384d8d8ce236323a5c42d0e9651fa731c3f907ee2b4a08dcecf0236398c76d54c1835243ba731c1171d11046e08d811f1cc552fe3f782049d9f3bfc76781251cc91c5e77c87171fad43bea2b820486931054877434386920d0a969c77f064a4b4a68fc407009a014468f4127824e3b6c0918e88824f049c0948e62a97b19042b654a180e201cc904549187ee259aa27c5f717a54ffe8759186a6f710240f38defa24237bc1f8536580de053a98ac2c9058a3f2a504c0dd1411474e20a915f8c3a1fbc103513b883e516288bc5f70bea2fe278fc41528b13c6e41b861e9b13005c6c44f17a1c643ac14683110856457a788c609194d383e00c800d032108260d482089bd731cc88b9150902f028ca2742d3a1d6438c40b82050f1a0b4c0ca93fe919f0f4c3cd4819883e30621b8c42303360dc48c3473b8daa0c8c20e877905fa52a414588cf0fe220643c6820506de0b4a387c3f51af1111e0d8825307090b2e333866f0ee904be04c937b025e5244a50842f1bd64d9422382cb0f361e6430886cf06162eac07d8bdd083606a410487f50f7a50c439d42cb8efe528421781e726ca102c14683f1022a1c3c3d882ca888f04bc17b8deb26f6045421684472942474c9b24447880a111a6d5c17f03fd2ef67078bbc841744ec1054bc9a93636aa39cc06926290b061d582470582304a097c12f1fc50cc6339823885b710149e041c188fa3c6a097d37b297a)) (q (ReplayFast.packedGroup 6 0x204c4464483801a013c6738483240d2ba61388d93239a203c3e381cb10fe31f419988a890ff09c46c9805b05560c3418d8c7f005a021c08b810f196d00ae139802b0dda1d4c6a947af9b1e361c6c58c9d1b2d00ae00182730e8a0fa41f1837f0cfe1d4c0158d9719fe366c32a887f0d4a22648d0887d0f5d21fe24b87af8f1e362a015c7530cfe016c04790fd113200ac68e8d19244e125c3c78d0e8ea71e0c3d7402b80b6023c87e8899101e1f1c33f81cb11520ccc3a988ab011633649138653005608e415682ab19051d4e0e588a90666016c047880f0f8e1d1c24584970ea61e3c6fe933f2ab2160c6778cc31ca91e3e3c1877f0f1d1d4e39485e30bd216a46f6933f0ade16142c18cc88e8b09c40228c49186a30ac34187450fc2313c34b8c4310fe164c3a947e18f061bb462687af855a4caa3a2d21b21fa226402287830f021dfc1099551187e54cc621845b0ca219cc62686ed0dc2313a001c27304e20fa41f1837f008a1e043bf80030e8a0e5462947458f021dfc3a28da1072b1a6c1ca474580b61d1433d869b1c92349492081cb101e43f43e388990e8e38143f0848b267e16142c18ae88e8f12749a3474580b6116c3c187810efe084caa886510ca61d143a3839506ee34923a3c7810efe1d1a3a2c7810efe1d143a3c3951c911d163c0877f093a38141cac5a10ea1000e139827107d20f8c1bf80450f021dfc1ca955100061d1c3a295410ea2552c2c587af092e12746f647af808a1d4c62140038f5e2d7c0018c49186a4b1c61f400396be000c5ab4b5f8f021dfc68b8d251a1e342caa587510b1611fc911953280070d940e5800310f6490470840038f021dfc406880f0fbe1f1c001808b0b1600cc3a88e0496af364c67f8d8b1b0e072c552c65926cd0e5602287af04e609c433d83951b2630d467f8d8b1b42125c34a8d9b154a1f1c44f92c30eae3672552c1cb092e33640458c6d0066361c28793331b1d0e5633d80450f5e09cc13883950d2a39246298d251c42125c92081cb101e43f43e388990fc3336404592c3191a00bc72f82ab11c233d21cac67b008a1ebc139827107d20f8c1bf86a1072a0d946878d1d0fc2226487e86d719611d4e2458045189230ac2479207187e30a41cbc585267d0e5633d927f21fa226440682570c6a09c402287830ea61f841cb82c3061a1b141ca8b571892313c3768c4c872b19ec02283951892489c62643958c6a19ec0e588c7154a0e523a9c67b008a384470c8b5f258638943a98e1c96bf310c8d5849d1c1a37b40298d6b0dda38521cbc67b24fe43f444c880d04ae09c402283970fc12d5e02281cb092e0e54aa0833318f92a96199802b04711f866158d17092e4b0c69387531a410e5e3bf87e1072e2d74369875b1cb90e5e245877f072e1b5c62781cb0b962a921cbc6db189e39040e58ced244e0e5c29b8b5e8fc32d5c3f08c4f1c82125c5d947e18efe1b543f08bb496af2d5c3f0c75b1c96125c62a4273808a0a1c353821307d20f8c1bf8045050e19b43af87830f02178c2f495510ca2116c2d487690eda1ab413987450e8e38943f084911a163744700859311191f8661d8c2b06ce164c4d4474798a638842488e048e8b30d46c584911b0d0e1e6c18d071baa21fc6f242738bc617a422d85a907d20f8c1bf877f134e273c4ed872d1bca36841b28d24808b09741378273192e32943a38045070e3314aa883e907c60dfc3ad87450fc23732662d30b091e49923f0c7810efe1d443ad8695198901163a38ca5192e122c139826f04ba0f6c1f1877f2a920114aa187e11c4a2e0e31484450f511f862478d3e808b178c2f485a9008a0f6c1f48679267e11d490e856f0b0a0d6411c8dcb0fc237946d08d2515d333d46618e5e8fc30f6c1f483592a960f8c1bf8cc91b06341c6ea8cd71bc60dbc2c981550fc22e0c0b48ae89993332467f8d8b19a636741b48593067a2e0a664c3672aaa34846648d0f0cae0cf438188b524695556aaa85931c3a330c66f555586ce2efaaa4cca504de5524aaa55598cf23252aaacd490dfe34d2aa4c06f194a09bc4b18d350dea355a3a3cc97091655843a34d818dea38c23a3c26f04ba09cc64b8ca5091601143a39549267e482c2d285851b01552669f848f1a891d1e1f183e90e8e558aaa1d543092612646f655439c1a123c6f84d81aa96122c02283ed07b60fa433c933f08ea48742b783590472037c15e86bb11ea55242498e391b02550caac8d8f19c638d41b3870324fe0cf445a55499b621bfc70647478e8e4c2e3ad8e248e8f122c24784930e8e5544932c75b1c111d1e3a386950c6a01141f683db07d21ee43ad875706b208e46628dad1b6a23d444b82bc9b03195432b953f1c6a23d47294cc58dea3972652c2771a99325e13b8c97194a36047084ca5992e09dcaaa90fd04e6376c12e8d9304de36e46528d1723421dfc033868d196248d48e086870ef60b0c1b08cc50b1648947204d8184ee09741378273192e36e4aaa90fd1bb6364c652930b1a2d32963c1877f00c64c341b286870cf608f4aa68e40992f55548d090fd04e609bc12e83e307d232946c0837f24ca49ec34195491a0e325caad8d2506ce48d411f8d0f058e12cc9b58d1caab71dfc1c38d0f00ce32c48e086870586162c9128d1caa931a0c3c1877f00c64c3490d82410d0e377c6f282c32aa5) (ReplayFast.packedGroup 6 0x2ac3b68e2481570f8c1f480ab09221d7c1c0820d0d5a269c1b3876d1b4908366d08dc907da0f8c356838705da3964163897682af48ac8e040ab8eda3822047c003008a31243b68c5480571e0c3c0845b2581000e1398003008a1a8c143808f005630d461f80ab1886168c03c80450d52453a055c0452a66196424780671156314c2288683041a06543bb877f1136226444f914321fa4684120927f08fe0b0c1b083630b16489462785190a26143c36c8c27188e2254038923d027a49142b08c23015600e43da846b08d217ec2e9883302ae32ac382402b811e09cc00181950eee00ac340805d092e34fc01986592a66226c44c914321fa468491d846908fe17ec2af84cb10661eec2cc91cd1a6100ae04780450d460a1c1398003042600ac6c38ded00b6090c8e690fd11320d7424f91671be10d7634192270ea637e2121cded0f021dfc702835d0b4e1a6c93686530ea2122c966402b84e6000c32c849d00561184121914311361a94909954b09123682121c00304e600ac230849d0cb248ec2b782430f8e227c35292130c5e367425887b719a5090e00182730056118424e867b072a090c6ce8cab19a5090e24e86590f021dfc02d82430e8e0d840e6955d19bd19ee32c849d247615bc0018273005611840ac84b100b6090c3a38361038a35142d192da8963056402787830bda0fbc2f185db0426362c6d0845b24da46942e5822f031d118624e865907c60fa4394867f07021a9444d8899228643f48e68d8b1b3a01e46558cd30b464df2015c49d0cb200cc3c187810cee118433f86a51136226444f914321fa1f1c91d8469239a15bc26b8727045a089c1a986cb19a6365c0e6802b011600046368057022a478465044618cee127432c87830bda1e041f785e30bb6084c230845b0ca2469433d86a51136227c8a187c724760e542b783530e4d11863ab8e20872b368467a805b039a1d1a1aec7830bda0fbc2f185db1c0a37b422d91a4811f0e540478497008a1a8c143827306ba11842588d9d0eca3692258d5510d2a368433d877f0cae4b0c381889b115e12c499f84b71b1e144465082e30dcd12c62b785850e320cf4669446188f6554435186a11b361d5c6ce86570a1e363c25b9333267e31b42c2802d269e334a1aec08f072a554402286a3050e09cc00184610d2a16943ab95510cf60f6c1f484b106ba31f415682ab06361ebc3f08807038a1d12403c4970dae231a3f0c02d005e31723d7ce5526a633ba3a2c4970a321d149618899113e4b143e38c9318b2073466c47458dda394a258c4972aa219ec0ac81d90b0a4cfc25b84b11c6238d428c8657196601c440344b1892e12c444c92c30a1e3952258d0fd246a14441b0850f037e01c46604461872a023c24b805d08f6554433d80450d460a1c139877f0d4211843a28e5f09624b0a3a2c7651cc1118624b805d0efe22ac32a86570ea61b9c729830d18fa23841998ceb039a22a2047c395008a1a8c1438273186a023c3b28c54811f019caa8804518a2195c3a2933f0ade1614614833d08c2314c047870311691d16033848b096e22ac6238c530a1e1a5462744618d2a11822c3c0530b0d0e56aa880450d460a1c1ca8c430d531a5c230c7e1189d0e5613980450d460a1caa88753072a362c70a805b0caa1bb470c86951c4222ac245933f0b0a160c66f88831c390e56aa8867908b21e0c2f683ef0bc6176c10991a50d2e0e5472c86ed20490e56aa88697072a393c6cd865500b622ac245933f2ab2160c67788831ca90e5623086ed0de61ebc71684a3267e55642c18ceb1106394a139c04504e63744aa886a91baa1a4434b8287072a376a354c2731ba2554435486a71bb51aa61398dd12aa2011461d8d8300b61a8c24b86a9050d1abe016812501111aa633d877f0ea637743768ddf244e12c644c90fd141909ce0228273050e376c1ca877f0ea6377437c8de91bb218a43d483130dcd09ce0228c3b04e637542488d8307da0f8c3bf821304e219b46d484b10d521a3c1768ddf058e1a2e3698b72896336a46c1878307da1e041f1877f0ca20e1c1768ddf058e1b4c4c343878efe492a139c7830f02084c22d82731bb619b496042739b06084c00180451876016c1398de508b61a8c14383870d2e0e566ef86ed0ea637721c3c6590d16011461d845100b608343c187810efe084c32886730cee37746f193610e06226c44c889521fa1abc120954d1bbd09ce22d87830bda1e041f785e30bb61dfc93685a70d36469424587510ca61aac1b082431bb5000e022878107c61dfc1f4837f04e609c40018c3b1b06376c6838683070e379425887451ba24b3c3c783951ba91e3e341805b1132227c87e91a10f8e48d423f819f0e8d1d16aa886951bbe178c10984590bb61e0c2f683ef0cf246946ea805304e2376c2878dd90dda35ac6ee44b1893a125c6e88dd50d3655421c3c045000630ec6c1805b1a0e09cc1388ddb07b60fa490d880f21fa1f1c44c83870962122c24e84971ba23754aac8c7d29fa4cfa258cce91bc6238466b802f2671120e24e86a4870f09cc13880031bb6011461d82ad1bba0e1c24b84831ba90e1e394838709071e3c3768dde805700b432a84b0800709cc138804500061d140158d931a2e016c34591cd0396203c3e38ae91bea00cc045848b2a8222a4199848310fe512c11c8e450c6a))) (q (q (ReplayFast.packedGroup 6 0x25de06e8186922f157c6b394fa918f0c7c9d248b58c1603740ff489588022252455c60b286922a6192842d183d22962488e8a912b0c941cd83588db3116c80786d9091e4082446c9df02d6245a441c88710b2139243fc0f5040521c66b28d632225215e2a4861c9067192431d845d08b2140c28282b10d89204e2169198900f065486647e183ce181434a47b99c7a393c37a8dbc8f6f04543d6c01d0046042c45247778a323c9a1d8c3b123951d4e32f95388e8f0a7c2ee4745803a38aa38cc7550f311c164f7846313c91bae20d94be8dc7180ca39469d88b61b8c375869d1a82123433d46eb88b6351424786d91a991a76313869d0cf51b8e22c8d3f200634ec31346d988b61b643b6900e8db31b64248876d1d2a1d7c3b48773206240bc7fa827704d63efc7e89211007e48d487f93228db311643b690028d531a743b686a188b611643508ff709263fea350c48d0932401a34ec45b08b2400c246900e84231274758420f841e08443d5467b8cf6351c6a4862720351a6e18d82270575189e313862322251a563bf860f222519ee3148d630c5218843128d65222519de2b9846c88c3127432c8460841700f4332820b08d918be02b811f093e02222e9d0fd23424afc93f45a78a223c222ccc6b30dc61b0a2bcc58b022a4b122b8c4a92551144e3788db8858f0b1c44044b18246016c98c40458f061a3c0224489913e49bc9ae448386c2162c3dc44619136226444f914323421f1c34080332476093c70984690abe132c2fd8870872b017401781cd01150e1e08a85c509ae15621b1c3db07c611121aecd570a32326a106c20d1a890abe8d58c47092e3832106c497185d023e7088df5091a38a2001c07b12c50006001825f0002083470882591b62023caa3424f80b2072c3a3420d8426000c12786730d3e096412f820d1b7236f43c1877f0dda1b846e1420d8426000c12786730d3e1e0c3bf82af04190d3e37d8e2c855f1bec37a86e11c9d09ce38187b684a300cc96a424f8f061e0422d8e64808b1dfc3704001808a0004001825f1892096461c87830efe1bd49478c4e81571694055400180020836001825f1a99023e3c1877f251d000600182590f061e043408497011e116433c91b900021e0c91381d7041a1bd471882af1c9d08363c18dbd055e36d20ebc6ff0de6370a000c1d70006023caa8869d04a2093c12587830f0219e422c91b904b234d424b868111324684709858b113e1f1c000850f1aad000602e835d005a00bc1a7819504e600040e281bf041a05649998ce284e7045408e827318ce4ccc0ec8ce2869f0d3c646887d18c10d3e1a7887d266638e21aec08b011207140e681cb022a048c08e820d04e60d3e9998d1284e736240df810d02b2324a106cc5d1f8a31820ebc003011e1e0c3c0867908b246e412d82591b521bd46ef408f892e0174001825b04b2023c0eb8da91ba2378c106822d044e54cc019889b113e450c3e38d990112135c08a8123023a31c48f08ca883af023c24b86810eee075c0198aa5039a54cc44d8899228646841218d991c2617ec2bc420d8cee1e04393856f2a6644dc12141d7811e380433b800304b236b43c0877f0df637e437a8dfd24963782055c7810efe1a741be8750811f34fc047849700ba00cc1218d990ae249cc44f87c7011249bc00182591a6a048c26585fb0eee20bc42b86fb09d1023e32b849724e1000e698808f008a000c3b88c54811f023c00181d71012450c0558273011e02aca9f808f03ae43f444c9343041902ae047820d092e075c87e8899000609b43b580ab24e63712055c003011e075c40787c721fa226410684970ed6016c93b86fb011e000c13691f30cae1bfc1ae80ab1c6909ce3c0834f0cee1c9c2b787671c12090e32c849d24750836047800304da0834aa88243076e02aa121c2430dfe555a121cdb51c1a1a5c6c0420d8006075c40787c71012450c047826d041a090c24f849d1be1090e1218dad0dfe37c2121c05b0efe00cc6cc80890a8236d470686f50df638c43d68e2c841b000c3b581d721fa226440787c71012450c02d808f0d0609b43c1820d091612ac6d88ded24ee1bec0198d9918f2385426b8673056a1b2a106d53f090636b46f6820d2a9d075e02d808f000609b40eb848b093e127424b83b7048636b40558db4848749ec3438243015637b41068dfc815702ac63e42439c6238349b58cb28157014c1f683db0155075e04780030486075c3b38e09006609ca0ebc08f04860d8c1c3805b000609b404782431a6a227c3e3927711324684343927b0d0649fc1b08881058637f46568c7501620e5490d8d0b00e211846f691c1248a162c08a81d7011200bc66d44618f061dfc68143959bfa1e0c3bf95531c090e1e001826d011e090c69a8363113e1f1c4408033060654821b1d53f242509ce32c8781069e19dc393856f08d644dc9094243800609b469a805b011e1a1c12182732a890d7633c8783069e089c7298c890a021b2a139c08f11020b0c8f3424380b61a1caa88053011e000c13a86fb04861a546b58e4e84871bec02d86872aa209cc34b824284e755443508c9d1c9d090eaa8888105861dfca52420d8f060fb41f1877f0d2e4dac17586ea81574ccc6b582bc811f000c13a87711c95000e04780031a99023e35382130cda00ac138808f04e61e0c3c095510ca2) (ReplayFast.packedGroup 6 0x2d7c2ad89ff014216dc30946c78f6e1164363831f0ab11b1e3db84590aa610149dd8c610c9218ec3628015004e00742db891f037e269c7b946a1884630622f1c421106900562e5801508b21edc2ad43d18ef2108c1e844e3940e516c87c4015a7320eec051831f0c76005427191230472140e3b6828889c74e643b683bb01460c7c321863b003a0054144828704724d248aa445d8f6e24ea22cc7b713fe14cc271813d08b22d7c2f18ae888b3138c324863b08ba11642ea85028bc7138c36385e30916135c34a863b08b6007400a845900463fe480290150d423ed411c831f014e0ebc8e58113029d1a8608a8cb5007e21343e485191dfe04cca458e888bc7178c4ad84e30d8e02e43db89ff0d4223cc62883090f6e27fc34a845b200a405428c87d88d4302e43db89ff281224d42fc83ff03e61fa444387b70c3627fa2f1c6a10f721b2c2f18c468f73138c324863b08ba116457486c529a51a86271801d0d422ba492c92d68d431a84365c76d28291b1e22c8c670a0d178e3db852d13fd144e20292ea89c71edc4ff84e3126e3184918901289c7192431d845b002a1164011845f0d8e178c26485131f6a029c13780ed0d96138c37686f120a1138e34a8ee720aa0a8427146cb8d2a42f485a86f520a5138e34a845921160054011895f09c6029c0768ee68a27116422d85e30c9218ec363845f18c2144c84f9089216a1dc43b290790d9642fa289c6490c761b1c28947458d7a33f22f1c76d0c9218ec363845f0a273184860445f8f6e14cc4ff435d86ba351209ec5e30bb604f43b68870827b192431d86c5027a117c34a87450a2639023a2c6950df61bb46e1445f8d2a1ee209ec45f18e204f43a246cb867633c222fc6490c76116c22f86cb18c2385434a8e4f0a3232ea22fc45d08b631c42ed87b708b2117c633850b1c2a31d422d86951c32156c26186ed1c21117e2f1845d0d2a176c324863b08be313c8b886c51976331c3b686ed196d313e22e8c710bb61164633850b189e31d61ed83e3028611143b8844a989f000434a851918e20f6c1f487b7004e00542ad8e5d098613143b887651c82313c6ef83570b9616fc0c787ae98e3192431d85db08b2117463885038d8a140a638c7b713fe192431d86cb0a66318471647b78f4e50543db88fc8a0b037c2824c558b76063a4e5c5c913fd26a62e288f2874b0e9440249378a4e14b44e5488d9b2253ea3c5c41d0f151f8605c814c8d2b492c34a893a8dc7117422c89a88d2b3154291924b0fc21a544468529126d1a5634a86e2911b17149258c550b921f8422d845918e214ec2dd888d247e3cdc2468f3898e3315429489ca90671e8431546958c9218ec35d86c30c0620cc03e869498db1054a8a4c678c9218ec3624c6192d61af44f2460788ba11643034c5d863a317262cc40318b1317620193a898b30c3c9d44c55a496028433d89fe8e031c0430f4c27a42646bc11f4c1fa8aa514a0f7c163017207ba60ec6bd19f52ba6324863b08b2367c36285069353182c5744991880a111249dc0a113fd06e620a83f9221d028600e81c1004e02840dc89a913211eb6a518d2e81431eb40e0842d01420bcc49d4b738bf22dca4fad4fb21da312a47bc8f729f527a60ce8f78938b0eaca2240a18f5a0704050893a936314cc61a40a188be116c3a186110b5206543b685b70efe02842f9861b110a43ac3d690cd1389028622d8459222602844eb46a18d42116c22c8ff9200a123c80849a988b6117c30887410b51269e0cd819d135126463d6893b938a309c47bc7ef18391eb63d194150f5923ae0d48f788f5b14cc4c887ad0f4627123d6c53313220704013801d0f5a23bc21482f3037623dc49d88eb28be34ba4cec8850c3d24ee2148743074e0e0c1ea893a932323f41858995132225124cac5f907f254b24c8c1c1123e10546bc83f507ee26744b590d5183e545c87783b71b7e26c249dc7a30c92190c3a1917b074e52bc8e283848e0b518c9d541c18382172c2e185b90e091b6622c86d9200521fe21489e8838307044d385330b7227d42e18c530c322214875887f230a260a43fc5c318a6186444290eb10da34bc2e589b10e860eb443f8935127611f42af8c5890ff0eb43a18619110e1fa4442886d21d607042e1899110fe22a48918195219a26ea43fc99507fa07cc05c80a3288a0c540ca887f028d26461d687430b96157c9d58c55132211f462cc597032a511262ac3ad0382172c4549123032a43342cb847d136d314e2fc85f5127531462a4854311e5298e29e8a62988f116c22c8c471d76123c626c4971d4d27a63d1942c8383172c30a855b0b720074011810b038223dc2998db2838327a4011801d0216172c30a855b0b96116c2998c4d0f4626dc0e088ee989b116c79090a501f611f447941c181f607024f4c5c30b7227a42e586150ab6172c22d8c4911e614cc7864c49882a51824f4c8f713d203ec2fa8f1e988f116c22c907f04224272621c3911ed130fe42e888a8e0b116c22c89f513ae11f43828ff6987311f428d4c358f7e53ea615c19d21dd309e48f94fb13e9308e26592e8983f17dc4f24bb582da54925b9c619228251e25afc1e70c16444a5abc19f1bfd2a96013801508162a92574c0dd0a092a9606d8f11031e07da506c0b913bf14a4a0149a78c9218ec22e84590c1603742858ca70d89)) (q (ReplayFast.packedGroup 6 0x549924937802a35fa38ec0150e3924be00a8a2a911f00546e347af802a385a3a6c0150e991e5e00a8b3c8ca300546f045ed802a348a235c0151a2111a600a93ec87d300548dc43e3802a1942014c01500510f6e341805b0cb600c41ed927f07c6022c1c792f724250f8e32d922c87b71a0c32d928686c7016c9b7895a86bb18443a08796869f01bc94b42dd83b2168c03c91e8855f0e848bb41d788d2510c23540ab8b0a0764973408f925e023c6b2876500020fa41ed835707c61d6c1c08d311a5a34e46b089a106ce2e1a047c08f130e1a8c05589371a6902ae16e834e811f098c49781d7011e0b746b28987243e1d9400083e907b60d544b78b510efe2e541ae80ab055d0d7600083e907b60d540f28cf9152e30bc0e38ccc855f00041578dd51ae638747108cdf135233a2157c945000247cc44d9169055e30cc61d919118510abe36d834f0f5e377a0ebcd65125e00041ed83e904c6075c106c76506ad075e6b2892f130e0b740eb8765243e00046a28d2d1a7e268467841d7a43e0f8c1f480510b0a11dc31a81d722e600640ac91550eb60e0a0ebc001038a3514696888f185d023e4c3921f011e098c106408f855e0b746b28987243e1a8c3c1877f06ba18a42dd893b011e48dc8d4867103ad0d761ed892f07c611144dd434f8f061dfc91b42af9aca24bc4c3921f0efe0abc31483630f510b761a782df243e0b741ae434f9aca24bc4c38249049626d41f683e305e226e4351800105120fa41ed876506ae176c222834f03be496409981fd031a16ec4dd434f802a0f8c49783db088a1e043c182150ca200041f48d650eca0d5c4c3921f0bda176c4b789bb0b9216ec4de8671008e02a41a78472937b1a8c0478b92937735943bf87a893730f6c1f1877f170526d600a87810f06085412589b50ca126de0238472936b1dfc894450d82b20754021850c935345bc8c849a7871a4e9a4d0cd390676356a4c3c9871a9926763c18c84930f1db46b249838722520a4b7c00112de35b46bd833d19a125be679833b067e335a4b5c6670d89257e0e48a9503522a6248ac0511229256e02d9522929702a402181fe928b000432d86571af5023eaa1808e927736e46da84931b6124de6ab86f51a9924d607d8a30869f04cc28441d785ee075c1a7492f8ee23592491c6d70da62dea345c6d70d15247e0a091d4922b16140c748fd808601ac0ea80a891e70e4c4fa404b802a10ac1468325221a391c0f5950d009600a4a5093ae91df0f941eb835481b3005406780d88ce7005406a924288b73da474181c71e69070600a86731bc10076008920c802b116c4ff801d0382005242dd42321ca4612354c39f260d005600e85cb002a275a28bc51725d10056354801508b627fc4798a0681430c148a84015802a02844e4801d084617244ff85c3137617d42dc89bd0abe1de497494590a2e4f6234ec32522e919ee435885a88bf152430e948711090286050801c88b7172400e40a18142272a00ec45b13fe19ec29b845b13fe1a7400e89a888b7116c00a80a11392007447785490c3e221487188fd08be224a47ec0150142108c4e4445b88b60284503445b803a116c47e4911a7fe2212479d4ab1339116e20b854908b521c63f488870f6f152430f46e3882e0fe42fc86d98616460234ad2d1110d1926146831105e1190e1fa83930871009e1d09174803b005400e802713fe02843d486d88c4f150c41a445b8c86187a013c69d003b009c00e845b13fe17142d98915139e06ec0ce8cf719f2189c7bc445d8c1e1e5a22dc01508ba26dc00a80a11392116c2a689b909c717dc63d445b8b6e0054488869508b6009c00e81bb137a0674721445d88ba02844ed80150c2a1a5436987a9205511762df84e30b6e028430d888521d6438c22e863b29f627e2321d3ef110918ee29986078da653ba271d4d918a61534371445f802a1b4c4e4445d802a24442f789228047143c80c4015802a008c18e869508ba117c32187d909c5116607a845889c7181c271445f802a008c18e84030c9218ec22f80db28121b0c97d887088bf247c22f88f30f6e27fc22e861d110a43ac49a9185125d24d622f88f30f6e27fc22e861d110e1fa444290eb002a008c18e8c171246461ca3c89b521ba2682497d0e327e6261a48fc45f11e61edc4ff845d0c3a221487180151296508c60b892e91e7008c00a87b713fe17cc2fc8ca7128921c600a8023063a192431d80db2812264455295310d863612271ca07130644142c4402391fa008c00a87b713fe02844388427061e0a34a83854909c521c63db89ff00460284438892f130e229e2fc8c7a90e3008c3db89ff01421edc4ff841f01f2081c87588850a9218746b885f91295008e34a80150046007408587b713fe14cc22d90d50ab23bfc80a851920091b1e21286c6909b0e6c8bb4835884254ba321c0150806449400a8643003a229c8aa47d9884e0c3c89747c99f9e40a41678f088f73100c892460781ea1a544c18459a62a47ba09ec0db056d005622c85230f6e27fc00a813d0bf2192431d86c512d6518c639950513ca02e4303413d827a251200ac7b713fe028400a87b913dd005600a891e8f731edc4ff813d18a611642918619110e1fa444290e3128a478c1e183ff27ae25ba365c3ff23c51b1e1cd93208c270c4c4c8413d8d8e502422c87b7027a) (q (ReplayFast.packedGroup 6 0x192c31e821704260c7404ed4e3013a0ada49cc1691271243e00d80250375213e48788f913fe16ec2e4884f13d527fe2e48013004a16ec0c788ab13c226642e4891b0c7a004c23c89eb02da3cdc2e2846313a515ce1098e851cce47e474885731325243e08a85b3121e172448d499f8b8a155a4c6c415221d25c6325863d21aa102c36194e292db085410980071fc63f4c7e08faf0ec61d647ef8cb91fc1251e10a821924a124c61e0892b81463b6a492c2150026006c1099257287d243e0e289990f56270447c89f107ea1054a7d90eb10725222427c94113320ff49d587e910761eac62589c08f9705ac0b6893087a3192c010862127f50cde0ce89fe866b02140e942d18bf6132c99441f5853a0d22095c12b071e0e34487412b920e0e444c640ed8026009410c821306ae0d54392818a800f045410a8013003608641098021000e0eac076871303ea0f441c0837f02560d5c4d4835b080203a40ea8ed7066a02a211ec683184d04ae1d583d1066e07d403f800712a6085410c837f032a04ac11e80fb0f96080a11ec115047904ae10c8971124a0a2c20f82fb02560b443e943d1866e07d403f80ed0e260eac0038213084a10b421594f3131a267c492897112a60c143e58da2866f045400d802102160eac10c821501da0f4419b842b070206543a18217042a10ac175831307560864787896d138e209620a8e5118d90cde1098115066d0f461d5821504320454076821323da0cdea4d80fb1df60cec77a41f587560454109821504fe0a1410c8337064210ac0fa4337842a086421281f58ebe0e02076c3ab022a08541098337084a10ac49583ab03ea0cdc212842b022a085407683850eaa251a076cc3b022a004c00d80a9038a0d8400383ab066e10ac1e986450432084c0ea81b306aa121c1e880ed1dae3b4476c8ed306722092076c013004203a442780ec87a30454a4d821504263f0c7d68ef707a23cc261dc115066e109421583ab0d5a251e190943e92570c8413f43d18672249219bc1f5042a0eac10c8757070107d61d58007022a004c10b801b0432084c0108edf1ab23fc46ad8fbb01d20cdc4d4892b1fbe0f441f881f51e860ce44a9830513190f4610a8fcd0856526c1e88f069257008400983ab003604540038edf01d226a46ad83371fe20c841098fbb1ab6356410b821908560fc40fa8f4306722662492c0f912e10f46a6782c512e50d264a9890502d2249219bc1e71875045e08b8e94800f03ec08a800707a2006c109802102160bd677a82a31e0508fe1a4843c800f0eac003423d85ee4cda003c2f5022a001c4a6949b2359001e10982f51f6208547e1864b0c7a08641b082c3085631ac1c08007101245a411086c51fd9001e91a823f047a3f9c341800724da3fac25a8e8285eb0bd44b343358716045400d802504321ab43a4943f064206ec63542f587160bd419a83d1042e0cdc10c8213128e24ac1f84c4f85423edc14e8fda85430a8c1508fae928f34a41518d4e925702f44a08409080a1eae48d8999072627021e8c64b0c7a1b1219bc64b0c7a084c69686c50546354a19ac0b9022a0854009801b04261094215949b064209fca1f8daf098e02a217ac0bd0716085410c8c4f05ea0cd4a6691ed128e43dc4954335842a086408a8213066a0d541ab81d51db60a1419b875507010cde212842b06410cd605e821507a6465c409894685eb313c05e838b042a086408a8213126231441e8819503aa1eac1c08729066a0bd43a1894685eb085410b8779084608143f887f711aa1e3436794a91256318417a4335866e0cd479747ab87a206541fd8115081e10b42158205128e526c49587f10ef203e414587ab066e3baa1e8c3fb0716045410a821904260dfc8f6842d293624ac4a380f905163bd419a83d098a3313c05e893118a6192c62882a318c63a449a08e8c98c7045408b864b0c7a31843628f0298c3006ca5a4c51822a006c109802118a1314e109838b0432045400d802106760cf473f8f2f022e3bd408481d918d5313e060838b0172085410c821313c2182c62781fd050a0f4c3af940698a339fc08b810b1de9313e10a82190c164ac40fe81d5188f0f4c1bf4c3b884a101489042f1920202f448240d188560a3417881e708160fc4195832d0382034407080288a5314a49e6409f813e08a413f4c33848e45da617d535147930a66148e791f1207347954c29985239ac0e58f4a985307240e38ea0972b0bc432882ea86970da41a54b83a8b62212075c017001a03aa3ffc7ff04092d7e192839f06b12d46298852188fa148259ecd6f0a6a46ca2a2c5450c3d20ce307883295d3157c9fa4aa5884e0c4c86f4613877a184a54cc01f003226a20e0c28d05d644740e082b6952b183c3d284290f3528ae0ca8a07a1d643324ffc415260608124fcd3bd230927be20b8c14889f067422749e585520acc1f849db8c1e1b9a4ebc36906ca40fa4afcf8306ce3df239bc33912bd1936039864c819300cc24d805b0e6d012615080c8802b02c40248014939f18fc1d083250c8218d42f649cb8e86318a25cc0570971272603a9162853749ec8da829a937b4064784811f1d2526ee2fa861a9373157c2cb487d8c06153c315434b90fa164c1a54015802a43d24dac01529cd26a600a94d4934300548c74987802a37ba4b7c01526f5251600a8e369277) (ReplayFast.packedGroup 6 0x1994a8f4225867e08921f6c3df07d91f663d089ca8f6f12bc94942d388420b4a3d7c05b26dd0f161e2894e8bdb10ac2f64793885624ea3c8cecf1a3d1d3620489b4855b0ab4a74471b87421d32334c03726f1061665181848bc7199c334434380020d0a1f6c3ed0f5d169607d945f2901151e1fb8d788a3f1c8441c445982fe372a050c41501410b8687588850f6d082e21487a305e504ae20985cf0a3e207c43283c71ad103b6711888481d303a4076820b12fe04ac18188f882570bdc095420b81da2704180897e8257100c04e40ed81da03a44e082150fb21d743bf945c81db03a4170820b042e084c17b813d12820bdc1098217027a0fe40768c4b108220dc464830481db0bdc1c58213042e04f421982150036009410c80ed0256251c8f685a5037503b61c5840701d9110621783f085c30bdc498820a827b102c09e41db83b6312a074c2f7075e03a214cc2e12056084c1708fb9042a0f4c10b85e3084e11041d782b7013a0a5c4b894e329361c6c28084fb1e0a135c7ff901508b20a642a388e48bc70b841e9820d0f2240a421682151f961dc42f18fee841b1ea417887710426086410642e185c21e4ca2e409d8c9618f410b821301390b8617082131f7e0f4c32586450c7a004c10b801b109e0a5c15b94e30d86140426b80df09f6400c80d82990916126c2468e95201e5404054484f84263efc7f1864b0c7a1b141d79027053e03a6074895685c3192c32282e10dc9200601b8c3123391f2e19193c88f5717fc95e479d92020eba374c3010dd2508a3c5c0b9236d1dbe443885682130454a4d8217043203e4a4b8c991df23c2c1f983f102120c823aec427061e240239dc30308d91b861fe895c8cc7183c3ce45738ada4e3a218c5492a5d04262208109085a1ea211fc5491329042617b84410c9619148e1831b0ae610c43c889c100360084084821511f225fc3e480f91dee08fc2f1c367135915ce220842f0f5111b671d80f91cad10f6299899486ff1b54901436b8c9618f486a86c28693549c9d5430593f607d62d981f50866213c3d0860f0b920c144678348860b004c01282130b9216ec0c58304869303b400980250432084c2dd876b233d0c163b0875706b50a0e1ce8c3283eb17240fa420b861623e20fac433109e191410a801b004a193c10c81f50ea20e8407683d303760dfa0fac433109e009400d81f5037e26b44f88a0312361cb490041f5842a0e84487838483b720e487590e311bd06261c88d9481e331a421e40e9875e18f4009801b042603a40e283c1125650fc76d86ad0e7603c4199818308ee062492c835a8313085410987630eaa4104819904920ce41341b38665007e4c7a078c0e9078250fc3af83af01d20f04495943f0e763b6c10a80f103aa0e143c5896d11d103c607483c1125650fc76d88b1075e1cec0e281db06d503a610a80130036009410980210f5603c449280e9076e06240fa88010eba1dbc3e582830152122c1058f431e7a3cbc7a28ed10cc63934910420b86920c1446c88e702d2236a0fac025002606241098fbf1fc63d1c0fa8ee281e31eac10a8013004a084c01081150bc606243708fbf1fa23f8c7a383490ae600ec14e829f0ade3b8c81380f109f6140426b901b20061994064820b08da3a547fa884704fa04cc87e902124f63c2a370c5e3042a084c40087cb0eda50fc14183ab014e1b82458c77111d91f2e3e58fde90031d8c3b3943e8f971eac012801303123ccc2b9856f04263ebc316c33f0efa2004458862c8dc30ebc42787cb060e24122f1c7ab076e50fc76d86ad0bc61db407683d3042a006c01290490dc24824a5891768dc326b41c8891a8bc7192c31e80ed0d8a0fcc1e983af0c8a085410b85e305d60bb409986e110260ebc10989190f42241462782a11db92416482890712c924661d782131dc63fd462789048f57004c00d80210f560edca1f876913511eae1d787cb0f56259c48d8919075626b49d3883921d6308248cc2131fa63ec414f864b287e25ac7f6490b908631b2150c2a11da60a7c76a490792aa25649d385432a2523b63b6943e91bf16249ad94208f970fd41fb89528ae71f2c2b989188f971f2c49c899286d7412410a82131f0a41048198f4900c60d9419c803b24ce0dac833875520c91cee39d830b060e237a39dc8ed0612255a095c12b0e7524164ab89050722255239dc98b13460e4c48545e38bc6253418389728bc70bf41808956875f086410985e307a61cec1d98357225a0eba3c5c78b120e257c7c0490786de275c81e478ba08e275c7c147598db6040ca0d473b8bc6109c212842912ce280c4cc89ad0e7625fa1d7c3af287d178e1de8967088a0fcc2008405089a2664a1f8941042a085c10c87a70f461ab43ac89fb1406274ca0385f90a8626b419185e312fe0bb4367878a9203085c10c840329c653841f84573920e05c448042f1909e4e4c4ff884f0b9218f4009801b004a193c6138405031216ec2e287270152274c23b857305e2021447c42f18026008407480250312241c46c890105e2501448c4c278b92004c01285bb184e063c9ed49ff909e17240098025080627fc3028c55087d27fe4ff8c268e37192c31e821704261c6c36182be984f00942e480130312213c3d3863d0036193c10985bb0b8a1c9c4e98477015215cc47c808523f6241a4ffc84f0806)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43f412082c312721a5c37284810c6e167c27a411d805e09b47f040c980de4064249900c815f1a0c04ac2611f9d014e90f8fce805f019c80f813300ce407c0178fbd0092014c6b5408d85d2491a034c583267d00be0178f0900ce01a406490251d2601047e7901f011a403424b86ff00ba40649ba86f51dc240a405881370c9902360208fcf203e025434f82e9236101a680f804911ea04ca017c0af005e3a4c25484bb00d100be057848b005e3ef4033901f1e8a00ec02b84b926ea04643e18ee1204a45a4338850102220a5c04680948233019c064c6fb203d02be0178fbd00ce407c0578e9300ae1bec812884b1dc24dd406486f5092e00348149291201902be02380c9015e3b82064c65b023202b414e88010df6135c92d9024815f212c024c6fb204900be7a28679009200d40178ee11d2603248068511203212ec44b4049815e3a4c12e80af1d2619e4033901f1f9e49ec40487cf019240342889019097623d48b68897204a135c7708119015a0122064c067203e0d3c34b8094815f19e40298067203e3d146ae8d61023a02bc0e681c71fe63ddc12d8fcf24f6203c3e3862f2a424064245849709ea40342cf8e72815f02bc06481572019032602986fb0a2240946b59018815f0a6c7e7916d243e403437d8511204a13dc80c4069a01a144480c40678eda40c2030c0411fc2018477080b1026a333c498406181ea01046af80611d26127c09286f306c501860208fe100d204e425f804700823f8413c8ff3243a482c92c902d1eee330c7a24041808240340338e9300c24004242901f0266019c7498041201a01848008485015d02ee3db809480c3018405d901880c3018478480671d26010480686f720524dac25a821e8177018478480671d26010480684ad015f1edc80f80958dea40a2030c041201a019c749806f00c2048480c87b72052459437a901e80c3019c749803f00824034037806120321bfc929901e80c3019c74980951dc2018416280f50082403403782f7047612bc3db891f028240a41778687148620248b48753204a13ec5228463148e16c4954409580c219940338e930082403414e84cd023202b43fd880121fa137434390190f6e40a2033c041201a02bc8008095203e02ec24d9019095a019c78440bb812a407c05790010cca016c020900d00ce3c242569019025224ec0648b1f2052135c26d829724be409204ac0af2002010480686fb012a1bd481282c302ca40a2057c05b00824034057901f01761a1c93d90291e124dac0abc4a302671bfc80c40bb8062202487e916909824d343a9848b1dc2212c81240af80824034253866b0d22016c0578f09095a4dac80c902902521a1c4078c952a161f1c7a284df1eed02be020900d094e1a44018950b1eee321c3b98ff280cf0b1404a8067203d025602d849d110243f4260406780fe0bdc10d823b0175010610d804100ce1dcc17b823b04fd019e04a848b00821a3403380af200200fc246901905a209f47f98133101245a49918482826709043bd930d05863c247bb8069250a482a057c09509160104023866b08ee15bc90e84bd205a18b47a2409580821a3403382f704360254749813320320b4426380af200223d4997902505763b84150822114721fec87e8303048102be02080951d2604cc80c84c705a211ec0f18156812b01043468067006202bc80c80951dc219a409184b10cbe22a4161902525b240a2057c03100821a34033850f025240a44ad868f0f861f048b490fd0ea6090481282c3236102560188041265e400433280950ff6211c3a9919d196a409414b84d70d910256346806721fa09043bd82c303423c22020c067203e196c04a80411d261bfc33480af2031010680f80950dea357c099901900824d343fd88030df643f48d0916b204a49ec8e088f5200228cc3ee84e109b214a42af8830812b407c34682f7043608ec24584970926123c749901920020b440208047012a4d3403487fb1e1243f43bd4041a03e0bdc10d823b1dc202bc2458497091e3a4c80082d1008213e404a80eb26364d54304840b0b0a10fa057cee10cb61a340338d5f06763a4c01884c121fa35d44408f09058604dc058810d00e23ddc2e980af01151306018865b0f821fec044830923390cee32d92cb21fa4c4c93d8f08826704cc10fc6ff203d04ce2888f090a1a3b84020931302661fec423933120021304425902504fa197c3a9829f1fe600ec10f8f4506764cb4816450d8a1e40a437f901f0d1e1bf481290310d661d8c383902d0ff64882168c68d028204ec7708f09053a00dc3bd87d12a76202426b900122d2322c088901e83c70b447a281e309071da481642d18d1a019c286880910a249fc24191c082af403413e8f770cca08ec6af8ff3070a21ec1b2880902ae29548a191690b1e1f7465a8747262214ac168493b825222a64ad91b5115124e6376902892631be4812492b9e8a143444d4925802a3d1248cc00d22c513d623a847709ea13ac2bd85f0920f16146c6490586364f7a480c403274523ce0f484692a1923b6a93947891d30c441468c1291cf0fdc46f48e587f2460246fc30723ed0dde03183768f270e843c948db80022792309c4270c2519de1fa88f2807b00f433b42118932084246cc2fd2591233e02d92769153016c343486580222a62426c4251099213e1d088a8903f) (ReplayFast.packedGroup 6 0x19c80f8003200200dc74980331136450c6cc84d700d23f840a1855680d3227c3e3889921fa008c8068003200200dc749803300ce407c25c8f0926d64814814869f058e3f3a032c067203e000c80080371d2600cc44d91431b32135c44f87c700464034935927d20323c24902869f1f9e016c40580888047000c80080371d2600cc033901f00ba54cc44d889f22861f1c6cc808909ae0454937802280c318bc784936b0239014e001900100ce407c32c91f30d4a4034024c067203e1a0c029404180b6025201fc067015e407a01bc0491fc2019c80f8041201a1a0401b8fcf0006400412e82671f7a3fcc01f953325f224aa01fc25d1f7a3ddc0328067203e1a0400190010df600fc32c8d5f2a66226c44c914322d2468465a87dd269a177423f84d70996157c7708297242a169c0eb4049806e0492020c053006f00dc7de80032002019c80f826f1fc20104784865924f643f444c9212808300dc7de826f1fc2010480c813b0ab618a4818404180ce087a01bc067203e00dc44d802e806f000c800803f00ce407c8a191691b32044426b8297006e1b24812403780ce407c0019001007e45a408891430d7a3662017c0032002196490940238aae406200ac4910729000e01780230006005425f8e92802b00bc00a8023897a407a00ac037203200547e7802300d500de25b8002802b000c25b8003009211bc01b87c121fa2204161801500fe00bc02880411f7a0d341368c7d1fc24354482927b0322383c9458f088083406402480370f8243f444082c30f8645a400a807f008200c408880611fc20a5c37c9031204a110c28081490641012601b87c7113e000c245802f0ffa40b432b9212806f000c245807f006e3ef44ad84b7203201844de4037802a000c245826d1fc2233c770802f002a0d3427e902504da1bec7f040158006122c0178ff3006e0f6c7f08fbd042601a40248ee1055631f4470902d0cae0ddc7bb801500f613e40a1934b194603ba03dcf0920321444252900c80d31a0c001848b005e1f043e390fd113e49049618f77205a05643fe88e121aa161a024c05b09161abc0244037806e0bdc351807f050d00de01b82f70d4601fc1444049896e406201bc0231fc201a4806805d0d02000c245802f1aba358433c86f5205200dc770802d02461bec04490250f8e194444f92c3205a1ff4470870b0e1213c446d879505ce1b9a01bc02f120e0122011c003004640a425b80372031008e034900d000612dc01140698006128c80c8069023901ae37f8fe080d3000c25190190dfe3f8401bd2991261000e0178051265a40b432b8069006e01ac74980811f7a00c49919169113603249f390250dda40a400191f3201a01ec9484003892e127c8068003203103262c2802e81030e5c017406b806e00bc028858504c64f9c0248fe0806f00bc996902d00d2195c7e78585267e3ef401b837707b63ddc74981d500d500de0178585267e3ef47e78069265a40b401b8e93092e00c4806932305ba1fec7bb90fd248100de7e7802f0b0a01a40ef806b1eee49044049169006d01ae02884770c7a05640358081005100de01781df1f9e161499f8fbd00823f8402893e7204a3f1c034932d205a088401b8ee1015213e4064403784de04fc7de8ee1006e4c8a040c0511f8e1b348c640699fe600ee3b89030805f00ec806808102523ddc034810d1fe600bc7f08067203e3d1409a902d26a2330c0928e92826b020401d900d021a3fcc033901f1e8a48742c18e93267e125c1ca8c371f79020601d900d010204347f98067203e3d1424584bf1d260e54099c7c7113e4b0c8168765206104a6094806980ce407c32d86571f7a01a48164129807640340868ff300ce407c7a281291f7a464440187c7026640b490e8e93092e0e52099c10d1fe6019c80f8f4502523ef48c89169113600ec8068081005e3f849a892c31d26124c023920b028a4062094c03b201a04347f9802f1fc2019c80f8f4526a209bc749403b821a3fcc0178fe100ce407c7a284a500763ef412c933f1f9e160c8168cc3024355847bb403b894a04347f9802f1fc2019c80f8f4500763a4c023921d205a04847bb8cc3024b098c7e74121a416542c0a28697203204763799028807702040868ff300ce407c08e8fcf00760f6a08ec4a5243d02060868ff3005e3f84033901f1e8a1a04341867d201a3f3c81484a504b23244640826305be3ef47bb858b1d2645248c88059038e05541b08080821b00bc7f08067203e02bc0178fe1012a3d1408e8fbd02420494749805b0252003c006804d1dc21dac816877d0ff6200c87e87c70482256c93e82c3022a04347844129823a3ef4033901f02420494749805b005e357c0948ee1026640b433a858308ee129425b900d2032143c28887af0d5d04ce033901f0cb604cc7a24129823a3ef4033901f0242196c7a28129205a04ce459877c8253019c80f86750b0611e423b84f9094a406480680610b4d049601782791fc1048608e8fbd005e3f8401d82791d2500ee2458067203e08ec0178fe100b6125c24f900d203200ec007800d009a258c77081210ff643f412082c3262e1f22090cf450efa0884816865d204900ee0178fe11aba3584684902500760a5c1518ee1112e13e40a1863526aa4c6c77e857f267a121a01dcd09204a019c80f8f45007635746b081110ff6)) (q (ReplayFast.packedGroup 6 0x503c4c74217849e108c0d0877904b617f409187f118320984433885503da09b410a845108ae114c2508243042e15dc03f819503521ca40b18267077e0792127c26d08a6115414c88730f7a093a14cc1a104f2085422b84530b2a1cb44a19411135d09e63d3821484db171429789d484cf085412d8903121a05c4363890884a31b3c394825084c3115c22a8779105d085610a89c284b716ec4f6425188ae114c22a851b28d6165210bc45708a6085a127c6d30a3506862d985c503422732121c77903ad09062fd84e70cf615da11fc41f03c5068622984550a5e06820ebc45708a6075a0c8c191140908562e48214832306444ea4193835234bc0c98596832314bc0c842158b660852110c04d2201064622984550321087e24091630c6a003423a421981f6075210bc12326ad085648e813313e5084e9848576826704cc0c994fa841b0c0486c41f5923211ca0f1c10303a9077e1858e2e83bb058c0b68d0d1335076e174838883af048c437859683ab114c22a915d040d06460c885ee83434fcc0c8c6d310c50596213942e82af067409fc6d3240504e63788892826b04cc43b87f902460f3460c413388ae114c0ce85968257026453841298856091c17681db07ca0e2c7874125817e1cea091c45508ae1f6a090c42b2881047603a88cc823353cc9044117861a304a088c6a7044e436c2f18b3705221c7c01d410d89ee3b3a084c307087903a614980b681b3102c0fe40d18d1640aa064c7a108b902ee05d80c914f205c455840c982d205b457d40bb95ba2a5c0b58b90800f001c47940af800e034204ec007139d012e003804a812b001c339408b800e0362015c00700550226003874c8103001c4a2407b800e1e4a035c007126d01a6003871c80cf001c38d4065800e17b2031c00708d5014e00384688077001c1f14029800e00a2012c0632471006e2a68150800f001c32586450c7a0854327801b075e100c14b80e91a6a3f8c3ce875d013a47645e491ef12fd006e4e080071162001c7f1830701d1004e2048a08800f001c18f89c100a6246c029803b002627ec20a82f7004a25040f3841500ca43ac41c843b21960fcc00d89ac80cb105410a8219230a461ca7d820512fe26b44f88195085e4a92030c5330dae040c09591d280a701844fd800705ee1054012894100ca524421d8841106e31dc4f090d1188217d44f540258bf20fe417b9180802707d43d0860503ce183c3bf800700260094315814307a247d42be88bc8077014c36980671382014ca2e803b05e21024106902a8077105c00382f721b227ec63786bb00765242033c0530da6517481589c103ea1ea2032c36b00750186178943703e9014e4e382f7082a014c4c291851b9e43ac1e3935e80a70c540034041a8a6307c85d849d1d8100ee10b821301b600ea010c4210861006e3bf842d2241001e47c82f7008227040038941047e0c12003c041138201843bf8053085e23e417b8013042e006c01081e712de44844cc83f3081601944fd8549000e26b4208838d2a2610da032c0610efe014c21782170042006c009896f05e1014e02080610efe23e417b805312fe04244e0405380820c844bf80610efe270410c81f521a6079c02982a680c3280c87d88f8808323e402090fb1405010647c864b0c8a18f4327842900c2100c187897f17920102030c8f905ee192c31e801b00421b144b38007135a106c0858213236e03ec17a405b8b3a17c2029c6d7053101262178662808303e464c8c9b224100fe713843a8077102c15f40379e16045c771403384662682017c37b06f20fc2011c15500be002a001c067203e000c8008023093a3a4c24c9019091e40343db902900663ef4137802e806700ec7f980230916000c8008067203e126480c848f201a012424e8e9300de00cc7f0921f028a3f3c92c8f4523221fec87e930d024100ce033901f00064004011849d1d26126480c848f01764032017c6f51fc1008e001900100ce407c01b8e93006600bc7f080612032008c3e191431b32094493584d7204a3b8415886c88047019c001803700460184264901920023a4c019901f0c5e3c2403a803f00b63f3c34f8052807f019c0118003006e01842648e93007e3fcc800901f049e3ddc2d18033203218bc784808b0d5e07140e68ee1121e249201fc067000600dc0309019005e3f848008e930066407c020848900ce000c0178fe1007e4004967901e80c3000c8008067203e1964030900d0d0244e401b8e9300c2403402e8003200200cc032808900ce407c01183871b310196033901f00c24034340813280c312ac011402f805e3f3c033901f0dea40a434c8119204a1acc03082e90dc90186033901f00461bfc80c84ab201a1a04818862902320bdc0019001006e3a4c0198d5f1e1212e43e187c12286468428a82431b32384c26b85fb0abe156499480b9028d014e02c914f0b463dda017c067203e1bfc80c8023005e12ac806402f806e3a4c02d8067203e1a0c00190010066357c0178899113e1e3c23090fd23421f1c7bb8ff324f6384c04481dd0af23c22017c067005e407a01bc0371fc2019c80f86ff203213140114037804600dc0299029004612cc8068511245e3c22029c067203e008c3798037898a4062011c053004640340019001006e3a4c0198067203e227c3e3806500c24062032c0651dc2) (ReplayFast.packedGroup 6 0xb441cac25b10fe0e260928a6f168e151c5ef412584b617240924363a1b2303a16ec3fd03e504966068a6f024a0d8c20190d50712109c18793bf05b90e266068a6f024a435458485f90a922de43df8e3a86c704946068a6f0a922f7c4ca90d5161104966068a6f04b62ff41c4812516f20dcc5cf8363161202fca0c86e086c73034537825b17fa0e24092836316f104962fb8549106a0494607887f16110e2660685f72a562f7a1c3c63925390de62a0846c85eb105c17a4377881652e21b9c30f07610d8e1878a6f21aa152494f42e786c20d8a16ac8570fde4c1212dca6f05460b54185830906062f7c5a3825b16f10b5653782e714de0a8c56080fb0a6e17143ec8bed177e021495d42018faa447c8cd41d783ae080439487f521d6117440d88390d9e0b520ebc4150722066c10087f50fe643ac40d88231072075a1b5ca0f0fa502ae0cd8824804702ac011400b8156002a1b1c0ab0c650d8605587b4869f4a540dd434d88024f9219dc16902d62e62098c08502610cb618c8278860b4d547e391f485eb104c5bd42d5907e0b52178c5f916110a8e53782a305e22afc5ee8099082a2e746fd864285e30a8c5378c4917bd0b6e6108bbe8547303415182f114de0bd418982da85eb0ac416842f194de0b9e87d8c0e81a7438c3c3872921d625d40ca838504a645d419580d285bb2c2460785f90a92305a168cb0928ce2d1a158c7a327410a8e53782a30f0a0ac2163c4290f46505a151c2a3181d0afe88e82b703820cb446d42b196f2303ca4788d9168d0a8e8e38b78853b1ca436394f910990a6e3d193c685331b6c29393b284f310941d1899084db1b5c081918522b614a2130c3b91dc9096e3d393a0837f0de40af81be849f0fdc95742438602104c8c141bf80ee06fa030c30100c100fe180803e848303b463b423f88521e9410b8a948433105417c94db23090856192839d1e1d084e4428c7683fb1ca436341b18766472a0c9c5ff08461eac3c494e482f71e9c9db40ab815608542fc81fd049e186c1e68885110e43bc87587e9032a064c4e1817b123a067466e918713e6266c4d7874f0d8d05ee2e1817a832702ac10a85f9049e05ec1e4861b110e1fa40f883cd21de090c0e485c3123905ee05582150bf2186c448884302f6064c6368968832702ac10a85f9049e0f2430d88870fd207c40b189ed0362266c434845708a215d4389817b04860e2c113835a82f702ac10a85f9049e186c44387e9079227b4434845708a215d438981b1133607c40b181fd138622544d7819302f507f65028215015617e422b845528ee468a0f1c7251129077618e93c68363085405593ab02e21fac43581b083ab0c54a3e41ad87f206a43ff41918dae107ca1241238816038e06d81fe81a7034c0718028815702ac09189f282ff14cc099c82927e5048e099817f02460854211819113c6502410c88fa8323048c10a8779032105fe0d68123042a1de409989c3123a05fc4f181918bee093a0bfc78502fe27b42d6819082ff182c0ee817e8363114422b85f50aed06b609182150ef202ac4f985b113da17d4127417f88a2115c12d412381562814091817b93e6082c4e1412393e6105409189fd0a66187c0f188851302217c70186cf08a6115428d41338266108c0998123127e114c22a86d31126234c3de85330a3504ce055893d129204cc10589328267252420a8123127e114c22a94610a66237411f861f03aa24b4442889101ea10bc42f88430a3631b43678649124d02ae4a18133015605ec091845108ae23ec4f189fd0a7e17dc0d6816302fe49d44f641ad824627f42fb853f08a211540d68619110e216427380c112d2102c0fb41ad824627f42fb853f08a2115405c824082f704cc0bd817f249a064c4d783ad035a028c0f241ad835a06c404a417b815604cc10a826d08a2114c13089690816036c0fb89ed02c605ec0fe821284db17d42fb89dc84c302ac10a8c4508ae1154417826108a2114c69e8d4318ca4d2c2528d2b1d9e0a8c6a8426188a2114c06a81fd9a7a350c2528472815704cc091860b04c2310406e910703fa22ac1ea83d313fa058c2c5845108a627b41098d3d1a86064c25280ab03c254744d74261826609840fd821511f6270c20a82198a6a0862130c21513da098447d419388ae114c0c942618bea09841e6826790ae37cc44242618bea115c22a87db0edd084e228845708aa17d4109425b8bea15dc43491a2826704cc48e4251880a524a127c45708aa4ba2099c19d0265090e22b84550c36090c44283c9105d090e22b84551aaa0f3497442418c2e30fc27341d7878a0dca099c45308ae165c43b87e50ff204cc10283cd03ae17cc4a18205083e103c10180fb13864adc0b181d1071626444c0831711f5085609189fc834301bca7a91a6826b0e849904123842a16cc13c8123026a06844fb893d152a10a410b41a1826a048c13c826d042a096c2e2845308aa06844ec89490c0a3dfc95b84050172058c12089e7141223fc07d8d01118a26cc0ce882712410906228845708aa09020d0c26d0342085210bc761281504d609a85b313e504d60918a0504b617f410a845108ae114c54a87290b2a21bc4348135123a15dca138171133506867ea82511529048e0d0877904b6093c2fe81230fe209843f38279042a17142118c19042e244c69793ab134a))) (q (q (ReplayFast.packedGroup 6 0x482c054806d0a6a156c14840bb831a53141448287267e45241a58ab5017643bc79a81278396399a075c6150aba298c0758fd70e72475c09344b5863200f2258c52322bd12be31a92dc88af12bc8ef41c1851a115c0e092a704520cbc01444af895642d437a90bc89571bc437d90b682b707a40ad44a3a7160aea250c2271c164452075c7171b5e03ac8ea43d18bee2aea11ad0d507a200f49d0823487a3435401e82350ee220120dbc253036e493a11ac6150a6a15641e842258bee2dd2070c5f90e0900f62d7803c81b30894810403d807a08d4a2380e101b21284a768c7b14c1128601e85b709131854250423581c20364a628235145229042448a610956508a244c0e1148200f41798533081e104e081915e846b25e401ec5af01c2297c20985b7007a1224701856900d61c8c11a84070c2a14d42ad8fb5108a1d043c28333052e162c2518003202e3fe4381881f0ff622dc397867f0eda4042255d52911a9129e07690d0891312240708a5e891316dc2a48615021e48ca070c0e10b6e0b32236c6ed2041038607084138c2a1ea21acc3250e9210ac1d081b326420d649c6918c81c31dfc070803d085e391c2b48e0300d616e420385af0ee2104c77291030d82386c23643e98a663c6a070c5b701c20b3630a853328e103862db803d0b7215a406c848929da101c30a87710f52184408785330ab6351c7f48eff059a0e44070832518b610b4409910322160fa2209c3330b1618542d785b70826157453184a30eb61d943b8876d202e3fe40018fe920221c0c33f84a7115a22bc45b889b2a661cd480283690b463dba253c6610e291296907918c894711c433a8790891316bc24444a18a6a51c2244c0d9298a54aa241d4ed21a100f62db80d9007a53b42418a59149a28a4296861d110e1fa49d5947914ba16c4509448580161f32241c53301b200f4a76861d1122210c44387e923a612141fa84432a5a0bdc24180f5144e040c3a482c1144512165128483a19e16bc2dc81a4807b16bc01e447f8bf22be222ac5f90bea2bca01ec53500790896247900e807b185406c82970b16156c80d87a90f0a1d04001845509ae16e43b68765031a404480b8f3b0cae19fc381872f1172450c8b4803d044a3fe499f8fb488ab185406c855b20361ea43a080030f0a0a5c2c585b90eda1d943b8818d2022405c7f48f3b0cfe1c0c19e872f117245a4457822524d23ed48b68ff888832e9460593ab161d10f63d4901a886f011c92d44138c2a298c955434b8696104c24788a48827401c24e8e8686973fdc7fd84971d0906960d28a2d143205a45274291a0363cec7e48f6f0eda1d943b89011202e330c7f4427385220af2073c77f051a110206cc5b90b5e0362070ca53147e040c78f40d981b210dc86a86150ab218443c2858b0e82000c2db85331ede406c3b2876d0ee2405c8088fe90e0619fc39788c110f2204444e92411f92487c2d49005087a54cc22a8ff881b3065406c861521aa156407085b70b4614cc47e80e681c3185486a8559086e1d04001840b03ee03842db85a30a664d54905901b1e763a248028ff90eca1dc4248901704e63fa2073cfc7200a3a247fc861f092222145038a5881b316bc21b87410f0a102c30a858b0b6e03642d190d5000614d42aa901b200a1d943b68689202e4044381872f10f22274a998ff91f8e4d540fb40d98b6e10dc3a087850c2a162c06c921f21aa000c29a85551f92406c7b7836f0eda1dc439990111fd22304408924081b316dc21b80d901ce4d5430a85b70aaa14d43a084131ede3fe480280030eca1db43b88689202e40447f48703091e0d2a06cc6110e8203642d4447b8d6e02d426a446f908220dc63b4437886e29cc23d843721aa11fca6385b9082e186c448884308dd11fe21b8a5e88f710dc53981e7086e43542db85af08aa11fc30a85550906019c23d44838b7228745368a6b14ce295c23185390722423c3b8906a88ff185421b90d50b6e16bc22a8a5b14b2297423185390aaa1ea4847447b90b6292223ac5270dd511be50e864314a103662eb80d888db0f9468d446b8d821afc01d44698bea29b2230c4170c85115e146830d056d11562058c5f0f21114e3b2877106b10d1e000834684233aec1088c4d20fd114631a8726836706cc3544097876a0c3411380972891110e1fa89a687c717d41f14437a1f62f9420a84370c12036405c830b167910de87d843717c910f620585d70ad6036421f80e1031d10de86a91172a5510c61c68aa28827526480d43e38bee2fea14cc41f02060a621edc2b70576199c9c443d181f6043c77f43c9803200340c743c5838e3d321d8c6d327590e5612383a928fd03060608394875f17e4a954397865600a21cac6bd09d10a9606086bd05490d8e36b91f085a30e84983425b8bee18ea07ec0fd02cb1b5c294412594de04940b28309168d059612d816514de04943dc830316f105960928a6f06162f7a092c125168e29bc0b28b09017a0b4498e8c0e85a30d8c5ef8125168e29bc0b28b09017a0b447ea86cf0a6e0e2607d820086c729bc0b28b09024a4a245a3416585a204945a3825b14de0d8ca148405181e50cc0b28b7886c72f7c0928b4704b60b44a1b8b9f07f60e541b142d1981a049453782d1071229bc12d8c0d072e303c0fd8c050bea117a069c0d3227d0e5e6068a6f024a) (ReplayFast.packedGroup 6 0x1e1c28d858d0fb50a4600584e30bc62f9431685f70c36221c3f48c2b044a1444286859f078613f414881f28c5b17dc30d88870fd2089458785f7183a33745d28b8109ce2d3a2f1c5f717c22c2c63b8c1d110a221c5a490eb0fd20c748c38cdd178243745d044758bee2efc0cd84748af30c5c9dd4529844a2e021f7c42318550d1ea8b8bc0844b107c615400b844a002c55d423780ce0fbc0254225801614a41a3803d09e214cc1128bb70722544c9d34225844a0d1c01e85290af2002c11b43478a52002c31684f1082a16bc88b85e2846f06dc2d78415222e13c45cb83931aa906de3a4842b03ce10241d0809d064a15a416881b7109200ec0da807b25c208dc014835705260d1a316c2250af218b470186dd026918b611285790a52002c14680db062218bc31683f5222a2e5a317c28d01b6102c18882bd026a1acca3a462d976e260c60145fd882a06222f6d44f2a2e2e9a2f1c53323060c1c59f45b1a8d251e22bcc52900162c0c25cc3f90bf2105430d8d55097243ba294c52900162f4a294c00b0af2089430994c918f508b61838dea818308b4144400b801614a429e80c08a53002c294820b0a6616c42fb861d1122210c5568c6d151516c60058529044a14cc10583111c061b7409a85f70c3a221c3f48615155a474c07a85e30172539453e45298016138c56240c1807a18542ac86c90a1e404a005c0c10bee0894005853f0c3a221442f8e030d9e03ec294400b8a66002c01e81998c2a15640cc43a3882e5452060c533001600f42fb82250c3a221444890eb10860e8c53980c10b6202845f245b1a30e2cac2f68b348b4f06544e240c1844a00f453985f7018218721d1c5f70c3a4fdc44241998d9230bc8094197848e0a12060c53f110a43ac8c3888710b217dc0cb85b1099603020cbc427110a217c87580fb2862080c367819506260e8c1238e3318d504f621591be826b102c06d8311223a1b0c205828d01b608aa063c28d027902be08281070051002e63b80af026a17dc1128885112243ac42191870a7a031c20a90cd18da474c3218b29032e066444290eb230e14f4443885903da0454205828d01b60c4488e86bb222a262400540c7815e14f42d384d8801717dc07f8ce509ca00e400580c6815f31dc0578225110a43ac2f6d0cd032a1d244e245d7848e4a8c60942bf8856079c205828d01b60c4415f864888cf0eac18a8247014e4f721cbc105020e0e5a057c1350b4e08942718c77110a16bc443885910be17dc2998be517b61dfca238e030d9e14a42db877101ea2f2c0db846309ca1af45998311015d04d62d38225026a17f463b8415110a221c44890eb0fd2210c8c390cd0c86065423385d70bda181e6368aca8bdb1d242f693068bfb31dc57c88870fd231cc59945ed87160e8462583f71591178e0a68147014e154a025c3a1009504d62d38225026a31dc1128e030d9e2214443889121d61fa442191870bc610548668643032a119c576884f15c5178e8759187175a217c11285290bbb03d4474413598ee17dc4428887112243ac3f48843230e17748668467026a18ec57745dd910a43ac8c390e3026a4fcc5d741358e9210ac4428887112243ac78b87e910862f9420a90cd0c860654233813515c9175e20a86430ba731b456445a7844a109c18b85a7228e1dc44c845b198f62caa2d3c2250416138c58785f7183a31dc5a78887226a1fa466e8ba48a1b221444390eb0fd2461c286459f910a221c87587e9230e33745c444e78736139a148c0b90521161e41b881c8b07040ca15457f8a7a1d122becc73169d130629c94be88cb26ec8a086ca844b089426084650af3082c601422590b6089463d44c18a4e1304232820b0bee157663d8b80859317dc2ae42c59fae0b2416245558bee15522aeca912a2e2d6a2aacac50a57545c5e3451195de545c53f42c581ea0b147eb44c7863e4e12162c2c5098d143e35e8a8a8a1b2bbc6398b2a8a031b4c36b8a9289fb545c5ae44f187ee2cfa25cc1c90d2912d607d84b4854b0c2415241ad883606b2088c3b7022112ae18584b886a31bf4255434786a20d1a1cac42b072913a620393f8895300f409241a189520682163c401058d045e1468116850710ac14144e7861e472a04ec42b01390a46402828d084e0c3ca8684030521138620a90ee8097101c02544db8a6a285a266d5171759119629984cd08ca136c5c082250c0d136e23284cd16c2138c5b5446580c21192233c3f9219e07246254465899a104c2fb885b17a90b9e233846505cd1336266841509b6089430e8885112243ac4218205032a2a44610864309bb2d6c4278b5289b70184266c4cd16d11366a27861d110a43ac55691871759031e3e680c6899b513c20944c7829e40544948fc8898317dc209c41f082512fe2fb85f5157112ee029911489730c0c1848b12878b1dc43b6828080db3ec463e8fe4807b16bc01e83c5084e0c3c146806d041611a45398b8321a112d60818a4a88a311443ba43c58b5e01b401e820b08d20f14076c53301da187a244d42314e50f1663d8a4a86870f147c542b787760a1a148c343056d03ae8d880ea84e7184462d423598061b845d240eb84e61b9205dc2bd04561b0a036c5b7091200f43b88805046a00f42dc85b7096a03ac2018771088a103c1ef83dd277616bc3b687650c2a33540c680bb291a)) (q (ReplayFast.packedGroup 6 0x3e00788f089c305648dd44d9a5c61cba266c31d25d513061ea8c46897717342cb4295852a44c2255c52f0a4110e607a820721d620e4a8a420982061b5c104941323e1108621585d686530f941948b94876b147c21c439d862a0e720bac3b502e90dde205837701b607dc1e58173015d05d604b817509d10f3e21081a90e5a4c9c8ed88d3079e4ee223ac323071a4f22233c6d50602418a223c859141a0f2a1d4d15b0411027e18882472796045c1d4809e886b10b4a4a441387d205421cac091005108c61d68743088e028c18a82c1048e4f2c13f839502420414118802887d3172c2a9409f820e041404f8028812f0c4414680968797028c18a8146830305d40c08028812f025c25d439d87524f3a1cdc1a914e908ce119802886d70c0417e8a8486770a2c36d8582859f132c2928c38854706f47c2425195461cb456040c7818e34ba116d38d29e106b61eb82931b6d03be1c681ac81c70c1c1858a0a818b45849029364817f2b0c07187a7017e2b1455d80c529662872062c2511576240411640bf9576031450e823f14fa02fc15180ef0d92143c76e42a39576031450e823f14fa316454880f9017e0dac56740c5a4c629f42ff8c5d1516143c63980c50fda21744ef425195761b24287902681c7038c56187d9157608b455187a1288e2b040de88ea845b09b454841df8f42511a071cac501c62b0c0cf8aad27aa093c545419fa1f62872071cac501c62aec5568a7d082e0fe41168a8b041a51ec54840e39576038c0cf8aaf14fe287c20a81de833f108c5568a1d03be29f20c9cac1158a473c55140e381c62a8c5628aad14fa0fe40c9820d017203145488a8b051a0c4488a40e3958a2a8c5568a7d153a1b4c1fc838d11ad00e630a800b01c60a8c01c825102ae2edc0cf81bd0bda3de41c887711ed1038e16782510072002c0ab833b08122ff42f68415176e0e44a8b8189066e17cc278816301c50cee19d94c902ae094401c861b110a43aca7d85ec82af0b3c163815685b306f44f442cf84a2002c0de815700722ff45cb819d059e19dc2f642cf8f463de2128c2d904a20b3c0ab8039001630944279117032a0e742708bce85b3055c12882cf0812079c969804b87361e8c3a1823522f60b6435c804a86c30fa44204251859e055c01c800b04a22ff41b0800b0072055c1678bfd04a20e721b0d44f0cee2e5a167d4c9001600e41678361073b186c44290eb29f62f4a1b0cbcf09722c02167d4c9001600e45fe836116060e6c200861b110e1fa401c822516ea139ca0f82ce86c3532401c861b110e1fa41b08cdd172d0d8601c8b0282af00e40ab8c02868f107439682f50b9a30520abc0390016055c5fe433b8072002c5fe42f5997a067c28842db91a21eec88842cf967e421c535419987260fd421a4135880a4e8a07fc401276d03f61678f74818f1fdc46a9326807311bc0058039018e17dc4d88c6d168d031e07f803901fa002c063803901fa1e1430a85590a66406c3b8876d0eca1d6c7f49011202e000c1c983910cae1c0c33f8731117222bc38a40c78bee26c463b888521d609045bc81350dba0b6c188877f085a1d0c15f81070f3e1754063410187ee04020adc4ab1879031e146840b01b6031c08281ff009e056c01441018a4e0c1ca9640ff807217dc00589b109722c22025cde70dca1a6442640398072045428685f70a7e186444290eb27f900e617a804b03321b242fb861b110e2164442885f21d603f43c28533099630aca40951709b22ccc4df83cd020203fc35e92e909ca33942b0856300720d8445f8743204a1cc42c686d10a350bd6005804b17be066617a853d03310bd607e87a3282908c6118806a85930cec56f816d16090a96261855284b7149c209404b8096096c2fb84cc84b7096c15880fc8523100c9e0425b8096002c23a85f7044a0b22025c0fd04b60a442738a5f0efe0c44025425b81fa17dc148825b054a0bd430d888521d6297c1a382be85eb002c5ef42a588160a9212dc2f50bee186c12d8886868f03d4a40425b8fd2096a17ac29101fa100c152c30f04690a4607e800b054a0bd414842a5a91e03f2148c29105490bd62fb822516d10a961208b6485230934537425b971e51e457c424d88060c7411ac7a3295d07be149813c81fb03f40f7800b022a049429f85f7186907be0f780fd001608d42fb841518560d1a11ac23503de03f42fb800b049a096c14889b1064a29bc5a482a5108220dc61289bb180d0a961fb85f7082a10e41c58c6b08ce06542608bee852309342fb89b10bee2d245bd82f507ee0a4212dc00b01fa07bc2fb89b11742105412d429185f214f48c1424d8bee26c4537841504b62e84040c0db06360e74113911511de0a3c0408093049a4faa12dc46f0c8508d600580fd03de17dc4d884b9161507be12d80fd81fa13f45f240fd8522002c27e812501fa29cc2fb853f0c32221c40a8c2b07960f0c1528b4e81fb03f4196855481fb03f458788c9110e1fa42be40fd94e614fc2fb8619110a221c42f87e9046a44d40f780fd15b507be777816b0766302c18c872503dd08d644387e9046a2c3a288c72d10e913f6148853d0a1a17dc27e450d80160492148c29109c62f94005850d0bee14aa286c4050af2303c2fb852884f30c7c13c41ef844e12840f7835a89fb185c442888721c6217c3bc84cb0da6) (q (ReplayFast.packedGroup 6 0x3943cb86df033a33dc7bc8da7125e1d943b8846b15d504061469114819f101c146831101be033c30c82bd0456041c01440ab80020ccc0d391350c2a1ea48bf86150666069c00091350f5202ac2c582d881570004254800100720ccc0d3808b86220a3403dc0df2229018e30d888521d6108c9ec8c150b1209144ba402f8bea2af2013c1cf03a50006000802700720f445458aad02022aea013c001020a0ccc0d3842700722aec01782128003022c0138ca300022a2c55685d515790006098802701164bc40bc8ca31c7e10240f380ab0666069c21583250742212403d800106ae0a4c0148253055e08bc03140ab8156545c5d684d1177504c619981a7004e022c65181b70156545c5d688e7165102ae2fa93e1168602ac5dd408b804e022c09884dd28120ccc0d38427005e22142bc402f876643ac6978aa3064a00bc8ba8ac48263022c10585af157a1444562408b804e022c26e9409031215bc0c38c250b7e02e40f1861f110a222c87587d7230e143c5948a57061204c20f1c5490a86299a0c4c19d03c617d423485490c3e2214875918712ea06240178c0a83c7067419981a7084e10240f383ef0c36545c442886d03120c940178849181601ec888829d1129062628b8bba8117009ca048333034e082c2d781b7011617d4234815ba1f6302a045d51718f62f1a013c02701162ab453e81091515009e013808b0312056c57c8b0906522b4a0adc333034e022c2fc84b917ca545c0ad8bac8313108c0fe818915f20ca458441898bf212e41f78bde82b71d0c1414027804e056c1738e63097210540c48c6d161e2bb441c8a2b109d056e04585af02b5009e0458333034e108c4538af915a6398c0c48c6d15da20e42158325004d022e163808b158a17b463d408b8116078c5a7842303fb2d1c56985f91855078e0fe82f1161e17e430d9517110e2f1c3f4835903c50bc6587952708dd07f60458333034e4f4c0fe85f905e20d1c57641fd884630ac0fe435982c607c2045c5690666069c2d68465013a1d241ac803b0f06022c2b044658b5e11922d6c333034e4f4c32285ad18f617e4a758aed0a86178a322d4c518f50d6620087230b5e0d62268c4150bea26ec615889112162c92194d4fb21da31b2082c03900162b02067c293020a134406780b6820f041c1944255961234bc576408b864a0c5c2138401109a1b1c12a8253036a223c045800480030c9409e800106ad190e9cd8886859b16fc166434d8f460d32125c24b0d4e0a1a31ec71f111d18ce424807a8b071da41ad40c1813603021a1c3430b05049e0e481268c5f3e8483d81c91eb907c61ff85f903e1136e29e84da8c5b053c27d81468c330c4414684071aed17fe31c86350ea117b62fc8a7c8af3187c2a48a1c805f10043bf802e8ac7152452b455d8d5a0a222accd2f153d07f687781951582303ca8b8c1503fa2efa26ed409024912162fc84a688df302c2b18b0e88cb531430d88870fd2545c5dd8b290d962bb2173ca8b09722b4a16dc14d278a05420d3c0ed00a9056e5998aad17b6119457c40f781be0aea02ac05516a5029665e872d03520b6a00dc0a50035015602a80f702b6229c5c0415b95b2441c2f9855c81ef0b1c07b404b8a9217b2017c84f27a2204c02585e5005d03de07b815b16d201540d38c570ab22b620d3c05518ae2b642fc84150b722de48778195035213720d1c4850185056e0ad8ad916d2042458c415b80aa4bcc5ba846f02b503de02a85c301ee2da42ff8a4881ef15e4254840700aa05f46e5897d16d229245bb85d716ea10542af853f0c3252fc4428887032a06a40d181a721d6438c4348b5b09ba081c5af8b8101ee1c4c3bc878727b215d441786850e561ac4173457980aa170c2bc45ff875e2b622bccb770af22c622c6c5b9024915e62fa8b69149210541fb86d88a2f157c0ce85f50a661864a5f8885110e0f34875886d0fb615e4a4045118bea31ea02acb5300aa2a4416385111702229c56c451182ae50241d98b811492145c44285108a2f43ac8c38b5b084a1a72122c5910a2d0156548805516d212e456c40898b5e049202ac03900aa02244bb85d72a2e09140408b5a848b186c448884302b72da46368b188113185486a815b06424b7a02ac03900aa25dc2eb95170c3622148758b69100e137202ac0390c16435465186cd02b60c842eb808900aa3f8c3c2861b2a2e22443b687650eb6210c7ec8fdf000619fc3818731118220441228fc100ee213c2c68b548bdb06a437545e3a8be461a2ebc5f516ed17561fb83070bea47da2e6c3071501167e1838ac68b1b31b45884343868607340e58f2c8b0739f475281c91cdd15f656685330dae0bf438045798a2a26e22b1c6cb169d158653988710a4115662fc863b1701155604d81508a575314868452587f217e429245298bf22b8a293c593201d149629982428a432c3c5a7946f14e5147e2fc88e48a2315144dd8b710b7e2dda287cbb30b7e2eea165c2cb2265143620a888c82bf091c21583ab0e861d2c16094450242501c0358105020e057c355802901360a1a1bac1a90e5a0dd227ec41f278513c61f682ec8433086418e84f111b22d2a10ccbe3062a2df418d821889e30c545be436382060d8a10cc219169513a63058ca689cf3ad4762848f1d551396008800d038501e603c81ba89b319fc38184d919d1) (ReplayFast.packedGroup 6 0x222c3eb81e300be182c184919b017210b41d68743295a0e0a107c0910292297a0f8d3e110ad078e0f1814921f62f920f1c149012229842e1851114b905262e18148830f061ca9541498292078c0f88015041e43ac41c898d07ea2c842a49178841f36ec0f141f183c6456444241e38292024451e41498a8e00540488a510b8610541fb846923ee35548778f1f05ee0be41c5838d032a03d452493cf14ad04a620b8d5481230244599809103e2017c455817303f203740a4409180be28241eb83f3115605cc0fc80dd1882182c20a81e3030e04a407a80af040e457c8758523107210ec17b801b02a202449f4811283c728241eb83f3115605cc0fc80dd188210540a481e3087204a695381290052148c048918305ee051a0f1c0610bad052605783ca82534a9c1ca814880bf017c094801503ab2e3c1a485c317b5064e02a93ab16c504a657c805f8252017c07a85f91e3d04a602f80f5002a04a420a820721d620e42e983f508760c1c8788a208253017c07a8415040e1fdc46a90eb107200542e983f5088610ec0c9812918da08c45654129882a10ec0c982f703c604a46368ad48253508436781288213028c0ea405f8c2a017c00a8109041e17e41098a37163a14cc86880fb110e3bfc3f4855b275617045964213a8ce297a107caf90213017c10783af021228f2107c015041e28843878ac8841f0fdc20a8c6d060e14cc41c918321d636eca7641fd97a6096c5b441f191b22da202fc5c300bd068e20f82fd21a2161c1b14191871a1eb202fc19100be2bfc00a861b110e1fa40d181f1165a4eac58e41f198e607c45e681711715068e02f819115e22b3435e81a30afa2b5a0d1c19100be2bfc5668af10d7a186c22388868323017c57f84150c36221c3f4819104264eac0848b4283232bfc30d88870fd218540fe851f29ca0bdc0b3c0b90297028c1f4814a80bf017c22a861b110e1fa40b3820f02df4eac5ed416780be2be20aac2fd0321017e0aa841509ae09142fc851f1e3e186c877888700be1fa486794e5275605bc0b380ad021225840d14245882a084c2fa8ad106c254520aac41509ae00540fe85f90a3e3c7c30d90ef110e017c3f490cf29ca055401a80ad021225440d1422b8fd208aa109c41507ea47dc30d90ef1aaa22440ca838d1086084a115c7e105b9084e0c9839d0c0d083e00a8b8e83fb531400a88e7159107be52f847514ad078e5778acb049e2b9a0d9c6e7036503c618380f083a72de42bf8b4680432b640108a2e839f14d451741b38dae2f1c5a78419064614cc14582fd0c2e2214416831f1b81064e180859e830322148718cbd14ad03965f291cf175902862e194c4802b0ccc00a81a6813b0494442889121d6210c697809d082a31b410380fb146902760d981248097012c57640158002170c00080a1002a060404e80e507ee000488385f311bd03965a38b290002441c2f98415298102760be840903ce0c94215863316bd005600080a102fa10240f3809d283a441c45585b9019603542ed8193085e0ee40518315002a1db407282870492261a0c9c09d01420004a0e80d50b7205f445591230c2a1ea400ac3b91fea3d1c0e2833301460c548e485cb0732079474a824b08f253dc4159003201e1f1c00a409d8002028488c819310fe16e4092809d0c36221487581b39a5e2eb204ec42f0efe0ee40be840903ce0c9404e8b5f25c218f20c9c0a1030204940009119154a064c4dd861d0a9229720c9c88521d634bc5f282151759061e2fa8b428143061c05094c5000228f48918b33032618ec5a74193830e00040508a3d22462ccc20a94c50002186c8778885032a43ac4278b291a5e16e45a3418994021de41074187a98a186c44888430142061c6368a5f18f60d3453941878c36224442180012246061c6368bda830f186c00091231122210c0c38c6d0261061e30d8891108600042dc8c6d0002448c30d888510da43ac5ef855f1a5e2eb442781950b2e43bca2b83cd0a2a4ba2098cc7b17c902860508ad30142531430d8885000204541dc83af026206040928187064a0624215917516690626192842722ea2d3a0c3c61b110a43ac6978b2b00c71de40314131875e02841a68b328143061ca62861b1122210c0509467110e1fa444290eb000204541dc8131024a2be4697842715da0c948ba8520830f10bca62861b1122210c0509467110a43ac08a8181024a2be469784010f464efc5769371102506062dc80008263519ca62800102621d240d9413185aa2bb2083cdbb14ad040619292610302039e0f581ee81cb0f941eb845281172eec65e8c0a80cf17d44dd855f2501012e52b856328ca2ca2000c0010666069c0258311046e000419981a7009602ac03380cf07a214cc30e888521d6002c0728ac080cf02ac033800b0325019e0008333034e022c025c0010666069c30a91350096019c11b85e51ac61ea440982df0869012e00084a90156012c26d83d10c3a221487580e59a5e2a8a025c333034e000489a84a9015643542f680e5153e012c50940e5943a0ebc53e40ab80020ccc0d380390156033c01e877f080e0394192910d1ac6213c4098e0708a5039619981a7000200e405580e5019f1dfc2178e47080e0c4406f80cf2a1a039a072c333034e00041868001007a06f42548333034e02ac3bf842f1c8e00e4203828d0202))))) (q (q (q (ReplayFast.packedGroup 6 0x82055c1a300ce078c0fe805501565024294820b044a2e7a0fec1a311da02ac0f1940901da2b620f8c2e11c75078ea4781a3041604940f185490b49078e51e88d91491068ea4781a283a706f450d8f78834700840d18021152106cea04809c834723645454193882a2cf20c4d4cb23a905c60818a4882cf18246d5415788520e9c8bd8743270a4edc16f90e0829712049da864108a104d61e68ae882632eb45ed8bb5155903ce53e8517160e057c0ce858b15da095420d87f30f7603cc2df8afc820b0f54a81407580ea051a079c52d08fa12eca5f40e18ba2146a061c03508861494052caa302be2a4204ec0350072002c5608039006a2aec01a8039014a03cc04e80c302ae187444290eb1a5e1e8c09a80e1049a2a8a079c0350072090454840e194fa307454540c3807200d455680350186000401c8a9c81870fd401a8105032200e455180c302be0272061c03500722a441208aba813b00d401c8ac5006a00e42718aba812f14f412140358146025c0108023063a100c1df844507be00d406f82bd081e17e4316815101ea12c201ac5cb0046008418e8403077e111420786150346034c04b85f90aa614cc30e915f0366221c07a822b00a9008e01080350186170c01180970a660384067809c81c317e409840c38b86008401a83110046025c2fc85330c3a221487580c300422f6c1a48b8f046e16dca6140c3812e008c29985c3004200d418885f90c3a221c42c8bdb17a62f2c070846301e6052c89e8b8e806b170c01a40ad894e2da201ac533012e008c2fc861d110a221c87587e9006902765ed80e1171d00d68c28192804700840c4816709ae05c40678533012e17e4010809d23a6265430e80f5110a221c44890eb0fd2210c86694e5219e37dc01a80ad01861f340118997071a23a44d541678a6600840b88311012e17e430a91d30c3a03d444387e902ce53920b8c533012e17e430e85c3110a43ac8c288870fd2433c02a817116ed06260e985cb013a025c26b81890bf2186c20a83f90bf22214443889121d61fa442190cd040e5394867843b015a00d406187cd004614b44e84189882a0fe42fc91d3132a1874442888721d61fa486694e5219e02b401a80c30f9a062401141d38b9618542a98533087907062538b6a83670b148af414b8a7245e42318882812f025c010831d0c2a052c051940901b6104a0a5c021012e0efc201831d0536052c222840f161e14cc36b8103275a173c41a414b82962b620d3c3a90955052e01087b9012f008404b8ca706ee43542f981fd012e008406d8ca70be643541bb818107ea18540d3853d23a654b407a82f70295069e0308b748143173c4fc409795f2025c05081a70a660fd41218ad8834f008429991d30c3a03d44488843088623a4576409795c6060401081a70efe10bc7238096834f028431d8b0e8303018402a4101873e04020afc31502bd056e26d80be82af14cc05f414981ae186209cc4bf017d034e20184cc815707140ab40a587a202fa04ec297004101b60e280aa80cf0ccc0d34039838a00e202fc30d0381012e25b84f48043170c0108b4300ce0084025805f10fe17d45a7845f1479019e010804b00ce017c1df8405283e502459f82991631019e010804b00be21fc5a7404b804205241a48ad28043019c010805f009621fc0ad4067804201b4536404b804201b45369467160d00862e585b900da008402f85f5002a0494025805f077e21fc2fa8067013a44ec309845f170102764dd888521c6017c533848914e6118c524818114d6109c069404b94a244ec30980548043017c2fa806d014a0fec010820b009628bc22f8b0e809717d40b8809080430294036805f024a00843d189bb110a221c875885f0fd234bc9d5804b145e2bf48bd86cf01f62d42010c06d0bea017c00a89bb013a221c3f4844127564f4c01040a580da0054571946714a10246321861a80db16e402f806d10fe02442fb853d0c2e2214871805f00da078c09c82790366029404541b383a6303a052c05f03c61af429e85f704f20fec0528cfd036502965ad80a5170104e6036805f10fe0054048806d00be078c09c805483c710140d1c3bf283d04e620f93951749024602f806d28122ff402f9409222e2fe402f887f00be50240488513062e068c5ba409180be50245db80a5180501b602f8015012204e403694c503c6186c44387e9114e11020f1c3bf298a2c3c2e58423084a2bf42a186270c2e2b644428317283e43ac87183d507ae4e0444980f50d9e4e7a09cc05f00da0276a62809d0c36221444390e30fd24eac0458c04813b2c245768b0f014a2c1a048c05f00da005457188a7174901b63d1939880bf024402f8b3280cf26ec44388690abe00540338577067a0cfc036405f8b7202445ef85c300be1b24048809d0d7a409c2fb801518ee221c5ed88690abe04e42e58bca82732e3c23185770aea0cfc19e8771206a31f4837409d8122017c5e940918b72172c0488b47012202740a4805f167600548fe81910bee105429c90ef1aaa06541c5813916521d0c00183850b2616446408d43184504e62fb861d110a438c00a91fd2a5a1b2420a86150f52409c09c8b4e82930054591409d8122017c59f40918b86017c88b88e680bf0524599814900be024452f81f10a8a17045e5405f8b720244107888521d603ec1018195013a) (ReplayFast.packedGroup 6 0x840444027804200bc571402182fe008403085f90b62018a010c021004e170c01c803d0bf2186c44387e928f217e430d888521c628745519467197a12a4545403d8042009c2e1802f14fa2bb4488803c807300842e1806700c1009e013803900aa17e430d88870fd251e41d38023143a519c4028a8a80cf002c5628a730a6a2dca02ac02700c24f4c01140398072009a01ec1cf0c3d009e010800b0c2a1ea41664021805e002ca6280210c36221444390e30fd2009c03493ab0115009e017806d00422bb4583802f298a186c4488843088622148718cbd00ca0154254841d182a0c8c44487e3110e20843f48023007a28bc569816d071e0fec0138335068201fc57e821b06260ef42ae4055805e015453b4021805e531430d88870fd2019ca3c803d005e53140368023004200e4048802f298a186c44387e902de019e01794c500da019c01193d315f1024620b93d90d9e51d2036c06100160d246054061805e0182034c4a900ca00bc2fc861b110e1fa4a3c950f27560694a338a8680cf105c1fa802313de04a49ec91810e520e2c36782f7024100e601183a5004100be0338091049e01a401c802f00da2c8a048c039005e01b4044c00b174900e6017803900cd01a60ab802e80cf14cc09980670c26008a033c00b17c900be03390fb005d019e0058ac5026a00bc87d80670bee0084205800b07c607ec0b38bd501720c2c0c9406788be54ac03280210046002c133853501f6215c1e6841b29a2221403384cb17aa2ee4187851280cf217c079882e805f019c0348417005e00d400080230112173c54e83f50a660ec412786d301ea2a2c46b82bf08610226034863b00cd01a601781b3006a2ab2033c02f00c700d40058ac4805f28740338023004201943dc8069239e00bc032806708d2018a034c06700ca0084011947b03dd019e0058a7280cb008401a84a880ab221c44887e9108651e42308af8807b29f49d58abc804705fc0118035007a002c549805500ca23b456d4065807a002c0118035152601540d9803916d500f6242885b007a01860058b0e807b216c01181b300c2002c36b81c10a660282017ca57184a2942011c02f21f6008a017c02f00162e02017c1f1004703b4524400b80160194000802300ce00bc24185490a8a1874a7585c1298900be017800b000200f400a8065004612a444290eb1a5e019400080230efe00542178e4700d2041a033c02f0016000401e877f002a10bc723806900ca008c254828d080e079c86a817d1b4e14cc130806b00ce18742f9911703fe060c155937e80cf22148758d2f020d00f63bf802f001600542178e47000201a4032809121a2008c01e806680d3101c1cf80e702020c9497292610465019e44290eb2985002e0448035001601a40338a9d09722b8a044c00b00d2019c52883af15c501a60058069013a00d427481a300ce23dc299800b00ca47fc5918b9f060e16bca9685f5173501a6034800b00ce01948ff8d7903a501a686a8067082a002c5288b970bee099a033c00b00ca2e3a017c02f00160602017c00b00ca019c5c7400b805e23b4017806907260fd4005867718962c2442088370b5e14aa034c00b00ca2be202fc0fb02e100be02f802f006a002c2f68a7d18d2030a02fc065001600bc02f802107ea35e4a76809680bf01a453e402f80160ccc0328af903aa2ab2005c00b005e00e61c983f506c2312a017c039006a002c1fa802f0b5e2b040c88061014900be01c803500160fd405680890072027430580dd006a002c1fa83330816048c1e48533005e2b048e982430c221d0407a8a910f6610bc02f4089807200d400583f5011202b601788df1515022601c803500160fd4299802f0322474c1218aa301ea0afc5484039807202b4010800b07ea02246bc8a1c811319dc04440ada1aa002c1fa8d79298e025a01cc039007a002c0568547030d02b60108a1d147a11a4056403980720492056c39301e1025e299841507ea1b6412180ad149100e6005803900420fd433b841501c600bc8c04039a1aa002c1fa8039012e0084071813902b654b204bc00b0a660fd404b9117015b187444888430886221487591d3020e03d408b4097a22e105436c8a6b012e2922005c1e30b5e002c03293e1006a04c40af80ac83c7002c03280ed0a662da430f888521d6057ca61400b801616bc032812503c6297c29a85a51559078e2e1800b80ca002c3a0803d00424f8452f853503c604c407d85a729a1002e032812500162f6c28b8aac8017002c09ad0d50041002e03293e1001607cc52f8bd3110a04948758bdb026a35ba0f9c9bb0c3a297429f8bcc83c744ec5b44157a1aa00e2079c58f0a3902ae0ae818e8017002c01e80208123513c9f0845908fd01a655683af1439019605582b102ae00d404e80ab01e6502400a81a30a52082c3d1831715c62c8c2998b9f07fe23240ce8517110e1bac5cd80910fd22e1c0b181f3046a45ec3a183a701720f5436e80690ace0b2c3ba82d70cd60192079c1e30416055c04e9409006a02ac47680f31611078e2998157006a0274055820b158250242f6861d110a43ac697815f1545074e00a8a508347005454e41578346071405587a30416055c16c81248347068c20280ab0f464f920d1c0ab0562068c05587a30416055c09281bd03a63de41cd81a928ce2a0a0d1c0ab0562)) (q (ReplayFast.packedGroup 6 0x3bc2da820d0da6235c9018195156a049c1fc898307262ecc5c9874905a22dc2093c0ef15fa4f540934149838a2ecc0de8bb11885049e1278b3a81f3183c3d2887c81c3022c5f440178902190431f9163002e00642b940d388b6049c0eb40cf9e723bac28c8f408117105418580cf017e022c7178afc819f03bc08a94b317ea030e2d981250b761f645d984110f42299c5f580e1089e030c5b840b78fb22eca048c1df00d900ce2d5847280030004048803c80030efc11284290806507c00086e7006602dc05183df01a60c6c3b682b7229203341f4854d01be0af49b1820301dd033618d8151029e033443040b781460efc18d8503006700e40ee803c800f05243bf842f1c8e02bc146831b05d6033c20380b70492001c01940f381f2048c1fc80f281f30fd41fe80f882fb0dbc77840d5835204c203dc07b2015032e0be8409283a0d5447781e5019603541ee807712dd0986217806b09e1096e3d3825284ab026c9b44253862e4772125c6bd16050916175829505dd027604e888e848309041d383172505090e82c86ef20b509061d3842b283e0f548de40278482009c00a42418e1e008211bcbe70d7a2cea11acecb0dda3b32119cf5103923e3a0adc3910726056a118c77900c503b63d480010dce03b2115d43b02cd089618d9126807f2a9c547803f14f1086e40987a880cf153c033421989664aa2109c58509c108467b982111d19074e65781d28423071c79f420f97ce09b45b8417b82ca00fc0b741718bb24ae205dc16704da05ba05bc28f019a02dc26980ba819312049da869701910406202817a81e303c4080830102e10826010830102dd03b683180f102e203b4233810081e30bf418380f0840f418482b905c8407139c10184970922424a101d0a9093a420a043c05d010d08060c086c90aa614bc86041ff8a9e20ca0fecb4703fa398c1068b19239e07fa0fecb4703fa0194a1b8a8b19462d0c2af82f503ff085459441fd80ca50dc5a38a8b1632508c46a87f7103107ce0c09026834f069c0f8c0390f4643ec03141a7834e05ba0f7c66f06ad076e01c803c834f0c5c01e405f862605bc18f831906260bdc02f8b81084629240d3878b1efd069e5c084231492076c8db405f86260c7c0d3831905ee3f5411f86cf03b62b64524805f0a6e08020d3c31906260c7c0f78b1b1faa183c36793d104162c440928935034e171458a41efa1f628c20f1c635261d076e5248ad9017a2c620ebc45b1ce20734794405780ae017478e41d5969e1af460141d3999630b40e38cf6839f3fb474681cd1e7d070620488b48067101c1f889870066035c0c941b3a01e3a54248900283470d4422b86f70dfe430a0c9c3d523d505d60ba802e800300045bf41918002086205fc001017d061e0008bbc830700045e24181800252120bfc001117505c60008b1682df00045be4167800230020b2c0011619056e0008b8482af00045d5414b80022f0a09ec00117b104e60008c08826b00045a2413380022f72098c001181904be0008aaa825700045e8412980022a6a091c001171904860008aa0822f0004561410780022c9a080c001166103e60008af681e7000457040f180022d9a077c00117e103b60008b4c81cf00045f940e580022992071c00116dd03861c8819b082a0bfc07c81d681871ca404c40a1876e3412024c00117c60124050409f86361552024c00117c61724000809f17962f8c556819d009218a423e852f1ede5584802404980022ab40ce809f17962f8c23e80c310e621dc3de87f909fa2da4350804917ca0b3c307887d17a5030e0008be30b2e157c2dd8bda815b1e3446888d30f761ef40708594809300045f186cf0da601245f240a58a5e0842050c5b317bd027e00085c517c502763c0878300750266217936c812f01bc2434091a29a10a43dc83190dce00048ca8001060634cc7ee408b822a0152044c6051a1901fe010806d800217240368ba3181a2c3403f80ef178501fe000807f04622df203fc001174600048c287f10fd24eac670406d8002172410c8ba3181a30441fa8417041a01b45be83ad0e4220e4a8a809f169501b60008ba3005e1f2c5e14069a4520532033c6030a0900fe20a83f9007d002e00585b5024901960008b4a80c700046084061885e09cc3a781da80ab002c2c6402f80025132005c00b286e008a005c5c9002a00bc0058405224900f60008a7080730004097403589021a440a5402f800200843878a7080171724005402780020262005c00b002a008e000812a802b00045d1400b8002002c2e48b7c8017002c1fa85c90002525c538400b8b92000400a90d5001629c45be90f7169500562e48001002a002c6008a7116fa1b541818541084603e4a0d88cb17860cb4a42402180022f8a005c021002a101486a887f00162d3c5c0841f05f6008c4138209178d008e00087a71821008600a81fb021e21fc5c08c030042302a00ac0010029008625a86e70dae157c2fd84cb02ca32fc41840158b922f8a005c00114e608fc538400180420054000802306e600d401c802f004e019400591cf01ca1b8c52b40398046008400a828d00020dcc203800b0c2a1ea46b18d65027900be0138021002a00040118373005e1854032800b239e1ea48bf8aec804f01840108001006a00540118373001629cc1d78be48043008445380268043) (q (ReplayFast.packedGroup 6 0xada059c0b303bd081e808803f1ff10806143828919024cfc0fac1f50401080e14381ad851232040d642019d0a3a2c0638e8683eb07d47fd80c9200d07d6074803f1fed077e27784d483bb16e40fa41d9801a11da0bed01b200603cc060817d2041075e7f78e8f03963dd20dcc6d5079d06ce2d98190834716ec0c7c5c527cd01a605f80df0a9e0c6c034418b803a532c1a74085810a39c20bed511201d056e00784768207152c8c5403f893a00fa07dc52f007d03de24d803e81e7126401f40e9892e00fa071c495007d035e249803e8193124401f40c7891e00fa060c48d007d02ee24f803e813f455c063407b80120322035c0d7013d01860ec821280ab0c6c07b40438092297a020c423076900e630291f5008622f2004c5b30b5e01ec035803d0082082c3a0858b0f0a000c05d830b0182380c367803901f6002201cc20b00d6010401e807b01760c2c0608e0305c6396c03594b7008201543d8818f041600f403d80bb0616030470182e30072182c366843f02160f5403880610ee202947e94009858600f401c8ef90012038c86a80e90ab650e2074c48b0d5a3c0426c8f070ece191c77d8f0306ce195411e40e3a93a00f2060c03d021e03ec77c94bb0641015603d806b0082082c02a80bb81e635e401e40a582b60292035c06b02be082c0108041002a0fd40a585fd012b16e408b406b841600840208015082a05bc01083f50b72045c1c9885280830edc2d9802300d6068c2d9804102f6070405d406b808215a470191c900d501ee1058020808316dc2d9802300821db42dc807b1c06038c17282e905be487c30887410b5e304c060824922a616a42f3856b29e200a404a80e881c701ec701856900d6010418a822f078901ee2d987410b7201ec2d781b3243e204c2528103001e038c0c5410382de052c081817c836716bc02085b900f600fc0dc81b3064e1db48dd92ed069506e603d85b90e8216bc020803f085a4c840da84e125da1db41a541b3a72218443a081b3094a0f4c2d488a30eda15aca7892ed21e506ce25285a90eca08b203dc5b300f6004c01141ada67e024203dc5b3017501062d985690c22082c3a0877f06ba511c17983dd07a60f840d6804103721a3c01d85530ab601ec35b80f10aca16e42ad8553007e3f8c009827104f64e44a849291036506e61ae87410082511c8c485b30eea327c1a9855b14f600fc0a2834b243e0a120d6d4df1bad010617983d307ba511c1ae85b304161d040d687751bae4cb401c803d007e01ec0209133040203c4a8d8206835b1da41ab827119aa03c47f1417d835a05f477983651e3105f61b3817c835b1c4478941a3841616cc010416b8b7618943109344829315342a5803c825b16cc08081bc810b021401f40ad8b6604b40a4841d1efe02fc06e81250e5a171401f852f0da611f405641698a6200fa0a4c23f158904b620287a7276e2a8a094c36b0b9904860d184570486115c37986f920bd044e36986d7149503be0e48f7880a70c6c02980af0299039e1fc89f481cb067449140e3803e006408940e18a7600fa06cc3a10f52213c2c5821b00ee47a406c8f331fa60734740825d29ad036612c94d681a300fc06c9002818f452c93c82ea818706a4099407b844e0c6c1ee83df1836440c03d40b988fa00fa05bc16902d62c82052c121071a04a2048c4c9014a00fa045c463007f00fc5e5808b172603bc05c809115fa4eac2dd8bea811703bc3d388c7011602e407780b701222bf455a8a6717d6478c1e180c317ea2a54394844f04162fb2061c0b901222bf405b8ab523c60f1c3658b3b226a4c045b840b98fce43ac07780c30f4e02e4063812504a646145b640c79a5e1a8406840b981de1e9c05b8ab3017234bc5d987d9018d03465d987d917e9031e55b93b11429030e2d980ee817302dc1299185151d02de2e480ee812302dc06180912812039401c87a301ce471c30980e2816f030c11f810101221e9c2d98bf5176613743968003018e1a2c2138216812303bc04887a70185024601f8bcb01c20f4c74c83df012202dc21380b9089a03448138237057209d4093d46d1fc503462cc80d081c3024405b860503ce030c202939d1efe502c22581e101724e846db81ad0d9208dc6a983450b76529a05cc2f701722dc40708be906f229a2070c6d50259030e01f8bca816f181430785570c5502469ea86c9046e409a01fc03f0122083a01fc0ef007e153c3018833016d00fe01f8bf501de1724061409181c2299c07080b701de049c0708091052e442420a93e315f9038605b842f01de183c0ef87d90f4217243cd887d0ec2052405f40b7807e2fd2048cb3b0122038405b8afd01de0454093c0550187030c55a40b781de03840488115024e04940dc883921d634bc05b412783be03ba070c091024e2bf401f90d501c1049e8be8091807e2fd4077809116764f545334091824e20ec57e83f901de299c59d800718962e4c1c980911569049e57e87e914ce2cec0038b9327562fac045c5bb01dd00fe20b808b15fa4fc41fc803f082e10ec1858a668117022c87d90d5007e093c51c408b824e022c5f3412794ce00fe0eb824f024e0fe40f680ef08661b4c2f790d911ae235410682f707161fdc874920301ea06540ee8b6d0d42172401f41dd84062ce49e781dc840723a45f681dda39e2eca0ebc12707f2) (ReplayFast.packedGroup 6 0x4c63e8239001a09540a491650eda08da0dbc027007a069e00992b482f71ab48b68027007a004c35686a7054a053c90281758eda019a052c02f014a0554004937282330d6c1b6811882cf1cf4a3f4165802631ac1cb93ce82c7004c06d80a302a104e6013803d00263f8a020c027007a004c0c382a2805f009c031803d009205d40b2802f02ce045c0208155027d01060138231007a0124031817502ca00bc020813110b606dc0b7404182ce045c0b191cf0082052c612813882cf009c01e8c5725e608ac03241638722052c42d821502dd0106013803d122e0cdc0b38163038100be0138015039e018c01e8049008200bc86b404180c6010442d816e8083009c0ba816500c600f40248041022e0ddc0bd404180c6009c00a803d00920e4c0e783ab004e00f4009885b008205ba0bac027007a0124031817502f7093c0324175804e00f4024806302ea009c0f6803d02f61774874417587f2009c0f6803d0296093c369817b0bfa019446b8175022d02b6a6e80478026011c10b402783e2009a005c1a7001602b408a87a70b6604b44f481248017069c08a800a834f04540d381db238e1e8c031422d8fee23549f98062809f09fc143804f28790896894812080cf09640334217809a05420ffd39124b107f682780c7209907460de81871eda3dc40638f6a826747544a540d98266055c06c80b903523e320a2d097028a3b220e7c3f5004105b60b6901282c309ec13582ec803f16cc31086252542007c0b09536836706cc3b6902683671edc2628ffd203a031c804406780ce423a05ac03114764c8a058c0b50162142a0cdc01d241506660188a3b0ea5064622e80991c3d05b60b680c101c63aa20b6d08101ee3aca0a1c6290179022e9c980490116153c5fe81430116148c3028ca70322090ca004143828618146538b490116153c5ff86bd060e004c3648fda811716ec0a18013011603740a680f521d2303a045c5c50c0a329c009830502da2ff4070808b209606461838b4682db2d045fb83070d7a03843649052828708fc3028ca7002601245a3830702862ff436486bd1fb5050e30281fe8027099c18f80490322073c0b69217028609740d9801306360bdc18a84150c0a20cc0cc9151107243ac8718c0f12ea0394a10419983fa2d220b6c16d0366004c5cf416d84ba085c0b6839305ee10540cc883d0fc607440cd81b30026064418a8b79177e1ba43ec8c0e842f06cc0098c04839f085c0d98013082a097418d82f7039e301210bc01303660c7c57a8013063606cc18f8b2f17ae097436587e721d6085c5f0918717520c5417b8b6507560a2c36a82d2842f0644009831b03660c7c5978bd704ba1b2c3f390eb0fb2461c5d441cf9cc610ec41d87e923c62c220d8ce8501e63a2a0c2ce6d01ae39a20bcc18502f203dc0798ea2830b41ac750803f20ed05e674e80bb20d9051606490ac80f33e7407b8f908027162c12e831b05ee09b4138801300f206c40ea94fb03fa43ac1fb822480f305140c885c50b760c6c13680130d9209740ce858b00f207147b9801d26b246340e7407984ba07140c88089030a05e47b98079047905160c885c50b760c6c00986c9028a26dc10b90131ffa03cc13d901c842f004c138826d0b16097418d81b103aa53ec0fe90eb10720e8a0f1c5c503c5004e136801304ba0c6c17b822d0361078e283914503c60e1c2678481042e00ea139c7730b0509c60c8860f0f4221f40d8831b04da1b24139858b04ba07140c887d9037a099c0ce82f704e23dca139c1910c0a485c0a1883284e353ec3f887e91cc6081c28692ad07222eea136c25d063e0c6c0c882f7022a09b2116d4fb1cc608b2136c04323fa53ec28690eb07220e4c41c8b8716461f641d18ba484cf16ec0c8425d8322172418f804906362a2c10782f71f65096612c80c101c63aba12cceb901ee4212129d0b501ee3b0a125c0f3007e3af2121c6bd168d08f67468ffd0192402211bce9520060324807422f9d9642bc0649098845b43ac112c8391a29086e05c90ae840f092c56941b1863e012209ec2071d1102de05b8ad282574d544db8150817b02f40958ffb0182401a095c0f301ae3fda073cfe71fca031c7f540d9827a022c0954023804203640738023001201fc427819502bf10540b283f9041235f2073c15f01b1008e01180d9804e00f2011c15f0012045c0738023032204c410480d91fc5039e073811700420e4c00a40e782ca0024010811701ce04c20cfc2c3034e06c20c7d07720d6031c838412fa3261dd2052c0a5024604ba0aac19b0295040e08b80150272052c0b2838f07fa2d5c8f181310fce0024871940d00c503e6826904f01923a6a05ed0051ff2031c80840679d820324852400f822e003c033819f017a2872033c00f022e02fc07c8ac50da65084469881b02aa096c548400f9582045c05f82130a9e0c7c30181031516096c06f814d05b6003c05a928d031e019a081c117017e084c07c8ac50da60c7c12d86e702062a043ac93831505040e2a780df029a0b6c0a880b500ce040c2b880b901f6428205ec3090a6e02b47ea8a7d0d9e02f41c4412986d604a454642178cce0242109c07b033f067c562420f958a01ee08b860f0f4202fc43e8009024a171403d87a1041b02e4807420b849e29da0efc3d32491048e0528157071e048a0d6c3bb035a)))) (q (q (ReplayFast.packedGroup 6 0x71400d8407004e00f400980df222a0f9411380070062008c05083b70012029c140950922920742011c01b004e00f404080228043001c0a48000800f067c003801b8036009c021802100ca017402a8001038a00c4013803d0026090421383bd00d61e8c9e08009069a0f5c0c381bd00ae027c7d38fa51f361bd437f85bf1f523e8406380e923ca5464757402180aa009c01e802104820104035c00102aa060c11682048043006c0104041800207143d180090081019602a801b004e00f4309804880bb009c02a801b000200f4024824102aa04fc0318001038a00c4004817f037a010437d8fa480af015400d8001038a009c01e80210482040a02ac16f11b2019200dc065003600240008825033a04c200dc433005d000608b8001004e00f402a88ab02e6037486a860b03f24bcc6208027007a004c00d803101460f040a38289050e02bc4308331267e02c202ac027007a004c018805500ae1b241f4812080af0004013803d07d2058a02ac0010062009c01e801300aa0ddc20580db01d6028c0fb869903c20a1a02ac0270d92060401e80131fb6015407883c10062009c01e81090146004c143937707d2205a02ac001004e00f4a0480bf0b9616e4013803d281207ec0188027007a004c05185530359000602a8117039e009c01e80130536018c013803d00020904032811d067605ba02ac09500aa083c0078785005d01560188027007a004c1e080a3050e08ec02a8057053600040a58063026204740dc816e80af06dc02ac151004e00f400980310782028c143823b0536448c0a58063026200541918374806308a402a802f006200240c381bd0eda3de202ac09b048e08a402a80f103e1015604d825f01da08a40e7405382aa3de2003c027007a001c01740318062026c123805300620eb42e586ab0eda1da42e1815b004e00f4009844d0b72026c640825f04d6019c07c813701e203b4250807e80a7026c01883ad00a6009c01e80a30b96004c0a3814f265e16e48a5855301be1db422680f101f1014e04d824700631db4013803d2732026c135805304be070402a80570eda00c48a58e971ef640e427286ab0d5a032495990368063014c0e0805500ae00bc035842f013609a413581c5004e452c0188e7d1f163e6c02e80b503323eac0368fa680af015c18380c302ad015e08381a9026900c604d81c122960154029826b004e00f40188eb900ae3b2c0c0829f0dfa04d4760854d0171015e017806b085e014c04e403181360704017806b22960154217826900a60714013803120ea01740cc809d20f900c604d806b049207040e18159005e01542178053038a009c02b805d006202d40cc8f6100da3d8a02bc09b038200bc035914b00aa10bc02981c5010e015c174808c810f10bc01380b5033242cc03690ae80630ce401881c5004e021c3e187c522d2095c10e83070731015604d806b049200bc0e0825f04d21dfc1358027007a004c7d78055038605643b690491e920ce400a80cb02a10276977808d8ebe1e6202ac027007a004c0e0876d00a901b6977871880d7070404d80530d26455403b876d01e2009c01e801300ab03547c240538ee6026c017809d085e09ac02a808d01360274124802f004e00f400382a5004e00f41bb806b00a606bc0368042811b00bc04e842f013609ac02a86310199015604d825f004e00f400980df00aa051c046875f0eda1e62066c09b04d6079425e809d049200bc013803d000e0ddc00982a5029e01ac02982e902ee380c03686ad01b10276013803d013609ac349801322aa01cc06681470986037c2a9409b81360444013803d04fa028c13b809d0012045c10b948f030e03b4052800702f503b6013803d0026102c06d90d507b50276013803d022209f40d3802e8137009c01e876d282a044413e8027007a028c09182170136004c04e816501d90276088827d004e00f40518123042e026c009809d036a1d240ed80af05810276091876d0222009c01e80a306da4a840f4832b013a10ac0788138813b044413e8027007a028c09182170eda1a9c35582770702059c3aa811903b602741f6840d02c222ac97781f2842f1d0c2168009042e0e12091c76d0222009c01e80a30d4e09f43558013045200bc3c28009041e01040c381bd01e23e2c21782610bbe048a114c76d004e505401e421787020cac950421580461ea20f8c76d0271076e013803d002603b20e7c023005d06de0bd80d581aa052a0bdc027007a057c0244151805e009c01e8049029604c403681a9000e2094032414982aa018c1bf816e823b019417e816e82231dcc08e81b7004e00f4009827f0222199c35686a702920ad415482b3045205440a380af0aa611ac197842f005d0526013803d00260e1c130802e823b06dc013803d002609fc088811d0d5a052415a80ec8293009c3d4803d002605440a384ad26c608da08ec1b7004e00f4009827f0222047415a93eb02a21ab40e78552823b06dc013803d0026044436480f10c5a1ab4004811d0292054427b876d01f1052627d884b02e904460888027007a004c13f4111804e00f40098149022205ec0a48027007a004c06f92fd005e073e86a8027007a008c004807f014a045a0a4c027007a004c95a876d02921d7c013803d00263f8c7e88ff5000603c41b3828302950706004802e829305ec3368027007a) (ReplayFast.packedGroup 6 0x40f3806d015602e408894a71ece001409d826b0072077c0ae80d50269001601180b3022202ac05880810026051c0028773009d00169bb82e901b61b9a000c0430046000409680b30026007c0c693910d3600140468081004603d4000812d010e11c40598013006206cc13b8049040e0a845a192ad0fce43ac87194fb0bde2d1c00481d4806302040118045010e02cc009814708f601ec3af804100fa03da00fc08d0046000404384710062007c09b808104ee09ca00fc0230086020404380b3002600ec00f814708f601c40028075014201ec3b9875f026a04e403ec0992255007e0118081008a021c05980130126001400f403b811a02040118001025a021c23880b3002600ec0d9827705760a8405b807b1e8d00ee3b980d28047032404384af0002037401d86b5011a020400986bb00fa267404b80c5004601d4050875f00ca01043b98043026a03dc09c859d027609dc13980cf000603bc1648fe70b263da206ec087270d032603d80dd0192004c0468087000211c407c9063209e04ec28c8f1481bb0374378902a81bb03240468087000211c4811822f215e04ec3bb40c9810202cc00992f5095a051a040c01301020374064807b00620432064c0dd01020234043800108e2004c03d8131021a049c09e8ec321220324853412780f60234043800108e203740098127036504c603d80810026417206ec087095e008c0468087000211c40968097010204fc8634081811a021c00084710026020404b84af025a008c0fe86f501b904b6043900a810302340408131036601ec018812c8263023400986fb00f600c40fe4081802604c403d80808263004c03d90c90dea4182086c081218900060098001225201ec35580810c6a023409890c7218a0434011813f825a42b409d85191e4904c60098001225201ec35580810c6a023409886f520c2043401181fc8263004c000912900f61aac0408635011a4324086802301bb426c06390b08103020437686fb20c5020686386f120b90006040800101ba02343af808700ca0d7c3b08043026226dc7e380d28263023406840dd811a323a018c0b3011a00c2011c0b3011a008a059c0a100ea023406e80b30c7e04c40208480826301ec0a08131011a08da096c12d215a421401f8eb881bb010406e813102820234a88813780f608da06ec1370bd617a40988141011a07d499e80dc827b1bec0a240dd8902458c3208019000e15b204cc0dd01324972096c12d018e03a47574139800e01042f585e901ee16740694137826a01ec6b14131810e0234009889726aa45b4026884b0c6e025405980a10af604c409ac0530be104c60f383d907d625ec15c94fe825b3b24064909682533e4c0608fa0824703ec80d412183a602fa08ec11d1eb104667c680d71f21042673c8e7501e639ea062c0b10d91025e25780c5086e01043b6809702110316062801500f6001c3b68ecf0279031603d8013095e031408c876d021104767aa80c71ea10466023925a822f4edc21290e0822b01a40f5911a80030644000408b81160002088d217000104260a18000803f007c000410783c60002081c1a3000104060968000807300e400040f782d6000207ad393000100ce019800081e3040400040ed82e20002044c0890001026604c800081d70c1400040e1847e000206fc8330001037622e800081b71f6400040d9952a000206ac9db000103369ce8000819754f400040c38b8e000205cce99000102d67bf800081634f5400040afa4320002055d1f50001029e7ea8000814b183400040a38c460002050c6210001027e2d58000813b16f4000409b8b6a000204ac601000102362a88000810f153c00040818f42000203fc62b000101ee314800080eb1894000406d8c0a0002034c603000101962e48000808701ec000806504b600040218ac5017e153c009806900ea43a4036820a80eb00040218013017e153c5628ad321d201b606e945080870004032825b00262b14032804303da108c03a813f27ae43a40ca88d501ea1fdc036842b0842091c122406d800216cc03640759cc60004369813f21d2093c46b819501ea0e2c9e78a83239e16cc5444043958a019405f8013022a037c14680430da643a41fc88d701ea23a488a8aa3071a2a72034c069000101b62ac8aa880cb000428086e7017e153c56280131fba40ac0358065029a03d4873406b8f4e0002032c0bf01be04a2031c06300ca3afc0798ec680cb00fc07b90b880c7425475680bb2119017606b80e91d7d015e2e2800080a7014c00040558be2160405540538b8a023a020c5b3000100f60ba8090805f4f6c0004027833a0492010c99f0001006e7c78f95018e3e7200ac16901c229aa003c5bb000300bc013803d008209042138021000e006c0008013002a018c0a58b5906460e3c11d8370808305bc010885b00c500be01780218012006c0108027007a093400380010092005433b813080631a5c011c03122c1008600d8027007a004c14880090002071400381bd00821dc40524007876e0084003801b0002009c01e82270046036c0298215009205540af40538042001c10481388083014c0004031802601bc03a4021804e00f4009803121ba0082018c027007a004c92a40238046006c2038027007a004c15d819303de128a011c01b004e00f400980df222a0f7c86f802f0002)) (q (ReplayFast.packedGroup 6 0x6605f89b701a50046004805300ea028403d802b0082001c27585f1003200442b6870d0e121dd200cc00900a600ac050807509d617c400380650082015c0098025000211dc31c856d003202a406982128027014c03a80a1003a11dc239863909d6016a004c057000e004c03680df003e537423b93e70012001c02b8013003e11dc31c94dd00da03ac047802b001e0104032812500661d6c0518047003202a401788c3005900c6107872d142100be0078057000e007ca6e803122020194020802b011e03ac23b8639008e219400c806d09e6017402a802f00720414128820e808f007c03688bd0ada13fa00fc04d00a202aa009c0650016004c020812500ae023c015800f000e4cfc019876d0eb6028c3b2802d00c200740de920b003e0d6c23b8473032e0a1410081a50c720c840df837b0b3a0a9c08a8071023500b6001802d0b2603ec802403380260104092800f00ae0832016cf6d1ee2035c7b740138026015c003812b00d2037c02393e7006602b4112402b8056019497f8057000e4cfc02081bd07b20f9c1aa8cf7199634a439b8d36805707a41f083e70082019401681bb00ee00ac1c0402d87c20f9c1c1802b8eb6358a007c041000e015c027400b80ae0104003802d009e01640359397001600ac0248057001e012a02cc02d0077010402b9510801f01ac9cb80650082009c007402d80d64e5c005804900ae019c0359397001600ac0328041001e00b425e8342805b015c003933f00d64e5c005802b00920194020800f0072014499684770eea00b407880e10bfd00b60c691bb0802374a00dc1291f35002e057805900ae019401580490082003c003831304f6002c00d807f0432017a00dc06d010d002e02b806504de09ec189802b009201ac020800f000e1004092802d00da02d4070800b02661124110819d022601bc3738fa50036035c7cc402d8082015c032827b000e07fc10c802b00920194020800f00ae001c8e491a9007600b40e48073003603cc0608f9680b301ac015805880bf063401d802d034a07240b4801a80b311341318078805701ac032804100ae00ac00e81bd098e482a015c0650202012403580570082001c076844d0102004c0c6802b00d206f49db84030316041c02c85088093019402f80070082015c035807d2ac2113404182650092015c0fa408380d6019402f80070082015c03e9561037a045c3af8285019607d2010c00100410206035804100ca03fc0de407d8002066a02fc06b00be0c4c226405f8002015c2ab807500ca010400780070106017c07082c7014e1cfc8e8818d2362387ca4f840301a646a40c4850a80bf020c3ab804100ae4ed43af806b089a01d40008065001e001c042826f04c6017c224807900fe020403e8087819a10141e48132810701ac226800100ca0104007805701b2021413180790105021637381d701ca0214089408381b2000402b855700d61134029807501420194020800f04f6098c10c805f0eea01fc040807d03ce033405a84ef232603da03ec00100ae019400381ff00f90206373810f01ce07247b280fd1dd901f6020812500ca01f4007407f80d6010400391a9243a18e431a8e1f0eea029c3a8407d833a3ca203cc4c1276d01ce01d823303920462038c073021500e601c801e809300740de837d22021dd201cc0391852071c0e680e31f0d00e600f80491852072473d80d71ced007e01c801f1eae038c7ac405d809a13cc23b897b0c72016a015c0bf002a00ac7444059803a040a00fc039003e02ec7aa4031806242e476380e3215500ee01d811c8097042403c803f01763e3a024cea11d3e035c751402d831e00b406080f320e5010e0008013040500ce000804708ed00b683680d720d100ae79d81cd1fd100160168005005605b4003808300d2537402685e100fe1db4016c02b000a00b47598ebd01ae3b0a016c02d0176038c853402da16a03a484f402b800a01ec000804104360492012c05300ea028499a80510b0a13e4275804b026a18e4012815d013615b2012c05102ba22f4a78400580e20014012802b1d8601ec11a8041253500ae01f901c804b01c4002824b04a5001601980430056012403e8059243e41146a7805d2ac2323c7d1902506de0094404880d22d21f7c002858b014a166c04f88e309fe4cfc7af8ee92076325401686530c6a088c8b08333079100166479025243e4114ab08fa3004a203c3e38d4f000a42d402789c90b0a3c8c7af811f09bd016602c807d80864244038c0412a2100ce7fe821f006600348b08635013e11c2015ce3d1bf219ac01540598cd65444450800d013e11da021c04300933aa40208070808702ec021804900b2087c6a78005009e16147ad81c72ac23e7a02cc0490176353c2d18059000a404a02cd3350421012605d8d4f0092001402e80710b16027c2d085a3267e40947cf8fb52676487c02c865b20860dbc0128809101a45a43ef822311c606ac1998f5b02a62452038c007009f458c027848080bb026c04e80c322c6013e31a81d8809302fc04e81dc800b01d405084eb000a04d42cd8045a2c6120400c94bc808702ec844807b213100ee01d80d701e63d3a01dcf5701823d4a01cc1851cd500c602e8eb70176428a011c0010245007e07480d71cd500260098224800b0254050857b0269000600380650102008c05980870026) (q (ReplayFast.packedGroup 4 0x54007800b014201ec034800900ae01040038135008a0342008c019001e002c03d81e7002a0004004805700820194003801309de02e42048035002207d200cc00b00f6005400480570082001c044803501a1004e00580a1001e01a409a801500a601ec0208007002500563af804100ae002ca888001024a01ec0048065000608dc0cd801c80230f2492c400b8016015c020876d001205f2005c00900ae005404895610096004402b8041001200540488c81050a003c0038287055a019400c800b009602446408179276a018c1c2836914362a0c2a38a9e8033015c0208015000e010a00ac00900ae010410c80bc802305e40e581b11d11003e00c800f002a015c0208065017e001c0088043004d003e02b9561001d0056020801500ae544400740198076003a00ac00f0012015c02080070022012c050807500a633dc00b401381ee0574386812e8023003c0208218801f015c004800f0042004c008876d0035004e0088057001200843b680670022019405f80130eda00840078057000e008c0ff80150c5d004e03280bf0082067404581248023008400480570179003e010806500ae0104007819b0012015c05e876d00ae008a007c057007a0026015800f00ae010403280070012000403d8025024a004c00c80110ebe000c00ec5271ef1) (ReplayFast.packedGroup 3 0x2000c3b8877300ae010400380052036408407980bb2006068474a40058002000c3b8877300ae406c81080d7201d000600187710ee6015c020800104324a6c004800508da40aa004c00700ca010402b80a100ea014c0008003043200248b1800d090218d423b80450ee613b400c81348013458c006801703d6079c0f48121272200a2000c0010082049402b80030ee20832001c0570012002c03d801501a2002c007804100ae002400a8019002613bc0088001024a01ec032800719020864ab0916313924ed49c883850006034c01b80308033352c69d80c7007e350410c8c2c8027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33321 : (runProg 6 (evenMask 217) (s33321,get4 s33321 0) p33321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h56 h62 h64 h79 h80 h84 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s33321 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R (R Z7451 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z4729 u62 62) u126 126),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z6560,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z146,Z3741,Z7736,Z146⟩,⟨(R u84 Z1037 84),Z4952,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1812 u103 103),Z6082,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4050,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u56 Z1210 56),Z5159,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1969,Z6246,Z1969,Z1969⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4415 u62 62) u126 126),Z499,Z499⟩,⟨Z1408,(R (R Z5586 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u108 Z2175 108),Z6404,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7332,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R Z906 u20 20),Z4753,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1568 29),Z5954,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u108 Z2466 108),Z6596,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u84 Z183 84),Z3800,Z7772,(R u84 Z183 84)⟩,⟨Z1111,Z4997,Z1111,Z1111⟩,⟨(R Z1840 u44 44),Z6120,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2626,Z6831,Z2626,Z2626⟩⟩,⟨⟨Z363,Z4119,Z363,Z363⟩,⟨(R Z1251 u120 120),Z5436,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6284,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u124 Z2986 124),(R Z7151 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4468,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u124 Z1443 124),Z5642,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2223 108),Z6444,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3296 124),(R Z7376 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R Z7577 u64 64),(R u65 Z62 65)⟩,⟨(R Z959 u20 20),Z4815,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1641,Z5994,Z1641,Z1641⟩,⟨(R u113 Z2512 113),Z6660,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z3857,(R Z7811 u64 64),Z263⟩,⟨Z1147,(R (R Z5045 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1860,Z6156,Z1860,Z1860⟩,⟨Z2779,(R Z6862 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z392,(R (R Z4182 u62 62) u126 126),Z392,Z392⟩,⟨Z1328,Z5488,Z1328,Z1328⟩,⟨(R u56 Z2046 56),(R (R Z6314 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3031 124),(R (R Z7198 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4546 u62 62) u126 126),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5697,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u108 Z2283 108),Z6479,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3351,(R (R Z7411 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,(R Z7681 u64 64),(R u1 Z100 1)⟩,⟨(R u84 Z1020 84),Z4858,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1712,Z6040,Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z6712 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z290,Z3991,Z290,Z290⟩,⟨Z1183,Z5122,Z1183,Z1183⟩,⟨Z1942,Z6202,Z1942,Z1942⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6944 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4341,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,Z5533,Z1360,Z1360⟩,⟨(R u45 Z2095 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7286 u64 64),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4614 u62 62) u126 126),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1491 93),Z5742,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z6522,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3430,(R (R Z7432 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3500,(R (R Z7456 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4733,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1532 93),(R (R Z5845 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),(R Z6568 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3760,Z7743,(R Z164 u20 20)⟩,⟨(R u84 Z1041 84),Z4960,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1817 u103 103),Z6092,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z347 u79 79),Z4071,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u56 Z1217 56),(R (R Z5181 u62 62) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1974,Z6254,Z1974,Z1974⟩,⟨(R u113 Z2927 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z506,Z4421,Z506,Z506⟩,⟨Z1412,Z5597,Z1412,Z1412⟩,⟨Z2187,Z6414,Z2187,Z2187⟩,⟨(R (R Z3234 u47 47) u64 64),Z7345,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R (R Z7484 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u84 Z921 84),Z4757,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1583 93),Z5964,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 Z2478 108),Z6608,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z189,Z3830,Z7783,Z189⟩,⟨Z1128,Z5006,Z1128,Z1128⟩,⟨Z1848,Z6128,Z1848,Z1848⟩,⟨(R u84 Z2664 84),Z6843,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z372,Z4132,Z372,Z372⟩,⟨(R u93 Z1287 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z6294 u16 16) u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2999,(R (R Z7173 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z531 15),Z4492,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1447 84),Z5657,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2241,Z6452,Z2241,Z2241⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7394 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R Z7642 u64 64),(R u65 Z66 65)⟩,⟨(R u84 Z968 84),(R (R Z4824 u62 62) u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1655 u80 80),Z6008,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),Z6668,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z270,Z3875,(R Z7845 u64 64),Z270⟩,⟨Z1158,Z5089,Z1158,Z1158⟩,⟨Z1867,Z6172,Z1867,Z1867⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6873 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4187,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1344,Z5498,Z1344,Z1344⟩,⟨(R u56 Z2050 56),(R (R Z6320 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3035 124),(R Z7237 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z568,Z4552,Z568,Z568⟩,⟨(R u29 Z1472 29),Z5712,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6488,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3359,(R (R Z7415 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,Z7688,(R u65 Z115 65)⟩,⟨(R u84 Z1024 84),Z4867,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1735,Z6046,Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z6755,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z294,Z4002,Z294,Z294⟩,⟨Z1193,Z5132,Z1193,Z1193⟩,⟨Z1948,Z6214,Z1948,Z1948⟩,⟨(R (R Z2838 u103 103) u120 120),Z7022,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z471,(R (R Z4363 u62 62) u126 126),Z471,Z471⟩,⟨Z1370,(R (R Z5540 u62 62) u126 126),Z1370,Z1370⟩,⟨(R u109 Z2121 109),Z6354,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7296 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4652,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),Z5760,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R Z6532 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,(R (R Z7436 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R (R Z7462 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4739,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z5868 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6580,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z172,Z3764,Z7754,Z172⟩,⟨(R u93 Z1077 93),(R (R Z4977 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z6102,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4080,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1230,Z5419,Z1230,Z1230⟩,⟨(R u39 Z1984 39),Z6262,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2942,Z7099,Z2942,Z2942⟩⟩,⟨⟨Z510,Z4432,Z510,Z510⟩,⟨Z1419,Z5610,Z1419,Z1419⟩,⟨Z2205,Z6426,Z2205,Z2205⟩,⟨Z3244,Z7356,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z925 84),Z4799,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1604 u79 79),Z5974,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2497 49),Z6616,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R Z7793 u64 64),(R u65 Z221 65)⟩,⟨Z1137,Z5014,Z1137,Z1137⟩,⟨(R u108 Z1852 108),Z6138,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2693 49),Z6848,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4138,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1304,Z5459,Z1304,Z1304⟩,⟨(R u39 Z2037 39),(R (R Z6300 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z3021 u60 60),(R (R Z7189 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z546,(R (R Z4508 u62 62) u126 126),Z546,Z546⟩,⟨Z1451,Z5666,Z1451,Z1451⟩,⟨(R u108 Z2272 108),Z6460,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3320,(R (R Z7400 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,Z7661,(R u65 Z70 65)⟩,⟨(R u84 Z972 84),(R (R Z4836 u62 62) u126 126),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6020,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z6678,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨Z1169,Z5095,Z1169,Z1169⟩,⟨(R u109 Z1906 109),Z6180,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z6902 u16 16) u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R Z405 u80 80),Z4317,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1350,Z5511,Z1350,Z1350⟩,⟨Z2074,(R (R Z6331 u16 16) u80 80),Z2074,Z2074⟩,⟨Z3051,Z7249,Z3051,Z3051⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4581 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5720,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2306 45),Z6496,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3375,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,Z7697,(R u65 Z125 65)⟩,⟨(R u84 Z1028 84),(R (R Z4896 u62 62) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1759,Z6060,Z1759,Z1759⟩,⟨(R u113 Z2554 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z298,Z4010,Z298,Z298⟩,⟨Z1198,Z5139,Z1198,Z1198⟩,⟨Z1956,Z6222,Z1956,Z1956⟩,⟨(R u56 Z2844 56),Z7057,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z478,Z4370,Z478,Z478⟩,⟨Z1381,(R (R Z5549 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2144,Z6366,Z2144,Z2144⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z7301 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4686 u62 62) u126 126),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),Z6540,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3462,(R (R Z7441 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R (R Z7466 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4744,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z5915,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),Z6588,(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩⟩,⟨⟨(R u84 Z177 84),Z3793,(R Z7762 u64 64),(R u84 Z177 84)⟩,⟨Z1096,Z4985,Z1096,Z1096⟩,⟨Z1830,(R (R Z6110 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z6809,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z356,Z4094,Z356,Z356⟩,⟨(R u84 Z1238 84),(R (R Z5429 u62 62) u126 126),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u39 Z1996 39),Z6276,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2970 u60 60),Z7126,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4462 u62 62) u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5632,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6434,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3259,Z7366,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R Z7538 u64 64),(R u1 Z42 1)⟩,⟨Z934,Z4803,Z934,Z934⟩,⟨(R (R Z1629 u16 16) u64 64),Z5984,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z6624,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,Z3852,Z7806,Z247⟩,⟨Z1143,Z5022,Z1143,Z1143⟩,⟨Z1856,Z6150,Z1856,Z1856⟩,⟨(R u113 Z2720 113),(R Z6855 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z385,Z4162,Z385,Z385⟩,⟨Z1321,Z5467,Z1321,Z1321⟩,⟨Z2041,(R (R Z6308 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u124 Z3026 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4520,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u124 Z1455 124),Z5679,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6472,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3328,(R (R Z7407 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3672,Z7673,(R u1 Z90 1)⟩,⟨(R u84 Z1016 84),Z4849,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6032,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6696,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z286,Z3974,Z286,Z286⟩,⟨Z1175,(R (R Z5113 u62 62) u126 126),Z1175,Z1175⟩,⟨Z1931,Z6194,Z1931,Z1931⟩,⟨(R u39 Z2803 39),(R (R Z6937 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u65 Z434 65),Z4330,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5527,Z1356,Z1356⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6338 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3083 124),Z7266,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u108 Z595 108),Z4587,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1487 93),Z5733,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z6504,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3399,(R (R Z7428 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,Z7707,(R u65 Z129 65)⟩,⟨(R u84 Z1032 84),Z4911,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1763,Z6068,Z1763,Z1763⟩,⟨(R u113 Z2558 113),Z6771,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4042 u62 62) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1203,(R (R Z5146 u62 62) u126 126),Z1203,Z1203⟩,⟨Z1963,(R (R Z6236 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u56 Z2852 56),(R (R Z7070 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z491,Z4386,Z491,Z491⟩,⟨Z1400,(R (R Z5575 u62 62) u126 126),Z1400,Z1400⟩,⟨(R Z2159 u44 44),Z6386,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z719 u80 80),Z4692,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5800 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6552,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3467,(R (R Z7445 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z5 1)⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R Z4730 u62 62) u126 126),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1528 93),(R (R Z5816 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z6562,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z148,Z3756,Z7737,Z148⟩,⟨(R u84 Z1038 84),Z4954,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1813 u103 103),Z6084,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4051,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u56 Z1211 56),(R (R Z5163 u62 62) u126 126),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1971,Z6248,Z1971,Z1971⟩,⟨(R u49 Z2895 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z501,(R (R Z4416 u62 62) u126 126),Z501,Z501⟩,⟨Z1409,Z5592,Z1409,Z1409⟩,⟨(R u108 Z2176 108),Z6408,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7341,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R (R Z7479 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z907 u20 20),Z4754,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5956,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u108 Z2467 108),(R Z6598 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u84 Z184 84),Z3823,Z7774,(R u84 Z184 84)⟩,⟨Z1114,(R (R Z5000 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1845,Z6122,Z1845,Z1845⟩,⟨Z2628,Z6833,Z2628,Z2628⟩⟩,⟨⟨Z365,Z4120,Z365,Z365⟩,⟨(R u29 Z1255 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z6286,Z2030,Z2030⟩,⟨(R u124 Z2987 124),Z7158,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4470,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u84 Z1444 84),(R (R Z5645 u62 62) u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2224 108),(R Z6446 u64 64),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3297 124),Z7383,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,Z7607,(R u65 Z63 65)⟩,⟨(R Z960 u20 20),Z4816,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1650,Z5996,Z1650,Z1650⟩,⟨(R u113 Z2513 113),Z6662,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z265,Z3861,Z7833,Z265⟩,⟨Z1148,(R (R Z5049 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u108 Z1861 108),Z6162,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6869,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z395,(R (R Z4183 u62 62) u126 126),Z395,Z395⟩,⟨Z1335,(R (R Z5492 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u56 Z2047 56),(R (R Z6315 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3032 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4547 u62 62) u126 126),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1468 29),(R (R Z5700 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6480,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3352,(R (R Z7412 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R Z7684 u64 64),(R u1 Z102 1)⟩,⟨(R u84 Z1021 84),Z4859,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1723,(R (R Z6042 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z291,Z3992,Z291,Z291⟩,⟨Z1184,(R (R Z5125 u62 62) u126 126),Z1184,Z1184⟩,⟨Z1943,Z6204,Z1943,Z1943⟩,⟨(R Z2835 u120 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z459,Z4346,Z459,Z459⟩,⟨Z1362,Z5535,Z1362,Z1362⟩,⟨(R u45 Z2096 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3089 124),(R Z7291 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4615 u62 62) u126 126),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1492 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),Z6524,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R (R Z7457 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4736,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z5852 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z6570,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3761,Z7744,(R Z165 u20 20)⟩,⟨(R u29 Z1044 29),(R (R Z4964 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z6094,Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4074,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u56 Z1221 56),Z5182,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1975,Z6256,Z1975,Z1975⟩,⟨(R u113 Z2928 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z507,Z4422,Z507,Z507⟩,⟨Z1413,Z5599,Z1413,Z1413⟩,⟨Z2189,Z6416,Z2189,Z2189⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7352 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3586,(R (R (R Z7485 u16 16) u64 64) u80 80),Z35⟩,⟨(R u84 Z922 84),Z4758,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1590 93),Z5968,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2485 u80 80),Z6610,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z194,Z3837,Z7785,Z194⟩,⟨Z1133,Z5007,Z1133,Z1133⟩,⟨(R u108 Z1849 108),Z6130,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6844,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z374 u16 16),Z4134,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1292 93),Z5453,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2034 39),(R (R Z6295 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3011,Z7180,Z3011,Z3011⟩⟩,⟨⟨Z536,(R (R Z4505 u62 62) u126 126),Z536,Z536⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5658,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u108 Z2269 108),Z6454,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3317,(R Z7396 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,Z7644,(R u65 Z67 65)⟩,⟨(R u84 Z969 84),Z4825,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1656 u80 80),Z6010,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2517 113),(R Z6672 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z275,Z3880,Z275,Z275⟩,⟨Z1160,Z5090,Z1160,Z1160⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6174 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2785 u126 126),(R Z6877 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z402,Z4188,Z402,Z402⟩,⟨Z1345,(R (R Z5501 u62 62) u126 126),Z1345,Z1345⟩,⟨Z2067,(R (R Z6326 u16 16) u80 80),Z2067,Z2067⟩,⟨Z3038,Z7240,Z3038,Z3038⟩⟩,⟨⟨Z573,Z4556,Z573,Z573⟩,⟨(R u29 Z1474 29),(R (R Z5715 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z6490 u64 64),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3366,(R (R Z7419 u16 16) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,Z7689,(R u65 Z116 65)⟩,⟨(R u84 Z1025 84),(R (R Z4874 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1736,Z6050,Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z6756,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z295,Z4004,Z295,Z295⟩,⟨Z1195,Z5133,Z1195,Z1195⟩,⟨Z1951,Z6216,Z1951,Z1951⟩,⟨(R Z2839 u103 103),(R (R Z7038 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z472,(R (R Z4364 u62 62) u126 126),Z472,Z472⟩,⟨Z1374,Z5541,Z1374,Z1374⟩,⟨(R u109 Z2122 109),Z6358,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7297 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4666 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5772 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z6534,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,(R (R Z7438 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R (R Z7463 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4740,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z5879,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6582,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨(R u84 Z173 84),Z3765,Z7755,(R u84 Z173 84)⟩,⟨(R u93 Z1082 93),Z4978,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z6104,Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4083,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u84 Z1232 84),Z5420,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u39 Z1989 39),Z6264,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2946,Z7105,Z2946,Z2946⟩⟩,⟨⟨Z511,Z4442,Z511,Z511⟩,⟨Z1425,(R (R Z5615 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2209,Z6428,Z2209,Z2209⟩,⟨Z3246,(R Z7361 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R Z7511 u64 64),(R u1 Z39 1)⟩,⟨Z926,Z4800,Z926,Z926⟩,⟨Z1606,Z5976,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6618,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R Z7795 u64 64),(R u65 Z227 65)⟩,⟨Z1139,Z5015,Z1139,Z1139⟩,⟨(R u108 Z1853 108),Z6140,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2708 113),Z6851,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z4147,Z380,Z380⟩,⟨Z1307,(R (R Z5462 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z6302 u16 16) u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z3022 u60 60),(R (R Z7190 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z548,Z4511,Z548,Z548⟩,⟨(R u124 Z1452 124),(R (R Z5670 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6462,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3324,(R (R Z7402 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,Z7662,(R u65 Z71 65)⟩,⟨Z979,Z4838,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6024,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z6680,Z2522,Z2522⟩⟩,⟨⟨Z282,Z3884,Z282,Z282⟩,⟨Z1170,(R (R Z5100 u62 62) u126 126),Z1170,Z1170⟩,⟨(R u109 Z1917 109),Z6184,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z6932 u16 16) u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z406,Z4318,Z406,Z406⟩,⟨Z1353,(R (R Z5519 u62 62) u126 126),Z1353,Z1353⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6332 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3079 124),Z7251,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4582 u62 62) u126 126),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1484 93),(R (R Z5723 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6498,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3392,(R (R Z7423 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,Z7699,(R u65 Z126 65)⟩,⟨(R u84 Z1029 84),(R (R Z4903 u62 62) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1760,Z6062,Z1760,Z1760⟩,⟨(R u113 Z2555 113),Z6766,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z299,Z4012,Z299,Z299⟩,⟨Z1199,Z5141,Z1199,Z1199⟩,⟨Z1957,Z6224,Z1957,Z1957⟩,⟨(R u56 Z2846 56),Z7066,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z486,Z4378,Z486,Z486⟩,⟨Z1383,Z5550,Z1383,Z1383⟩,⟨Z2156,Z6368,Z2156,Z2156⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z7302 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4687 u62 62) u126 126),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1500,Z5782,Z1500,Z1500⟩,⟨Z2329,Z6546,Z2329,Z2329⟩,⟨Z3463,(R (R Z7442 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z883,Z4745,Z883,Z883⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5935,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z6590,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z179 84),Z3794,(R Z7765 u64 64),(R u84 Z179 84)⟩,⟨Z1106,Z4986,Z1106,Z1106⟩,⟨Z1831,(R (R Z6112 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R Z6828 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,(R (R Z4114 u62 62) u126 126),Z357,Z357⟩,⟨(R u84 Z1239 84),Z5430,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6278,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7137,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4463 u62 62) u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1440,(R (R Z5636 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u108 Z2217 108),Z6436,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3260,(R Z7369 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,Z7552,(R u1 Z43 1)⟩,⟨Z936,Z4804,Z936,Z936⟩,⟨(R (R Z1630 u16 16) u64 64),Z5988,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6654,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z256,Z3854,(R Z7807 u64 64),Z256⟩,⟨Z1144,(R (R Z5027 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1857,Z6152,Z1857,Z1857⟩,⟨Z2734,Z6857,Z2734,Z2734⟩⟩,⟨⟨Z386,Z4164,Z386,Z386⟩,⟨Z1322,(R (R Z5471 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u56 Z2042 56),(R (R Z6310 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3028 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4528,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u84 Z1456 84),(R (R Z5691 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6474,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3333,(R (R Z7408 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3674,Z7674,(R u1 Z91 1)⟩,⟨(R u84 Z1017 84),Z4850,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6034,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6698 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z287,Z3978,Z287,Z287⟩,⟨Z1177,Z5114,Z1177,Z1177⟩,⟨Z1936,Z6196,Z1936,Z1936⟩,⟨(R u39 Z2807 39),(R (R Z6938 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z440 65),Z4332,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,(R (R Z5530 u62 62) u126 126),Z1357,Z1357⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6340 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7267,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u108 Z600 108),Z4588,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1488 93),(R (R Z5736 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z6512,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3410,(R (R Z7429 u16 16) u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7711 u64 64),(R u65 Z130 65)⟩,⟨(R u84 Z1034 84),Z4916,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨Z2575,Z6773,Z2575,Z2575⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z4043 u62 62) u126 126),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1204,Z5150,Z1204,Z1204⟩,⟨Z1966,Z6238,Z1966,Z1966⟩,⟨(R u56 Z2853 56),(R (R Z7071 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z496,Z4388,Z496,Z496⟩,⟨Z1403,Z5576,Z1403,Z1403⟩,⟨(R u108 Z2164 108),Z6392,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7319 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4702 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),Z5801,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z6554,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3488,(R (R Z7447 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R (R Z7453 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z4731 u62 62) u126 126),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1529 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),Z6564,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z159,Z3758,(R Z7740 u64 64),Z159⟩,⟨(R u84 Z1039 84),Z4955,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1814 u103 103),Z6086,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z329,Z4062,Z329,Z329⟩,⟨Z1215,Z5172,Z1215,Z1215⟩,⟨Z1972,Z6250,Z1972,Z1972⟩,⟨Z2916,(R (R Z7078 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z502,Z4418,Z502,Z502⟩,⟨Z1410,Z5593,Z1410,Z1410⟩,⟨(R u108 Z2177 108),Z6410,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3211,(R Z7342 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,(R (R Z7481 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z908,Z4755,Z908,Z908⟩,⟨(R u93 Z1580 93),Z5958,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2472 108),(R Z6600 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z185,Z3826,(R Z7775 u64 64),Z185⟩,⟨Z1119,Z5001,Z1119,Z1119⟩,⟨(R u108 Z1846 108),Z6124,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6838 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z366,Z4130,Z366,Z366⟩,⟨(R u93 Z1281 93),Z5448,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2031 39),Z6288,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2988 124),(R Z7162 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z528,Z4475,Z528,Z528⟩,⟨Z1445,(R (R Z5652 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u108 Z2225 108),(R Z6448 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3300,(R Z7387 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7618,(R u65 Z64 65)⟩,⟨Z962,Z4817,Z962,Z962⟩,⟨(R Z1653 u80 80),Z5998,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2514 113),Z6664,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z267,Z3866,(R Z7836 u64 64),Z267⟩,⟨Z1154,(R (R Z5056 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u108 Z1862 108),Z6164,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6870,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z398,(R (R Z4184 u62 62) u126 126),Z398,Z398⟩,⟨Z1336,Z5494,Z1336,Z1336⟩,⟨Z2048,(R (R Z6316 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u124 Z3033 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z565,(R (R Z4548 u62 62) u126 126),Z565,Z565⟩,⟨(R u29 Z1469 29),Z5701,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6484,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3355,(R (R Z7413 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3688,(R Z7686 u64 64),(R u1 Z103 1)⟩,⟨(R u84 Z1022 84),Z4863,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1729,(R (R Z6043 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u49 Z2532 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z3994,Z292,Z292⟩,⟨Z1187,Z5126,Z1187,Z1187⟩,⟨Z1945,Z6210,Z1945,Z1945⟩,⟨(R (R Z2836 u103 103) u120 120),Z6951,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z460,Z4350,Z460,Z460⟩,⟨Z1368,Z5536,Z1368,Z1368⟩,⟨(R u109 Z2110 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7294 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4616 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z6528,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3439,(R (R Z7434 u16 16) u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R (R Z7459 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4737,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1552 u126 126),(R (R Z5855 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2409 109),Z6572,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3762,Z7746,(R Z166 u20 20)⟩,⟨(R u93 Z1070 93),Z4968,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z6096,Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4075,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u84 Z1228 84),(R (R Z5185 u62 62) u126 126),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1976,Z6258,Z1976,Z1976⟩,⟨(R u113 Z2933 113),Z7091,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z508,Z4426,Z508,Z508⟩,⟨Z1414,Z5603,Z1414,Z1414⟩,⟨Z2203,Z6418,Z2203,Z2203⟩,⟨(R Z3237 u47 47),Z7353,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R (R Z7486 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z923 84),Z4761,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1592 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z6612,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3842,(R Z7786 u64 64),(R u1 Z195 1)⟩,⟨Z1134,(R (R Z5010 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1850,Z6132,Z1850,Z1850⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6846,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4135,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1293 93),Z5457,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2035 39),(R (R Z6296 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3018,(R Z7187 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z541,(R (R Z4506 u62 62) u126 126),Z541,Z541⟩,⟨(R u124 Z1449 124),(R (R Z5661 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2270 108),Z6456,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3318,(R (R Z7398 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7651 u64 64),(R u65 Z68 65)⟩,⟨(R u84 Z970 84),Z4827,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1657 u80 80),Z6012,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2518 113),Z6674,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨Z1165,Z5091,Z1165,Z1165⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6176 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6880 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z403 u80 80),Z4314,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1347,Z5502,Z1347,Z1347⟩,⟨Z2069,(R (R Z6328 u16 16) u80 80),Z2069,Z2069⟩,⟨Z3043,(R Z7247 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z579,Z4567,Z579,Z579⟩,⟨(R u29 Z1476 29),Z5718,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2298 45),(R Z6492 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3372,(R (R Z7420 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,Z7691,(R u65 Z117 65)⟩,⟨(R u84 Z1026 84),(R (R Z4887 u62 62) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1737,Z6052,Z1737,Z1737⟩,⟨(R u113 Z2552 113),Z6758,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z296,Z4006,Z296,Z296⟩,⟨Z1196,(R (R Z5136 u62 62) u126 126),Z1196,Z1196⟩,⟨Z1953,Z6218,Z1953,Z1953⟩,⟨(R u56 Z2841 56),(R (R Z7053 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z475,Z4366,Z475,Z475⟩,⟨Z1377,Z5545,Z1377,Z1377⟩,⟨Z2133,Z6360,Z2133,Z2133⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7298 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z671,(R (R Z4667 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1497 93),(R (R Z5777 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z6536,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,(R (R Z7439 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R (R Z7464 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4741,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5899,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2435,Z6584,Z2435,Z2435⟩⟩,⟨⟨Z174,Z3767,Z7757,Z174⟩,⟨(R u93 Z1083 93),Z4979,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z6106,Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,⟨(R u84 Z1233 84),Z5421,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u39 Z1990 39),Z6270,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7117 u64 64),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z512,Z4444,Z512,Z512⟩,⟨(R (R Z1437 u20 20) u60 60),Z5616,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6430,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3257,Z7362,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z7517,(R u1 Z40 1)⟩,⟨Z927,Z4801,Z927,Z927⟩,⟨(R Z1627 u16 16),Z5980,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2506 113),Z6620,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,Z7803,(R u65 Z233 65)⟩,⟨Z1140,(R (R Z5019 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1854,Z6146,Z1854,Z1854⟩,⟨(R u113 Z2713 113),Z6852,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z382,Z4152,Z382,Z382⟩,⟨Z1309,Z5463,Z1309,Z1309⟩,⟨(R u39 Z2039 39),(R (R Z6304 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z3023 u60 60),(R (R Z7191 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z554,Z4512,Z554,Z554⟩,⟨(R u84 Z1453 84),Z5671,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2275 108),Z6464,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3325,(R (R Z7403 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3652,Z7663,Z88⟩,⟨Z980,Z4839,Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6028 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6692,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z284,Z3885,Z284,Z284⟩,⟨Z1172,Z5101,Z1172,Z1172⟩,⟨(R Z1920 u103 103),Z6186,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2796 56),(R (R Z6934 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4322,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z5521,Z1354,Z1354⟩,⟨(R Z2078 u103 103),(R (R Z6334 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 Z3080 124),Z7257,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z593,(R (R Z4583 u62 62) u126 126),Z593,Z593⟩,⟨(R u93 Z1485 93),Z5724,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z6500,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,(R (R Z7425 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R Z7704 u64 64),(R u65 Z127 65)⟩,⟨(R u84 Z1030 84),Z4909,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1761,Z6064,Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6769,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z4016,Z300,Z300⟩,⟨Z1200,Z5142,Z1200,Z1200⟩,⟨Z1961,Z6228,Z1961,Z1961⟩,⟨(R u56 Z2847 56),(R (R Z7068 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z488,Z4382,Z488,Z488⟩,⟨Z1386,(R (R Z5557 u62 62) u126 126),Z1386,Z1386⟩,⟨(R Z2157 u44 44),Z6378,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3100 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z714,(R (R Z4688 u62 62) u126 126),Z714,Z714⟩,⟨(R u29 Z1501 29),(R (R Z5788 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z6548,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3464,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3542,(R (R Z7474 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z904 u20 20),(R (R Z4749 u62 62) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1566 29),Z5939,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6592,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z180,Z3797,Z7770,Z180⟩,⟨Z1107,(R (R Z4989 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1834,Z6114,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6829,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z359,(R (R Z4115 u62 62) u126 126),Z359,Z359⟩,⟨Z1241,Z5432,Z1241,Z1241⟩,⟨(R (R u39 Z1999 39) u47 47),Z6280,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u124 Z2975 124),(R Z7144 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4464 u62 62) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1441 84),Z5638,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 Z2219 108),Z6440,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3261,Z7371,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,Z7567,(R u1 Z44 1)⟩,⟨(R Z957 u20 20),(R (R Z4811 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5990,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6656,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z261,Z3855,Z7808,Z261⟩,⟨Z1145,(R (R Z5040 u62 62) u126 126),Z1145,Z1145⟩,⟨(R u108 Z1858 108),Z6154,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2750 56),Z6858,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z389,Z4167,Z389,Z389⟩,⟨Z1323,Z5474,Z1323,Z1323⟩,⟨(R u56 Z2044 56),(R (R Z6311 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3029 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4532,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5693,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u108 Z2281 108),Z6476,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3335,(R (R Z7409 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,(R Z7677 u64 64),(R u1 Z92 1)⟩,⟨(R u84 Z1018 84),Z4852,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6036,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6700 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z288,Z3979,Z288,Z288⟩,⟨Z1180,Z5117,Z1180,Z1180⟩,⟨Z1937,Z6198,Z1937,Z1937⟩,⟨Z2828,(R (R Z6941 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z441 65),Z4334,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,Z5531,Z1358,Z1358⟩,⟨(R Z2082 u120 120),(R (R Z6342 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3085 124),(R Z7271 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u108 Z601 108),Z4595,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1489 93),Z5738,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z6516,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3422,(R (R Z7430 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z139,Z3737,(R Z7726 u64 64),Z139⟩,⟨(R u84 Z1035 84),(R (R Z4919 u62 62) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u39 Z1770 39),Z6078,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2576 49),(R Z6778 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4044 u62 62) u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u56 Z1205 56),(R (R Z5155 u62 62) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1967,Z6242,Z1967,Z1967⟩,⟨(R u56 Z2856 56),(R (R Z7073 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z497,(R (R Z4413 u62 62) u126 126),Z497,Z497⟩,⟨Z1406,(R (R Z5579 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u108 Z2166 108),(R Z6398 u64 64),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7320,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4703 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5805 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6556,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3489,(R (R Z7448 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3498,(R (R Z7455 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z4732 u62 62) u126 126),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1531 93),Z5842,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R Z6566 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3759,Z7742,(R Z162 u20 20)⟩,⟨(R u84 Z1040 84),Z4959,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1815,Z6090,Z1815,Z1815⟩,⟨(R u49 Z2588 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z332,Z4070,Z332,Z332⟩,⟨(R u56 Z1216 56),(R (R Z5176 u62 62) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1973,Z6252,Z1973,Z1973⟩,⟨(R u113 Z2921 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z504,Z4420,Z504,Z504⟩,⟨Z1411,(R (R Z5596 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2182,Z6412,Z2182,Z2182⟩,⟨(R (R Z3232 u47 47) u64 64),Z7344,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R u84 Z920 84),Z4756,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1581 93),Z5960,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2473 108),Z6606,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3829,Z7782,(R u84 Z186 84)⟩,⟨Z1124,Z5002,Z1124,Z1124⟩,⟨Z1847,Z6126,Z1847,Z1847⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6840,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z369,Z4131,Z369,Z369⟩,⟨(R u93 Z1286 93),Z5449,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2032 39),(R Z6292 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2997 u126 126),(R Z7166 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u15 Z530 15),Z4476,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u124 Z1446 124),Z5654,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2235,Z6450,Z2235,Z2235⟩,⟨(R u124 Z3309 124),(R Z7391 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7641,(R u65 Z65 65)⟩,⟨(R u84 Z967 84),Z4819,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1654,Z6000,Z1654,Z1654⟩,⟨(R u113 Z2515 113),Z6666,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z268,Z3868,(R Z7839 u64 64),Z268⟩,⟨Z1155,Z5088,Z1155,Z1155⟩,⟨Z1863,(R Z6168 u64 64),Z1863,Z1863⟩,⟨(R Z2783 u120 120),Z6872,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4186,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1341,(R (R Z5497 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u56 Z2049 56),(R (R Z6318 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3034 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z567,Z4550,Z567,Z567⟩,⟨(R u29 Z1470 29),(R (R Z5707 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2286 108),Z6486,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3357,(R (R Z7414 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R Z7687 u64 64),(R u1 Z104 1)⟩,⟨(R u84 Z1023 84),(R (R Z4866 u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1730,(R (R Z6044 u16 16) u80 80),Z1730,Z1730⟩,⟨(R u113 Z2549 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z293,Z3998,Z293,Z293⟩,⟨Z1192,Z5127,Z1192,Z1192⟩,⟨Z1946,Z6212,Z1946,Z1946⟩,⟨(R (R Z2837 u103 103) u120 120),Z7012,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z465,(R (R Z4362 u62 62) u126 126),Z465,Z465⟩,⟨Z1369,Z5537,Z1369,Z1369⟩,⟨(R u109 Z2115 109),Z6350,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3091 124),(R (R Z7295 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4619,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5759 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R Z6530 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,(R (R Z7435 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4738,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,(R (R Z5862 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u109 Z2411 109),Z6578,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3763,(R Z7747 u64 64),(R Z167 u20 20)⟩,⟨(R u93 Z1076 93),Z4969,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,(R Z6098 u64 64),Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4078,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1229,(R (R Z5192 u62 62) u126 126),Z1229,Z1229⟩,⟨(R u39 Z1983 39),Z6260,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2934 113),Z7096,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z509,Z4431,Z509,Z509⟩,⟨Z1416,(R (R Z5606 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2204,Z6420,Z2204,Z2204⟩,⟨Z3242,Z7354,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z924 84),(R (R Z4766 u62 62) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1594 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),Z6614,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3843,(R Z7790 u64 64),(R Z218 u13 13)⟩,⟨Z1135,Z5011,Z1135,Z1135⟩,⟨Z1851,Z6134,Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R Z6847 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4136,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1299 93),Z5458,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z6298 u16 16) u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z3020 u60 60),(R (R Z7188 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z542,(R (R Z4507 u62 62) u126 126),Z542,Z542⟩,⟨(R u84 Z1450 84),Z5662,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6458,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3319,(R (R Z7399 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R Z7659 u64 64),(R u65 Z69 65)⟩,⟨(R u84 Z971 84),Z4831,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1658 u80 80),Z6016,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2519 113),Z6676,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨Z1167,Z5093,Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z6178,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R (R Z6886 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z404 u80 80),Z4316,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1348,(R (R Z5508 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2071,(R (R Z6330 u16 16) u80 80),Z2071,Z2071⟩,⟨Z3044,Z7248,Z3044,Z3044⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4568,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1477 29),Z5719,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6494,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,(R (R Z7421 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,Z7692,(R u65 Z118 65)⟩,⟨(R u84 Z1027 84),(R (R Z4892 u62 62) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1749,Z6054,Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z6763 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z297,Z4008,Z297,Z297⟩,⟨Z1197,Z5137,Z1197,Z1197⟩,⟨Z1954,Z6220,Z1954,Z1954⟩,⟨(R u56 Z2843 56),Z7055,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z476,Z4368,Z476,Z476⟩,⟨Z1380,Z5546,Z1380,Z1380⟩,⟨Z2136,Z6362,Z2136,Z2136⟩,⟨(R u124 Z3096 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4668 u62 62) u126 126),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1498 93),Z5778,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),Z6538,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,(R (R Z7440 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R (R Z7465 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4742,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),Z5907,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6586,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z175 84),Z3773,(R Z7758 u64 64),(R u84 Z175 84)⟩,⟨Z1095,Z4981,Z1095,Z1095⟩,⟨Z1828,Z6108,Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R Z6805 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,Z4088,Z354,Z354⟩,⟨Z1235,Z5426,Z1235,Z1235⟩,⟨(R u39 Z1993 39),Z6272,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7120,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4461 u62 62) u126 126),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5623 u62 62) u126 126),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6432,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3258,Z7364,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7530 u64 64),(R u1 Z41 1)⟩,⟨Z929,Z4802,Z929,Z929⟩,⟨(R Z1628 u64 64),Z5982,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2507 113),Z6622,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z3850,Z7804,Z244⟩,⟨Z1142,Z5020,Z1142,Z1142⟩,⟨(R u108 Z1855 108),Z6148,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2719 113),Z6854,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z383,Z4156,Z383,Z383⟩,⟨Z1310,Z5464,Z1310,Z1310⟩,⟨(R u56 (R u39 Z2040 39) 56),(R (R Z6306 u16 16) u80 80),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R Z3024 u60 60),(R (R Z7192 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z558,Z4516,Z558,Z558⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5678 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6470,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3326,(R (R Z7406 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,(R Z7666 u64 64),(R u1 Z89 1)⟩,⟨Z988,(R (R Z4847 u62 62) u126 126),Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6030,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6694,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z285,Z3886,Z285,Z285⟩,⟨Z1173,Z5104,Z1173,Z1173⟩,⟨Z1924,Z6192,Z1924,Z1924⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z6935 u16 16) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z429 u13 13),Z4326,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1355,Z5522,Z1355,Z1355⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6336 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7259,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z594,(R (R Z4584 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1486 93),Z5732,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z6502,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,(R (R Z7426 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,Z7706,(R u65 Z128 65)⟩,⟨(R u84 Z1031 84),Z4910,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1762,Z6066,Z1762,Z1762⟩,⟨(R u113 Z2557 113),Z6770,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4028,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1201,Z5143,Z1201,Z1201⟩,⟨Z1962,(R (R Z6234 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u56 Z2850 56),(R (R Z7069 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z489,Z4384,Z489,Z489⟩,⟨Z1394,(R (R Z5570 u62 62) u126 126),Z1394,Z1394⟩,⟨(R Z2158 u44 44),Z6382,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3105,(R (R Z7305 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z718 u80 80),Z4691,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1502 29),Z5796,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z6550,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3465,(R (R Z7444 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3543,(R (R Z7477 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z905 u20 20),Z4750,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5947,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z6594,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u84 Z181 84),Z3799,Z7771,(R u84 Z181 84)⟩,⟨Z1108,Z4991,Z1108,Z1108⟩,⟨Z1837,Z6118,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6830,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,(R (R Z4116 u62 62) u126 126),Z360,Z360⟩,⟨(R u84 Z1244 84),Z5434,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6282,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u124 Z2976 124),Z7150,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z522,Z4466,Z522,Z522⟩,⟨Z1442,(R (R Z5641 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u108 Z2220 108),Z6442,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3263,Z7372,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,Z7576,(R u1 Z45 1)⟩,⟨(R Z958 u20 20),Z4814,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5992,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6658,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,Z3856,Z7809,Z262⟩,⟨Z1146,Z5042,Z1146,Z1146⟩,⟨(R u108 Z1859 108),Z6155,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2770,Z6861,Z2770,Z2770⟩⟩,⟨⟨Z391,Z4171,Z391,Z391⟩,⟨Z1327,(R (R Z5479 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2045,(R (R Z6312 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u124 Z3030 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z562,(R (R Z4545 u62 62) u126 126),Z562,Z562⟩,⟨(R u124 Z1458 124),(R (R Z5696 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6478,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3339,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3680,Z7678,(R u1 Z99 1)⟩,⟨(R u84 Z1019 84),(R (R Z4857 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6038,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6704,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z289,Z3990,Z289,Z289⟩,⟨Z1181,Z5121,Z1181,Z1181⟩,⟨Z1940,Z6200,Z1940,Z1940⟩,⟨Z2831,(R (R Z6943 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),Z4336,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,Z5532,Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7278,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u108 Z606 108),Z4596,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1490 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z6520,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3427,(R (R Z7431 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3738,Z7733,Z141⟩,⟨(R u84 Z1036 84),Z4920,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1789,Z6080,Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4047,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1209,Z5158,Z1209,Z1209⟩,⟨Z1968,Z6244,Z1968,Z1968⟩,⟨(R u56 Z2859 56),(R (R Z7074 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z498,(R (R Z4414 u62 62) u126 126),Z498,Z498⟩,⟨Z1407,Z5580,Z1407,Z1407⟩,⟨(R u108 Z2173 108),Z6402,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7323,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z722,(R (R Z4704 u62 62) u126 126),Z722,Z722⟩,⟨(R u29 Z1508 29),Z5806,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z6558,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3491,(R (R Z7449 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33321 ok33321)
