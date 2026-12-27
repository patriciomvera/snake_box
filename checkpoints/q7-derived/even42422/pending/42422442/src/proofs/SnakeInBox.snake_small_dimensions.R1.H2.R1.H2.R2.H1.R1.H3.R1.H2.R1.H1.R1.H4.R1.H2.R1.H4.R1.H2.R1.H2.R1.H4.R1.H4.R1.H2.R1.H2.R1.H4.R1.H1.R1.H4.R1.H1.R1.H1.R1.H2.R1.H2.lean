import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s39160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 738668409583337486) (lf 57349)) (node (lf 3825541157) (lf 918841539252813888) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 7084333445201925619756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 738675560569667598) (lf 7047258149) (lf 7047258149))) (node (node (lf 73735) (lf 3490145) (lf 882795692287361060) (lf 73735)) (node (lf 532521) (lf 17046683715) (lf 532521) (lf 532521)) (node (lf 990904631520952460) (lf 8265006131814288850990) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224444023324234301610) (lf 1044926383417786406) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 1134992876326379548) (lf 1044953867785797712) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 8855401011470265925660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 8265105215404137693238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584161873) (lf 1130534362850115672) (lf 7584161873) (lf 7584161873))) (node (node (lf 10551960965571011592206) (lf 963864889196724268) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 9372026940224896368670) (lf 4362592303) (lf 4362592303)) (node (lf 1810637) (lf 9298240000213807661152) (lf 1810637) (lf 1810637)) (node (lf 141304224719085) (lf 882780299124572168) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597579) (lf 3506491) (lf 140747018469390) (lf 1597579)) (node (lf 15772016811) (lf 1080973874818842696) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 8264961094718503436332) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 1130538755930636302) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3244399) (lf 1044926379995037734) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 819740897712603164) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978770662473870) (lf 9298167915131978907694) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307900154029) (lf 1130537659237564472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5838725143) (lf 900806791725080606) (lf 1153051262549065832) (lf 5838725143)) (node (lf 12886417588) (lf 1008893184392364062) (lf 12886417588) (lf 12886417588)) (node (lf 9076798002144061571222) (lf 112163071557696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 5460866824533992112136) (lf 16577880243) (lf 16577880243))) (node (node (lf 123158188507292) (lf 900827139535339566) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819226783) (lf 819750793317302312) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 747682759421771784) (lf 15101321375) (lf 15101321375)) (node (lf 9445881521099734106334) (lf 8707836055084459556872) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 140747421122580) (lf 10000343173)) (node (lf 1062952877763674252) (lf 1135019264605519939) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906121) (lf 8265060173910305767468) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 1044920335768289302) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 3391869) (lf 1153030368606601272) (lf 918828891447050372)) (node (lf 134702859460757) (lf 9297933718055750565916) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309215443) (lf 8265042163909842763828) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007367613317292) (lf 1130537660042870852) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1543675913) (lf 1135014319085289502) (lf 1543675913) (lf 1543675913)) (node (lf 1564827) (lf 8264925058224903012382) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 8855401035659521736776) (lf 761939) (lf 761939)) (node (lf 1135041812513980596) (lf 5534689829625983565832) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99517413499013) (lf 1144021519413788718) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 1080963973643681832) (lf 1614019) (lf 1614019)) (node (lf 141302345474265) (lf 1071941932593037320) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157564759124345024) (lf 6789140486433576091660) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 1062931982679932950) (lf 4764852231)) (node (lf 131404458745999) (lf 15033172035) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 9372080991117006307372) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960348811304) (lf 1130531060825522212) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1006739465) (lf 783715955829489692) (lf 1062957271447371844) (lf 1006739465)) (node (lf 135802102669491) (lf 100066027552796) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832672917) (lf 138550545711156) (lf 14832672917) (lf 14832672917)) (node (lf 140203773485231) (lf 140754334302278) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286299) (lf 1335336) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 8855337962174994251806) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 123158993305676) (lf 2056403) (lf 2056403)) (node (lf 1144050111280365750) (lf 8707601867903835865096) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 127005338427527) (lf 864791194952532022) (lf 127005338427527) (lf 127005338427527)) (node (lf 13758931077) (lf 1135019264605519912) (lf 13758931077) (lf 13758931077)) (node (lf 1876131) (lf 828747552983023628) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 8560262104693537964044) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 747675608838094862) (lf 548883)) (node (lf 57728185999397) (lf 12886237248) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 95669054717996) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 1130504671069667342) (lf 7852564549) (lf 7852564549))) (node (node (lf 9195012228) (lf 3195235) (lf 1062939679261327396) (lf 9195012228)) (node (lf 11216124835161132335144) (lf 1144052856904466556) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1062970472097415308) (lf 7527172397661583638574) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792478765) (lf 1130534359494672422) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10182836931262867980292) (lf 1144021518205829148) (lf 1062977062656868432) (lf 10182836931262867980292)) (node (lf 3825655861) (lf 9298167905236374257692) (lf 3825655861) (lf 3825655861)) (node (lf 135804653084887) (lf 123157516910646) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303419347177) (lf 140754334449752) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12819095703) (lf 11544059948) (lf 12819095703) (lf 12819095703)) (node (lf 4228309023) (lf 783720896249823272) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 138554572243056) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 1153029265873731592) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1089541) (lf 3440961) (lf 6789077440436839301140) (lf 1089541)) (node (lf 7315234853) (lf 1135017070347386952) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874249) (lf 7527136367765052981292) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 882790749048438804) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167620109) (lf 3178869) (lf 8707908129171172032550) (lf 5167620109)) (node (lf 93091568025198314593337364) (lf 963856087935942684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 139649654702126) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091597) (lf 1130512371275055172) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118208171532435) (lf 918841536971112478) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007677) (lf 1144001175226744862) (lf 1007677) (lf 1007677)) (node (lf 1777753) (lf 9298122889031309770816) (lf 1777753) (lf 1777753)) (node (lf 68727329415221) (lf 630578719991365640) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 303139) (lf 1008901984982138926) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 1008901980485435432) (lf 4362575929) (lf 4362575929)) (node (lf 2089183) (lf 882790748243132424) (lf 2089183) (lf 2089183)) (node (lf 9408965512754617893054) (lf 9076861008551869251592) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 738672807629848598) (lf 11074117765)) (node (lf 4228243495) (lf 1144026468625399884) (lf 4228243495) (lf 4228243495)) (node (lf 8560262138234951729288) (lf 8265105209906579554348) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 140754333909014) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3539325) (lf 1107986671322398776) (lf 1171471)) (node (lf 9002857885867424759956) (lf 7527055294175667142684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449555) (lf 7896125296833490157620) (lf 16443449555) (lf 16443449555)) (node (lf 69826438291503) (lf 140750642700356) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5972877321) (lf 94560953106467) (lf 5972877321) (lf 5972877321)) (node (lf 2056371) (lf 98966650126366) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 9371954905720602493000) (lf 680011) (lf 680011)) (node (lf 65428660084791) (lf 1153002877594271752) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1026915284114751620) (lf 864790088998453300) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 963875879145439272) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 1107970729612066824) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 8707691942095406694412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 1153052356557783062) (lf 9597689991)) (node (lf 1071961176664260750) (lf 16107462768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344237589254090412032012) (lf 8264952088618760306734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110461640) (lf 1130537657895387172) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5435940873) (lf 864776894858919964) (lf 1153040265016705092) (lf 5435940873)) (node (lf 135802102669479) (lf 8855301932278463594524) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854691476) (lf 7527136373262611120182) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16040911023) (lf 138004279394384) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286173) (lf 139648916504616) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 8855355976573503766558) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 138552156323916) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 7969741112153366380552) (lf 1024123) (lf 1024123))) (node (node (lf 1035927981061849222) (lf 918834384642531382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027664485213765386246) (lf 1135024762163740712) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892515) (lf 891797947766325260) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 6051207674188580175886) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 9076626824669780443150) (lf 1335429)) (node (lf 7046766601) (lf 1135014321366990912) (lf 7046766601) (lf 7046766601)) (node (lf 44535120453641) (lf 8264952087519248678956) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 1130512367651176462) (lf 16443580645) (lf 16443580645))) (node (node (lf 13422895238) (lf 3211625) (lf 140748494864420) (lf 13422895238)) (node (lf 12148170899) (lf 6715326497336932417564) (lf 12148170899) (lf 12148170899)) (node (lf 14966907023) (lf 9298077843139431333934) (lf 14966907023) (lf 14966907023)) (node (lf 68726792233005) (lf 1130511270958104632) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626117) (lf 774706001822973982) (lf 1099008059235991632) (lf 99516339626117)) (node (lf 4362543157) (lf 138548935098396) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 9298239977124063477814) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753663541484) (lf 140754334580840) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 8191210140077751713934) (lf 1144008874291871788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 918828887084204072) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 698134917183275016) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 8707754990291166740488) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 738671708118220820) (lf 4630585349)) (node (lf 130303739125925) (lf 1008918477656555596) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 105564659515436) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 1044920335634071572) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093899) (lf 3162487) (lf 7969876246530466807864) (lf 112710479093899)) (node (lf 99517816152213) (lf 1134992876326158364) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 100067638165556) (lf 6510223433) (lf 6510223433)) (node (lf 139104127590573) (lf 972885282054144068) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782210711) (lf 1080953531370700830) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 8264916051025648255006) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288969) (lf 131954281152576) (lf 6510288969) (lf 6510288969)) (node (lf 1675407238955302964) (lf 9076428662987640897544) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 1351843) (lf 11678277678) (lf 1351843) (lf 1351843)) (node (lf 12953559225) (lf 1144009971319816232) (lf 12953559225) (lf 12953559225)) (node (lf 12986944728738600517712) (lf 85221278613512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904033) (lf 6789041407241773760524) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 7305739397988488773654) (lf 13221798021)) (node (lf 7449468943) (lf 14362632278) (lf 7449468943) (lf 7449468943)) (node (lf 12175328511995280900106) (lf 8855446056262632734764) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908841) (lf 882795697320525860) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3441023) (lf 1153049060304551992) (lf 96217938911371)) (node (lf 1499191) (lf 9297942725255005323292) (lf 1499191) (lf 1499191)) (node (lf 16443400341) (lf 9298077846437966217268) (lf 16443400341) (lf 16443400341)) (node (lf 132507192090799) (lf 972886381565771846) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5973155861) (lf 109964249595944) (lf 5973155861) (lf 5973155861)) (node (lf 9224227824150015983770) (lf 8264961087021922041886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 138551887888456) (lf 1810635) (lf 1810635)) (node (lf 140204310421719) (lf 7969669054559328321544) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30239724216359) (lf 963869287243235380) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940559313576148996) (lf 963880277192015912) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942183) (lf 698136016963354636) (lf 942183) (lf 942183)) (node (lf 3449251) (lf 7969876222341210996748) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3473755) (lf 7969741127546529169444) (lf 10134610055)) (node (lf 385069) (lf 1135039055815114819) (lf 385069) (lf 385069)) (node (lf 100344827939109294114897932) (lf 7527091332868290822190) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957033582792) (lf 828753601303609382) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 663565) (lf 918820090991370268) (lf 1062958370958999622) (lf 663565)) (node (lf 135801968418967) (lf 109961632350236) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 9298023804341949300790) (lf 1761367) (lf 1761367)) (node (lf 62129856946281) (lf 138004682096720) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478164998020038606860) (lf 810742495423397932) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 8855401012569777553438) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 9298167937122211463254) (lf 6510321693) (lf 6510321693)) (node (lf 2056435) (lf 7231952413996934955016) (lf 2056435) (lf 2056435))) (node (node (lf 22542605918217) (lf 12214362166) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430052551) (lf 1135030259721961512) (lf 14430052551) (lf 14430052551)) (node (lf 1990851) (lf 1044920335097200652) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 675618014800035854) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 9076689875064563744782) (lf 1335431)) (node (lf 11745468587) (lf 918844288233209928) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 9371756731943835041836) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 1130531059349127182) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3195245) (lf 828753596270444582) (lf 11476770955)) (node (lf 16308920467) (lf 9371657643955939688476) (lf 16308920467) (lf 16308920467)) (node (lf 122059348295822) (lf 9298122879135705120814) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507057873101) (lf 1130522266074546232) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 810733704834072708) (lf 810734798842003486) (lf 8707908156658962727000) (lf 810733704834072708)) (node (lf 105565532897460) (lf 783713199668396062) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804653068439) (lf 7527172407557188288576) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577896691) (lf 140753864188020) (lf 16577896691) (lf 16577896691))) (node (node (lf 15101075613) (lf 819750800632234030) (lf 15101075613) (lf 15101075613)) (node (lf 17114341567) (lf 11543085096) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 698139315229851656) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 1062924286098538504) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 7969876226739257507860) (lf 2483200005)) (node (lf 130303739076749) (lf 1080976073842098252) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 8265042159511796252716) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 882790749182656534) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 3449251) (lf 891813886658396216) (lf 112711552835717)) (node (lf 134702859493557) (lf 6715389547731715719196) (lf 134702859493557) (lf 134702859493557)) (node (lf 12470512451469747699730) (lf 8855301945472603127860) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9298240007368016167084) (lf 1062957274601717828) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963870386419851410) (lf 10603749406) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548443) (lf 9371720695450234617886) (lf 1548443) (lf 1548443)) (node (lf 123709622509769) (lf 9372081002112122585152) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549861) (lf 639585919246123016) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351717) (lf 1135002771931029550) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1135006070465789992) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 1044920334828765192) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224686273) (lf 1152999579327774732) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1543577607) (lf 3539277) (lf 1153022669743390742) (lf 1543577607)) (node (lf 131403384971431) (lf 1135024766928781398) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925323) (lf 131952938975276) (lf 1925323) (lf 1925323)) (node (lf 13282160193960349040712) (lf 90170356006948) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671480967) (lf 711654507528044572) (lf 8560181070686570725444) (lf 10671480967)) (node (lf 93694038668630720082395158) (lf 98966515908636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443449541) (lf 9371954894725486215220) (lf 16443449541) (lf 16443449541)) (node (lf 17114734831) (lf 1130533262130511942) (lf 17114734831) (lf 17114734831))) (node (node (lf 1261056277933637640) (lf 117660831105064) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4362575901) (lf 8855301933377975222302) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 8855401037858544992332) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 6789140484234552836104) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811120682653817520134) (lf 12080144436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 1135017065582231592) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 738675560435449868) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 972854491232206860) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 828752496758816804) (lf 13355901063)) (node (lf 368681) (lf 16912769148) (lf 368681) (lf 368681)) (node (lf 130306960629957) (lf 100067235512366) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 891803996086911014) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 1080971123422527516) (lf 8707836089169320017990) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8855355975473992138780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 7896125297933001785398) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584211049) (lf 17181925456) (lf 7584211049) (lf 7584211049))) (node (node (lf 14832345229) (lf 878307491996762156) (lf 14832345229) (lf 14832345229)) (node (lf 16980091053) (lf 123155906297886) (lf 16980091053) (lf 16980091053)) (node (lf 1843421) (lf 9372026971011221946454) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675347516) (lf 8560117987306438590472) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7046766631) (lf 1144014369366499382) (lf 7046766631) (lf 7046766631)) (node (lf 118210990497927) (lf 1144046255204073512) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 1071941932861472780) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 6125057700878335901710) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 7969732108252646506510) (lf 286725)) (node (lf 2751766537) (lf 963875879145463872) (lf 2751766537) (lf 2751766537)) (node (lf 1646665) (lf 7895990184446622285868) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1130493675953225742) (lf 7852630117) (lf 7852630117))) (node (node (lf 335881) (lf 3514795) (lf 891802891542118436) (lf 335881)) (node (lf 7583834153) (lf 17047249022) (lf 7583834153) (lf 7583834153)) (node (lf 1062962225558880396) (lf 8855301942174068244526) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941613) (lf 1130531060959739942) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 1062968266563715152) (lf 1220629)) (node (lf 9076653868811560468630) (lf 117658213859356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 8855401025763917086774) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 1130537661385048152) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777399830) (lf 1080958479508570156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 138549069316126) (lf 4362592287) (lf 4362592287)) (node (lf 2072797) (lf 138553498501216) (lf 2072797) (lf 2072797)) (node (lf 141304224653501) (lf 7969876220142187741192) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335443) (lf 3350935) (lf 9076770939857856561166) (lf 1335443)) (node (lf 8633859947400709554314) (lf 13422362691) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 100067101294636) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 140754333843470) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 3285391) (lf 1062940778772955174) (lf 1155085)) (node (lf 64325255864341) (lf 864776894657396764) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 131953073193006) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091621) (lf 1130538758749208632) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838921751) (lf 900827138461597726) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 1080950779504033822) (lf 516157) (lf 516157)) (node (lf 9076770979996205891734) (lf 9298077853035035983936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16309182643) (lf 5534653800828964536328) (lf 16309182643) (lf 16309182643))) (node (node (lf 15033958558) (lf 918829992434565166) (lf 15033958558) (lf 15033958558)) (node (lf 17114325167) (lf 900815587817930792) (lf 17114325167) (lf 17114325167)) (node (lf 1827031) (lf 1130494775062216712) (lf 1827031) (lf 1827031)) (node (lf 9445881521099734106302) (lf 1153040260990173192) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 1153040261795479572) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1135019269370642508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874296258756) (lf 8855355984270085161004) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577847527) (lf 1107970730551590934) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707914) (lf 3416479) (lf 972878680488017976) (lf 918828892453707914)) (node (lf 134702322458773) (lf 9371720694350722990108) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 8855337974269622157364) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 1130538759554515012) (lf 1957999) (lf 1957999))) (node (node (lf 3825393685) (lf 1144003926154002462) (lf 3825393685) (lf 3825393685)) (node (lf 2056383) (lf 8855220868584682405918) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 117661166649416) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 6789068426640514777096) (lf 2023543) (lf 2023543))) (node (node (lf 125906229502117) (lf 819754099167117364) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 12214255656) (lf 1630403) (lf 1630403)) (node (lf 15101305049) (lf 1130534357481406472) (lf 15101305049) (lf 15101305049)) (node (lf 1157564759124213952) (lf 738667310071709708) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 1107967979624726550) (lf 2617434119)) (node (lf 855780147877691534) (lf 15033983072) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162573) (lf 7084360467899201519662) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960214593576) (lf 1062939682415673380) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 122893) (lf 783712101566103580) (lf 140750642348100) (lf 122893)) (node (lf 105015777091751) (lf 9297978754052024352796) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443285653) (lf 139650057355316) (lf 16443285653) (lf 16443285653)) (node (lf 16040943791) (lf 118757658394704) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302683) (lf 548904) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 109961766567966) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 9298167931624653324364) (lf 1728667) (lf 1728667)) (node (lf 1144050111280234678) (lf 1153011673687425032) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 819750800901554310) (lf 864791188510081078) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15369543813) (lf 1144026463994478632) (lf 15369543813) (lf 15369543813)) (node (lf 1925351) (lf 1130504670935449612) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 1153040261258608652) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1153012773601722382) (lf 1106053)) (node (lf 57727112224777) (lf 12885450816) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 9371729710346070769708) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 882790748645785614) (lf 7852564517) (lf 7852564517))) (node (node (lf 109960357789828) (lf 3228003) (lf 1071946878650286116) (lf 109960357789828)) (node (lf 1466419) (lf 711654505716105244) (lf 1466419) (lf 1466419)) (node (lf 16040681671) (lf 8265042160611307880494) (lf 16040681671) (lf 16040681671)) (node (lf 68727060930637) (lf 1130537658029604902) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339626131) (lf 86865915215902) (lf 1071984262045827152) (lf 99516339626131)) (node (lf 4362543159) (lf 131951865233436) (lf 4362543159) (lf 4362543159)) (node (lf 122610110881943) (lf 9298167919530025418806) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153054011731837160) (lf 1130533264412213352) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14966579351) (lf 11543273516) (lf 14966579351) (lf 14966579351)) (node (lf 8523341879) (lf 810742494416699432) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 139654083887216) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 891787498379329544) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 872488965) (lf 3473729) (lf 675621313334919188) (lf 872488965)) (node (lf 7315234829) (lf 1144024264971190339) (lf 7315234829) (lf 7315234829)) (node (lf 57730333745161) (lf 7896071249239915102252) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 1130511268542185492) (lf 7047274567) (lf 7047274567))) (node (node (lf 5167751181) (lf 3195253) (lf 1153049059096592422) (lf 5167751181)) (node (lf 101716973740197) (lf 1008892084880736284) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 7084369478396991160372) (lf 6510223437) (lf 6510223437)) (node (lf 139104396091565) (lf 107762542051396) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782145171) (lf 963857187447791646) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 6420241643651337650206) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 9371909865326282195008) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329300533) (lf 7969624018563054534664) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 319523) (lf 1080959579020197934) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 1080959575597105192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 1130511267736879112) (lf 1826975) (lf 1826975)) (node (lf 141304359002353) (lf 1153051256106614792) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 1153011674626949142) (lf 13221601413)) (node (lf 3154436111) (lf 1080981569252753494) (lf 3154436111) (lf 3154436111)) (node (lf 1044953874296258696) (lf 8855401020266358947884) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577781927) (lf 747687708499165220) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080497675) (lf 3359103) (lf 140749837041720) (lf 2080497675)) (node (lf 9002839869819446395028) (lf 7895990175650529263644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564352149) (lf 8265060178308352278580) (lf 14564352149) (lf 14564352149)) (node (lf 13503521126143666995246) (lf 140754334285892) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5973155863) (lf 94568939094056) (lf 5973155863) (lf 5973155863)) (node (lf 1400987) (lf 9297969747952281223198) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 131954818023496) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975162455) (lf 6789077433839769534472) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1026919682161262724) (lf 900818886352986164) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940561512800755778) (lf 1008911876090232872) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 843877) (lf 1130538755527983112) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 9076626823570268815372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 1153056754604359702) (lf 10134560903)) (node (lf 1071961176664227982) (lf 16107044931) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827885064449117683724) (lf 98967723868206) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131957033582820) (lf 1130538757407031332) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 663567) (lf 878307490923020316) (lf 1153051260133146692) (lf 663567)) (node (lf 135802102669463) (lf 105563585773596) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098997070428668052) (lf 8265006136212335362102) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114718383) (lf 129752774836304) (lf 17114718383) (lf 17114718383))) (node (node (lf 10478020865789331144716) (lf 139651063988264) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 112160789856286) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 139651667968076) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 8560036922513145774088) (lf 1040507) (lf 1040507))) (node (node (lf 8486322024707295297670) (lf 1008906383028650038) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 1144031961552699432) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990891) (lf 85221547048972) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 6124994650483552600078) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1153022669206519822) (lf 1597573)) (node (lf 57728185999369) (lf 1144019866924638272) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745223) (lf 8855247897879028072492) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 85221681266702) (lf 15638241477) (lf 15638241477))) (node (node (lf 13422895236) (lf 3309929) (lf 8560262117887677497380) (lf 13422895236)) (node (lf 16308936883) (lf 7526983236581629083676) (lf 16308936883) (lf 16308936883)) (node (lf 16040648847) (lf 8265105211006091182126) (lf 16040648847) (lf 16040648847)) (node (lf 110016824881924623630630956) (lf 1130512370469748792) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10537312389) (lf 878296495940796446) (lf 1108015258624950352) (lf 10537312389)) (node (lf 3825639465) (lf 139648446742556) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 138550679928886) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753663541480) (lf 1130537662727225452) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12953313437) (lf 1144008871808360492) (lf 12953313437) (lf 12953313437)) (node (lf 12953575607) (lf 963864884028997672) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 1130480481410842632) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902529086) (lf 1153030365385375752) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 828743700665794580) (lf 1409392645)) (node (lf 130303739125901) (lf 1008918479804039244) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 9298023798844391161900) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 1130533258775068692) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835723) (lf 3228023) (lf 8560172056890246201400) (lf 112711552835723)) (node (lf 134702322573477) (lf 1144000075715117084) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965257) (lf 9297978767246163886132) (lf 7583965257) (lf 7583965257)) (node (lf 130307497500845) (lf 1130522266879852612) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782145159) (lf 1080950779504255006) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 8855211861385427648542) (lf 1564861) (lf 1564861)) (node (lf 1549291054346977352) (lf 9298239982621621616704) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16980549875) (lf 1152998479547695112) (lf 16980549875) (lf 16980549875))) (node (node (lf 1368227) (lf 11677491246) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 900818886352863272) (lf 141300197728441) (lf 141300197728441)) (node (lf 12986944728738600517712) (lf 137997836746760) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904001) (lf 7305550241306580729868) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 828744800177422358) (lf 7231862348606289805445)) (node (lf 25841409253391) (lf 14362001475) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679563) (lf 123156845821996) (lf 1679563) (lf 1679563)) (node (lf 62129454227529) (lf 1130511269615927332) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10671480971) (lf 3506559) (lf 1153052358839484472) (lf 10671480971)) (node (lf 31339772698647) (lf 9371729701549977747484) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832836805) (lf 117659824472116) (lf 14832836805) (lf 14832836805)) (node (lf 140203907735783) (lf 1130522267014070342) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5973155849) (lf 112155286634531) (lf 5973155849) (lf 5973155849)) (node (lf 1548349) (lf 100066161770526) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 139651399532616) (lf 2056413) (lf 2056413)) (node (lf 140204310421687) (lf 8559964864919107715080) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88858040197222780681601030) (lf 963869282075697204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940561512599404548) (lf 1008916274136809512) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 843843) (lf 639588121155059724) (lf 843843) (lf 843843)) (node (lf 3514795) (lf 1153029266142167052) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 8560036937906308562980) (lf 11208351879)) (node (lf 385065) (lf 1135039060579942512) (lf 385065) (lf 385065)) (node (lf 130305886871749) (lf 7896026214343152943150) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957033566408) (lf 1130504672680280102) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 663561) (lf 918841536836894748) (lf 1107994367903793222) (lf 663561)) (node (lf 105015642742935) (lf 9371846795140289593372) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254343) (lf 7896107283534492270646) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946257) (lf 138005084799056) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537312397) (lf 819749701120606252) (lf 10537312397) (lf 10537312397)) (node (lf 12685058205) (lf 117658348077086) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 9371954913417183887446) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 7305739390291907379208) (lf 2056427) (lf 2056427))) (node (node (lf 57727112241189) (lf 1135007172595253302) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 1144037459110920232) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 1130531059214909452) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 7969669057857863204878) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 972855590743834638) (lf 1597575)) (node (lf 11611234443) (lf 963880277192015939) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 7084369473998944649260) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 1062934733740933134) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3244397) (lf 8560118003799113007142) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 774704900767809564) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130855441318030) (lf 9371909855430677545006) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057873069) (lf 1044936279022436408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 819744752982736926) (lf 1153049062452035672) (lf 1237015)) (node (lf 105565532897460) (lf 864777994169024542) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 109964048269376) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 140754334679156) (lf 16443662547) (lf 16443662547))) (node (node (lf 12886196380) (lf 864786796906020910) (lf 12886196380) (lf 12886196380)) (node (lf 12819292335) (lf 1135001672419213352) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 698140414741495816) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953199) (lf 1071931485487497224) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 7969885233938512265236) (lf 4630683653)) (node (lf 846771849111306380) (lf 13690830915) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906181) (lf 8855337969871575646252) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 1130511268676403222) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 3187075) (lf 7969885253729721565240) (lf 112711552966797)) (node (lf 101716973625493) (lf 7527046286976412385308) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761491) (lf 105565196386356) (lf 1761491) (lf 1761491)) (node (lf 8855504637150434525356) (lf 1130533261996294212) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963870385950048390) (lf 13087522846) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056381) (lf 7084333437505344225310) (lf 2056381) (lf 2056381)) (node (lf 15101272265) (lf 8855355999663247949896) (lf 15101272265) (lf 15101272265)) (node (lf 139104664461493) (lf 7969633025762309292040) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274378863047984037892) (lf 1135014320159031342) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 900819985864507432) (lf 581699) (lf 581699)) (node (lf 1585320401323098192) (lf 1130531058946473992) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224555201) (lf 666609716033650700) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 1153029266813255702) (lf 2617319431)) (node (lf 131403384971407) (lf 1144031961552699459) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663115) (lf 9372026947921477763116) (lf 1663115) (lf 1663115)) (node (lf 13282160193960349040680) (lf 137999715794980) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11745222791) (lf 878288799225069596) (lf 1153030369411907652) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 9297969746852769595420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564237461) (lf 131953475846196) (lf 14564237461) (lf 14564237461)) (node (lf 140203907735727) (lf 1130534361642156102) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1261056277933621256) (lf 123158389325864) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8389140541) (lf 105563719991326) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 117661435084876) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 738665111048454152) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120685952352403462) (lf 13087703092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369576645) (lf 1144024264971190312) (lf 15369576645) (lf 15369576645)) (node (lf 1925349) (lf 1130493675819008012) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 1044912086343876620) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 8560118002699601379364) (lf 13356032135)) (node (lf 532525) (lf 16912449603) (lf 532525) (lf 532525)) (node (lf 121509793800333) (lf 9297978763947629002798) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 1130512369261789222) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 10940022812) (lf 1153040265150922822) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 112160655638556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 8855355989767643299894) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695761) (lf 1044953871208480856) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8117414155484147122316) (lf 900827139401121836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 9298167906335885885470) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 138552827412566) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 9076626821371245559816) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338833174537) (lf 900825483422752832) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503909063) (lf 16912449576) (lf 15503909063) (lf 15503909063)) (node (lf 7315726437) (lf 1130534357749841932) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 6789140487533087719438) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548869) (lf 3326245) (lf 8560027918612425900046) (lf 548869)) (node (lf 7046766629) (lf 1080969474624847936) (lf 7046766629) (lf 7046766629)) (node (lf 44535120453701) (lf 8264925065921484406828) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 747682759824424974) (lf 7315693637) (lf 7315693637))) (node (node (lf 598025) (lf 3539297) (lf 972867685371740196) (lf 598025)) (node (lf 925737) (lf 1144052854756982908) (lf 925737) (lf 925737)) (node (lf 1062970472097464460) (lf 105564793733166) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930667) (lf 1130533259983028262) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1946329107) (lf 1144003926019784732) (lf 1108004263508508752) (lf 1946329107)) (node (lf 1515577) (lf 9371909845535072895004) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 117659958689846) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419363565) (lf 1130538760896692312) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10551960982613777399822) (lf 1080958476085649452) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 139648580960286) (lf 8523358271) (lf 8523358271)) (node (lf 1810589) (lf 139653010145376) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345131228) (lf 8560172030501967134728) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3375425) (lf 8707908115977032499214) (lf 1597587)) (node (lf 1417261) (lf 13423370312) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 9297978762848117375020) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 1130493676355878932) (lf 1892455) (lf 1892455))) (node (node (lf 1946263563) (lf 3342703) (lf 140748629082150) (lf 1946263563)) (node (lf 64324987297813) (lf 900805692213231644) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418185) (lf 9372026949020989390894) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 140754334187576) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47832447049751) (lf 918823944785068062) (lf 47832447049751) (lf 47832447049751)) (node (lf 499763) (lf 10603528222) (lf 499763) (lf 499763)) (node (lf 9076798002144061472918) (lf 8855401031261475225664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 6124949611188743929864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15033958556) (lf 918841538044854318) (lf 15033958556) (lf 15033958556)) (node (lf 17114325151) (lf 918829986595848232) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 828747552714588168) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 8707908112678497615880) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 8707908119275567382548) (lf 13221568645)) (node (lf 1062952877763625100) (lf 1144026466477916236) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 972888033719779464) (lf 112161729380396) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911047) (lf 1130538756467507222) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 3473789) (lf 1044936275599687736) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 6641611578635998052380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 109963242962996) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574767) (lf 140750642249755) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5972877333) (lf 1144001175226966046) (lf 5972877333) (lf 5972877333)) (node (lf 1466539) (lf 95668115193886) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 9298122893429356281928) (lf 761883) (lf 761883)) (node (lf 69826975260759) (lf 666607517010395144) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125905692565637) (lf 819754092724666420) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 1135007169977434152) (lf 1663171) (lf 1663171)) (node (lf 17248821469) (lf 1098963530357309448) (lf 17248821469) (lf 17248821469)) (node (lf 1157564758318907584) (lf 7231952416195958210572) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 4764917767) (lf 3473751) (lf 140747555340310) (lf 4764917767)) (node (lf 1071961176664260774) (lf 1135030262339436640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 7527082325669036064814) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 1130533259848810532) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435940877) (lf 878297595318222876) (lf 8560262135479863541828) (lf 5435940877)) (node (lf 135802505339063) (lf 7527136358968959959068) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269854691524) (lf 9372080995515052818484) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17114718439) (lf 138003205521488) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269907) (lf 1597480) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 9371846796239801221150) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 131955086458956) (lf 2056395) (lf 2056395)) (node (lf 1112522164304265398) (lf 6789149491433807593480) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1035927981531652258) (lf 918834384642424867) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412634141899923931268) (lf 1080981565829988392) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 882790748511567884) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 9076861010750892507148) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 828740402130911246) (lf 1138821)) (node (lf 3825541129) (lf 13087801408) (lf 3825541129) (lf 3825541129)) (node (lf 48933703852103) (lf 7084360466799689891884) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778560549) (lf 1130511268139532302) (lf 6778560549) (lf 6778560549))) (node (node (lf 109960357789828) (lf 3260771) (lf 1098968476817162276) (lf 109960357789828)) (node (lf 3691421747) (lf 6346391615862070296604) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 109962840309806) (lf 13624729743) (lf 13624729743)) (node (lf 68727060930605) (lf 140754334040102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537312403) (lf 107212987236382) (lf 140753058463824) (lf 10537312403)) (node (lf 3825655849) (lf 9298239962830412316700) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 9371954895824997842998) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153054011731837160) (lf 1130534363923857512) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12819095695) (lf 13087637548) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 819749693805658152) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 9372081028500401651824) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 7969885227341442498568) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 7969669061156398088212) (lf 1409359877)) (node (lf 59926403915789) (lf 1144024269602144328) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 8265006130714777223212) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 85222083919892) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 3277173) (lf 7305793459875714990136) (lf 42334217805837)) (node (lf 101716973740181) (lf 1080949679992406044) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965261) (lf 7527091336166825705524) (lf 7583965261) (lf 7583965261)) (node (lf 132507057627309) (lf 138001863278660) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615985488007) (lf 963877533244899358) (lf 100615985488007) (lf 100615985488007)) (node (lf 516123) (lf 7084324430306089467934) (lf 516123) (lf 516123)) (node (lf 6510288983) (lf 123158187999296) (lf 6510288983) (lf 6510288983)) (node (lf 1675407238955417652) (lf 8559919828922833928200) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 352291) (lf 1080959575597277230) (lf 352291) (lf 352291)) (node (lf 12953575609) (lf 11677319208) (lf 12953575609) (lf 12953575609)) (node (lf 17114587295) (lf 891797947497889800) (lf 17114587295) (lf 17114587295)) (node (lf 141304359002337) (lf 5534662810227242549260) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 1153012774138593302) (lf 11074183301)) (node (lf 7449468967) (lf 1080981565829988419) (lf 7449468967) (lf 7449468967)) (node (lf 1044953874296242312) (lf 117659287601196) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15503777959) (lf 1130494776941264932) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154370575) (lf 3383707) (lf 9076770962947600744504) (lf 3154370575)) (node (lf 9002857884217955877012) (lf 8855220867485170778140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443400389) (lf 8855355988668131672116) (lf 16443400389) (lf 16443400389)) (node (lf 140203907735787) (lf 108862053679174) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3825377289) (lf 107213926793256) (lf 3825377289) (lf 3825377289)) (node (lf 2056363) (lf 7379517371482252951582) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 9298239987019668127816) (lf 1827037) (lf 1827037)) (node (lf 69826975031351) (lf 7231799291609604079624) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113556504708) (lf 918833290969448500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953832472922519257092) (lf 12885426216) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 942181) (lf 140747891343368) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 1153022669072302092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 6789149506826970382372) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 16107724912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 9297969756748374245422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461640) (lf 140748495478820) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 106505) (lf 900805692213452828) (lf 972886377069412422) (lf 106505)) (node (lf 100617327796375) (lf 9371810766343270563868) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269451923604) (lf 8855301946572114755638) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9372026984762366017710) (lf 138004547862608) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10478164980977407000588) (lf 783720904101576748) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 9298077834343338311710) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 8855446079352376918102) (lf 6510321741) (lf 6510321741)) (node (lf 2072827) (lf 8707610875103090622472) (lf 2072827) (lf 2072827))) (node (node (lf 2751782949) (lf 1080963977066709046) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 1080987063388209192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 137998105182220) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 6789077437138304417806) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 891790796914212878) (lf 1138823)) (node (lf 1400875) (lf 1144021520621748288) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 98967589650476) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 137998239399950) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 3342697) (lf 8707908128071660404772) (lf 1138699)) (node (lf 12282388627) (lf 86871887822876) (lf 12282388627) (lf 12282388627)) (node (lf 16040845455) (lf 8855401021365870575662) (lf 16040845455) (lf 16040845455)) (node (lf 110016382146554406048989228) (lf 101165472284728) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12147990677) (lf 783715955963707422) (lf 140753326932048) (lf 12147990677)) (node (lf 4362543145) (lf 9372080982320913285148) (lf 4362543145) (lf 4362543145)) (node (lf 118211661586583) (lf 139650191573046) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753663525096) (lf 1130538762373087342) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 15100797085) (lf 1144021519279570988) (lf 15100797085) (lf 15100797085)) (node (lf 12953575599) (lf 1008900880973791272) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 698136016694919176) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902398014) (lf 972852292208951304) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 7969822183543728963604) (lf 2483134469)) (node (lf 103915460010125) (lf 1080976068271767587) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906183) (lf 7527172396562072010796) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 1130537656821645332) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 3252619) (lf 8707746009480191049784) (lf 95118293049477)) (node (lf 134702322573461) (lf 6420241642551826022428) (lf 134702322573461) (lf 134702322573461)) (node (lf 7584096337) (lf 7527136372163099492404) (lf 7584096337) (lf 7584096337)) (node (lf 139104127393965) (lf 1044942876092203076) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 819742003734659206) (lf 1080971123556745246) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548467) (lf 94568603549726) (lf 1548467) (lf 1548467)) (node (lf 15101272279) (lf 138551351017536) (lf 15101272279) (lf 15101272279)) (node (lf 139104664576181) (lf 5534662808028219293704) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1400995) (lf 13087653934) (lf 1400995) (lf 1400995)) (node (lf 17248559289) (lf 1080962874132037672) (lf 17248559289) (lf 17248559289)) (node (lf 1585320401457348696) (lf 972862740790706184) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358772929) (lf 639588118269378572) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1105927) (lf 3457357) (lf 7969822184643240591382) (lf 1105927)) (node (lf 61026049777679) (lf 14362894422) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 9298167914032467279916) (lf 15772262603) (lf 15772262603)) (node (lf 57731139051561) (lf 891802896575283236) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11745222795) (lf 1335363) (lf 891820483728162884) (lf 11745222795)) (node (lf 65424767508519) (lf 7527082315773431414812) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443482329) (lf 123157382692916) (lf 16443482329) (lf 16443482329)) (node (lf 16175194343) (lf 1044943975603830854) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261038683465875464) (lf 112161125400616) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575925) (lf 7527136360068471586846) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 9372081006510169096264) (lf 1810587) (lf 1810587)) (node (lf 135805995245751) (lf 1153003977105915912) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88859811120685952419553314) (lf 1008913530995081268) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13758963909) (lf 1080973869248479272) (lf 13758963909) (lf 13758963909)) (node (lf 942147) (lf 698139315498287116) (lf 942147) (lf 942147)) (node (lf 3547567) (lf 891789697402585100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 8707610890496253411364) (lf 13355835527)) (node (lf 532527) (lf 1144046255204073539) (lf 532527) (lf 532527)) (node (lf 112713566560397) (lf 8264961095818015064110) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 882796796832153638) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023080049508360) (lf 963856087936163868) (lf 140750776565830) (lf 1225023080049508360)) (node (lf 135802505322663) (lf 7896125283639350624284) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 8265042165009354391606) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211053) (lf 138005219033168) (lf 7584211053) (lf 7584211053))) (node (node (lf 12684861589) (lf 864785697394393132) (lf 12684861589) (lf 12684861589)) (node (lf 16980091061) (lf 9298122870339612098590) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 131955757547606) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 828737103596027912) (lf 2072701) (lf 2072701))) (node (node (lf 3825541159) (lf 1135007169977540662) (lf 3825541159) (lf 3825541159)) (node (lf 13490512007) (lf 16107044904) (lf 13490512007) (lf 13490512007)) (node (lf 1597603) (lf 1062934733606715404) (lf 1597603) (lf 1597603)) (node (lf 3359007) (lf 9076473702282449567758) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 1044913185855504398) (lf 1204363)) (node (lf 15772000427) (lf 963880284506996808) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 7379517379178834346028) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1071941932995690510) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3309933) (lf 1153022670817132582) (lf 11476787339)) (node (lf 1482805) (lf 783712100156768284) (lf 1482805) (lf 1482805)) (node (lf 130856783528078) (lf 8855446057362144362542) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127639757) (lf 1130531062167699512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080563219) (lf 864777994370547742) (lf 8781713156148537688168) (lf 2080563219)) (node (lf 12416630964) (lf 900806791724859422) (lf 12416630964) (lf 12416630964)) (node (lf 9076798002144061571270) (lf 7896125303430559924288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662515) (lf 140754334695542) (lf 16443662515) (lf 16443662515))) (node (node (lf 15033680028) (lf 864786790463569966) (lf 15033680028) (lf 15033680028)) (node (lf 12819292319) (lf 1144008871808172072) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 738675560167014408) (lf 1843423) (lf 1843423)) (node (lf 141304358953183) (lf 140746615816200) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 972858889278717972) (lf 4630814725)) (node (lf 1062952877763674276) (lf 13691805772) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502109321) (lf 109962706092076) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 85222218137622) (lf 16577798375) (lf 16577798375))) (node (node (lf 774704907278172292) (lf 3219847) (lf 8560181064089500958776) (lf 774704907278172292)) (node (lf 134702591025317) (lf 8855211860285916020764) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990867) (lf 9298023803242437673012) (lf 1990867) (lf 1990867)) (node (lf 9298240007368015970476) (lf 1071964473856475204) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870386419851398) (lf 1134996726899245086) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564851) (lf 7527055295275178770462) (lf 1564851) (lf 1564851)) (node (lf 123159866687688) (lf 112163608428616) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980549813) (lf 8707502788712033533960) (lf 16980549813) (lf 16980549813))) (node (node (lf 88255274414891845003001860) (lf 1144009973803499566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 918834384642424872) (lf 614467) (lf 614467)) (node (lf 15101321433) (lf 1062934733338279944) (lf 15101321433) (lf 15101321433)) (node (lf 141303419248833) (lf 6789077436038792790028) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 891795194960723990) (lf 4764803079)) (node (lf 105015105872015) (lf 1144031966183538774) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 138550008840236) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 1130522264732368932) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11745353871) (lf 774708756574732316) (lf 972885277557784644) (lf 11745353871)) (node (lf 101717107957927) (lf 9371756723147742019612) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443449493) (lf 9298239976024551850036) (lf 16443449493) (lf 16443449493)) (node (lf 16175194287) (lf 1130538759688732742) (lf 16175194287) (lf 16175194287))) (node (node (lf 237595) (lf 131948911853603) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 9298023791147809767454) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 9298122895628379537484) (lf 1826971) (lf 1826971)) (node (lf 135805189939383) (lf 7969732104954111623176) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100617059360903) (lf 1135006070465912884) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490495621) (lf 1080976068271767592) (lf 13490495621) (lf 13490495621)) (node (lf 1990885) (lf 747682759690207244) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 1062926485121794060) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 8707691955289546227748) (lf 7305658333200028598407)) (node (lf 7583834157) (lf 16913031292) (lf 7583834157) (lf 7583834157)) (node (lf 130305886822541) (lf 9371765740242601426990) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 91269867634726) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 10469531676) (lf 1153049061244076102) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9298077833243826683932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 112162400469046) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584194665) (lf 1130531064315183192) (lf 7584194665) (lf 7584194665))) (node (node (lf 1302559) (lf 918828892922937388) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 131951999451166) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 139652339056726) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 1153022668803866632) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57728185999399) (lf 900827140743299136) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430036103) (lf 17046683688) (lf 14430036103) (lf 14430036103)) (node (lf 7852597349) (lf 1130538755796418572) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 7231862345302922264590) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 548871) (lf 3162407) (lf 1153011674090078222) (lf 548871)) (node (lf 31338833158153) (lf 1080969471201927232) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964805) (lf 8855220876281263800364) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 1130494775464869902) (lf 7315693605) (lf 7315693605))) (node (node (lf 4899282953) (lf 3162467) (lf 1044925280483409956) (lf 4899282953)) (node (lf 925761) (lf 1144052852273938499) (lf 925761) (lf 925761)) (node (lf 8707854107422429315212) (lf 9371810776238875213870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478797) (lf 1071947981182058534) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3557007381) (lf 1144000075715338268) (lf 140751984590928) (lf 3557007381)) (node (lf 31339772813353) (lf 123155772080156) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881991) (lf 9371909859828724056118) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363561) (lf 140751984877656) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546511) (lf 1080971124496269356) (lf 10671546511) (lf 10671546511)) (node (lf 4228309039) (lf 9372080983420424912926) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 9372081019704308629600) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 8707745983091911983112) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 9076861011850404134926) (lf 7158066364012550996100)) (node (lf 3020201997) (lf 1135017065582231619) (lf 3020201997) (lf 3020201997)) (node (lf 48933703852041) (lf 9371765739143089799212) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 1130504671472320532) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020136461) (lf 3482023) (lf 8560262118987189125158) (lf 3020136461)) (node (lf 93089501971846011145191444) (lf 918820090991149084) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 138550143057966) (lf 5436448841) (lf 5436448841)) (node (lf 132507057823917) (lf 891820488761327684) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985488019) (lf 918821190502998046) (lf 100615985488019) (lf 100615985488019)) (node (lf 499739) (lf 1134993975837786142) (lf 499739) (lf 499739)) (node (lf 9076798001593970114710) (lf 117660629778496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 6789032397843495747592) (lf 2007157) (lf 2007157))) (node (node (lf 1335331) (lf 963865983540813870) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 963865983540641832) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 1130504670667014152) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099197104318) (lf 1153049057083326472) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000375941) (lf 3408201) (lf 1153052356423565332) (lf 10000375941)) (node (lf 1433647) (lf 1144026463994478659) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 9298077842039919706156) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911015) (lf 140747891458070) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707908) (lf 3506557) (lf 1062950674377605176) (lf 918828892453707908)) (node (lf 9002857885867424759972) (lf 6715398554930970476572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564352197) (lf 9298059832039456702516) (lf 14564352197) (lf 14564352197)) (node (lf 69826438324271) (lf 140750642962500) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3825393673) (lf 1144021518340046878) (lf 3825393673) (lf 3825393673)) (node (lf 1466523) (lf 7527082316872943042590) (lf 1466523) (lf 1466523)) (node (lf 778315) (lf 123158724870216) (lf 778315) (lf 778315)) (node (lf 69826975260727) (lf 7969660047360073564168) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 810742502000967812) (lf 864790095440904244) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 1144014369366392872) (lf 1728707) (lf 1728707)) (node (lf 17248821465) (lf 1130537656016338952) (lf 17248821465) (lf 17248821465)) (node (lf 1157563658807279808) (lf 828739302619283468) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 1153040261929697302) (lf 4765048839)) (node (lf 1071952929991475342) (lf 1144037461594194016) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947140) (lf 7896017207143898185774) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388489) (lf 1130534359360454692) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 122889) (lf 864780749122306076) (lf 8707836088069808390212) (lf 122889)) (node (lf 101717107859607) (lf 8265006121918684200988) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679371776148) (lf 7379562420672666271798) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 140203773452463) (lf 127553751547984) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269899) (lf 138551552344104) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 7896125284738862252062) (lf 8389107741) (lf 8389107741)) (node (lf 1663131) (lf 9298239989218691383372) (lf 1663131) (lf 1663131)) (node (lf 1144050110474928310) (lf 747672310303211528) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1035923583015338118) (lf 918834390481076278) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 14362001448) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 1130511268005314572) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 1153051256375050252) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 7969822180245194080270) (lf 1204357)) (node (lf 7046897705) (lf 1135012667535679552) (lf 7046897705) (lf 7046897705)) (node (lf 57729796874311) (lf 7527082324569524437036) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 891797947900542990) (lf 15906709733) (lf 15906709733))) (node (node (lf 109960357789828) (lf 3178857) (lf 1107975676206120996) (lf 109960357789828)) (node (lf 12282405043) (lf 6420178592157042720796) (lf 12282405043) (lf 12282405043)) (node (lf 16040681615) (lf 112161863598126) (lf 16040681615) (lf 16040681615)) (node (lf 62129722466349) (lf 882806692436803640) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12147925139) (lf 774708756708950046) (lf 1071986461069115472) (lf 12147925139)) (node (lf 35737953542185) (lf 9372026939125384740892) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441649815) (lf 131953610063926) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507124990184) (lf 1130538761970434152) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14966579343) (lf 1135014320024813612) (lf 14966579343) (lf 14966579343)) (node (lf 8523341871) (lf 900814488306286632) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 139654889193596) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 8560181037701221892104) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 1153003977911222292) (lf 2483101701)) (node (lf 95119232770189) (lf 963882476215304259) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125765) (lf 8855301941074556616748) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986864231) (lf 137998642053140) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049483) (lf 3309941) (lf 882806687403638840) (lf 95118293049483)) (node (lf 134702591025331) (lf 10469310492) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192777) (lf 8855256909476329340980) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590605) (lf 972885277557686299) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118208171532423) (lf 1008895937332641822) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007679) (lf 7527046288075924013086) (lf 1007679) (lf 1007679)) (node (lf 5973401673) (lf 9371954901322555981888) (lf 5973401673) (lf 5973401673)) (node (lf 1675403390463279156) (lf 8707493781512778776584) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 417827) (lf 1080971124630487086) (lf 417827) (lf 417827)) (node (lf 17248559295) (lf 1135002771930857512) (lf 17248559295) (lf 17248559295)) (node (lf 1843297) (lf 1130512367248523272) (lf 1843297) (lf 1843297)) (node (lf 141304359002305) (lf 6051171644292049518604) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 7231952421693516349462) (lf 13221666949)) (node (lf 4228243471) (lf 1080981571400237142) (lf 4228243471) (lf 4228243471)) (node (lf 1663051) (lf 9371909854331165917228) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 1130504672546062372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448981879698046982) (lf 3408255) (lf 1153040264211398712) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 95667980976156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14161584277) (lf 112162266251316) (lf 14161584277) (lf 14161584277)) (node (lf 16175194347) (lf 138001997496390) (lf 16175194347) (lf 16175194347))) (node (node (lf 5972860937) (lf 105564055535656) (lf 5972860937) (lf 5972860937)) (node (lf 2056347) (lf 7527091324072197799966) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 9372026963314640552008) (lf 1810643) (lf 1810643)) (node (lf 13798700558169410289718) (lf 675614716265152520) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1368103) (lf 918833285130903604) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 918844280247222312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827459) (lf 140754333794312) (lf 827459) (lf 827459)) (node (lf 3416479) (lf 882782498147827724) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 747687703466000420) (lf 13355786375)) (node (lf 4362461229) (lf 1135039058432458864) (lf 4362461229) (lf 4362461229)) (node (lf 100344827939107644646129676) (lf 7084369475098456277038) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108541542600) (lf 140754334023716) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435924489) (lf 900827138327379996) (lf 1044943972181082182) (lf 5435924489)) (node (lf 135801968418983) (lf 8855337961075482624028) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269854576788) (lf 105565330604086) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1974385) (lf 130852286480464) (lf 1974385) (lf 1974385))) (node (node (lf 10478164998020038606868) (lf 878297596391964716) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980123837) (lf 8265105202209998159902) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 123159664394326) (lf 8389402717) (lf 8389402717)) (node (lf 2089211) (lf 1153012773199069192) (lf 2089211) (lf 2089211))) (node (node (lf 31338833174565) (lf 12215148598) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 15033172008) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 972862741059141644) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 7305586271203111387150) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 7969885230639977381902) (lf 1204359)) (node (lf 3154485291) (lf 918844280247222339) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 9297969755648862617644) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 1044920335231418382) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3178861) (lf 1153049058962374692) (lf 9597722763)) (node (lf 16308953267) (lf 9297870667660967264284) (lf 16308953267) (lf 16308953267)) (node (lf 130856783528134) (lf 117659421818926) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104396091627) (lf 138001057972280) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12147925125) (lf 878297595452440606) (lf 140753461166160) (lf 12147925125)) (node (lf 106115288719541) (lf 774706000279437342) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 9372080996614564446262) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 1130538762775740532) (lf 7986913395) (lf 7986913395))) (node (node (lf 15101075615) (lf 810743601377476654) (lf 15101075615) (lf 15101075615)) (node (lf 12953575583) (lf 1080958476085461032) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 1130481580922486792) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544365527102) (lf 1044909887320621064) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 1153022669609173012) (lf 4630618117)) (node (lf 130304812884133) (lf 1080976068271767619) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125705) (lf 7896107278036934131756) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798631) (lf 1130493676490096662) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 3342711) (lf 1153029269094957112) (lf 112710479093893)) (node (lf 103916265447573) (lf 6641602571436743295004) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 8265006135112823734324) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167116) (lf 1130531062973005892) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963857191810515078) (lf 10940039198) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548459) (lf 9297933719155262193694) (lf 1548459) (lf 1548459)) (node (lf 14564384969) (lf 139650862661696) (lf 14564384969) (lf 14564384969)) (node (lf 16443662517) (lf 6789041405042750504968) (lf 16443662517) (lf 16443662517))) (node (node (lf 1466531) (lf 1135002774548742190) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 12080021544) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348688) (lf 1130522262853320712) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224686305) (lf 7969633027961332547596) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 9076626829067826954262) (lf 1006706695)) (node (lf 96218744414351) (lf 1135024762163740739) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 9371954890327439704108) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 1130512369127571492) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96217938911367) (lf 734173611149213724) (lf 7969885260326791331908) (lf 96217938911367)) (node (lf 65424633159703) (lf 8855247889082935050268) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832836757) (lf 9298167918430513791028) (lf 14832836757) (lf 14832836757)) (node (lf 132507192058031) (lf 1130531063107223622) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1261056277933637652) (lf 112163272884264) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362575917) (lf 8265006123018195828766) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 8265105227498765598796) (lf 1827027) (lf 1827027)) (node (lf 140204310323415) (lf 6125057697579801018376) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88859811084653856798556166) (lf 12080930868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 13422362664) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 1130484879725854732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 7969885229540465754124) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 1153012775078117412) (lf 11208417415)) (node (lf 925743) (lf 1144046259834699888) (lf 925743) (lf 925743)) (node (lf 130305886871693) (lf 8855256906177794457646) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 1130511269750145062) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 1080953531236483100) (lf 8560262136579375169606) (lf 10134659219)) (node (lf 135801968320663) (lf 8265060165114212745244) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 109963377180726) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856913489) (lf 17181139024) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684861581) (lf 864785690951942188) (lf 12684861581) (lf 12684861581)) (node (lf 12684992669) (lf 9371909846634584522782) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 9298239994716249522262) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347548) (lf 7969822176946659196936) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2751782921) (lf 1144014371850010678) (lf 2751782921) (lf 2751782921)) (node (lf 127008023060679) (lf 1135039055815114792) (lf 127008023060679) (lf 127008023060679)) (node (lf 8929278100447367282850) (lf 1130533258238197772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 1153003977508569102) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3440955) (lf 1062927584633421838) (lf 1335435)) (node (lf 11745452171) (lf 1080973869248479299) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 7527091331768779194412) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 1130534357884059662) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3211631) (lf 891803991053746214) (lf 13624270987)) (node (lf 31339638464533) (lf 810733698323644444) (lf 31339638464533) (lf 31339638464533)) (node (lf 130856783495310) (lf 123156980039726) (lf 130856783495310) (lf 130856783495310)) (node (lf 139104127639725) (lf 1130534360702631992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3691241495) (lf 878307491057238046) (lf 9003074085033454960744) (lf 3691241495)) (node (lf 12886417590) (lf 918821190502776862) (lf 12886417590) (lf 12886417590)) (node (lf 8191327264458147414166) (lf 8855355995265201438784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880275) (lf 5239505895649074839560) (lf 16577880275) (lf 16577880275))) (node (node (lf 123158188507292) (lf 878307492130979886) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325175) (lf 810743593928343592) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 1130493675550572552) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887647) (lf 8560262102494514708488) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 1062930883168305172) (lf 9463472261)) (node (lf 1062944631225090188) (lf 1135019267223158860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595131529) (lf 7896125292435443646508) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 137998776270870) (lf 15638257863) (lf 15638257863))) (node (node (lf 918820095354028164) (lf 3375485) (lf 9076689898154307928120) (lf 918820095354028164)) (node (lf 134702591025301) (lf 94568469331996) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728659) (lf 9371810779537410097204) (lf 1728659) (lf 1728659)) (node (lf 9298226494919463764140) (lf 1130534361507938372) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7896026205551422750854) (lf 1134993975838007326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 7895990176750040891422) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 9371864833728054919240) (lf 778333) (lf 778333)) (node (lf 16443547829) (lf 1152999579059339272) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274414894044026257412) (lf 1144009971319988270) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 1008906378532012072) (lf 680003) (lf 680003)) (node (lf 17248821471) (lf 1130533257969762312) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124345056) (lf 675616915288408076) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 972859988790345750) (lf 2617368583)) (node (lf 131403384938639) (lf 15033720928) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 139649520484396) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282128667113555558440) (lf 1044925283906158628) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 783713206178758790) (lf 878296495806578716) (lf 1044942872669454404) (lf 783713206178758790)) (node (lf 101717107957911) (lf 7527091322972686172188) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443482309) (lf 9372026952319524274228) (lf 16443482309) (lf 16443482309)) (node (lf 17114718443) (lf 140750777180230) (lf 17114718443) (lf 17114718443))) (node (node (lf 253979) (lf 131954482479144) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 7896107270340352737310) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 9371909871923351961676) (lf 1728715) (lf 1728715)) (node (lf 1144050111280365782) (lf 8560027915313891016712) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 127005875364007) (lf 1144013269854871604) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369609413) (lf 13690830888) (lf 15369609413) (lf 15369609413)) (node (lf 1876163) (lf 1130494775330652172) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 140746884251660) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3473761) (lf 1153022670682914852) (lf 1122313)) (node (lf 925741) (lf 17046986878) (lf 925741) (lf 925741)) (node (lf 1062970472097464516) (lf 7527136368864564609070) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943787) (lf 137999850012710) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 13087506460) (lf 1153051260267364422) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9371864809538799108124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215052822) (lf 9298077847537477845046) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584194641) (lf 1130533263338471512) (lf 7584194641) (lf 7584194641))) (node (node (lf 10551816850382935736334) (lf 918841537910636588) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 9298239963929923944478) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 131956428636256) (lf 15101304989) (lf 15101304989)) (node (lf 114852565098911132447113276) (lf 7305793433487435923464) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 57727112241161) (lf 918839882200670272) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 1144052852273938472) (lf 15503777927) (lf 15503777927)) (node (lf 7047258181) (lf 140747891376140) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 7305649321597894688782) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p39160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a868e0929f8292412294ec15320f14a6e1dd863509e60fb294cc4bb0a4d4a5e2e3853ca4d749ac406529589b24232949c4db20614a46942853ca51f053c818528d82460fb2945c079251149c645e9270a513051c824528790ee202a942c5c721214896321879b244a4a0e2f586eca50317ec32f450b8a1614142b4527fa4f6197a93ed20b24f747cc4475279849a075a93bc3b90c120f42292c15321090fa61dd83e88343039c800921d04be095c91e847d08ea08f424b836b0b3a0682291c5230aae149293ac4bb0a4149ce01883cf08ba050407380ed206240049368fc2a4e320d41e8526f808e49b60b9921ca4ab0b5c92a526b9046225432d5269880610bc32f85ff2101499e31a84f907d90c06324806f08010bfe17f833d0601499601f9228a4c7184433751e78352479a92ac1ab24a94986021925f80de023a92ec1ab05aa07f40ec91fd0cc1496e2878400a4b3003c0058134a4af002c09b52558c5a018c0ec42cf88820242165c2cf066a0b2a929c15f0ed616441c88795225e060a928c5a307e214728b9c07b22e5493e2d486d90f4145ee1d1917a827b0d6c1aa8357182d04e609e801702710c3e187924aa49b06c402481c6a4970c5465d524988a61262360c0f702311af636085db0d79491e2bd8488a48b127c24b809f01bd490e315865ea48320fc906523f899e15a291ec097017948ee38c861d0e8148e617282e106a148de0558fdca46b03dc09b52338bb61bb2918c8bb107e482a84fc62b0c5a427a0ddc1a9006a08b40dd522f8e324892916c115059148ae04b80dea453025c06047678ede1db43e147638ec617943b341eb8c9607aa913c3952301234616d88d1103322e440c52258c861e6c3b05223898a161408684e8a44308f4122821b017d487e3b0875f05ee147a90ec097017d486e0b38161017d486625e8724a42f2104455c8bd115548560da821b004d484e3cd86eca4230b540ec520f803217da906c63924170eec1f552098776019c1f648ad914622b2903c28f06a148160d986470bed480e2ce84989e6303c40798f30a40319748ffc1d723fb20bc447480f9176203a8fdc429081e36ba750c21904c538d6750829f1c6947e637580df093147de2fb87710e3e15a2460c63b0cd51f3e46087cf10f616d23bbc56f0eed47d61dc83cea3e722ec41f51f18aaa159c24051ef835206ea3bcc7690ef147b6035808a8eef1da43bb471b8ee21c6a8f5c3b90bfe106c1e7479f8f3e47a626685688e371c6c2b451e7853e180401c81bca3cb17fc20f865ea3c7086404e80dea3c31cf43c440c78b5a0e943d340c38186003406351df8b020f5424051dd8ede16943ad87a4a3b7057c1c4811f0305476639c87330bed475e1b286910ef91e2e44088831059150e3b783990b3e1ed43d2864306de15f43c58677239911c62cf91d688d711ac2a18470a3af1dbc3da91d587321e9a8e9c4fd23a31f443fc51cf8b0e1e2a8e6c76d0f121e2c38c86170bed024e0d880430c3e0af40e540918126002c04851cb8b6e1e5c8e4c8cb10f11f9645c87e4a38f0e8c3d451c58df2189c33051c38c0206ea8e0c1b305ce07a28dfc50d0801137e26684df0ad146f60d9864103cd201617b8804a377027412b80dea34b068c2bf819a800f001c00091a4a3730a5c1a851b78b0212128dac28f05f546ce0c380df003a04da894d12915f602ac55f51b181ee04ea3d4c76f0f5146be1e081b100a2009a8d6c4bb0ad122be2c085688f971f2c4574e1d9c3e38742b451ab8c4201441f251a990ee20ea8d3c187026a007406f4801917a2002402c7190ec91f363e688048143059c05051a58bfe197c8d1d16507a121ae05480ab1579219e451886a8feb219c3fa51a18c8a1934132519f8af646762298480a30f461c3fa519b8d8609a23ebc7f50fae21e42db51998c361aea8cbc76f03d6191c32587a8a32b192c0f451938dd646328c8c0fd0269463e07b8134a31b114c24e518b8dd6462606e8268a30f233443c518582260434013518381ba460610c8268a2ff1604273517da2da16da8bdc76f0b521bac3d34d81836619340f544838d5a120a44dc8b5113531466288d810d5a3152628c6a90d6a31428bcc57b090145de3b6878aa2eb22f441a51738c9a07a28b8c89b116a20da42fc8cd10bd45be3f5887aa2db44d443d4867919a22fa431c88310cd1f463e88862a2d720ec43b8802a2d30dac8a9512b8bae44ac41947a38ede1e8a8b3c007000217fc1e7865f22cb20d445e8890a2c719dc35c467384320992338c6710bb219ca8b0c7d3118d457e051868322a545763218760a2b7045c1f084eea28b0d8c8a25159919622fa8abc34504d945560da81b706a1454e10c8240a2a31db41bc86b50f1944ee3b4913aa29f44f41d5514d904e1fae46187ea9027230c409514b878a0f1c2b45149855645028a3c1030e4e13a28a2c5770d1a1df28a1c28f228308641b88350a27f05742bb816ea27b44d4413513b8aee1dea443c7ff105f22ec40347d58faa20ba3e4c7c9110e175a89cc0f7004d44de25d84e8a26b230c4605133904a44c646687f4a25f234c3fdc8830ff5232e46688caa25b0dc411e512b9176221a3e9c7d30fe11f6e3f588c30fb544a605380a91889449e0ae857106b205ba892c15f0b260e0c0c145bb88aa11fa2dcc5bb0a7e16e2891c459092d) (ReplayFast.packedGroup 6 0x3d6a986c613210217e401d83d2a617061c09b5309a0f2020420184eea5274b6c7e1481b808a022a292c8cd10360cc2244c14d25250ab62c08488810302041568075200201bc0738f5a855b020484390830a4a0ab4036906f00d24004125805500d6412431c81ab0776002c00a82cf210a13d41f68841108622f443b88351016076c16882d7063a423c31e81a12102051481882bf211a49dc304803707963f0c22e9272a60f0b4418f83b521210ab684380811eb64ab415652e786e20b32956c071259d4a968458675211114260d581f725490ab6156906f00aa41248418f5b01064a8c8478149210a4ab40a0903100fa18e429283bb01da3f0c28484db21024a1c41992e711764adc41f928ca5fb16742e446318e321d7a156cf5b00ee4124968807720921494320908300aa0064956814120620ab41dd82e9211e4b7c93342ad8776396c72c831d063e079415682b7072a0d4412c908b0c624b7e9838840a4830ed48bd45258a4a41e40359049059e4bf2292d07921063d6c292907900aa4b7c03b906f255a0eec0a69031248222ec4199286a60f22f441a9286a567183c33b87030d754a1e8c792b285a70b4c95b4081a10e02047ad928725ff10e404852fba10a4bfc045528781023d6c843908325f6022498392b5250e41ba983c0811eb6421c044804120620b3c842814520914a1e31c806703560034007803f1f86038c800818701be04d4906824705a24a1c4215305836645ca277c4ef20914c0e020808a916f484438b874f116e2032980c08f008213aa277c08f0082050c81844eb89d6153c27752f180ce4bc297fc04102a240c297ec14b21094be60a292f8a5f741e40488441210a054497cd03125ef01040445287a50e076a975c55f0ab21472969c835117a019c96952e5807e0222407c80f100d4b6e01f808aa54f4a9c84552d98c82068621f92c08103421c23d81a125de41e404092db2092496c842814f2062011c97292d921194b96301860921124b9484052db8342039c9759000a55f0f0402592ae83430684841518f89b6137496d90808343039c07690011f8606848428153029e052483c90312092011c0b981870d82463c18b819a834303b47e180e72002020c0408e5b1cb24bdc83c8509211e068483781b30c8247040f381e92092097412b82dd02820d4481883b1056e0c82284ce5b1cb214248408609211a137481881412092061c28882eb02714bde0a3814d209240c40c3817301ee04dc29a819ca5eb0bac18f52f3856e0ab41a852f1a5364a84908c1ab24214af616a82d3257a423a977c14702a6412492d9084a5db19d434a512b8cea44aa939c173017d03ee309866a8103020c04080fb08f703b47e140fb81f64b3a1d9c173033503ee07d908324e6423c1d9906f0c6e06ac1e18e5b1cb24bac82481872456091c246849103ae202445e883524b6421495f814f210240c4309804b08620f9423d923ea4b718fc1e1925aa5d718fc1e18e5b1cb205240a09085206210d4936840108a6124428184d70ad10ece0768fc301f6420c31f83c30766470483c8153210a496e21a925aa5d312fc2b443b387664b3e0739000876741240d980fb210618fc72d8e59029205040a39085206241e421a804702e649b491e81e703d219c4249821904ba450c19086ad047a0ecc38846358bce17a401340fb81f618d483752a387760b5c93392b725434a1c4214635a4e6423c0d0c1ab0c6a0174073900125d2210c43b880b256e075c16882d7048e469c82440fba4e6423c0d9805d07ce396c72c80e701da40047e1809725d2210445e8835254200a4018802d210240c41e0926d02e6009c23d847501f615a40c781a124554a8632083bb25421904951907923824b3c82452e98c6a482a972c3c30c1e012c21892af88fa0f9294fc47b08ea15a2939c0e7200249cc84191bf210a4a740a490490a360bac0c38138a4e74abc8379273210a039c0769001253e3f0a966c5a30ad149ce957906f255a18e41dd805b0356039c076927320023f0c83c92cd256e075c16982472092061c91552cd901222f441a92a3829a4b3294fc63900b606ac94f824703ae4a8c406529fa456061c94f527381da3f0c07390010c72016c0d58e5b1cb24ab4284908125ca4b9c0eb824724e54b9e1dd9271101149ce1dd805b234e41249068141108240c445e8047106a49ca972c3bb00b60b4417592b72092202445e883524e6050402390308a130f04309843b00960f9423d8475098e15a428492e38b7a14f2970c3b907a146fe1e1863d086a46fa96fd28920f118c6318920aa4db011c073926d20014b760b98047017d4b6e304908c85eb1c741a842ef85de0bd41a852d982e60afc36048b7904622da96bc8bd1112175a3e5c7cb107522a63a788a9116322ec45852a1a10a054c95052d58c7e10c496052d390824832968c14921094b3e0a092cda56640c2965c60f0cd54b26845849320014b1e0d5805b242318dc90852c585d207a2961c4f105a204ea960c6130cdd4afe1dc803107a14af628d9048a5434a8483c52bb84420d4295cc50f25114ade0d5863903b14ad632091c0a567136c1e89080a55f4abc82492b305d2051c83c52b38c824ac60d981e8a55f19040d982f703d14ab6018802d20624aae26d9080a553061c80052a78e0e4242952c24b03ad4a8e41188452419)) (q (ReplayFast.packedGroup 6 0x1660408f5b02ee10ac108863703d201640a49049114a41bc3168509101a208c44a814f2062479432f90810bfa421e271908c914b06cc4524509810218b40d5821103ae14248e546cb81aa009a31bc0811eb605dc29486510896020428ac21108562f5a244c5790b910f3e27a83ec83d33d6c94e817682f306ac93c417782ee42147ad808102f2108c84081e90a1e4c520f4d08502f2100c948417982ee42147ad81e9206205e4287931282f33d6c0bb81e92062053483c814102f2412202cc05b00b206cc837417980f2396c72c80e701da40047e181872366025c09c813707360b9c00780ff091a124c24882650ad208640bc41e982ee42147ad8081042207a4286908f0c522f5c1e7926883d34214365907902ee3d6c04082110912412403c80f702760b4417382eb20de423c0d5862d00b607644068823112a2f5c040821103d1122604082110a2a41bc24486490c8a423c845925523fa4712244c0810422039c8008075091218dc1e7c3cf085e420202cc05b00b241bc82488a585ce45ca284c62d0a111b2e0bb90851eb64ae4452817700f248d43658f5a914b4a247ad448980ea0f0c0408401085e124c840908b07df17fc31386f90cb905de8428f5b2106017404084170c560eec108817720de122483c83ef09e20fb4421887710164c1c95b43efa10602047ad841704221944948844707de4a54285c5fd24850fbe02e8081082e18ac93e43eb911e22ec41f83ea82ef3d6c244907902ee420c7ad805d0a1605041f790309113192c962450b891241e47ad850b02ef05dc824450b9eb6020432881412062142c9484489a10602047ad8417042219445eb8489088d20ee33c8568876308cc1a8417785ce01dc72d8e5901ce03b48008fc3030e469c8c891bb04ba0d440bb83b103351b2e0c392ce879f00c404085ff0772224445e8835079e1174076926d1f85145603d864d0c6e10bc84080310102100c1088515211e0204314842f21020ee42019287107621dc44992688a2b06cc040821105d21d8c0f586eb2116189c37c85148c6f0f0c04082111cb6396426b84010b461434281908f0ad218a4245908b0df2136c28a84232101145604084db231e420432e83b90062468a285c4db088d0fbe2858081210618ac1dd841707dd142e01892aa87df13c496f83ec85af459492141e9810218a493441d38dd6471a0d0c6fd0cb90206040840303a63d6c0d0806f210e4c0c81892d521020ee431f850b2525074e0f481f7210e068431f83c30102100c72d8e5903a6412403c840124b6168c28a90850842420430988a483a7074c0f482d7211e4b440e982d1210e068431f8081080614343b285dd0cdd074e84381a101024b548408421210a4a3c0d083ef00ea4004040908725aa42042109085080618fc33783b90bf219c4931908d03d2016c0d586cb0496423c0e986370e2e202445e8889261d4a3e82488b380f2496a265c4cb0ad10fbe040908707de184c8408421210a0ee430790890c2242342fc81e900b606ac0d0863f0786100c72d8e59080246fc2d18503211e18dc38b81d9101222f40a088892062175c26b86750ad2122c84543efa10e068431f83c30102100c72d8e5907de421421090810292412403c84010b461454452c8b7251d2286248856887df07a40d5805b1142423c31b81d9101222f444480810806421c0d0863f0cd20fbc03c9049028240c426e84db211a420438b860907724c3a1f7c1e90356016c450908f0c6e07644068823114a02042019087034218fc33486ef0786396c72c840124b6168c2819049028240c426b8569091a122c800908b04960fba450c0810806421c0d0863f113e412436592d0913f0f0c03c851b08011b2e84381a1237e01d496741e983d241ba23dc6cb0bae227c45e888883d311ec84381a10c7e02042019263211a01ec0d981e905d2423c38b82d103ce091c1e1840109e219c433786ef0dba183c84590890c5e19d436588a1116a22cc3a7528b8b0213a28e5c24d259111ee83c81a108f601bc8e5908502a24c440209030a397421c0d0847b00de496c98448b7809e0f94270849e88f741e47ad81a1251611ec83790791eb6421c0d0863f07860204201840109e24af48e5908d116e423c8df908508424b5484048b783f6016c31b88b6a39706840408403210e18fc93144ef8b22472a23dc1a10102100c843863f00f611ec96c866f0c224c0484380810806068483c925b09dd11ee7ad9087034201ec977907887df4a9436541a188f6015484183bb210e4ab47ad806b00da01a4824906f200206ac31c81a10c7618f4845908f04aa13e416b83ee8343020484392ad1eb6420c0d09081080e0b3c8425317874e066a987c5d7254b42443838709254905e60bc80bca55b11ec8418081082a102c842908109b640c40a092ad2091226645e889887df0fbc0ed449f88a615a224dc49b0ab2127a986c6090e5d11ee8418081080611ec98752e39036420223dd087059e11ea953c22b0c0a1194976450b8102100c84386710dde19bc2fc860f211208ac232930d107621dc44e86950cea4a9a23dcf5b210e0204205908109b640c40a090490c26100c285804b08f5142e1e08e5b1cb20f942c084c708a6142c9718568a62b136c8189313828241221f7c80d104621141f753118102100c045530fa10a101c84084151036) (q (ReplayFast.packedGroup 6 0x465e8cb9082a36718641f251ab8aae157c24c51a7a10618e41259197908a20340eb5195841e07d4839515b8c8e079a844c54d211145462ce9248a28b193420051438c7e1002844c551093122de1e088b6a10f192c90f48cd8c5a4972461c62d210d06862fd81a0917718b490848b980e2469a45ac0712365229e0d99196914701a404443d180ee0f42446c6f5254d222e03392a291070eec93342d380ce0b4a187c3a7061d06a60d491c291031da48eb48778eda47822a1c54308e121d62c0915a82df05740b7417f82be05fa0c2c15f03091dfe3b4877e837f06a40df41bd835206f20b8c15d02e105ae0ae816a82db05740b643cb87720f2a1e6c3b907990f4e1dc83d28307057c0c1418182be06020edc1ab03b50fb61dd83ec83af06ac0eb41d5835607523c9c76b0f251e663b587988f2b1dac3ca47918ed61e42439c76922891dee3b4877a8efb1da43be47978ed61e5a418c41f21111ff641887fc8fe720c43f947e790621f9a42dc88310b521c6441888090af220c42b484390ee210a42ac8a710a9212e453884a8fbb229c3ee48499172212240ac8b91029213e461884e903b230c40e48539186214a42ec8cd10b9205e4668816909b228c4264451916a114225cc8bb0971208645d88208baf22342eb486f9116175a2a5c8750a9521b6438854a90bb21b42a5485b90e6152a427c86f0a9512e642d84b8909b217425c4451909e1142410c84d08a10cc64108330903f207c198481d903a0cc289dc06b25c9424603392b686030f0c180508f8ee248620ddc607037542163b7924ea107019c90650818eda473a83cc20923cd41be3b791d4a09301dc8e0503180e646ea080c16502011c963b88724844706d411147a18ede1e823d2c76f0f491e9e3b787a683cf06cc0f341e5836607920bdc16102f507360d881cc839706c40e541c9836207220f1c1b303c51a063b986808f131db43c447878eda1e1a3c2c76d0f0910061e18400853706dc14d41c78362071a0c8c16303211e363b6878ca0030d9c89d43e587820f9272cc0772329074e2d481d2913f192444f4d8180ee4ad244ac39f23b9031e3b780c6900f01ec6c047d9878246aa067c58722a1025603080671ff102061a2833f05f500ce02c8e5900d602240409091012a00cc02c8651008a14dc2214033812a420c01980612002016472c806b030e033c04441d989761472067c00f026d025602c8e5900d60f0c0ec88a520f2201c21b908502a240c407b81b30082009c04a8081086642042ff84030c9a0fc41e89235211e05f40c386292002450c32f888f11761f6444a80cf048e079a44ac08100b239640ec88a520f2201c21b908502a240c403583f107a2423c3148403086642048a18006900f016472c88a520f219341e1806b0802143c97d41d9a0de02040fc808100b242442199081086e4214201906f0c5a396444a91e52062223c07b88bb100e020431681ab00b2396403583f1209204dc0ec818700be40028d1c41f1129450e1078080a0930fc416880591cb209160359268847f08fc19b82449cb7154424e4e5980b2450c8428e5b00b2450c842904900ca3964841514380b2450c03692f92091450e824906f228642140a2903100c600cc02c8041231f01bc04451738de219628a1c05900c6396a848c09100b1423637c865aa1170114219808ea11300ec8c7508783f2480272dc0331cb310dc048483f8cee1ada3cfc17d034511e6022844288e701041f5c06b011100ce040908307d6421420980330c56396c72c81f9238a422c8439031112a05448409079107e22ec447865f0cc24a0428590910bf21bbc844908d0f020ed433b86b70f8211e4239879e907f0fac8428033010207e441f90492106104c0d5862b0776468a843c059006602040fc883f209201ac841862b07d6421420980f7251e22ec4479172907f020484183eb210a104c0198145107e40c42fe85ff210d3f0e30c92ae87d701641f58509880602421f5c50900660204841862b077607e41f5483f835618ac1dd9243111e22ec403883f251a076245ec39b228500ce019840300b241bc03680812106102497147f18fe20cc44418820806741bc01980592062010441ac06d01110f4607b928880670164837806d01020f449368841117a20d49728fc30066463c8409285808a0222936c0591046423c0368081210618ac1dd83ed24ce13c482482e724d90f4683c8151210a1424040820f250a0f42284c50901010f4604090830c560eec02c92431122223c45e88bb106a20fc1f684f10a7a10f4840803b07a1208e0368888901b208c40641a1841e0682948c3a103454a3e0d583bb100e20fc0ec92c307d94a2617b813aa3ff0b741a851c583f206ac8e2824d23fd4a1e1da81a2a4fb114c242527980d2022a0f5c64303d548060d5824d0df24802938d1fd0cb9468e403883f03b2075c1f682d1049613c48d1526d80b249a609d800f0111225601d889523c948460fe921123fa197a8cac1b305ee465292dd27b0cb949562af8526a47f16ac8e5c453092d22260d98888a3474aa409c518f877217fc1e85173a3ca142c843d08721010f3e1dd83ce89c3138491f4f5b835609540eb489591220ee42ff92708c6f06ac0ec45098bfa14221f5c3eb2485142684685ff09b242020f5c79b0ebd07a603b81b305ee07aa0bbc62b2415) (ReplayFast.packedGroup 6 0x9a2a0bc3c1078a11faa0ac6a30d2e17daa09c7350e7617daa08c57127f547a61bd858b0eda1aa4229878d23d211faa07c57127f645bc2da540d8ae24feca05d16f0b6d50268c385b8a80f19941fb8442a80b02dc0bd54038abe15642905401830a4ffe8c385b4a7fb232c898839127b6061436180c9094149562d192550941494e25d85a307e214dc928851f0e86046c92953fb86c6029c0b853f9872e0e943e253f7a1be3e5c20590eea7eb101420e8f72a7e717642f186bf0e1d4eee3b493baa7e3140c24c53cb86f61e2283ac58b27953d867b0909503fe41d2135c6eb04cf09ac19f8266a7df01d420048818ada4e4c44053ed8d5211fa9f5c7b127d31b6c9f453bba7761df29f4c3a30f4d4f562be93d4a7cf192c0f253e5898604029f1c36f22ed4f8603981e2a7bf4c1424d53dd913e451417d53db872216643cb53d98b4a41ba9ebc45b01414e6e081939aa7ab1eec8bb52838bca4a0a9e9c5730ef903e639080f8a7a303248cd53cf8b5241ba9e6c76b0ed235529e5c37b22ed4f262b98880a78f0ffc24d53c58d061e329e1c6a70d3617da9e0c3850f29218e43184fca75f15f41bc859f0f5a0e7c8bb87a50f4e1a7c9d753a786f24e9a9dfc6c50f2d4ef614782c8a777216c46353b989d2157c24253b78afa1e2242bc85708cd4e9e2be93a6a76b18741f253b383ca201c372849aa763191c0f253af8c8647329d6c8cb0f2d4eae14a93a9897e04029d3c7b727294e9611d93a38c36072a9d0c3670aee1a0c3be539f8976147a9cec3fb0bed4e6e39382c8a733040c165539780e6009a9cac6ab22ed4e4e46388710b614e461c88795271f44bc0c2538d8c861d7a9c5c10702dd4e261669387868a08f29c2c33f04794e0e1ca8268a70313242b4537f8e9a1e529bec28d0a494dee9bd8468a6f34de40aa537b90aa1fba431c86311a5215e42b88c6918b231442a846ca6f31fac3f153778476087435b537589d24dce2729371809e46ca9b7c6170e8217ac35b536d809a071a9b5c11b0e860bf29b4c60d00694d9e308935e916f184c45b536580e244e29b1c63903ad03e607c829aa6c318b430087010cb94d7e31d87070cd5456e039915aa6bb01240e4534d809a4d329adc60d260d1c7638e829aa63f1884028931ea6b3079c45e92b0a6af013430f82c303954d563008034a6a7088c1a853518cfe088a889c6010c4e1be499580348a0f0af40e545038a0e140c2b44fe584aa4bea7d4d1131fca03cc7d4520b8c4e482a450c48d114105e63198178a69f05cc91e534d8c2a4d2e15d81caa69318348fa534788aa1a029a2c28f05f94d0e31f9341886a19ba99fc07726414cf632681e6a6771c04207865ca2cb47d48b2865c806b00d411391eea67300ec14f81bca66f110402191eca66b187c0e5533389b60b2a998c06d26014cbe1b89152a65b18540e4532b9002224432e4c3b8e1e109461d52cd89764b32994c58124f94c9e41e87cd03794c8e951865ca04f010c1f54fe59fca409c07591129fcb4c8c9848fe487db13d420683eca42318ec9085325808608fa991c0f122254c863208615263f4ac40f381cb117a072298ec62103954c6e19f8240a63318840e453158b464632989c5a30a394c460349300a61f01a49425265807a180432e889122ea20048fa91ef08ba0894932530980d24b92983c03d25c1478631691e0a603010c04452fb8c5a07fc0eb52cf8c72019c1269196a3771ab438742d78bfe0b5c8dd51e5a33a114c2a68496a2b7097c8ad4fafa3ca46ea265c4d709950256967809500da00cc044803f01e23eba1e7c065079d201632588049fd308cc33d8fe8a5f30e4c1db52ef8b6a213c43d52e3851e0b12955c64b03cd49ce4678796a00f08842fb50058aae157c24e5003874e1e7a418c45308b649ca169c8310bfe0b4a7ffc8910cb13ff62f186b69ff716ac0c84ff98cfe3fa604c822285a7459432c40958122100c01992cf1ff24aac7ff8639012a400c220843d200a3ff40fc81db8e024a8c8e24095a59e00cc0788faf22763fa47fc809125563ffc31c8095080613d41f68845101a0b4c7fd8be704e6076c168831f076a401a169c1f505a54aae201843900de10cc8028ffd0c5a07e438092ab23894b7e1da92d98b5e068a968c52d1ae94b3e0758032a59318ec30787030cd54b1622f91eaa587160495ec45308fd4ae61cf8350a56f16bc0ce52b5a1124bf2957c7eb224d4ab62fd86fb0cb14aae448917523764b947d752a990ba1fa2953c71f03d54a962bc84e6a3c3473c38091e0a4b705cc050520ba4161bdc92d52a3911e4a868f99082a53b1c7c3b2527f8c56482c2ff927ea52b15ec23f529388a6477a947c10f02014a362fe865ea37700dc8dd4cf38e3207aa5afcb4d16be047c6794b4d824604845a643cba2ca0f2a944c5ab073a0642940c61307c949b636e849aa4d30a3c16352678c7a19ba92ec04524bd493e01d9276a43f026c05f521985220402908c7070cd14836036808ca40318f43185195852a0402331d19520f607e4836466189ce157c24045cb8cc6172c33051fd8c3249f28f3c5ad0321115e22b80a09cab395472b8568a3cb45948e251e1a3fa47128eed1c50bfe00ec44891d7a2ea4b828eac45b0939473e02f824b0c5a075a8e2c5ff0cb9470e3228400a3834a8484851bb88c247aa8d3c061234d)))) (q (q (ReplayFast.packedGroup 6 0x12626ecc5670aba12726e8c16102c606724acce39121b00d4034890d1ba203c4709490d81c603ac6f5480b807a18346ec93688c0f0ed40cd40358376202c303803525923b9a01ace39006a06cc6ee86071d5606ec0b285550ac6059c3288de50c36010c0e5802707863b34204890d041e3a5404982bb09d924361e1816502c624344a884430a6e04dc4ac81211c7937963038035101638e40d98ddd037619dc2b3855509020d2c19c8563047637a4019820528ca0104a3186bb0c2e13b26ecd16b23e9181e07880351016456c303480ba3e2159c2aa8e39006a06cc6ee84810696059419c816102ce202c6ec8deb1dce510c1e18027008608ec0198205153602a45c84dd99c7200d40d9856702ca15740b38dd900863a1a6ecce39006a47c40d98ddd254601040788df11bca106c6ec52a38ace05942ae81671d0f009c6fcc3c3092d202e1128df9101637a26fcc0432871202e0d98ddd101637e420d8df1044e397a6fcc1b31bba202c0b2816728c23a1c1e18027008203c46eccdd91be237e46ea82050e02189c8ee51f18ace38e42ae92ff092d37a66f582270065202e9aa8de483b71c2433540359016076c01a880901e237a2743c5670aba15542b18de9044e3952405c03501e2202a6eec16502ce0f040228026901700d4303c0eb1ba1076e30383390696202c11d80351c7206ec07883e70ace15746ee8dd903da076c8f88e871be210fca2584969d0f07b420792a326c1076e0b2816703b6379430c804507ca009c20185ef259e1aec6fc87051bfd076e31c8405259e37e495981db1be1181e74385ed06720d2c405823b0376177c2b385550782120435d83410c0e513e36e8264a6ab089c7284e878ace0f9c743480ba60238e201ac0351d9a37ac40480e31c2520261a5834102ce058c06f849304c900d673e8deb1c72159c2ae816702c60f9c033863901c6384c06f84970dd21b741239301006607b40eb8809101620044219355006a420c77385f9289d51960b281671296253401354638e0a3bdaa30c3e72885517e1508b8aa8bb420c8ad8da0a897183c381944aa8b71904335545982c2058c0cf4def84761af26f0cdef1bc14e462cc9390a8af0d041a391bf11660bf2a2ac20d1d35514e01580311bc9514644381d6a89f100c334544d805e00ac6ec544b8c7619a2a24cdad081236a2a23d447084610a475554479b62106c6d44e8f9002224432d4e399c723a3aa22c25f1c95510e2b3855d092d510603388c2a87f08149aa543d8e0200caa1dc677240911261e083c3089150ce314865ea863070411d463582ca059c31a54018bc61afa401c43b0cdd0f4e30f84ec837f06fc1e98802837706ec6fa80f11dd53a1e2ae84989b23011402084e683770ce41a58241037638e46c88e871b22500402280f11d5550062aa8567008a121c731c22b08ca31126c8c5670aaa36440228043090e398ca188c44a35346a476684271da146a620884151dc5227644e91a923e93a3e6c88e8781e236c271cc0f301da37aa70ece391d1e0b9c92c497d8b2650024b6c50d05f90f4e8d483d283770ce41a58241287206ec19c834b048205941a081671d0e398c4be896d04ca06cc01383c12862398c0b088df015237d24b6ce6312da181c2b381650aba059c70e81b3004e48c61e184a09cc7398ca198df49d0f06ec19c834b0482159c0b283410aaa059c24383c1004e06cc13286071c3a25b4731943b1be9398e113822b1cc5387670e825104963a1a70ec5670aba15542b18e0511bb093470e460782ce058c06f41bb86720d2c120943906820ce41a582410c0e06ec13188dd0ace05942aa8167287608ac918896d004e0f04243897d08ca39d41258e0aa87737746e88dd9049608a44b6523191ba08ac19c834b048223744a586070ace1554a1d8485246150e60b28167287106ee46e83390696090430385670aaa12140dd9231287737740f681f91bb24cb46f8523182ca059c115897d2862118c8d78e7d03da00ca0ddc49302ca059ca1d822b12fa50c423183c1235e39f47668027006618e403385e103760f943ff8403246150ee0b2816702c637ac37f943d1bb208a44be94310782009ca1d8982a87b05940b38163036246bc0139431147250ee36e80dea87307240d885df004d50de1c183aa92fb05940b3897d12fe009aa18d43108c6117c6f254319bd611947554eb99d7207b41018da09d73392c0fb8d9c91bb0ce41a5824102ca059c75c80271bea06c4731822702c22374a1880a912f950c62b3855509093ae619c834b048237d42b385550782121c75c94311cc6089c4bf84611dd5181e2b381650aaa059c0d980270782177c24386071bea50dc0e48e62a86f0584a1ac227286d181e2aa85670782121c1e194350452181c4bf94391bca37a401e943b1be21bf431584092657081499581a8a87715542b383c1090e08a44bf94390bbe4d7c6ff4def82a637baa1cc3c108ca118c75554358bbe0584a1a822b286f25fc05488dea86b07246ec496d82ca059c4b7896d004d50ce1148dd8a863177c0e4542f8242060243bc58306ea21daa16c64d00f64c7aa15c0ad02e150a634c86a50bed509e1e383c30a3d509630c861709c949b61f880dd24d9508e3b9867d8cfa15a2a10c5712715507e094812f004d50762c8876b02ba15c4427541b897614dc2735419843e) (q (ReplayFast.packedGroup 6 0x15742b1806f00da01a4035851f12b2486c8d7847d012a059c0b080bd044a486c22e8de51082382a461d3551dd6022a420c60d1c09015e02b884100de10dc6f0405790820f0c0158de5037605844ac8057080610d42178db11b7236a438085ff118637d40148047009236646ce8dd51b8a185c486889107de19746e086290cee481438c8dc8921b45d440091eb1c5a117411280c2918710bc6d484351b7217fc6d887010806368431691e1238a3654447882f092601d46d0862d080605940b18dc11186093403181d507e2366c168813e80af015c015895903763f0c4208e1d288e36e202bc02b108206ec02b8e1d1b71015e01581bb12b236c47e18da91082379438080570bfe002c73e889107de19746e08629238614346e4405792b2379402b81ba9083385c015890d108206ec4ac8fc3289236a42ff8dad0c5637942b3855d1b624cec44791f3092e517424c4e7da2ea17fc01492e080af015c5ea4841908200ac6dc8e17921a159c2ae8e751bc34b6c01a490d908237942b3855d0806378421e9355121a3b5470b8e81093239462b3855d241e125a70bce5102ce058c03391a71c2e3bbc06f4e5180da01a474091a71c2d243672881bb02c2059c73e890c9ca324342018de50ace15747288e7580d21262705cea71cea469c7054e5182c2059c05f845d017a08942b3855d0aaa158c0b18e510bfe381472a80330c564cec4478e0124564a84a2284969ca3159c2ae81631d4e3aac728862b0e02180432e888f26724a849158e7504be125a8b5cea71d7a39d2725c5670aba15542b18e551c963af60338ebc9c0b00f48b54de1908206ec4ac8e05088d375693b82a5264d21060dd85670aba21043818496908300ac6ea8441087637946f088410c764b2c0dd4e0f8a6e07aa6f0c1bb0c1e516a6eac1bb0c1e37548be81bb2896159c2ae8e0f1bc24a8a99cceab01d6382a700c03301d63802951c02b1bca06ec4ac8fc3108138b601e860d23dd383e6f2802b037600d47e18e0f007e2102707c1bb1baa183c31a86689bc301a42504dd583761c0ca2148419b5a36c46e08da91b421014967405782c2059c05e802d8d5a02fa015c1bb00ae00ac201944b005a510a02cc075101100ae015802d01e63b32016ce2d078637d401688091c1d00b603a8e0e8057015c420802b005a0164a29944d1baa136c9a68de080b306ec7168841005e00c495180591ca14a8e0dd8e2d235f05840b38e7d847202f2420d46112b20f9c0dd80570c1e157433b8703235e1adc35c845d04722104924920f01e639f4951933ca41f059c0b1825f00e6037a707c0f31c1d210603f8840a35f38b44ac81bb02c2059c05f86b50179465e00d920ea2fb1904334516ba3ea45ac8f74eef848e3af2716ce2d288606ec96480569d7b18e48cb4eb58d6e02e435c4e2d8376015c70e8e2c9cf3183499c4e2d8ac6155400580351c53012c02384e69c3b183c9a1405780fe06ec4ac805708063f0ca23805712b206ec2018fc31d6a10747734e1383620124013405780ae03cc7734e058096016623e921a80af03cc02b8e1312b2015c70283c31bca38746fa804b008e012475e86f900b138764ac805701e6381470e816502ce38b48d780331dde39f43008e289c5b20240738e0a9c3b06ec99e800b2435381607980571c0a01d47074e0581e6015c7098e1d0bfe03cc02b880901ce38147778e2980b6230a70ec0f300ae0f0c4ac8df5008e38b47098de51dde189c37c91dc9c27124c707c0e71c2501660b18e511c52180475e86270cba224440090790282387202bc9592886015c014803101e64da40dd405780fe37940dd816102ce015c07980bf017a383c1128239107a50e402c4e0f88ba45f499e40578376002c707945108ba015c8ba917d01e64cf2707c049001601fc6f2822500ae20040d4884181e6016202bc057108203cc0bb8ecc80af059c0b1805d00b6015c73c8e0f04be037aa28c161018550e63e681a8a6d3486c99ec47d1d5545f62ff91f49cbf19dc3cd87050dd939068be877c9c6345b43be4de5837639b47208de51cbe3ae401a807b1cda390472f8eb9006a37940398e309cbf08441018e5e9c6339042b3855d1c621282720ce6d267a25646dc8eb9040a3672718ce6d1bca191c9b090490422080c7208e5f0c363ae401a800b03960aec0a08e30a6c30844a2a4e6d9cda256475cc04926c139b699e8eb90c8239b40ed8dcc9cdb4cf475c82030c8239b40edc60f03b54c36456872e9ce339c46dc8da103fa369274dc75b06051f2e3e5930c9ce34da474d81ff1ce14da610981fb1d014d8630d823903914cf699e9355807e002c01a533d81123bae2b3855d1bb9181e0b081630c0d37760348ddc837706ec77552d3910e47ba959c34b067205840b380bf0186012411e52a3a5a64d226fac16502ce06cc03d80269b7b51448f741bb9b7a06ec6fa834b067247c611e8e1b8ace05842aa8167018602f4025847e9b7b06ec6fa856702ca15540b3804923e2386c2b3855d093201a40798dbc9c3701bc03a8dbd01d2386a8f8d1af08fe486a0ddc1bb01de36f20ddc0e51c36028c03481ba9d2b184427645078a0e072c15d84e8954f2e440538aa69d0f16640c24e438aee0d9c3be4e3d824a1d347214e39a2660eaa6f8c07b267937ae181831e9bd3058c0cd4de583ee08447404ddd80de) (ReplayFast.packedGroup 6 0xb2aa74c6d929d153fe3d5917aa1031aa484054fd86b237129eac58127a953ee5d480cd164153e61f8849aa2e70cf41a29172a9ef44bc0c1536ba3d64dac0c154f38b561b74a7954f58a9e157c24354f381ba4632a78c1b7295953be36d80c6a7a34f6c9e88e86a9db119485754b38dd652caa75c773043a0d42a46c5992919529e05d94a6a9d316a43d348a781b2229aa73c6830ef1539610a823ca35f463422980d9235d538e1c68184a9c344d43be46cb81b61b2aa6fc16505224502a6ec57706ce53640b754b981ae52e2a6dc11128095136066838d28994ece9f093b2a9b3458480054d7a456002c91454d5a246126c0698222a9a7045416254d187aa506aa67c7170f95533627082c8a99716148a5539786e208bc9cb46238cce070c3115171a2e21a52a64c10b0222009aa38c58128e1531e1ea82aca98b1c9c916c3732459530e1b88345056208eaa60c73f0bed52fe08a81a4914f034c01341e983d2229c0398daca97b0e7c2d487a4a00f0d1419b834b200d52ee1a28337058d52e60688026a4630f149184d0187a20b225a8cd0102422d423e5c7cb249d52de16382c9009a0722a5ac5730aee2bdaa59c3a328d2086406e91b11cb209b2a58c371022a16140bd8239059552be22c8680a95b0a4401354ab86e245048aa94a9852617daa17c58107aa50bc2724e0186ca15dc70093caa94f16240bd54a59d720b32a51c727059951763ac945ca9430a0413d8b94a53b16a4229849707e60fc43b7927d0ad237041d2929d0f51527e2c0847ea93b157c24b549b84ca524c1345499874a068a70dc5550ace386c242549780961132803d155200e0d42a4ac27504f63012a49c073256152461498350a91f0f041e18442a91b03340c2462387b61cfc311548b8bba17643b2548985260b32a43c58502f537e61e28df8a8d70dc4a3554859c72476aa41d14b242952060448446a8ff007409d547d850209d45d4547b8e3e17daa3cc0c902363feaa3bc0691b5951d603681e2a8e708641b8802b229208eaa38c3d508fd51be04e8222a8db14dc9cf546b847a0aac1a854698b5a0e943d454678e5e22b42eb5465822a05eaa31c3710b1202ec0bd82bb047d518637385f697db0a041438beca8bb1d4c2fb5455843a4d1aa29c0a32339514680081030e4e13aaa26c5970309512e3f58dc4a8930ddc05d8240a88f02ec9945445873a0d42a21c3d5257950e60928597030550be2af847ea8570dc408a80bb02f54f4e34593d2a7ab028c93e53cb8aee4fea9dfc8730aee45849fd539b8562090a9cbc17305894e2e36786d50bed4dfe2d1849ca6d30dc40e19363843208f29adc3f10a451b4636886d70bed13be3b584eea417161490553558b3a3b3204ac40f012947a60b091e885af103c16b533b8c564cea7d7c41b1f5d478620d91e0a4ff102493f5349871e4efa8bec45322f936663138d988c1717f4a1941d78c16075a99ec597285d200e3098802a6730d7c9c55113840a444a418c04710614c2e038930a9fcb016c7f244b9877e12e2426c3bf109911461de845090430ef4410520f86c6483a8f5c59923d5475e1c591d6a64f16748c6531f8b3a3b5270bc3671c2d4c662bd927ca39f00f49a44e5f8c86397a441c1f9239d01960328882a36316ac8d841cd8c3607326fac3c31be94bee0289318a5970dbc9ea52a38b164f2a8a2c07b228949de1c89131119616648f581830e86046c29052718ada12a42db520f8aea50aa905ceb90c36072c8fec11302f547ae1c88794a3cf0d9c2bb87eb226a05bc9cd9000a3af16549bf51d38b3e0e7c3d24dc58aea37128d8c3a101ba06428d7c4970ad2144e32485130801469e2c885b4a2fb47f42405173852238a28b5c7b320dd3fce3e3917a9ddf163c2b885b49dd704c49444ed58af61722768d1d303053b3624e85510b913ac62cb812103053a9e29685b89d03164c3b585b709de21e43619131244e03240c24e7d8b6a39468e487949c9716b41d287a49c5b1b640634e2984ca09a404b93969c3b0dc49c382c69c2f15dc0b84e1389e63fca705c11f02fd38160b88e018fe623243be4de18a6a17226e0cdc10939375635a90809b931f5c0c24dc5815205c26e0d22b00ea125a6d6c3a523cd07360248239039936a630b943a90db0ca4193886c9b43016c97d4d9da2ea4d6a6ccc5fb22e536562c084532599243603591b0911701b4325931e908b04840918b52901b2eb413a8bcc901305940b38e1287db14343b141d7854a06f204ac0672415015e01e91d680ab49c40eb402b805602546d8805501d6365202ac02b012a202403a8dad00ae36d40388d9b00e6368431c80551bca06ec6d8840d259e0fb44458dc1108a3724406864326c6091c72f8dcc9013015c01580951b6a25646f281632456091c6d8890d1b4220246d6840d1d792436907805712b2159c2ae85550ac6125c1e18e291be9230e4618ed11d9a106475348c391863ac42068eaa9187101c2028ee2812b4d546f281bb02ca05840b388c30806025401a921b017a46bc22e847d044a36640d98027078639444864d99a6aa059c0b08095006a02f411281bb243611f422e91af1186100c6f281631b3248ac40482471c9621048b54d99812a00d49aa81bb235e230c201921b08fa059c0b080bd044a11746f2890da672210470040959186100c9aa80570376))) (q (ReplayFast.packedGroup 6 0x554c1a294f72a8a0b2aa7bc371056253daaa9c37106a208c416355438eda392c06385ad0c865422a8fc6350346547c9fc8635168206942c583710d5654c639e878ca8fb51f4ac7551f867e0cf431a8b4106e206942c592a320ea547caa282c4aa3f0dc416194f7847205ea738c7b90d564e141db46358c6a0ed4a7b43b18eda0dc42c592a320ea0afc15783b102f532761f5953101110aae1b882ab2b2918d65a0876d193a374445e8bef16820dc464e8395076e1ebc3dc82190eda18d40db82931ce2547c0c9954304be191c958801b00ee567c0c8943b0a9a554c11e554386e20e541db876d29be0864913949b0bce550aa8fcc9d072a2d041b883b70f721ebc738876d0c6a0a4c0db94df043206742c595352a3e191c958801b2aa608f4358943aaaa70a4c1b881c3056650ec3c6553586e20704a9a4e718432098c06e8e70aa8752e40e0823b047a02e49379500aa3f08641ca92272936179c365529186e20704aab4e719b0a553c5bc4635a9be08641b883510056256434192b3047a02e40d881c30c6a39c494895969ce319cc4608e708c6b547c03686352561547e01586830aaa059c10c826300d2505c01354fb8f5e21da64ecc9d17dd53de43b8b40993b2d041b894f7072e3272a7bcb4106e253dc64ec3b70f723272a7bcb41033a0ebc83a86ab193952662d487a70f4a1b7ca2e54758dca504a948c6412b0d4526054816c993b09cc1428c9c968345245a083952521028605780a0a27f0d9c6e24ff7841a08440fb909a97e71b0c9ed4b41a2922d041cc949897db0d9c89f4bbf87e6126a5a0cbed1a5a45241d6914907262fcc9f081e328ea01dc1c98397177e0ebc5a094fb1642047c7fb4b4184e62d04ac48ba897e745241c98bf3177f31d41398bbea95f1ab43885431a7864136a5785f697e745241cb83af07262fcc8a483af2ac645241d78397067a07445a0830d0106047c82c951f1ef92fcea7d8b2117e64e4408f904d1172402c16a9012a09b55a4826535987221664a7b93daa293556cabe914926b2554c0b095a12a8607843208bef043250c40b080832aed550e18b92b100360864a4d806d06e21b8c5f79543038608f496495a581063e9c1028f62ab430ed49ac5553833a064cabe914926b20c5caa986472a7555de6e78fa7228208141558f62aaa7058c10c904929264ac4a4d81910036567caa1855b0cee51aa9acd35906e255f41db9149036606740b0957703ba077c45e876f0f7e4da45319552aaef55f49ac91492aee0dc41db82192aaa1efc5f786dd244e526c039864116f23424186811f01063d2cac594df0269554eaa987710ee617daacbd3611b72083c6d255558dd6074c325949aaa8b05cc11d5543aa8648129acc3712afa0edc8a4954502c608643b79505117a4d64a4980771b594526aaa95972b424524abe55a388123e2a8a4c21904c6036c0ce8161043250c48a48beeab430ed4acbc3712afa0edcacb8672ab3f002c00a8371038608f411d86b3017d565e37586dd0f7d553e1c8954ea293020cacb8dcf229156767b781f91f4d50c61b89430ab370a3c17c5555aafa0864aaa547780d651daa90c3672a415666256846cab2f3dbc0f68f62aabf028caaf4e0586ce15dc702477f91921dfaacac23106a1564e016823aab23232c8eb558f990209cc5e5546d914e3fea3cec7650f3a51b2ac6c10f114d562e6d3820f1b755626041830d023e3d2aac3d5730cd55616383849aaae70dc4ab9558388a61282abbc06d2aed55f6abe8c9eab0318f43d4557fa3c648ac120557d84e62fbaabdc3f12af3168c24b557786e24bdc972808903820b14abac34504755496a928f6ea93b168ca4e55738386184416355718c9601cc0f3556f80d255ac044556d8c7a1d82ab5c00d01bd55a62cc839120b2060c16a87fb11a647aa092c5970722475c09294f6aacf0e34a9b537986ce4de489f555981065562ab2c44f08d9558e186909caa3f0dc4035951f0111558684e8f6f040e41daaafc7d31c2d547e0e0951eaabb0dc40e081110589556e5f68d2caab307441868f64aa8302d4aa05557807e08eaa18d4310111555606e82628f331d0c3cc5553917a537c0b3802b12b2009c34180b92565554603891e2aa9f0864131867301921b0c897d12f1d0d55363208264aa97070c70e5549801e04eaaa3c1df04c950c69729430aa8b08648c487beaa871dc4a55554186e205cc05794ad058954fe39b85f6aa7b005405f553b81ba489aa9bc6c5291a44be89793da97db0e9c5f646e787461b9a5f6d53717d950ae2c4942aa4b349641f55539843246229b4c6a726d154dea3e8219034646261d09188aa6b02d411d5533823e0b6aa32c58528c954c60348ffaaa2f168c1cf875b2a2d54be1cf94e8aa5b48549eb552b8b32476aa94c57308c61df292ac07724a9549e8d5851eaa4b3d8c0f98fa6aa470dfc18583aaaa4344fc80094a38206528a9dcc5812771547e02082c4aa3b0a4407b82c4aa370d6c3bd55198eb61ea2a8bc6d90f5154560b09513a72e0d428c4c6dd23114f162aa93c500551b9e37386e129555446356823eaa1f0fcc22253c78dd2009c36593c69aaf12b46ab550d844252baa4ed49d0a3d542e1f88444aa13452c8e6550783a6526c3258264aa0b0e8c37382650c9651a2a81c0a3048507a61d285ad276207a4a3455018f02) (q (ReplayFast.packedGroup 6 0xddc05a91fcad8f01dc8c8520ba41608eab62cd7f050a2fbab61c17b26ae08eab60c38f29195afe2d39274acab0e6cb2a56bda2623ac2b5dc0dd03455ae622984e1090d59961d09664ad6f168c93b56b582c23652b59c3a703455ac609891b0ad5f0d6c3be56ad809648a2b55c4c10ad15aa6260851cad4f161496651f78c9247daa99c7f9103254cab52c21706ba2072b51c6ad289154ce14683092a650aa608182a8ad4302d40bd5163a2c619dcb3b4dd586f23752b4fc37906a15a7630d86b6ad37007c00c80deaa870e943b7816322aa550c8bb42db86120b6aaa1c69f2a855a660b18d94ad2f1a0c11f537d870e4df2b4ac35f020e58e6b1c9338ad2716a42fb945d0dca1ea2b21c3672c851c8e39184c30535594e1bc86b52c62033ab07c39506d6594a72dc3912c1d1c962a68e5a898b13143925691ad1a03c40798f32ad1f40840738f9cad1b3f7c0768f9cad171dc414c8350ad13007400780bead0f44c446593d0ad0b0dac35587b90b0645dab41c3f108955a061b093d2acff1ab438a567d862251d499c567b872e0c741db5679807e02fab3bc5d90dd9234609188d0ace744c44658e8727b60324b3956758fd605aab39c6c304d959c638c8760acdf1a0c9f15519873e5462b36c63f0bed59ae2c386a924f959a63d58e2c903f232c9a44815902a207a3f8c7f102d5599e184810702d61fb440a82a90e4e160c3c455e5868a5792ac4c389102e44c416c817f039e0324131539da73a1fb212dc0a32b11027612d809caccb205c29282152362037408d8263039e0b62468c38b0e9a23448eb56638d861d0c3c856618f6638b2a77c7b329dd462610a9188acbf0774131565d85da098ab2dc21922a608f4b2cc0492caf18540e55655a262232c9b5834527a1594e10c915f119e1fdc9e85379820e4de2b28c615047d593e8bf855f23bd593636e8710ac9715dc99c56498c82524ab22c4bb2c89591e1bf83aaa2bf0d9c2bb87eb226a457ab1fc3952c7d4f461c893d0ac8b1d0c290563f843258fab21d13f22c24f4aa1cc389287159062ec8740ac7f55543758672a2bf385c8af877cac7b0864aeec3a12bb958ee3f5816ea63b014498e56398fda205415356378c221d02b1ac395076d58ce007801701111dfe2bb83670efe385ab18c241047a58be0249334ac5b007c00880beac5708141018f78a8c30f1c1e084e48e63012402382c48e5b34246c2874d1add173639885cd0e5903867e38f7501c240328c5c3a123151b863709460aa93587caa480c0ac5301a4223562786ea56b43c656258592013416356238c86099ab10c1731d720b2ab0fc01500160302b0ec7af22f5586e0108013017958662cc83910305585e1ba873d0b061e32b0ac03f24193a1e1c88e86ac2719941f98446ac231604243855f09d9583e1d591332a55583636e918cac1752442fb56098b5a03748c95607843e02c422b53998e4e4e62b02c6150c220b2ab01c3f12a4f168ca9356018c2e1afaafdc0dd2bf557fe091811f16dd57f636180c904cd57ee36e8266a7bf4f7c13355f98bd6178c3b255f78a6e12ec8bfc3d522fd57d63488e00abe7185c35c55f184f22f2aaf7c64b0ec957963cd95e4abdb087c9eb55eb836a06cc13255e9851e56f2af3c459259956f61b995bca71f4f6c1c88599271d56feadf82c4a5771dcc95d55e584b20beaaf1c6e30dd217daaf0c4bb0a6e16041ea84e4abbf178c35c4127825a049c01355dd81ba46c4aeb807704c5576e1a28268a9231dc4a4855d9808e012416542b38566314c13c8beeabaf09a413195d58c8e4ac2ae9c58123594d468e28d9d1121027604e9350aba3146c24d55cf8b16058483a95430cee031aa3bd4770115536e2c4837329b546bea3485ad0ede46baae6d2f725ca05eaae5c7eb27f5572625d84ed09d214dc7e155c7898615a2ae2c7f9273b1f940ab4a33893a126c22c939c946328c45198026ab87048c43155c183261f0aadfd5b9039156f6add9464a6d716641c8936aab770dcc0b995b926ba0b129b5d13111964daaadcc2c50c3e0b22adbc7430a4d56d61ce82faab6716ac24d8497031a027aad8c45b094156be22c86beab5301e409d53a9914e0a449d4556388a612743679562a92b1a0c93e5445851e5112640d4952b523202ad6c2c70c3652daad5c3b7072e0672ad3c5872b4d56a613a82711859569e354878cab43234c3fd8eb0ab3f1db46ca55958f7221daac7c3a7034956263419328ab0f01c409a513da27a4002ac0c5ab231955f63258760a9b353649e5557787321ecc1db477f8fe61dfaa9ec3992a79027e2b2809f08b24d4aab4cf651eae08247b55563893a1b542fb94292ab7187423f55578ac2154c273553d8f6653a2077c0ef1e6d54c63f4838f22625232a8fc5ad2295520e31d9580a8eb45341d54ed18b2e3b425a0c6df28e918d6972803f2a79062e0c5812d024e520a159c63505662d043b68371063e37440d281a3051e0e741a8951f04665192a8fcb410c6a06942c583712a6154569eb86e9004e078413654f780d201b413142b3aaae18d45a0876d06e2547c6e881a5034645048aa858b29ee0ad4159817b2a2a16ac8a555158eda162ca8a869f043254d4a6f94b92a82504c0f08262aaaf18d4a3e551586e25514a8a9553868a0acc11e554586e208fc161817aa9ef162c3b683710f1a) (ReplayFast.packedGroup 6 0x19ecb7154d58b56058c25d83f124a25354a488760a88b058ca2245eb8b5616bc1da8df90bd65ca40d2575b8f865d663559616ae530dc40c683b502c60454b6493a90ece45522f5c3b5013e16bc0d285ab1bf206341da80dd02c617acbac837328ca161408a83b50f861d9cb0b873d22aa5724b949415252e012cb0957598f860dcca3281152c2e1cf4b94804b09d5562eac5820d04223a72babc3c70be2179c3b0851caeab0f1c2f885e70ec2149aba6d74d21ca102c87b57539f2a417c0a0903caea306d411e574f88123e32ba6c4170846435aba5c61b0d7d5d26aec9228ae8f3e5482f814721855d16341802aae872bec9e48b10ae831934a14573fa7c24aac9a2573d84e22ebcafa8ba4ae770e444be529d89624a72b98d7312e733e540768fd8ae6f12acb9ac4b11a795cce3088615058d5cc60798f2b81e23caa853c1f70422429ab97c74d1a4d5cb679380f11ee9554e1b880d9072e4854b7154a9976255645944ff786e2554a798c3b50f852e761ba94130f192e360088013270216acad9912329512cee2a68b3a962f2e345ce8b93024a2c5a792cf250b2216d443d9135155e503c8008b9a9e4b2acc5ff94d9173939f62c88e7c9e470b545e148cd9fee23340fc820f1ec923367fb8f6b03ea3de2031cf3101e23c947968f231e4e018c466572b8b0e11fab94c58b0d561aa4914817aa0e30dcca7882c9058e06c4a644f5da0e23da40f68f5ca0e3080c0fb9070ae4f162423f57258fb20b2ab91d4010802125c891855f0aa21afc39f84ecae430a3c1cf82f8ae3f114ca4f92d5092d4a3e148928eae375c6c35f80270e7e043c276571d8ade15c4558571b8bc217bc35f54018bb25002b84c63f25aa19bc2f0873f09d6045cb8453ff8b264ffc0c057199cb2099a910c23f047a48841a28730ae171f64b8557178e7e0b1ab8ac56f0ae215b457e57138e6e423ab88c07327655c3e29685311a855c3697d970b89ce0b0c2725709821e009ab83c44d07aa0f6c35f57058c2613929c0c00d0016037a26ac4d527012a9e55380a901562a6a160c5510abe058c27384e5022e043c1609155114d34662558d18ae071df45f08dc515615c0608b958cadff50a4008923ca9db53b486356fd8fd605c2b7dcd211862483c57556f9a1da440420b8f94a76716a49d992ab073e1ea2a56c1b10c3652b435f538986e24e22a56c37104620704a5656f786660b32b7ad187030555a62c993ff03054ae6a2e87a8a0e71dbc14792b88427061c0804207840e084c83981f3041655a2109c207042607f4ab450739eb207fc8364207a0e65bd40f782072ad15bd684d81f11ef141ce83d907303f63d7a849d0932dea07cc1058f68adeb3d740ff9070a127424c7cf81f1214d5bce2988bd6ade317dcaf596d0addf01c4039959a813f027c3d996ed8b5e06925b6c56f0ada2db2b75c42f086a13b4387873f0d7d546e2b7951aadc35b6cb7056e98ade15b469156e78abe114cb5684e6adcb0dcc0b096e3a2aa52b6a568350adbf21c42db56dd81ce03ac7ca56d98d5a511a59dc551092d2c6e58d827505022c6258dcb3b04e62c6aad8d491278517ae1b981610bd651bca485559871a25f2a53c4b10956322294ec4ab179d027e04f87b325b1044636c85a900d237e4013409f86e6058436c85a90ede16bc1d2946922aa027c088929d022a1614a53914b275236b4ad8948b2ab25b641f2889f09ce157c25056d9977e126c3b295a90e6e488aaacc53d177e127424d87650abe10bca60c73709d934162968d05192e55645f353a9830e4ea294ec09f06e61dbc0b083a522aa1b64a3485a9051e1d4c3ac835129d60dcc0b0811528ca1614117914b29820b32175c8710b710446b64809f86e61dbc0b083a522aa1b64a3485a9013e582406e91b124620444ad8929d2db1044636c809f236251a4088828f05d5027eb6d809ea53b1b642d4923125395b6e13d827505022e22b37c281101957462988085096210b204fc6d928d2027c14796e323620bae17595bca53b36b48ea8126813f16a436c809f01ba48c48d8960906e61dbc0b083a522aa51a408896da8e3f14b46934111a3620374ae8409f86e61dbc0b083a522aa1b64a3485a9013e114c2c484970ad2452c8d783f30e3e50a494e409f8db251a41b9876f02c20e948aa87b32cde5b746d6946524525b7c3ab8751013e0442b71c7b32dc330c41388c8482230dcc0b094650b0a5764966873f08b217da04fc3a50ede04441b9816128ca161425d804b259a13b4157809eadbf5b746d687ab0b520e9436c946906e60584a4595f928de1afca48876529061c3ab6ec7b32cde16a41d286d928d20dcc3b7816122aa22e4ae896dbab625b66a3f80c128c956c628d95b1283d51fe00a947eaba31b64a34800f0016574409d566f933e09c44bc417f871a057c0bf552d86ee16140bd810d2d9254b48c24de58aaa59bc6f252338b0647643c44253918218ec919417fa262205c292817f04a60b62154c727055157fe1a882dd04c52d46aff8b50aa670e24a9956d78c3e1d02818d03105dd5b46b4d96d10bed55ae034956b01155b56b699586ab9f0e940b0876f06f64554ae756cf85e25b3a7ddcf291fb2053c7dd56d3803a005c06f547ba29651ec2b456d1a32e008406f56cf81fa5b36390829aad970ddca535589823e5622b64c58523fb))))) (q (q (q (ReplayFast.packedGroup 6 0x5704a5b873709ba13549c5834903620b12ae0cffb0bba07ac1609401236a56a2adfd231231a127424d855f0aa2116422d843507ea10bcb75870f022e5c6aad9c5ab072e3fec1da87b906d256cc24e95b108b21c24b8355b38e0e1b3c226844b08920f6c1f894b70e6e33cc9c59205236a008cad454b7858252dc14795a8ab6316ac0b192310e1e2efc24e849b0cce10c42af85510aca116427295ada2aa54faac6c5ab0f86585c39e85830e0a127424d855f297e13a421784ecaaa70dd4aa98267114a46c2aa9c223288a0c7aaa6d6df11a5394672885b6aa834eb443c55138b224f02a6bce5925124f9aa47c45b0931519619e8333058d50069d881e7073a04b47fd4a9b85264e2a45bc8071dd64512327c01d001e0302029c5af00a61c1436e86d50d9e193c45b8a9b25be38740e196d1052648b40ce508f8526423a45bc0530e0a585c32783711fee1254249848f0e0e027c2d780d301b25704a328397291e50048ad8187119a566cb7994d70b02527ca0b83e1116d535e0c380d306e23fdc9c3823f038222dcb9897550a79523e1da94658b5e027c02987052c2e57040d2532183da080c7b34ff783625d4270dcdb701e63b9234cc58b0f19193e7fb80530d9e1b5436e87070e0a027cb0b809d091e16bc3e18369075e193c54d86991c36527c1ef932095371cfc39b96d08c9f0da4b0b849301a603640c9864f2802456c466929d2de62a6aa00c44b088e136c26c83c107ba53c41645321a9225b421ebc44707820f5c2fb4ff780a61c1404f85af2c2e3cc2327c48f0b02527c1f0923d24f917ae1c284ee8923576490e405380a617ac2d784912eb2027c3e1864f01b60e540ce95eb043209949b4837102c2045403196c929223fdc11c9541058a179c9d44ff78e1e08f4320932128622e361e192968c9f16bc029819d0b5e1244bac809f0f860ebc2f58b8d0e121ab434180532d36018ca58922b0e4e1cdc00d807100ea01ccb7793c3119a193c3b1949d0a5214dc94e85b910f644d43bb8bfa971b12441b880530bd61c3cabf807516764a5c5c69447256d2e362d79759013e1f0c1b8957f00e2006cb4d9381033a0ebc1b8816100c62e347fb9512a52f156c2b28496971b0454b028063271248b41178293286219941f284eb09da155cac64b178ade15b45f04699ae92018c95b449180a617ac04f85af162e2e340ce870f00c6124439e86a92e911246031837301aa036c387868300561f0c1d795eb252e500422986a50d325bc4a6d845307aa111cb0983c3092250a4838877109a95006a00922927521cc294bc0630b0a04541b996e71eba3f0caab84e7259a0f1c2ab84bf004e536cb914f5da91e5ca25c6c5af162e014c0ce870f022a161403194d708fa48ac22980751b82111c2ab85a30a7a139a58bc09f00a617ac3849617171a114c2c0927d293e505c04b83e107aa48f408a8b1701b653c4ade4b178b5e1f0c1d78dc12456168c03880732dde4a5cb8792fb2ea65c3c7ae8b17096209c45d14b8d8b5e027c38496170f860ebc1b480530bd62e34a86819d2bd6045403196052e9248a439b80130e6217dc1a2954ca7530d14147949a971b16bc02994d700c60672160c00f0522043cadf406386e65192029cb8d0b5e027c1608187031a036406e85ab02c617ac6fc870f2e7e233402984530d5a1aa434c84970f8651bc1b481932922018c29e83fb12c250a2031c6ad08a6477c1f996fe80a706340c385eb01b2037416085ab1bf25cfc466870f0d062e3429480d302c6018c94e85b910f6214c89a93a906d21ee40c997151536014c05180bf0e6257641a4872709aa1ddc227846d17c1014e94788b7022e070402984d905954ea62d7809f1e49018e0c681870bd6036406e82c10b5e027c2d58df92e7e566c3878b8d0a52058c37784030a6e1d8cbaf8f2506d21ee40c98063275258b411995b0a7534a3c45b83dd00a54a3e0d881b50475014e08b81c100a5018e0618063153716e443d87eb226a2a6a031c0f300c53c963e181a506ea1cf4b109464971b16ac6fc82c1030e063406c80d301ba17ac04f85af0e1e5cfc5c688cd08a6160435686a90d321f0cb83836903265bcc79294f1247a56fcad684e309013c96b8e88750e4e3c925c6c5ab1bf20b040c3818d01b203742f5973f119a2e3494e96f32e8d2e3622683dd12c222da160c1870b5617ac04f85af0e1237e4b0b87c327520b04ad9958d03260da42d58df9030e034c0b18435171a125c9c3855f0aca08fc94781c12aa55636ac69296ab671784b809604ab1b19bc93394d58c7e4a625c6c5ab1bf2036406980dd02c610d433286672b662e34a7853a98b565c7a160c5af013e1c24b0b87c303260da42d58df901a617ac1609387047e06c40e088b6a70f02fc0e093870e6122deac693a885831c24b0b85af013e1f0c0c9971506d216ac6fc8187031a036406980dd02c617acb9f94d52e122cecad98497293a0d24a78855f05825c3c45b805109d21c9c7ae8f24a9ab566c38496170b5e027c3e183690cca535468280c32e6117ae2d785eb250d5d0e1c88bb0ade314f42d18d951bf2125c3b883fb2de1444e2149112ae7b12fc947413f897e04fa5cdc08502b12a6ebb0973d17222e6c89f8a9aae7b5cf4ba1576184f209cc604571385265c4abafc3f30c9d5d7621190dcae531134b8383dd0ee6) (q (ReplayFast.packedGroup 6 0x16442c98b28916f0d6ca704777a8ea05c20f2c5910b26163c5bb4053916e16bc0d1948d0eee1b3c36a86dd0e0e1c140f288b700a6027c2d787b91536114ca6d9727288e045426c83df250e4e5e0e482ca95370ed41b981610a520ebc54d828f00c6045491695bd2b721cdc7fb93970bee0d441e283c3162f156c24c4a9b8d864ec44668b171535523645b92b695372c942c985b510f2232c9ed8a9b29514a3e26c82c89e770334aac4e1d87063ac26ecc077246933ce3f58e1701460dc4120834523cd2efe06694e2964f318489f8ac2953703345d84777916e16bc0d183af0f7206741b98dd103ca4a1c54d805309361c3c22483c322aa018c08a8eb92c420b1439386170e6e0d141478269100e23343bb94b70a791dde34183c30a52027c1f98537278650a4adf8b170b1a16d443d91350eee2f145938bff024a2fa254dc1e500a6561421a863f078622dc2d78a9a975f039c07180eb1e512a6e9438449200a1c9429e819d034637449bf8d9506e604541d784592c0a56b4aa944498ab6159424e44318b46147a0f2cdd9116e014c2d78e1d175e1b7436a8431033a0ed41d784491be2079c0f28077051e0bf4a938cf3245911264668f3a886310c45d787051bb238741da88b70b5e1124226819d0d9e1b545df811515352efe1b88ff70c3a54fa5d7cdd9086238741da83af0f7222dc029809f09361c3c8dd92271be21a0c466802b162e4a3ca668bbf253a2abc5fe85910b6e21e443d91310fd644d4b81832306ce2e0ca468bae977f126c1e18371177e11349e18293292208c416284e3297553362188e1d076a37648dd928f00a6489c24d8df1119a1c3c341802b075e533479dd6f31e75533624d83c3177e0fd4a66528f86e2007c0d881b7251e4b7416254cd86e24f0ca4882332a5937662188371116e014c2d787070e12126c3928ff7078618fc0d183b5075e3764a8e819d02c205cca66551d847e070c33754cd86e258140bd93731c364e5ca484dd98b5e22dc21880530e0e1c9424d83c30c7e068c1d783b506e21c247fb83f50cce37649b98e1b292253340ce4f1f81e603c478f54cd843655749cb954520e152de2d18a32a95b01e42005401adea16da96fc64d0bed41360c280eb0b6d386e0db904c8863386c45b8053013e16bc21887052c2e1f0c1b486dd0e0e1c140ce8dd1075e161408a80631ff2524496f940108a6505cb9383df271606c40db82c4a8033d74b0f91ab0976470a96fc449089a0f541ee83db0182007c9c54f5d89d2139c39f8d0580960f92218c431116e16bc0ce8063022a1614029900509ce3f0c3878053093610c445b85af033a045470d863f2c0a19ba218c8b70b5e068c3dc819d00c60dcc1d78dd11c36014c5df849b07e20fd4218870f1eba5c1c04c94190ee60d4414788071a0a3cea218c3c3022a0dcc38496050862555cade9155209948862988d52a09b0d14149904c9e4b396428e4e1d916e4b6270dd2df116f014c04f85af116e3c943828e1b1c3a5d64a5683711fee16ac3e183971ff6064c29e850f2492126491083c508b6547270ece1b1e4a1c1c38288b70b56058c029809f0b5e5d643e183b50326387424c8447078a136426d8a9a9c3b0dc47fb83c3091610bca4f922103864e2c3b882930e6e132c1644a9b86e23fdc70e82c903862a6a70dcf250daa1b743838705116e16ac0b18053013e16bca5b94cd28022334bac87c3072e3fec0c996f31c36492484491ab2e16488270dc0792386386c9188d9525393ceeb6e923101e63ceaa66c8b7013e16bca5654b79e4a22dc1b887051fee1c1c2d5816300a6027c2d7844d0896112424594b707b64e2c3b882930e6e5332a5bc3b52b1950c67b884091ee542f6859840b21794dce2fb821d28613c9602988b7013e16bc7929373296e126aa8ec1c1283d52debad83971ff6143c29e54ad876a5d6a9b9cf2500a616ac8c688b706e2027c2d797590f860e5c1da95c0a4430dc49105231adba406a853d74d1f065d3c7cf4f69a14e3e7c0fc8f689e4b014c2d5918d246222dc1b88163013e16bc5df849d0936159422c845b07ea56343dc8397076a455479284350e1e52b49e182930e6e0b1a792c5af013e014c45b85ab231a126c24e856508b2116cac68397076a0dc40b191551ff61ee41fa92312b621c24a56844d2a3a0f7401348b780a6027c2d794b7116e3c9438296170d9e1b742d581630f860da41cb83b51ff614f4287924909320f142b2845b22aa507c111811729224dcc39f938aa6e7157c2a895529e4b014c45b94b70b5e3c941cb8ffb0a7a143c24d4f2580a6027c2d787670f864dcc7925553ae4a13b2792c7c31e4a585a9b9c5ab093a116c24d96170d2e554a45bc0530b5652dc9b9809f0b5e1f0c1cb83b50326576438386dd0daa22dc92480c328022334b799730916f3fec0b18079116e470c46696f31c365cc46ca80c2abb316bc04f80530b5652dc9b987c3072e0ed41b4918d2b8316ac9188ffb02c6127424d855f0aa2159422d80792e164554a8e8027022e139cad982c507c61cdc1478a332b514dceb0b873d0b061aa4382849d0abe4dccad954b780a6027c2d794b6ab67157c2a884e8a96f16ac0b1958d06d21ee41cb83b52b6614dcadf87070dba1b5436794b70932111c1e2856508b60f6c8aa82232c1552de36a86dd1ff616ac0b183c30916) (ReplayFast.packedGroup 6 0x6846eb93570ac2154c2728f31059e1244284850b1d7237cc315800724fd142e785862b269512461f382cf09224d3430a85090ab60d0c3b783490ac2110499b8bdb2606499c293806905fa2f440c88bbb169a1d347224491ae123ae40798dbe859f117c5ef41a19bae4d5c2b0855309ca01347988509069206c42858ee90c2a4d34b2b82cf245a3bb495f84651bda06846d980e70922385295fc7730ee21db43b78bcf12ae14ec2fb8ef90cca1efa285cdd71e62142c776862b26ae3bcc304804d0a121bf432e889122ea4afc01b971d1b65142e9ab8ef30a124cc46d9971f0a150b3e30a87730eda5c8c35b41a1a6624d5c026850903420b3c77441a19d2e3bb477986090c5606844489175006e5c766f68089002a4b7201bc0372e394cc69ab8ef30c121dcc3b6861b0d6e5c8c77493311de21c1477c53318a1251049988e7eae471c2477c570981e6364a93fd27f1be538ce1f392969baf38bc6eb8f3117bd375e22f84611c663ae46eb534b800e49fa986d1f30ee61dc44a885f70c96420c73b52618ee21dbc32582e90ec1496e2a9856109d947ee026934a9e473c8c846c5610aa61392791d3572aad194e0fb8e8c8a13100c2848f230fb2194c846841108163ab2846cdb3080a36aa329c50908063c8c3ec86531b5e3aa420e8ece9e6315942a98f309e4715942a98f231e63120475c847e9e473c8c284865309b6496c6d78ecf084e3b4a791cf230c2a100c19d85530eda1dbc1a485610ce219bc31d908d1d7259648fd871124c213a416485c71e61498679184030c2a19bc31d863d0c821424329834306920af426c82fb24b63b74b848e92a4b7496c6d9840d1b6d496e20884151dc947ee79184030ce2423475c85650aa611fa846c5650aa6423497d8480a11b15942a986ad09093c8e79185090ca636ec76b84111dd13c8e3298509175747ec6d984171d9d195632a8bab1da610147724bab8832101c76746559d523ab42068eb28ca7100c32a92610ca5071e1a6833b038e072c30d82408def09345d546558caa5d84b914655a4b610a421586550dee07fc75681b10c424b7c73f4f058e2e4c3237bc1b11d5a188478992df0c8a39fc7788f130c4a423402d888f105e0f9c0bc4655a4b60f0c3b98565069e156c2a981b10bf2195496f91f71cfe3ab41a18349263a5d0415e84d905f63a647918f048ca7496cbb084031b7636ac97d87d90dee19542fd86531b7e1ab45fa46f78362496c6d5862125be368c78986451b86156c1e185530ee615941a791f71b965d846dd8db31e26189498e829d084a1bdc6db84d91b8e1c5c39788ab112207e432d4ba19b86368c1a6834304ca07e45d0525ba4b6106c211840324c236ca92dd76124b636ec2019260aec306c430a966ca4b710747744ba1849a2e824b6d30512da451291ace9d1d22389c37d91dc8d830f0c2a9856101ee009c272834d0aca143c91a86c101a6496a96fc7730ee20f0c96f528f89b64a3abafc5112eb71dc43b7864b0ebd5d263b8876f2e915d5644885caae3f22448ba971eaea31024927574f9b6610946db57498c92220e286875e82f3220c0bc8ef11d9e124c70a57418bfa3bcab9fc7710eda0af4b6b5729876a1d9ab92d2cf1e195c8e0798ee8a3831dc43b7875f0ec213c416891c1113959b63b98771078659b2b8fc5ff08464afa963c3c323ed49ae93592c6ae3b11948fa5709869a0d0c1328e7b1db60b54b84571b9d96102c6e7570b8eda1dbc2e387beaadb1dc43b7956cae0f5c1c759841b1dc95c261268c78ae0f107c2128eacae075c0c207841b1d515c0e76784091d59019e73f80671d9d3c4e3b9877103620f0431085f6834306849468f12ae031c042e556ff8bfe17f476055bf86de56fa02ac1f900ce0152b7ac05f03f2092c02a56f18c3a44dab75c4a90d16390232fc62d0cbd01563168054acbb0d14b2e56e78f16591ab6fc6c509dd58be25a80cd2c5d5b761b2868d1c811b9e3b786e6ac5f164c2b78dc8a5730e6c95c5561823e476c18495c4915f114c45741bf8c1a06fa904c2bd2c5d07ee02091ec83df55840fd81ef1ec5203e90490f521b6106487d428980ce09340bc880f0511482690490e9080a441a904c3e7081a5b7244ec639241122362328037113a2232b6ed0e3080e43d2b45c06d260558863f58becac3f1644aa693c0ac2715e427251c98b2616dc8e491eaac17157c2a884e4abdb046427555d98b364e7a69dc4b1095634ea728c5911ca1570e2c084e4ab83047c1c49568ab7f1eec3c455b18afe05ea89bc5790a6a44da41dd4250d6e1dcc41d48d1851a23428b9c2932bc645caad6c5af1ba23652ac6c36f0f724202aa5d5c323ad55169ed91c90b714d1e34e93468d5f1abc39c878ca37b01cc8de550da5aa4af2a6bd57129ad52d61c78e7ca29315d48a451e183f247820ebc56f296900e601c81d6a8430d7ca1044c581aa57b214cc29909891b8e371950caa830d2c015868306720902740c3911d0138a6af58e28a7770d6c9dd53f18b464fc29fec59927f939062b78e40a7bb01e49ee553f871631ba3bbc3590eed54b60b2968aaa3b1844aa554e3a9c62704aac8946a9c753341c894e1871e245aa66c5912a8216d2a5bc50f295931f61c2838106fe31f2a54c3c303665d02a46cf8308363e7aa3ac52d1899511e1b2877aa50f15bc2b889029537))) (q (ReplayFast.packedGroup 6 0x1ec72c8e3f028e4bdc6d940379de63ab48ba924f1c5e154c2b08037038e139201bce971dd23bcc75685ff07721db477a8717006e4c1473f81ab11760b543e491670d0e2f1201bc34306920bec17e807b0d81000e0038ecf2ec23ba40fe8ef31d5a17fc28480371cfe4c1403d88a505a20ba471f8ef50e2e18a40018ef122b6385437e8659111e22c43a784f109ee470c772843701ce36ca001c6290e2e17fc1dc86751b3222448ba92d700064b8201bc0071d9e07f477981a11d5a3cc415d81c507a65d8477485ff0a1217344489175006e37b437e96f524de38522e6c65f03fe463c6d943d3aec23ba431685ff0a1238bc421924e85775d84774862d035617fc1dc83c30a121dcc2b28771069e156c2a981b123ee47ec2fb8ef51c5e191438b924f22563bc20fec0071d9e5d8477483c31d5a14243b985650ee20d3c2ad85530362187c9ab92df23ee17dc71786250c8a3bc4378973f1dea39fc2ff834306923a5c17d81fd05aa49ac5dd91a31b6610dc77241a19e6206846f683d305763bb21e9c7730eda5d2a15dce631d5906860038ecf2ec23ba47568f310a123ae4024924d1dda072414e861f1de60f4c15d8e2f249e068441c88ad0b9a1a2c3468c4487a7001c76797611dd201240e4861f1de6176475c8eed1d5a17fc1dc8f310a121db43a4908d17f61dc43b783d311063bd21e9c60b0e2e18a444783d31722252434387c887a71a2434889530f91071e3b8876f110506862ff924f0f9645d42e88ffe800f142400381a10ca61bcc774862b0bfe1d1c77981c71dda20dc1e98ded249a1d2415d8e2f2ea2210e8ba88910dfa19623a4c20f1d2d0f4e00381a10ca61bcc77483e70e8e3bcc0e388371dda17fc28485650ab600dc8ba889124b64db415d8e9703fa39fc6cc87491de1071e2848eb90c36084410781f91b663a5c73f8043104647ec0e38ef507a638ba41bc2250342194c3798ee90bfe142477688371de219d437888431bda11948b880369087194c3798ee9000e012410881f91b6620d473f48378ca63bb400381a10de63ba42ff862b0a12084410781f90dfa36cc74b8e7f1046191c77a90491c7e196493d80648e8f08441078db301263a5a379c3e7252e194c30a800707ce1dcc3b881b10c7617dc00987730ee218ec8cb85650ab612648ad8e7f03ee02246d946538342001c79883e70ee615943b8855b0ede06c471986f30c2a18ec8cb85f700264cb43a386530dda12648ad80dd106e3a140fb80891b7d20de1a1876f08be2924aa789288ca70d3419d8707048203ac711915b0ca64b946e747478ee61db438186b68de738cc00386f301d638648ad8e8303ee4c446dd46f39c660f9c2b2855b0932001c8ad86f304224c446d146f383f2001a248c7730eda5a721e9c29d299d068671983d303423adc30a87710ee618ec8ad8e77232e001c0fb93011b550f4e1f38565162d068675680070a1218ac0d08e0d00c2210c4498509041e08443808e911b56024cb7f86588343001c1f393111b5607fc73b915b252d001e7988509000e3ab41e98e2b26ae068475b862b2dfe12446f38eb91d761bec32e888f23e601849378e0c80c301840bb4491800e03c475641a1800e3cc43b9876d0c2a068475d84910d6d0f4e0038f310ee61db41e98ebb0c361adc71987051d950f4e08180071d5a3cc428487730ee21db43b781b10d06068475b862b0bf61bec32e888f0de625445ea870f07a64c349028ec30e8e39da1e9c5530ac20f4a379c00703423adc31585091d5a0f9c22184470de6176441b8ec3113a470473b489d8206208cbaf9235028638ea41bc00703423adc2fd862b0a123ab437d865d111e3cc41f385650ab61db43b787471c6639dc3a4d15b09311bce0d080071d6e17ec31585091d5a1bec32e888f1e621dcc3b8876d0ede1bcc7618e330e8e39dc4b292048e8f47cc41783bb0356424444e87490e9a1f245ff868717c51bce00381a11d6e17ec75687730ee206c437985f70c96190c73b80951d7d1bce1f381a10886001c75b8ead0df61a0c3b8895f0e2a383c38741a18a1206c430a81a107ce1dcc3b889510bee1a1631d9296834318540038ead0ee61dc40d886ff034112461f38ecb059f1c1c94b41a197ea19944b285f6800f3cc40d082cf092218540d08605000e00ec08185090d0a555c970973f10663a5c8f9814d1b66010c22091ed24ce38fc0328ef48d0b040c92d4491800e040c2a9856107a60684302800700763cc41dd85090ee61dc43b6876f0362124441b8ee908be2f844ab895317c647d45ee86850bee20cc3798625105e3c343e492050c863a0c7878747212120de31581a1000e142437e91dc8923001c28486ef09221bbc0d08605000e00ec79883e70a121dc40d88ee908be2f3c4ab91f5088e20dc021889b03920894976938b1e1906860038f310a121dcc3b681a11dda186c35b86ef2e463ba4248c62b23b9068600381032aae001c0818f310a12154c2b084ed0342156c2b283e7092e06c42ad87710aca1dcc28483e70c3e2d34b9f849922b60d0c3b7834909222f9c5fe87430e9a0bec5e14b4d8a6e14d44a88bcf17a617dc2548bd50daa125a285d205252d124628484911d72142c0788dfc8a171dc43b792012eb61d7c74186432e4912463b78f0b24023ea20d0c62b0e024772003cf310342001c2308bde800f) (q (ReplayFast.packedGroup 6 0x170c77b8ef92295044651281110a7617f2088c111144a192c37985088c970444325829d02d2009400d8013078200842c086fb146244fc3f988c920021c9caf646fb82221bcc512462586d21886147831723cd14261e083c70c410b6e14682da822304443128a3d0df616e429485088df7189451e83c110f61fac89a8e171c86028c34182ac8c4b1bec312887b0d831fac89a8e1708ca390a312c1110aee16e42db85290b1a164c2c785910d821d241e183c50c491b063608a5c8e93590c536474781524dea37dc1110df615dc1e283c114c61d1c70b87ef0fd61fcc42a887b119216dc72185470d0611a4a4f8a3c8e8f28941e280a30152477c51e46fb8782438c7568eab0be91bde0818bec8223289408886930de714ec5314693822214a42bb86f30d0a21ec34946f3822215dc37b887b0de51bde1e087eb226a385c72180a30d060ab451e46f38a521a4e29b86878d0e16d2329c3850755044608883c102d21dd42ef8025002617c42fe82b30e8257b2325c2b313a917d62df85c5229504461e081110ca6192a088c3c1078611142c685930b221a1c34986c10bea0f0c0128013078a008408884988d83509c1e197570262251a349c4ab096a142451c46878b22163c2c683c3078a297424b86d9096a293a325c64b0aee16d432cc52d14a9192e32586588d0b0d9c3f591352a52385a32cc509147a12a41e2957b15061b64536464b8782192c46786588cbf12ac4944659878a0f1c92896632af5194e43d864b8fd644d4a288bec8c4318842724647a2c2390a312c6d9092d17f61e083c70af217f4310c4e70c3f1c9c08194dc8bfb0f041e396128bf71dbc2cf914a8ba31dbc6ca45cd8d06142e0518e048a130f141e083c70b021394a4f84810e4e1a0c051877e892314b450e443f87860f04213841521a910f601f949685a718a420f82d285c70b8c8ff43f78cee19ec13443d38c0219721a7c3650d1a15bc3be41c588c2202a0d0c6772cee1ada01bc57d2b7d001e02880031bea50b2001c00703423a5c01b8ee500063c4c2ad8343069215840e28ee92ec218f4320851d05f6052c0a88e3f02a638bc4868db2838b001c0d08e97006e3b940e2935702a238ba0e2c00703423a5c0018f130c4a142477981c5041e4a320e2c0070a12000c789931d053a00dc7728ef30bfa0714778889111561cbc38b8ef50c92192c76794411cfd068601b81a0838b191432386431d9e019c21f8ef4806f00dc001931d06760d24947403783aa3be4003c00300a215942ad834f000e10f46ee808e800f000c78980070c92190c94b400780063c4c284855b0ac200dc0038be717ae0fdc28e400780060f4c0038f13038a141c3269296838f0d9c8a78e42838b001c1e98003038e3c4a01bc00707a6000c78981c5038e00dc0e2800707a6000c31081b10a164b7c28341c78c8e141a0e2c1c500060d3c0e38621078214243b881b117ae00dc21983d50a1617349c58490838b0f4c00381c71dfe0714380803717ea3c043828f08800f0d3c00186210aa6158400340378ba200dc1a745d18d864a5a2e6ced909e63ea2285cedb1e2a13cc780450783f2083c739443f8e2e4a6c90b872e87a70d3c00186210aa615841e9843d087e001e0498006887f0d3c00183d3087e10f477e80371dae3c4c31083c10a121dcc3b88e9d0a0e142c741450783ea4bc49678f0f0c863c321e9c003069e00dc02885650ab639d4047434f81e6071c6df8eb901e2364a174cdcb05aa2e8215dc169033d07562e39728838f000c78986250c4214242b2855b03621a0c07981d5038e36ec37d85fb057636bc24b86471b4607e499142bb9b760d341a192df0c8a368c3878dc304ca07e437b41c7806e071a0eac00303aa3c4a0fec4ab1ac90756bb086848343000c31080510aa615842834007a3f613a2001c00701e6000a003c0031e62001c0d881a10c2a5d8475481d503fa3b6422f92970ee61dc431d85f714721c1c77041fd800e5d8479884910e123b820eac00703425d840018f310dde1bfc2488ed88343001c0d08daf038f010c04481ab8aca156c73a41a180063cc40d881a1038e06ac6df8dab1d72186c24881fd1b264b7c377862703aa368a0d5c1ab1e4507f61e180031e621dcc3b881b11d72186c24892df0bee1bbc31286451bf63a240eac1f91f5d06ae03780430355071e0d083c300063cc42848773069a1dc41a185530ac206c47858eb71b763ae430d8df325be17dc2308e830c8a3c34132824d19122e9421b81f51d3a5cfc27241a1806e06820e2c20f1d3106ae21b808e8343000c79885091b7636ac2fd845f03420f2c95641a19b7618b43148da31b9601ec444958b17bd00de021918e8007001c2848773069a15943b8834f0ab60d0c2a9876d0ede06c47988ecf1d5a0f0cbb08ee90342000c776861b0d6e4f0c96f91f70c4a191473f82651dea3bc40fc824d07de2ec45d1888f07ee20bc5d3874d03a9000e0d082251d5a001c76797611dd217fc1dc83c30a121dcc2b2834f0ab6154c0d8868303fa3bcc0018e97006e3bc433a86f10c4e3664448888f11321a4c387820f12ba1f2438b87291dea2ed40e191f6806f001c76797611dd21bf40d081b10ee21dcc0038ecf078619142fb81c503865d8477480031d2e083c0fe8ef31d5a14242e58891111e45d49278e2f006e18b43148e7f1dea) (ReplayFast.packedGroup 6 0xf14524859d0af6210c24c868304c2097c015914b0eda1ae47d78df32a9e17d2033c00307860f0473f80671d5a3b3c019863903da00f43068dbc949322ec2f385ed0dda3cc47e985290d86298c78e8a491f5e09fc4ca4f1d896a3c74aa290bc9e3b0f141e08f1b0b7221e446593db1e3a37ca85ecfaf04fe244a524c3c507823c6c78e85f494735bf443d48bb9fa622ec524853b217a1dfc51c50bd94422864256850894733b6c25384b3147129262ef85e70a7619a24aec003047922ee5318f0f117502b60568a48917725742f685df0d6e1efc88a88bb14f942461e183c121c643d4204910c92bb25742ce85a31fa6179c2ef83c30036004c1e0853d211b19aca40495d8bce17b4376876d12ba452c2be8b4d1e6206725d0c3c507820f1c26584d51741420e19193d29e273c4c3b68e189fff1db47ff502da89621ea7ffc583229517d62fa8a88928f16442c989469fcf000c1a6833b0479220e40788829fa7179c2ef83c307823f4c33584429fa710fc5124faf878a0f042c480bb09013cc61e183c50b56037424c4f238036004c0444f1d8d6a5caa78dc5ed0bbe0f141e0961b09020ab4494c5870d71236e6f4859109de16dc191839110f6236ca2589289e1f12d47874f19829a40b278ace1d226650da789c56b1bd205848a54f0f895628e2343c6870b713c36472880f13753c262d483c300360f1401091f9092d3c1625a84b114413c0625a88f89a7712d469d4edb87860f0476d93f708123b7e20b8f809db70f0c1e090d5103a43ba763c3c507821c0cb934ec38b66215443f4eab8a5a37e470e4ea18a5a0484ab44e339c663a760b0876f0b52532a73ac78b0755398e04f94e89cb31eaca974dd782c6375a719ce331c930e9cb764e4591fe38fe4078a7c9be737cc46d4e338b521b648b58a0c9c5f1aa483a4e198ade15b45214e0f8b6637f68b794209bf3461c2d94df582c216248a54df3901e25026f4c5710ada23ca5e8c7b925460dec2c58bd102f6006c00984dd087e022451283c3078211126ebc76f2a3d372e1bc86ab0f0d36661bc93948913161c2444ba5974a42f47bc4d9386220eaa4afc3c507821ab44af4c898f721aac9f14815902a0a9a5e9c6ab26c52f4600980212b1a1ee406086ab20e92eee1bd817a976b0c5c97c4a5586d229525d2d431082e108c8564ba18b0613b25a6c76d02c2162c8a54b17a29a05ba52ac28f062e0b22524c8f3120617b42ef80130782008406286bf11be4f2434888c721d63f9c43884610b7128c61ad9522943b0a3c18b839305f102b64078a430bda177c00983c10042031435f898f015a483c7e98fe70fd6117c3a449dba2de16e24eac8ef143202b44bd494981920602012c02522960ce43c4946102c23744304c6550a762522032c3851cf90096a3083c11d96000c73786090ede179c2f883c709da009414e811500ca100c29b93070ebe20e47828f1c80cb1db44ea8948804b276c0018e6f07823b2c30483c31dc21dbc2f38025003617c41508ea5143a100c29b93070ebe20cc78e91f300ca392409d82e721063a3250eca2513ab0f0c77083c10036004c045971a93430f141e38f191e3615a24afc5890176121a4a8c4ab0b6d04462bc811089130f141e093ec822304444a8859d106e1c1c2e441118b3a044424445f5901e2422088c8370b3a0f0c1e284990bda179c2e285f50dda0374088876d0f76452c0b0819a822320dc2ce83c3078a12642f385ed0bea1bb406e86c3019210fc4af8a7d022224249c788da92bf06643e0495d8036004c90d803492b715f42cf87ad0b9117d62fd876f0f6a37a42fa45fb82c215fc2fd495394924f244ca495187860f04221843f12a627f40cc88ef0b3a15e42e487bb12a1254e21f83c3078a167441b84990d8603244a981610afe06542fd8923145a0e0c8974953887e0f0c1e2859d09320e9c0cd8187236209d44d04951822228a24a4ca29101e23ba486c935019a26ba461c947019a270245dca6d0d1628f2455c3951d4110fe00984030036022c21f42eb85d6231a452d74d082a10ac21090d89133101c2098f84887f10fc44c41bf807a06fa44ec3c3078e4c4a44cc3c3078222647c18f8d080a3e5244cc3c307822264208841d21ad22661e183c121ba102c87648938b260e24a004889adce16e2441c4b514e5210e2bd9416906f16746fc480f82221a1432ac83707860f141e386550a12171c2de85c3080a3b7c77085688cab0f0c1e086551186203a32ac3c307821952407c3c3078217d4407483787860f141e083c71016203c2e285bf0caa230c2b4480b8782171c2de85c31d963b1c8a5443f887e0f0c1e0880a903b108cad146c18b021202342c1110806006c009808f02221a14360480b8f963dfc2068f808f9710642038f8a8d83100c2f385df07860f043608f811f1610243e546c18806179c2ef83c30d82101420d866f1f1d1b0620185e70bbe0f0c1e08f7f081e19bc7c246858222100c2f385df07860f04360868510f610fc2dc841d082210a433790d8887f108421f468582220f043f591350d0a385c72180a30d060ab404389568d830444043895a8d0b044420185e70bbe0f0c1e086850d82435420b87cb8cde4fda323c64717d91f263a3913e8eff006c009808a8e9321ec2dc46fb835a06bc40e464b871a58ba2fec57710ae390a284c5c70b7a)))) (q (q (ReplayFast.packedGroup 6 0x8b437986ba845b023c05683c3078243c487091090812072650c897b002600840609236811f02b40128683045a023c2e188df0391170e3dc870a811f08b4056801b0026023c2fd422d815a179c2ef866e839325ec50c868f144102b62ef80130cbe02b40e48032815b0f042e1865f0026008436080ad21be08b44bf84650f9d08b60098021045a1f3e0608fda815b1b0405682290dfa261a360c5c30bda177c05686bb0cbe009488791090df229b22e1c5df015a179c33540ad815a1ee436080130cbe177c0e480330026008406294351fbd02b679186c10cbe024c53183c30782111429480ad0026177c0e480330126298c71985c304060ed41008f748d83024c5318e330cbe100c01285ed0bbe0f0c00983c100422f4435f80c11e46111429481c90066170c1018f9b1e523e047cc86051119170e2e1859112d5197e1e18025093603241e284970b5616a42c686c10a52024c5318f0f0cbe202c5e88e190f9d202e049819c8f9f25f42da839110f62a2489a89528de700942f685df0e261c3c3dc86be8d830f041e18f23088919560128b8c8c130f0c00d83c125ca11122fdca1912f61a4451445098f9e1df2244c003045200ca130c34d12b9044620784291efd024e012883680cf4c8401940258126298c13081990126298c13085fb004a28542bf81610c12452c001834d0676122403386c302221c14284823d1086247c4bc8a0127b645649e44111804a024c53182610afe0584304914b02220f0c1e08ecb1dc23be420286f2804b024c5318261032a0092284c09314c606541304025804a024c53182610bf6044432a853b145900961c284890c12024c53182610afe044436186550a12171c40580250e4e236c45f88cb0d824f6c29c892291b70d6c08887790d06117c421853b143118260498a630b7a0442244ca7d0126298c13081110b7a2d32012c0251341098603382610126298c24486090221220e10181ed040a3daa379c53b13f91b069ed87970b2a24b224ad06d03ee3d62130c261012628f42538a2514c61bcc08842618126298c284811081271b0c130890901261b046f485eb0d8609844848093092a1b046f48a0111d6164427785b7064640b2360c26111061b0470c48839106125604989090b22098403386c3092a236c5e881931c32243246dc495012624242c882610d8637a446d84ef0b6e245c1c788791196164447989bb0326203c472491782c616ac7ff4883812624242c888830b6d1b060338bd101260984360490daa9a23ce9ed94e10f2d024e130806709561b744d2809304ea2802049c4ab04c2242403386dd134a1b0c2c8838f0f2e234c3fd96c10cbe064c36189090b2212ac13080670dba26941c7879711a61fec46787eb12260f0c00983c1004237a405f88f3101e504448694cd2d8225fc1b787b90a52197c355823f1b9611141cb8093076d244e25584b1143124362558a429213019c7198a829207438c87a840b1f39237e3bf8eda811f023c76d488380ce1b0c43c88cb1105230e1b48bb48d8338cc3618a3d141a2a0c2b685ea8d0b276ca1044958dba019a137c5911c1d0986130845d00ce1bbc1e183c50782125476385892e4e120438290e321ea4434848862b04de3ae4019449580ce122413080671c661b0c1e283c10bea164424a857109de16dc191887b0fd605c405186c0892b019c71985f50b22098436183c50782240c2b784ef0b6e0c8c43d91350efa1a0ca4f426f8bfe00f4102916484c30f141e0949f04c2019c38186ad0d06122471986c307860f041378a890ade12c451684430dba14a446194e284df019c13788d30ff612544a096c10dba26ea24ac26f11a61fec467913500ce15bc3be836512265b0436e896e84df164403386c327b61e5c1c786dd122d098603384890d061ab41308495032609bc342898f04f62842342c56f0d0a1df2137c06709121a0c3568261092a064c71988bf1196237c4ca8a1504de53cc4e048df80ce1b0c2c888838f2e0e141c786dd133d1a161ad836512f112560338e330d86242448188df0b2215bc1b286dd0efa239445f838f2759098603387030d5a12242d7868500ce38cc544898f0b220f0c1e084b11452110c294940e80cf019c49482610b0e375c784426184c2298c24a888312520984531849500ce1dbc49a85ad121924d67848066925309845318f0f092924366fa8f00917717b42ef89290d75170e4a689571102259a24ac0671d3a3f4c28480671fa6170c37588bb0b521dbc71f8495033923e62f385df0786006c00983c1211922ee13b88e48d271ebc6ea45c384c2019c37585a911f2203c539876f1fa612544d78a6311f215c42948935121a556224ac163174109860338fd31e12170c6eb40678d8617b42f383c3078a1bb41238f31117629241308495044a3ebc3498a630b3a15ec42184990d06097c033802b22951a4e47c893514ee0e442b884ee892b09842f385ed0dda3cc4524893514ee3f4c29486c307860f1424a84990b3a551453142618bda179c1e283c304c2125424c8a490b46293c3768f31126a29dc1c886c32b424f6a24ac8bb0bda177c1e283c1092a3c6cb938b4d0d7109862f385ed0dda3cc4524893514ee22ec349826104be553a349cfaf11f20f0c1e283c12112126423f859d0d6a298c53986931e09292645d85e70bda1bb479885df0786) (q (ReplayFast.packedGroup 6 0x3b5a04ac4052541015e34380551d6e3ba436084650d0e0154360805703aa000c73082031b7607b4741968b2aad015e34380551d6e000c730860d007a0f2c36087730ee2154c3b6856103aa015c35f845d239e20f43e681bd053a1d0427240578aa61584a12405587961b04001805500663ab4306820500ae3bc404a80030066081402b8ef10df2189c7569703084636cc03781ab287e1e8a0d5c0030066183474740579d5a000c01987730eda1dbc38280571b66108c16982250d7a458caf9845d048e3bcc8e7883322ea20bc4488da103550b4e2118705000600cc01e87730eda1dbc42081a908ba1ffc40081a10d6e20bc44882470c2e368477981ab8c16202a02bc1ab00060d342b2833b0aa61db41f7405587961b04001834d0aca0cec2a9876d00aa015c169870503560fbe2408dee83574b6c03781aa85a7106c00182d31cce08141f7803f241a022c744806923c2387a169c701000618143c581f91c9a5a2c4118e251cd60b4c0ea8e5c8f17189c20d87010aa615843c581d509c91e2e00187710eda185c3a082bf23ba3892302c62708361c04102935087df000c73381c51bf5015e36083cb00aa106c2ff8701000603cc6cf820500ae5d5204ac77f07dd015638080031ca601541138de7012a18140798daa8c0b39dc0018e530c0200fc30296f524f23832302c03f24be5c0a04ac0031ca601541138de701e658546d540558006394c102870100aa36ac214802f03522004baa4055869a0cec00186050476394c30082050e0200fc02a8ebf2c2a39dc04a925f1d5101561a6833b000608ec01f87050f16483402a478b807e1dcc2ad876d0ede1bb40d0864524f2492202ace770006394c300834d0686091c13184931d525c0c02a46058006394c1028605171d0f2e34386c100060d3419d823d0796394c75d8229187a3adc302c1d52e0d0f2e343878b0aa6159423f8003069a0cec11e8605079618a431687cf1016117c61a82291cd64984726480b9dea498473f47cf88365c0cb8397491de918163608003069a0cec11e86871cc23ba4114845f186a119620c81d51df90f2e2a9856508fe000c1a6833b047a0f2c20d9703084600cc6d9820500de181423287a3a5b637b2302c48917210f2e37e860500061e8c019845f186a09e41e5865c8f471bf4302803d04524caa3c5c0031dda399478587010c1a081420d878b0c5218b47d492611d091e2e8e2877f80ae2242385c22b1bb51a1e360870b0c7e154c2b081d50d0d1c2e360876d0ede4a5c383870a859f0b3c338470b876a1f02379c06f25b51b060488dcf01e63be2343d2d524c61392334c5d90ebd198e1888f148cbf12ec29a84e488eb05ec27384e90096187423a83e48cb31b648d744e189c2467232ac5ed04791826009839b04320a3c45e94df02ce550439880272dde597a2facbb706222f322f8c0130c3650ea2f6c013101200d22f3c00f24ad004e0098a0d050225922efc571234e1e2c0c743c7896a16e21e2d2af10f50f0e1aa8d92831f0d643294093873e1e9a00dc5ad0781004e00d8093031e004c7d7819c804b0e44758852d2811008643c85b88037063c0498a63078e3c3c00d83c70026024c5318a6d12762a0c51e83912a6e15b474089b48037063c01285ed0bce177c1e183c50be200842d4801b2da212820c7c025031e16b41e081931c89063e0c783c70126298c01283c3247e3c3a0c7ca830c12004c0c98655004a063ca9d85f4831f004c0c9809314c616440b180250eda161c47f914b0ae2063c2db922710f2207c4da4655878e29b2304c3c714da182432a86c513691956304809314c616ac78984ef071e26d2304c013004a54ea2fac09314c612d494385f50a323c32010c09314c60f1c0098a6d11fe24ec25a857100422a0c74083912dbe26d2010c0211c89006e01280130922489c0b0836b0bce006c3b781d320624ac2116c393045917ee2c893488b8712d428cc38f2dbd12461ca8672878f0f1c722809314c638cc54180130126298c1e381930922257c71989470a3221e446591310b8608641ca93d11275170e01285ed0bce177c1e185f12da2126a28cc025078a16d42db86592af6244a248c0130126298c70c895f250d10fe2c88950878f5a1400943c18f5e41ba116c317268907261c88eb0818b54940f8820b215502b6ae5887a811f198c100820503da426a010c025004102361cc87a28027004c4c640218f5e4f3a009c08d004a0f0c1e091e5004a0f0c59d83c1011a4af4341849b01920f1424b85a9247e004cabd80210126298c536958d0c1214a404789410ade0d947188686811f14a40478a5914ba15bcb9d408f824214a49ff856f14f9008637788f90027289401080130126298c2f385df1e0a19a476d4021811a004c010801b25b500861e283c1090222ec1564013811e023401283c300260f0401080bd23c9023e04683c507825c9c047809314c612c43bf83c307823b6c3848902811f024c5318e33011a563432a83c5078225ec5168a290b2215bc1b2880f11de5c9c6fa86830efa231c438856f07860f1c2da85290922227428c8430811b024c53180ad122602b41e1801b00260f0404780c521e243840468f9908160722062c0930bda177c35d86bf045a1c240568bd1018a10fc047802b0caa14f42d18ba0818b004c01080c513aa3f7a116c5ed0bbe) (ReplayFast.packedGroup 6 0x50ea16ac0131b510b3e00993c2854b004c36842a18026507a104c013282907ee0099428838b004ca094179802646120bbc013275d0256009921480af004c902403d80264762018c0130a8500a600991cc804f004c2fb401d8026009a000c3490ede0d0c000801d0052015c0bb8031007a02520bbc89f05f20fb202bc0570062000404a802902ee0244316850700062eac249817908523a5c0198ef11dea180437c926a82f30d241a182fb05d2369a0bbce7f085202446d14057806200a400e80950ca20004360834d0ee20d0c13181c503f6015c70382511d1207ac286817680af1dc4125805703d614340bc41fb800202540148507175907161a6834304c6141c0e284d903f62eb41258e0d083638520fdc34d0686098c28385290eda1dbc70385c7175a2fec5fe8bef071e07ea0e2c34906860bec1a682630006141c19d82c7175a2edc5e181c51ce639341508e8a838b000c1a4833b058e092c0e28e0883f709442b794cc838b000c16a8e6b1e2e3884150824b173d06f62b785910a1106ae023934e80c3061cab5403d81222eaa014c001012a00740148091175600c600080950ca20244ac58bd680530d241a1864d296e25b200ec0290002000c3b8833b0eda0d243028013005200041e5800306920cec1638cc5054a013c0d581b3003a00c403b913880630f2c0018349067600041638cc50ede354c018855b0686158401e852105fa350c67b874d060e3a8a01ec0130796156c00e80290002000c1a4833b058e3314152804f02061db46a8876f1aa606ac0d987710ac2421cbad807b1be2009c8d88b6324ee1fa45f6810d15e10076009802900020f2c001834906760b1c66282a5009e040c3b68d510ede354c01881ab036602542ad83430ac2005400e803d28da2d8c02084c500c25d6c93b87e917da05cc578406186860f2c2ad876f1aa600041a485610a420bf46a1812519ed010695582fd03c500f632881fb2b1500c61e58bd680530f2c0d581b3012a000400180291cba3a64759820900824b7c01888912e023b92018c0031cba00f474c82090c0245d440081bd00620b3a020c0031cba3a64104860100c23b4a018c6171dfe4b147724029879606ac04a8001005200c430081c51d223aa4104862b24862244447880123e641e41e781531c5638ec6d5804100ee022a0e2c2d71d2608140e242d7841218043b8855b0ede158416b8d9d112250cc8438edc85af08240e2c60100c31dfc9214031802606cc00185650ab6154c2b08e4f1ca639542ff862b0066083c99d82d72346223c6ed8e2523e6011c1e780611c6e380c04b936480530f2c0d580950002000c0e2943d0006393c1078e5300f606cc96f85cb112245d422480290062022c6cf44498006394c2fc92e0838b0f2c04a80010a663a4430682051d2e1c040e28de30892124c0758e0888933a7c224862724c918366d380f31d2d14ce04a83cb000206ac0d992df0c5218348a286c1007a082427885f90eda1dbc970883922ea219c44885330b9616bc37787be8c1b000c1a6833b1d82185c3068229047a30f2314c00306760d2439382a1058e33121e5c3cb0129183630e86171d7506ae04a80910356000404a850717ad119691d84e6859f3a641508f0283ab07541678c0f0d16304a167c6910d1a33320eaccd1182e1a3c66e4095812a00043608003069a15943b8833b0aa61db4048860d2c6e0b3cb858709047a18a423281d5054a136c23f865b00663a5c1508ef28cb7196c5eb841d1d220a84760465b8006394c732841d08be2f3a0eac003069a0cec11e8bb31716075420e84110cb608a472992d51cad196e75d92d51db1119631480031b4e367c232945f1b8d18a600186291b4e08046cf46298006080c1068e4e859f1db43b886c100021834b1b85530ac25c14167460d86760d24b9982cf8c1a59b4167460d8bd219ba305c7730eda183c35b42a580060a947278e6905463892152ce3505420a94713409581220252302c4e30c3a0b143a04489800608140fc8e4c87df000c10282111b3d0f2e04881abae9e10a42158ee4835301bc9424055840a07b47414001800215942ad8ddd00aa206c00041799c2a103c70841779d0639ec2078e7e80af15942ad85530ac2092c46e400180aa1a1c360800302f206ac02b8001006603cc6cf4001812a2eac10283cb1122223c40091f30352000401781771b5d0f2e10283cb1dda3b3c37e862b07a50f2e102970080af015c3b9876d0c321ae438292968357000c0d58fc30796089cb848dec83570754079846482f3015434386c1035605e41f784658006367c1148dbe87df1b043438055035605e407981d589123bb20bcc1ab07ce000c04a81d500663bb46d982050c0200bc37e81790351075604a81ab00ae1c0407980eb1b2e07542498c3b1b6d0b4e00182d30e163992169c229044e37da0bcc7ff100220bc4488179101618a432d417980b605e20d5c0570ee61dc43b686191f861ae435f8705295202540d58db301da37b20d5c34d0686099416981f903550b4e0018da31c9a3a248898dde8357000c0d582d30797367c0768dda85a7089cb8441ab971e2e24214824d1b8502560d58ee880af000c1a6833b04763f0c13040558d0e01547748eb700ae02540d5c0f31b7502561a6833b000608ec1128e610c1a00f4b0a8e8303da47bc3ff80950de6))) (q (ReplayFast.packedGroup 6 0x41f41138fc892af06d40db836b1fee5d141a8494d8d6a0de47fb4947872e0dbc8aa494186d600440da81b1003e564c7fb493b8366006401181b7026e56d409d490584f60a1c4c147cf8fd644d43e748a582fa066a44ccd9508a600048bf817323bd1f2e3a682da8e6b0e0c1c289428e17004400f93a721020302360c011003e02f46ea962c8d730c2418589c68d0305843b6837b22a918262f481b30be606dc17c82ff073e1d7a2a6c1610a9917c63ad81d28ac70ccc17c454d87260db48aa43378d2e158c3d3854d0ab245dc19b86808ac70ccc19f91770aa21a02174c7570f410b4e1cd821904d205841bb8351052a0a5c2f880af016a0072158c6db0f5109865d78f1f1e7203b47da4239815602a4561404784725504130839529be08641b483470e620c1c1db804705920b149b382e929ee22640d886092b2e56e4375922f0d8605842ae856302c60ac45fe922f02c62c94361855d0ac64d64b07811b0a4e1ae471e82d317891ae65f482d38e6a18a2158cab315162a849ac81250236149c554423984c20e5410c836922aa4504158823905a511261918a3887db15bc58642c385863d3c829814d20550b0e1618f45028e40ca161c14302823dd211cc39506d20edc02382b104720b2c10c94910c2e098416185af05aa0fb4a6f8307016a037495b43ed84720b2c30b878122aa537c33b87051d6a1adc26282d78176067216ac26905ae098a161c2b1008e0e541b483b705860b5411c950085ab585c161c2b1072a09848a0836922aa086416182d3a25a070c024870a85870ac41ca821906d252441309155008e537c1db82390596185c16180bb016602e423e86a10d720c1c1f694f711320b5c224863b088e22ac04784c505660b542e387ca8587011c15882390596185c161839504c2450435b85e30cee4ea2161c39506d20edc3de82b28563098445e8395228208641b4823b03820ac436080d52bad0ac61b4821904760e54130932f0c3652448aa8629244e01cc2484047843209841b48395008e530caa08350808f09841ca94df04320da41db8047060e0b4c89681c326be0e5410c82d3225a0da413082b106a20ba4161889980ea01ec13142c384320b4c8968369072a0984158835105d2155444c856708fe136ca7b82c3278a3fdc3048173076e112c6e887b5114a46a46d88db5084a36e2452c395043253dc2ae816305aa23349b080771b364e7c5af4899872a0864169912d06d20984158835102ce05cc9c342d585aa2c72169c2610d0600ac45e839502e6086416985d90d6649bc48282628f97229485387cb11323dfa482c0152561235e46b8905041e08347af490591ae41ec1088f5891af0804b1542d597b62f64b078aa485a70e541308683005645041b49155008e1c2a130c3690692000c1628395069a0b4c11d81730e620b1c130861702061c9c1db80010ee61dc43b6876f09ba138c08783071276015c3df819705aa154ca6e893d2a9e2a122a9c8d72a9e241216ac027101e18ec22142d386d20d2400182c502060b1c3938773069a15943b8876d0ede0e541db82d50332065c3de95f3129a045c271810f293e25041698abf29ba318459b8c472d0e1fa48a442d586d20d2400182c5058e1dcc1a685650ee2154c1ca894702e606ac061826904c6015c16a955a928f0da43b6876f072a0edc3df83690692000c162811706d20d2400182c5021e0e541b483b7069a2534031819d12a61c14169894692a709a4af584c4929b0da41a480032e2d251e00187730ee2015c1528707011e252a4a0c1ab060e015c131493b80060d34130823b0e0a0c1a00ac015001602fa49ac5a307e24922496ce39030524a62bc83d522f214ec2af84e6924715d40548776923f1ad4a24491784424d1a489c73d2962585a486c4b10b712426a93849b02361b0c9ac49038dd6489a47fc52d0b6923e605d929291e700a43d248ef8eae1d4401348eb8a5a3bba472c593177d23762c386af0eda058c2d588af097a114c24e924911ba203c266878c91bf0dec2c5811328092376229849d2492203ca4f450788a6477c1ea88af097a12fc013801d0a0e0fcc6e092490c7658a246dc3f1086122ee1c283c28be3086413191530be208ea453c219015e03549eb489d8b3e1ed41cc87a491231a0cab2488d86b22c5c0c7486782065882421d13122491e862d287a090730e141aa85772cf920de2be92fc906757140c148238fd644d45f691470ef518de1f88498846f1b9436f802680b700bc0f8805b25a618da118c231046e0d4240fd1ab24a1004e04b80470025206e39e95c92c2d00a632191770cee00a2407c6770c8a009a405c5990f4520263f488bf0f9d20061ec80b709011f3e70b8e4301461a0c98c47a3872244c44658e870f2e03243c5c6c3264d07662cd81d88eff1d94839875e8027004c9b2470b802645ca379c01325711b9e00990708dc3004c9b946d180262e72365c0131c351b0600994f08d73004cb71468780265b9232dc0132465194600994c8824f004c093462d80265a4a314c0132bc5189e00986e08c1b004c5a046058026558a2ffc0132a2917de0098a328b97004c9c5455b802651b22a1c013293114ce00986ca8a13004c453450780264f1a262c0132971112600986e687db004ca5543cf8026401a1e5c01328b90c1e0098e2885d3004c40442d78026) (q (ReplayFast.packedGroup 6 0x220c0ed8f6e817f06cc0d88f631eae1c244ae402d8912063c01688fb06ee0c1418881b70362534c4eb402d831e0c141d38011036a06c400f8169017e18241b8912d059608ec01686808c130c444eb40bf836202fa0c7c3a7036218240b4818f017f0de45e980be831f18240b483a7031e0692304c5ef0bc206d40d8825511f60ddc7fb823b01761adc4bd85ef0bc2095447d83771fee06d40d8823b01761adc4be868307360e843bb860906b629e23bbc93d124a246c5188573116e209a3a0c3a306a11a061438a6e8c1306cca1b8609104e291454291350ae65aba304c9d5286d125624a81ed04063d9217dc95709110ae62c8940a856f0e544ab4255856e1db4244837904aa45544ab945884ab1a0424483790bde17a40d98019004606c400f860905720eb41d78395072639c417d894d0e821bb496e81c7026a1ddc4b5825520d2050c8234777872a25b448a46098c120e8440f8777140a09d44d5481f89120de43558ff68d0312241bc897f056e207c1cc8680903f12241bc897f0c111e4e2af848b0a391dde143827713351d0600c801f031a037a35cc05305651a06340819c8c130adc0d145f386be371215bc0190afa17cc340837b0c120adc0bd81950d720e6cb4d92f704c11ae62f9837b0c121edc840857d274e065495182b702f61ae43a084dd12b51d060118019026a28341d3874113ee250c4c88a45023e02ac18f8fbc8e8328343bb8741126d1dde50683a713ce25cc055831f1f991d0672d83571311182630486b88e6b14e49ad470b87e2207a12ac1b3213a434c809905904aa1b0648a811f13310afe15f831a8d7317cc0cc8a088be717cc50486b90d820bea2f9c5f3274e0a0413d894a8def167c3d345f38d721b042f940bf8022007c2f980bf12091ae63db85f30022007c05e80bf929a02fa2f9c1b503620bec482837904750bee0da81b106de08ec24442b982c61db44a342b78f6e1c2a02ac36b036612441ca8ff712ae4b2402a41c7836e06c41b882c4834f1fac43d88ea831f063c29a818f11f6071c53c82b7121e06cc0db81b10572069c50085f306660bec3ad893a8be706c40d385f312e627dcafa827d13ce25e44f645f386b20dfcb23886713850ae618a8960856f063c2f08011004617cc3a08a79038e0b2c47d41c7831e178400880230be61d0498b88fb031e0c1415b81630e8606d415c81c70ede0e944bf92f312610ae618288d514f1071e0da81b1150a15dc13d899106e25afc39a81c712be1dda15bc18f0bc2004401185f30e8223ec0c782b90d721bdc2cd83a70976148439a82b714211cd61bf83850e6a04c44fb46b9860a0d641d589c3104e1c9c3f5899e85731bdc0c788fb0bc2004401185f30d720ae43a046b987060e141bf893d150a26d44f942b9860a166c1ac83ab104e1fac25d852102360ae4098893d125a14fc35c816f0f171c9c4ca42b98b360c1425d85210af20d641d58825119606d400c8023026a058c4918a3f0f161e4c3b7897f074a15a497982b92b651e4e2bc83a70f8226923c5c979150a061c3c5879292bf1a0ca8146f794f2063c47d85e10022008c2f98741060a0d640db81b112be1d6c15b897f135e0eac4e188270e4e1fac37b82cc92bf0c1453f88d591aa0ade15b8931857244da487c18f0bc2004401185f30e831d0408c91368d730d644e18a7885970dc4500418f91f6063c53c82cb13fa18261438a6885970064011813705961ec44f086b9060a0c2c30489ee8d730b2c1ac81b70362243c49889150702270c35c83aa92630d640db81b1070650dc4e186b9904e1c9c3f58bed02065bdca7442cb8046006409b83a70596243c18286090d71243e2bb8359126e0e0c78a967d13a10b2e0da81b112622fb470b810301460b2c393900111921f544af890f06e208ea4afc023003204dc0d983052e4228c44f749318046006409b83a703661fcc4648e4312620c14b908a0106e2257a498c7f31192390c34181b5036244b448742cb83620b2c50a8305121f24c41c1890e92630d641d58827226a260478a890f926209f44874a15836e06c49734a1192fe066a433c727104e219c1654a01836e06c4163861f058926064c08873149524ee13d8990834f0e141ac8577034d23561c28359036e06c42bb89c3294622320d3c9c3273222320c7c8fb06b217a40d385f30ebe280453f838511aa29e45288595127620e40c781c71386209430188cb0f2e4f0433a874b0e8a519a49dc1b3060a24ec17f4a0191f629fc506818f104a232c5004a0d861627ba500ca5123ae27ba4bcc59f12f127f63d88e2c93c3167c9f549db8e8649424eac8252262232c4e049798f623b524afc9790616257a4e3c59323b5270e89e83aa92ff058c4bf49c19d0e57f49ed49bb9f46419c0a09042936b0e740d981b702623a6a4d7c38306fe246a4d2c59b1bc126862b785b4933f2fb44cac103226d1f8eb3a87e2931f04540cd498d8f5a4a8a4c3c3732b61260e0008d9492ff1dbc1d2915492fb0e8c4bdc1b3036a513a4bac5110a7925be2c58bba920b2414502827f12e91ae635c896e92f325d4185897292df270c18889e092db265c1c9839513320e5c00c8023026a047c18483ad20b125ae128824d2015259e263929e92cb14ec97e448992c209e44c44055836606c424480551cc1257e4f9868d13d925760fc8f5e844f) (ReplayFast.packedGroup 6 0x260c173812704c6099c05a8099172e1cfc39b82a4932346c44c4c063073a5b6c4c48990932f26244c896e083db1dc400187670bee0b340f682050e7e3a347888641004d265624481908bb7260c093422f80c604541b995bd045e0b1204cc099073a0a3c1668049045e4bec093897d09da5cf42ed8557003a088c06b81908bd351a42f48ff8932302d44c0498980c6260c09380b503265b824c1c73105ce061c0318193073a02bc04c82632dc11cc6031828f06e656f439880af024d2606b9e853292ff585c39e94a492fb0a3c9ae82cc92f7086419a8295047a454c024801c922f16140bc84ec861f0c3c2fa43ff88a60dec31688df02c2160c3b6856911ee181448b84bf004e1424b03958307fe00724b9c95d22de17ca4b6c6ab0f5641d221fc573087d25ae1de83bf109d19862c094dd2002040c463955f0cc125a6184830b1975259603a914292c3160c124495f8d5a45a24aec56d087d255e1cc836f0b0e00424aac56f2e1e16d24a7c4f709e641424a6c2b31981252e0269656928f14241364943867a455a4a0c59d239524f625a940c9277414482b84f320a906c630b8679004d004600881b0836f00440db424980220922125c011049502fe00880be91ab004446a40138022004a46ec01111b9203e008880e846f004411b48ef802223ba014c01100510b4e00882d28de7004437946d1802259b21e0c0110781196e00886d087af00441eb4651802251ea314c0110cb5189e00886508c1b004496341278022049a1d8c0110761181600886288bd3004431345cb802218322aec0110c09141e00885068ab700442e545338022156a12ac01104a914260088532898b00442844489802213121e5c01107950bd600885e8859f004416742a580220a92150c01105410826008820883f700440fd41c5802207120bcc01102f105de0088176807b004401e4031802200c2013c011004d0076008801c84170bd43c4401189120894008420183ea08047ab41f3813e38b20f8cf6103e642a40f88fa483e7082c0f98f6c83ff0d042ae87a683df07bc84e907f03e23df2062c0c52a4a41dc0ff9096926f1b740b084532af6260a498c593123524be9ea8e16924b15e429d85c8923712d4b6e4915823656da37bc3a30ded243e2cd9644920b0e8402a48fb87c6582a32ed3051e490bce17982ed06a1180614a93e4805f00bc30087ff111e47bc13f865c91ef12f445748f38b42066a34cc37b0d31239e308860f0f0908d611a822f05dd2386007800b02750b7617382dd0201069e0d3942091ab049c8d848d186b2209441391310fd644940a2816e916f40d40a08f7691270e6c1a2829705a9222e0be88678b5e5aca420c39f2bc919660b186588f2715643c94231800608c2400c5891001206e2c1881a903f0d54331481d883620723cec33d2cb91dde18488d08dc3000c44546c180064cfa357c57913491a762bc8964866f1eac19b41d98a6a0762340c36b2c690ac61d182b08cbf15e432f462d8b0e1aba127c33f049d182635094548bff000c73045f7800639ba2f7c79d0ec117a63b695088bc30e6caff45538bd217fa0c5c34b031515361bb96c28a8751fcaa445078b4617da1e7c3a32aa90f062e586e087630e7c31642fb82c20ec2155c00305550b2e307951c856f0de4aa14255873e150a127c34d079d09361ea919c8497169447787a4836b05f42d781b5034509262d281b786de0e640d841b58ae22abc0da802311be05841b7856b0d5e563412a817d0eda36540db83d5233a4af4058869d0a0e16a45fa84b517ce00945fe41b7804606d4ac6853f2de6071c2dc88792262476c47281b71759071e25884b517a906deb7985b910f216bc29e958d0ce202445eb88cb010a3e8c7cf83b50f5e2ff49ed96550df22f020dac56d17bd06ce25d853711b506c63d788f30781063e3b696b4826b033c35a80bb2d964d5c11f40bf83a61bac48b83ca805b494c4c140238ade2fea00fc2192d45006673a85b48023122400880bf04aa0dac7fb8683005606dc0da81b10476063c05d801f003226dc4cb89bd13460d842b9877d118e21c40cc843f1351006600c854d0d0600ac0db81b30332064cb4d802d0046297a016c249049e381a011c27312aa06cc139802d12d10066341802b036e06cc00c80230332064c09a969b0496071c4fb89e713d60e3c01641c783660e1c12681c7124a250c016892e849b06cc5428a3f14ca00b62b6802c838f1a0c08f8387049a15bc2c981830fee44d40e382b7139909360d98a67019a4d641268fea856f0d843be424b936e268c4cc86c1135224542b981c78956224a00fc18f136206d40d8836b047602ec0d9801f03264b74b4d81c7075a0ed417d8e8d0496388a0dbc1b5036e1dbc1cc8350831f063c4db894104ee29ba0c7c1b503620dac11d80a31fee1a0c70288e1128209dc47b40bf8022282413a89b080ab1db4b4f402d895613bc1268251201100460168489017e05a45048247036600440da81b109220adc1b588ab1fce000411d921d0806117423e849300aa06cc0d8818f1d7a39344208e76831f395c4208ea8817f095424481b3036a06c405f839509220adc1b588ab0ede3f9c11d85ef0bc206cc36e80dd0d6e02ec2a940bf805a12242f785e1036a06c447383771fee08ec05d86b7129e17a40d980110032020c04480bf03da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xefc1de8988894b1bbc1d386630f1e001451384a50f82001451383b9010a1e8c0488f888f4700145138085077643d492e8f9c8cc712b40d58a7b0f4617f4540898d0f5a1cf44ec86af06aa198c52941ab87720ef40d545db8b2e176c8e88e1c8f4717f40be93168bfb2294446459587720ef42fe41ab86b615cc3d1400583560012237c3dd283506ae23783a70a7605a42ca857910ae29ec0d587b7147629ac452c4ad0e8d215e47985c8835714ec2bc846f02d20e9c1ea819b0b4217248ce81ab2579165629d85948f471a2c42b93d2800b00144464595800a24e40028595111919867168a808b2b11bc2d088a50af217242858a3b0eea0e9c3d1827b04ea16543d889bf2a72264a2cac7c1135a52cc4c2450b87aa1984393942f2c161a0c28591de854715dc1c2827b02ba0d6c3b483bf077a165442e87e9104a22fc5f68e17075609d43bd96af01460a8c4d9868313164cbc4ec48a5914a11bc002888d0b2a1da41df83bd02ba15dc42e87e929fa2fb470b8a3b0206028cb2748a594a6001445285771119229623780050f06223649c878b832a23f23c1c009070a0d6c446878b13851cc64b5886109f511be398859f08de2294474853b12b6283c2bb83670af217243d88a070f4627fc3c183d50fe6198446488b18e4e1df4341942e914b1cc4002846f032a2472237c0050fbe11c43da859f000a0ee41de88a50aee065c29d85c90af6249c054913f0fde2154237868b0db224ca452c031000a22c2398c8a50e6122c60cb893e914b065c00289388f070d9c2bb8e1702de028c08189a88e63284c3988a0f0f0621463e0869c8f470ee41de84ad0bf91e0e3c18a030b2a001448e819511d21da41df83bd02ba24223c1c005123a168429c83f10f060b9c0c384992b0a116c221844b008a0a823c1c5a10b92153c84481870a3d1cc64288a13114a1a74002891d0e62281c002891d02c61db43d187e90fde232c42a88b10a7e15d49a489ff133a114c06e94710f062372458c15d0ed60ee41df83bd10ba16545018d9513fe12b405484688f47001448e853b0f4627fc22983d528e2477c0d5c7810f061ad427581ab11b91e8e0ae876b0f4645242f9859502062724501873d226d2296002891d0b421edc49248518f761a723efc19703322362398c19511d10016002853b12b61cc23a3c3b9077a53f42ba87468e632a042cc8391000a15f43b6853b02fa4bf43dd87b70e62066c0b087df1d0e1fec469879714a609f43628a6a8fbf0334529827d824a27c45358a0b1366207c4ec827d117a262a3d1c3b9077e0ef42ba80a910ba1fa442894fd08d212b4503477982be0efc1de854b0ffa060a002c0050d391cc62cc83910e6203240c293910ff61d0c4698bf307e21d3e975957a800b29ec4c88005021316645404005932224a400288a502be1da4505874f12d615cc1c1835b021224b4188827b14762764a15898a821304840af87690e9e25ac2b9913506b628ec0848a528e9f0e0c29d87f7104e06140c189a3029605cc1dc87790e9e43740728fd08ef30eec87680e51fad1d3e2198bae82130f5432f872702e61de43419246800b26444cd876902be0efc1de800514260e44084884f119e1fdc8f581831d621d0c08d873514050426474857f0a7615cc4ff899929a222fcb5e8a02800b2644002853b02fa1d3c084819a8e9f0e0c3b4815f077e0ef442e884f104a1fdc4d1874f030504262b9857f07062644002853b02121fec0c18eb102361d3c4d188251196243ca6887a314b51d3e1dc83bb0296051c81d903908663d1a084c82d1346002618a8962800b266c3b4853b02be175400480050ba6040c47a8929133e1fdc3fc91310ff644d44b587d1104a234c2b9899906b60e0c518892d0786054408485db0fbe22c43a793c11501266647489a913fe0f548bf80bb09d6157c4bb872728e20d94a7349299336066447e48f5933614ec0a28141028626641da81450282050c090811b020624a450587690a76057c1df83bd06b650dc41288cb10ba15ac2b9890f07720eeca6883d522fe23d486b8f83097e02c405b806f003924a60a181210236040c3b4853b02be26944b5857313520d6ca1b88250a76232c494890f948e28bc48793c0935324a44ff49a58286048408d88cf104e268c5098a03121e47aa4d1c35b286d266e3b4853b02be0efc1de857706ce217442787e9104a22fc3fb8bed26721dec8ed81030e4e266c4cf8121028650dc89b8a02933f58640c183831425266e081899b2c32277c52a89f8933705140a08143076a26661dc83bb217642c42198f76932f1a0ca3849918f6a282c3d888e3850e29aa37bcbbf11c61bac37b49898ae61a2c9dd498382be0efc1de854b0ffa1fcc0c280e502e124262bb854b10ba1fcc404913f13fd17f634585fc8e630fc448445e98b2e176c43487fd0391176e1df83bb024213ea173c5a7273d0af6041831302b507b61b4920681330e740318193132e06540c98373051e0454031897f0b0a0e740b092bb05ce07b4a2288bd013208bc39f8737057a009c0ef85db007e1cc418185e9030e1f0c133863b01891cc63ac863d0f8603122edc3730b0a0454031828f032a064c0b0839d25760b9c0f6944501321cdc39f802703be176cb9e83030912588a173c193179a018c08a8585073a0dcc143828104f626244c881870e62) (ReplayFast.packedGroup 6 0x5840c9893f08ce00b4520446784fa057c15185910ed60efc1de856d10ba21e425585b282af29ec13e82a311fa1e2c505818f070a16443b583b9077e0ef40ab88250ada16c443c887b10ba214c23386830d32138c26e8eae904b16e444285fd0faa0f0c4e74157870a040c2c5876d02c212ac25d85fd139e0c441e188251052232c3f2951302ae1d0c08d85a3259a149c22d83fd02f11e2e47e827d0546211c0c7878b0ada28ea3c5c27d054616443c5484792de028c3b6859102c204246ca89fe90571d7401e481b9b2a114c3b8800128e207ec29b83d5280d200645085268fcf14dc92847ad92de162cae486988bfb045440d896e84fb02fc47e827d0f5a29ec54088fd0b16092450585fd11c51f8e6ca8a3a8bfb1eac83a85fd25451f462d284bb074a0a84a3481910f9f124c29347ad817e294a3d4c58b0a0109f65298a81054609f43d48a0b032624e23d4c76f054605841ad89390f522764188828714d63654a8b8a3b13e212ac44447a9874a0a1c7318a6a8ecf1e943d486d90f8d1cc61df83bd02be164c97744c3898604a408592188cb312c4ae885b9109221f213ec59304f9176e00281a484fb057c1de83bf0ed215bc427887b134102fe05f88fc849b0efc1de85b504fa21e4194832710b902fe15180bf049a176c505811b02461cc43e8856b0ade048c08d80050f5a1f3c520828714e21d9c3e18dad0b5a05842298659100217a23e7c12302361f3c3f18a47050e1eac51b47e391be1db40b082870fbe29d42d68dad0bd317a445747df8b5647a23e7c00507720eec3c783850f8a28ec4f886a9013227641e1882b10965744a218a228f5b1eb453d87cf070a28ec4ec83c31c5e20b45358871078d1f462c7878a8f9f573c54047ad813221dc4fa478b8b6a22143ea83bf077a1eb4977832d064e1e2a3d6c32f06521e2e00483aa8e8f0ee41df83bd1d923b1497747318b1e15b408480a300c61d1c37b89c5073a15b437b80a300c61614055873112e11d1e051858513c60e7405589770e635b241bb817b021a14ca37bc355062209f22edc2a3017e093400281a284fb0efc1de8019065a0cbc977424d8242163c1b681930b0a176c031817b1232040c12689270ada09f42da424d8b0a0db42ed817b0206018c48c824d04fa16e2126c4b1049a24822edc58f0146042449380bb122209e4485427d90fa1f9415e890a82130ee41de856d0956042205fc2a311fa02fc1dd83bf0b1e13ec3e8887d0b6a15bc2ed827d07760efc2c784fb0fa221f42dc85b50ada1bdc0c98a0a8def249c48e958d096a24ca2f4c4bf0989176e151858f07760efc27d87d110fa16e443487e7001203cc0ac41b78b0606da05fc3bb077e163c27d88690ffa057c2ed81832872586419787310ad615b42b780bf120e23a44788901030316a44ab40bf83060e34b0c81811502032405f8501137229042d491928a0316a40db40bf941e278c4ce89ff06f618b405f44698206044c0868157023614ca216c48f25d21312151c00514c109f649f8193141d04267618468800b001413e40318f5a45ea002c5e9021200141df83bb033200c452d8a2b032e25142cb81210a5e13ec432886910961ff42168181289a129c25980c9137e291c53a859d2c1900c60188109000a065c151892b12421f7c49f852f0aee54f449984b30f9210b449387cf108d0a8e44e87430f6a00c40848005077e140452b82a302423b441c6917b1371140623881090a0254f43758a4d04ee269a280c89d0e861ed42cb876902be0efc1dd83bd024214044308869109e1ff42bb86f68bd309f408480051446294c3a385e9032e24e22cac7bb1ba9042629a810904fb09f45054109833204243c586ae82131f8c08488fd0b2a15d41dc83bf077a02a4234885910aa1fcc6e2886d032e24e42cc8a7b00622a023f1c1090b36001425687e30aea129c50f87bd2a7a17240cb857d094e24845138a2b279a16641c8836713051f8e25388ec8f930ee41de87c88213042498f8a3a8f472fb42bb92a88f171ef453541098f6a2a040cc8a3b0ed61ed43dd83bf077a065c47e8a7b021205743c54109821224e2398c3bf07761cc23c1c80b10110d4e39e80ce8547295c2978a2684fb09f451d88e30f0614a40028a23054629ec35493a70f6e420483a898b06a60dd447e80a713b20c4408380850fc6056a151c85714a61e8c471888d032a23f41518660911b171c3c148578a6a1e0e471827d0f4605f42d08a3b12f23b544468a810f6e29ec15185770f06294a3d1c8e304fa28ec1d3819b2db209ec4c5478b901215dc42e457380025a62252c0010ad109f613e8a6b0ae61ec435784a48cc70f9432f44a58ae6129400287b10b3e1b648428ecd0b922cec32493ee8ae7198c2b98579094a1edc97e466384fa29aa2b9c663150229ec2b98599127115ce2b984a50b3a001449c83850ed60efc1de815f0ef2216c427811b11a61fdc9ed91eb1d0e1b0c12887430192126c4d99275228a2702331c195000a288c33188fc8e8f14bc5294663894e1d1a216c3b90776021421645fd8c2e1a5c4779084857f0afc85b44a5894a001449c8a23094e1d1c3c5427d8bfa09f4252c5290a6a176c529427d8bfa057c33185990f4612940be931706f605841c1857d000a000437783a72ace09f4529859d09764b3493b8475104a04541e189d88f47)) (q (ReplayFast.packedGroup 6 0x14294809f14f60a8c004858f0a620ba4517850b1435001615180090ae20efc1de809f14f61da40ae92ef03fe0eac00289450fce058c1268a471b2a000415dc5370a15001604f8a7b057600240b4800503390aee15180090ae20efc1de876902ba4bbc2c78367049a59841948a2f149a160415d85b910f61fac89a832d9c2e1df40519494865309340b182e98ede1f8a15dc4b50545093600482a30ae212ac3e4409f80120a8c2b8815d077e0ef404f874f077206dc2c692ee84970a8cb3084b5146d027e1d58a810b0607fc15181b7049216b404f41ff80120a8c2b8859303fe092c12687310b6a1da4197887910f655a489887eb02360cb450781212672476c52b89dd13ea1d6c116424d83fe09343b48a7a849b07fc004815d077a0efc15185710b26216c46382bb049a1c9c8008a7a85770a8c2c981ff02061b3453d424d80120a8c2b88593077a0efc0ae854b0ffa07fc126835906be0d9c50789dd14aa476c4fa424d8a5213ac004815d077a0efc15185710b26216c46381ff049a1a0c72182bb14820f549458a27097614ac52b42bb801205741de83bf054615c42c9854b0fe63712126c009054615c42c983bd077e05742a587f302e2028c29495b310b6231c0ff91b7049a390c6e28a40849b002415185710b260ef41df815d0a961fcc0b8896b10f616dc0ff8463148209344ff82bb071227a452a9421139d0aee00482a30ae2164c1de83bf02ba152c3f9816f028a1de2126c00902ba0ef41df82a30ae2164c4b5887b0a961ff42e9424b83fe0a8c2c983ab001215c40ae83bf077a2a1c3b483670d9a152c42d896b0e62040c3f988c710f614a40b890010efa16dc05195290e4e1a0c9dc8a4683ff0a8c2c983ab001215c40ff87310b6a0cbc194887910f655a489887eb02de040c125933923b6050c4ef89f9049a1cf452a8a12849705f42e780090b06092415d41ff8b9e12ec2c185290dc21d3c2d2867d284a092c3c487330f0a1e8417481fe8f0b00a4407851c8497169419983390f4e508c125467d8b4a12ec2c1876d0f0a45dc39c83330672092c33e87a68e9f0eac54046e1865a0eac50587af1501173e37085cf05451b865298009054615c4398832f1d410ee62c183b90f5e0bd476484d91e0d063e294818e87570a8c2c880090ae20efc1de941d10f61dac0ae92ef0a52233c475853114a6288c08483ab054600242b883bf077a1dac0ae859125de1d3c3f9933913b20da4a0e887b11d6294c29483b906460e441c5816f127227c4081814f028a05440b18131062e0a3c50e96bf1e96413c37082c48757282c1518591001215c41df83bd283a1dac0ae92ef0e9e1fcc4138359070a0eac0a891268fcf0a8c2c7859114b51f3e36f824a8f470dbc314478b8cce1c523b3c583007a1e123a7c009054615c40ae83bf077a1dac2c8854a8e8f12ecb5b46cd801205741df83bd0f450bd61b787af0f1107fe3b787a703fe0ccc17a85690cf245da19bc6cd066d1bdea3484bb0b5a1f3c6d6466b87be0f84330c2370bd2463215dc005057519661f884532af1002600482a28bab16a43b34467919604221ddc18709350cb60029002857f169c150819084fb12ec49a845322fe004c8ef4009801223f20c7d40326fd04261f887970f2a1b0c3a1874e805b18f4016866a817f02c405b801c805b184430786988013002453d802d0012173c05f8529031e28ec2b685fd0b221dac13e81090b6d09f61df83bd10f2221442e87d5065a057c23340bf8b0a058429485310a5a29ec5408a2314a61db42fe84bb0b4a09244ec856914160d5418880bf1272116c0d583f105cd06ae2c2812f054205e423740bf8b4a164c1c1892d0236047c93a875b13e1027e296892a801309f42ea893904fa2a040c9802d04fa14b429885d5017e0eec5118a531416161400481ab14d61984a8b83f1013e0c6c85c41ab94161dd400283b90dde06ac3e38a3b112a0f54a6882bf2bc102fe294852d0cb2296c25580bf148d19663b781611272294c2c285ad097615a42558453147517562c987690ade057c4b587f7077a0efc42e887902fa00142db81a311ca12d454085d50f6629aa2ead53d22f626b22e9c5930ade0e0c826427d84fa00b42e7c52d14a50fe61f981fa84fb00b4294853104f90c9e1fc82e684fb16442b78769077e0ef408485b710f221ec442885d226a1f54196832702be1dec3938585097613a408a827d0b2215bc2db887911960ef41df876910ba0cb44ed879488cf24e44ec81930786282a13ec9211396064c1e189fa821302fc2558a3a817f12ec0b08898805b02fc47e827d054600b4084856f0b221dac1df83bd0e62119c977832d1cfa1d0c2b785b510fe212c1dc83bb0326574449084e389761f9a233c76b0ade04242c883bf077a4bbc1968e7d0e86119c2b785b510fe212c25d83b9077657443f389fa88cf15bc1df83bd0ed6164497783270b6a21ec89a877b110a1f541968e7d0baa174c2e786f7146222a439741098ade16443b5810913a6119c49581930dee280a084c76b0f1e16442718a2f00c6028c08444e38ade1dd41dc83bb08ce24ac2da887f1096574450d800507aa064c3e1874688cf15bc3984157ab1a068a016c0bf14a609f415188fd02ae00b40c9893902c2567c23383b90776494c32c8a1688cf1dac2b68730805b23f40ab827d0546) (q (ReplayFast.packedGroup 6 0x21fe6b98d6d1926559c5b74875a26221e4407c86d0b6e15b46af47a1901e1e846b6401186de16a400847e783260b6a1d5c2a50e210b6e693876505b60eac9d387e690df0f5429d844481fb03f4131455d88a61c6c2ae43ab87561f9c69343ab85b60eac0d1486d92ba356a1d5d539075521a68ed8d0690cb0864b18485b8d52162c93e80b710b6068a430c3b90345217605a801c8dc31b845bb485b8b561632330c5ad06f605843b688df0c5a23dc330458d86f605843b6858c87ff16ac1ff485981060c4c0ac469f8d621a7c01342db85b62f241428d2487570eac693485790ae2e4c13f8be490af0a1413c8c4a909f213c64a827f1805213e13b82711895212e4258ba7050a3252425c27704e62f92424c67305df0bbc39095ee8cfb180c33e443fa27e45bc21f48478d0653d233ec67d25d919ae3b785ad11ee19aa414c7b327d1209e2b785b722da4f22412c4b12819121e98e8486904354c489f47d78b261f5c472480f896a355a3fec6dd0e221fce34d87128ecb1d946bd47e784f60a045c9472f8c061cbc45685d68fc71dc48dc47db8ee223da026c04d03951d96082828117cd1a5634a867d91360016002886e8baf00142eb465181464c62082c67d020a349a238c6ad2c9904163b280a5020a2c0ca9e819708e104160528765160604140cb824b08e320245b9880b1af904160528b030eca065c3ed80a50eca2c0c0cb87e30d3a029423886df0dca22743b28b03032e1f8c2ce857b16e61dbc229865104aa45f41ef81048ca3522c09c86511dee391c08f8b5f0966340a3f1c7b50fb720245b9880b193609dc6bc47659ab61d940528b030fb644fc3f988c90f7a1b749d087108d371a0c015860f06d61a0410c922709221a6c3209493004e1dc417147db9ab644fc3f49131032e54f45b98c972d8209cc5f547c98d1656623bfcbbf23b631ca3b2cb031ab6590c6ba46db8fb603d233ec0a50332349a2e6c0f11f7110f680284bf0a11084e2e3917a831710f4060922923a902966b7867d0426029413d818b07550ac610c83a102c61dbc2d682b10db654141a886730e420bbc3b2418baa723132050c39d1ff6062c0938565069a02821d5c275192d029610985cd014a12d425584b11ab2350447c827b18950296109827b042635ec052867d0efe03741d0856f1fe60a1c6258d7904320eaa3bfc28704ea325216dc2871ae90a461c382da84270294693410b84320ddc1d0816326d25244a9a82a504d2254c08594df05221584109418b824e062c3bcc45b014117360d280a59ade19f46bd80a50b9a064ca5994ef2c122c0c6ba93bf2c8630fa2e6c0a51af619f42e681930f7e1de434080dd2362489c45586e920911de63bc8c4c8b9b02946bd867d032653cca9c8b0309733134afa8d5a814b35ec33e80a5032654f458185cd1aea590c6ad84b90b7221ec3bf91352741173625a84ab096235642e68d408eff590c6ad887b0fd624ba38bc3d50a7a56ca15bd4910efd02966bd867d014a064c6be856f0b221c5c25a84ab25a22c046ac85b5056e21ea38bc56f1aea146464b40a5832602946be45cd8b020f548ce81058b9a4af2052c591014a12ac25881051606356c2b786ad125e1fac43d85b5049a255225cc5290a165c3a082cb031ab6164408294d91c02503c39386830a5250bcb87410586ce51d461b8453132e06f2052c7c9192e08942b785910b6e21ec89a87eb10f2232c3778769071e13bc3ca86c71606057489f8e1717da400472180a5020a180c38b8695112e208425c885c8f9315bc2c885b710f644d43f58b03281a44fc70b8e4304b630fa3d0c4b5095635623c9c3612dd51de63bc8591160a4efc6bc467d8cfa068a3c2c30b29091a26458877a88f700141b283910ade16dc277887910f6232c89a91eb288e1df438b862f0c061a2423d477992362c04a0694d91c0257d4a0784b10e4e1a0c6ac8529285e35023a7d15f10f519f633e8d75050a2f9a398d4c5288d19f633e953d1af919f633e8d6e8d9b1b74248467d8c3e0674366867d04320e543988b732d0e21e43a7473184322dd46bb9687096a21e44ae85b91aba14c405d845323be351233ec67d0ade1b84398874f8ade164421f85b7096a12c46ac88f91a811b8659f85c316e11b3630f819d0d9a08641ca874f16e65a1c370474f803e0e5410c8b751aba5a1c43c895c8d9b187c0ce86cd0e9e2dca370c8790dc11d3e370873190f244c4b608c968dc310fcb6c8d5a8d9b2dd464c96c1226221e44ae96d91ab919f65ba8c992ace35da30fcc4d04f22f9a2f5c2cf12f5176e2c58c888ba7028c4b745cfaa66476a2c6c5e911b9152e39e837510ea131446e43bf86d641cc18b83cb038652ea194c3a1230503f607e8328877b1ebcae743b98f56573a1d5d19b0bd50cbe07e88ab0f3a0ca603b813a85d31aac2d5876d02c6033c22984df2e550ade3f591351c2e096c72142a38b060ada126c5290a15092e3da917a83ff1e4c966400983fe51a2002c009000a05a42ed41ff892636b204fc39f0eb61752002c3ab0546002404f8a7b000a14a40ff852d0a62296c51584bb0496291caf0861f22fd092e04f824d14f507fe0ff893902c600142948009013e29ec1b38769054615c40ae83bf077a0934174854b10b625ac36687f3118e21ec0818e1720021df42db80a30e4e1a0c9dc824a85d3) (ReplayFast.packedGroup 6 0x2eb43eb8b2492a72e143eb8ca8928b16e42db85310b22354a14cc299078124feb6c819c927313043b0493389763644045892f80d601bc9cf491f8266247a495c5a7013615a2494c755004d23d605c88f4924f1fac70b8af09243168c24d91ab244a149a47ac0b3017623d248fceeb033a247642b8173025704ac30047518b46126c24c92eb08b21d42479cc6b11e62d223a8c643242507d68b48751047901f603e820d03e9246642e902092231dc42438fe6808b110c22580451939146e25a8d6688f30fac28d84788a9b153482c490fad6258f2485cdf11199026e2d38191025e022c15f809b04c124261be88f6920f08641b593a522d12416980823a91d317647fe477991d21f5cba187789203061c0ce48fd800256b247bcaa5179e2f6c21f8bd88df323dc88486f9221d23de37a86fd221523d60ce83af057d201e9bb823e83c7201c9f093b103c64f9c92a48f38b2637e447243ef87de36ea478c8f11e7e03b47dc48f181ce038c79941f583ea3d9a476c50f07fa4b6c16141f99ece07e47cb48e996522c6428c8b2291c72a6c3c88b290fae2ec246dd0cb1172051c83248d98476231c8fd48c9a9ee4b92463c2410c3608ea458d659119910b694186ed090e10b2290c7230b464944290800106a11c8e2b0872306a122b62b2957b00010bcea758026812b04ac04a82f28a431c8c28e852107fa4642454c4b509562f72452c42b083e3e0244ec1892c0513862708508913702e419e489987e252723e8c4bb0a3a01e493a450d8eb60bfa156c3e101720ab2004c50d00111d5e10c89048ea3012490e474187ba110a2f7c0d3291d14ce02291b2804312c4010433d898a0cf2270c1652b8d005e00b96ec867b0cf4059801c885b087412042078ede08643a041e989c25b2a03ecf7503ee426200bc5af0346058403e876f0b4a12ec2c2856908b6116421695170db236544b696c906ee0e94a598e2d0a6651a415f82a1130207a400b810d0ea21d5c47788a1063605ec2f792db05864a743e889172c6e5b5c10347d18fb2184c103442d8b5e01f40d181610ede169425d85850ad2116c22c96c9074a1f4415f85330eae10b408680c70f8e00f43d648978286433a3bcc5931b9113860b085890176114c27045338ef214ca43fc87f12d233ba0fec4b503f922361438275194521fe4b4887e911304cc095801c805f47cc017487f862232c243acc791462329a436d15b0d4121a61a2939a8d430a3c18144878d661a84013433d867a0072080d3a3090d01f6080942b00f9217607580e31fbd213e82090650286432a1bed3f7103a3b7c86a4327870a0e3ca9f42e7815e21b203ec5af0346040426185a70b0a5b24a5f8063015e0a8400e885d05ce14dc26283fd2532535c048807c85f715bc2b68d6885cf12ec1938f5c8203040405d816106f9040608085af03460bec8d8837702c212ec2c296c905ce14a429b800110d24b342dc845b110a1f5469b884f1dd6036426281792329213e63e884e85cf161425d816105ce236c1fe8001259a116c0bc847485f7061cb64812f02520bea434c4b1095634fa42ec3a11329115e98e933509c904060b0810101760df66ca929300010cf604a8456820304042b7856d1ad204042b696c90b0a12ec2d781a30b4e05843b6856908b6116415087e70e721ccc01e83fb05ce149c294853709ba1d0c321875d0636141c06c808b10d2544c46988712e6a16e2080d6c90b5e068c08081290ef10406b648585097616bc0d185a702c221740c8833d06860df42b4845b10ea0ff400e8179020121d625d85a705ce149c29487431cf92176b648585097616bc0d185a706ee058406980d9098a05e40bd810106920a5442e88a105ce14dc96d831b10d121b605a82a090d30b0c2588d1890bb228421885270a521d0c0324857815e2172427c3c319c5212e14a8054901f14dc08447e7a5461a6435587c48f43086411d477f83a20b62171c2e303be0b3c7f34779898a04bc17dc2a1012a1de2151c011256e099415187651baa004443b82fa85471d9413282a28c3f16bc008819c84cb0b6c3b287bb1ade004416d87650f5e1ee41328b03189a1dfca0685911af9099616d83b504ca011c3b287af0f7600446b782192ca60bee5818d7d10da356c43d87eb0be6334a132c76505b61ee442540118eca004416d858b1912187a0f2c2e30fc60a9413240118eca0b6c2c581e527c64a8c30b801112de05841b7876d10ae212c05a82330d020e54105835105f60b54407831c83cb1d94008896f05b606640f287a10176215a0f2c2db033235bc16d83b50eca0dbc0f2869910ae212c023886483cb0b6c1d787650f5e00444b787e702c20dbc3b6885710961ac405a823303ca0d4414a85091125079605d823303c9203e14a85088eff12d46ba454d828240da008c7650b1605cc008877f0a9a4a8a3bfc01102e61d942c5877f0a9b153442b477f85b60ed400887650d32215c370c17306de0864023920a83cb0794407887922622dccb4388688a9b08642a6401185b606643f3876500220cfc1cc83932d8a1b8448f884e8dc307943d086e110ea1dfa008c17305b606643f387650b160044446887f25265c3c44b85b910f244c44448b72912f12d42588d40911b0b6c3f381990eca162c008887f0f421b840f2880f10f244c4444c8e5192d1b865b3856d0dc1)))) (q (q (ReplayFast.packedGroup 6 0x1dc43aa85052531016e11287150cde17e430a805b294e09cc94e405b80663e7485290f50c72016a009c1a107ae124c8ad83d30012004c35583d70926456c1e982e10b46123c0d086d50012004c1678771098215a4b9b8703063a005c1d688b9055616149cf84d300ce2422009c31d0daa124c2d187150cde498c2ee81c70c2a4e248ae8013253106861eb849322b60f4c17085a3002e4a0c30386f70eda06847f346f7875a0dac28292990eba48e410e86ec87a7002400b836b07322254a7485cd076e0c7469d8671038600cc033910d1f3a43d420b83d28dd3478c915823a87a7443485290f5213e4a8475e888f04ee0f4a137cb1119c209bc6c746e1876e56ac1a196a68d73410483281411f3918de45c81b28c0f124c2d1915d11724a62300cd3b11b63e7223ccfe706d651ac1db408b811611e22f5c00909ad17361cc87ce811700542d19679007e116c31b808a8a430e4c3f143d7801211e41eb84d7ad1e03cc0758f3e88f321742e6891887af024489d81b2869b06cc04842f383ba0f5c2f6835085a722ac0ee82d283eb08641b581f485c300ac4ac80958d064aca004c2e1002e00242d782f3076a011c6e8839504320dac0ce88a7012a11e43df8055097614dc0d9925105e20d3223cc3f10b460e5410c836b0dba2cecabd9227092222b42af80db06a20f5c8c884790e42200204ac8a7076a011c2d1839504320dac0008351012a1efc36e92270922036c1eb87232d4e5b2424685092a5a11e21ebc29703be17aa04ac36b072a08640008351114e168c2c584bb2d4e5b2422c83d701b62284284848f02f254b42488479012a180223cd1912afa149a1ebd2270dd200f434c86e10f590ebe0ee88aa869b168c29087230e425b3c3b083fb0a3d0bce487800885c3002400b85f12c7d083e3b6820e846b0b84179420f8b064b320e3c60f2ca1026e4668df10895023e2b681b5163d01f62d295188083112c22286131181008e11a89628013002400b836b0b5e026c011807d00d24b949808041069a08ea03ec07d013600241f895850a6e071a03ec0230136005c00485af00fa083c3df876d008301a41d783b506d6374497283d726021414220823b011e0d14020420f841e1dbc03483b526020f5c220808e846b12ac5ef40238136008c0348009011208d49c043d780d20ebc1f88dd10a0a4b9498088990a46397c11f40238136005c1d7800907e2168c49a849b23561b0c03e87b30f7256143828023038e14a41eb8ffb0a4e2a6c3a185b510f2232c471879109562f8a1ebd13b264a0faa0e3d60308f21c2a03ec07d0011026e00b83af00120fc42d7809b07ae071c35c84d70e0e55ec2b388ad002e06cc282c18703d9135e1da8447263a235a1ebc09b002e00241f885a30b5e071c35c84d709562f7c35686591fce1b3c38386d5088e0f5c98e84c1047e374494f44d78f7208d44b141c7838e026c00b83af001216bc3df80170eda08d42d78dd103da06ca11ac1870365071e00b83af00121ecc07dc53707e2168c225950b290603ea04dc00907e201f4ac280818a6e112a03ec3f10a6e1d42004c5a3002e0244000809b0f7219c40048d3b038e114c35a80cf0b0e4af426f86072b2d00260408235002e026c3dc8009076a0ebc00b80910b46126403e800106d616bc6e884d703db4e041b588b92aa201c40f6957f24564e9211ac01701360024040809102c61ee42d1836b076a061c11a84d78ce20004b7985b910f2232c282808505863e5426b84dd0f1a4b340679371091a0df2282cbd5174617ec5ed409b813616bc00487bf0a0a143e2d7893f2e6d141600081631b2a5cda04dc0170102024400485a3076a026c4b1807d093337c48ad80732489026e1da85a30326061c04d823580fa37c4ab89298813716bc3df86b90135002600b80910f5e020410780170f6619c400481c7076a2332004c081041e005c1da800900fa258a107d15b2e2100261da87b30326061c06c800900fa456c9d94009ade616e443d87eb2e8e058c33885a30002002425d8d950dee1e6c59d912311de083c37c86170c3213b41be8103179e4524552420f97ee2ab489f8bdc81030244040409bade62abc3428bb6810316bc04080170f721ecc00082610146026c25584b1041e08d438393151a7908d61da85a32b2e233446b8df103c646ac48f82350a4d083e2d18001253a2e8c5ec8bdb03d24c541c789270b221b0c939409b8102005c1da895b013601f41078df12b0a23d204dc2610102026c38395850c7e1c949bf900525aa19bc4188e948137005c04087b900462554130801701021ee43d983af0b46064c7fd85732de623dc918850f09320df4025809a810319c400b83b50b46242c33888f5002e0ed44ad820f075e1f242d787bf0a0a09841b58dd1033a05cc2d787bf0b1619c400096f3246216e49f888790bfa1eb422c91310f021ccc26c96310e7200f4283805707f6190c040892106fa046c5ed961916391416130800102c63fec77581e3119a5bcc918850f0a0a160c495804b06fa2f5a3e4c671002e0ed42d187c9121734ec0e3890b24911f263388017076a23d44ad820f002e1ebc3e48963804625524add00d01ce3dd247acf9701ce40723e4c02304c2028c3388017075e168c2d78ffb11ea5bcc91885b90a1e21ec24c8853089e026c025837d17aa2f643e48bce92ab) (q (ReplayFast.packedGroup 6 0x2449988a101860982251c4a30952352a237d2210a5216442db88790e8e0aac28c853116c10946004854f04a211bc2a98ca488df0944004854f0aa61392128c1851a7616e443c876d03de160c25d85d104a200240c983ad0a6e11bc5a142518b22168c004856d0b5e030c2b98959071e52d443594cd0e8609447da8901100117460c28d3b001215b428c84e4875b1db4241845b0b06058400b83fb07fa00f41d644e584fe302215ac6650e25061625582b503de1ee477b84e50a52160c25d81b3002e06143d144e5856a07bc3dc85d0856b07f415a856d07e217ac2c885b710f214dc00484e50bee2d0a29bc8cb2262168c9fe96190a6e47aa2fbc56d0bee09fc59545f78b2216dc43c91310b464ff48e496190a6f157c48a44e58ada17ac00485190fae11be1388b32856b00240f78537097649440d9858306de1db40b18397025204c4107801708b6088c150835107ba11bcb6682b509c917ae004854f0bd6329413f8c0a8bd7153c00485528ba314dc88345cd815202ac55a4573959a503c603455384e209dc62d446f8b0611ba2a8cb432b8231da2a7c96103dd148e9298b6a8a1f15bc6b445058a6234f21e2c14307890d36367834c80cf0ddc03344d38e121a6a13ec53704f913061ba897e893315c44684439876a235a11ac55f087108ce1198234891f1a9c311448382c25a9a240c7bd0ff911d60b1866a88e30dc443441058eea0412187c3a7061d08be1a2822e87d30e2c1f442ed85da5b1a151c009054511061c1892c8873154423a442d8a12154a1f4c1230f950f662cb8eaa85af1db40b196a708b6168c09882d71dd50f5e2b7835b00310f4e2b883590031063e2c988cf0fee21ec8f593db2c323a1c2da87430d86046c064818e83070e440c1434d8daa0d320c2d2510daa1d7445c94f883070fc42d19131119606140c180c9023653e48d586c30f32149a1d6c1790f590d3601e87050d310bce5898c5f2bea35aa171c82727921a442a388c485bf0c2c61142d781b2162c3b684bb02f2005c400882b0f590b4669885191a6d0a261ba873b0f0d094eac28740846b08d4641827f180108d613b8271185d08ce143827504f6301a0f7c0092dc1071e09e8018812b0864179405d80560254aa040458d4e19ba017c53703660fc445c95850089005e3b995e680271c9427640098012004c0178471002e004c170836b00120e54340802f043201740e3831d05c6005c00986cd005d07b610881f72155071e1ca821926d211e415287f281f73f9ca35405d8fc6524418e402f802e0024009868104320dac2d7802f00ba0674033d6cb0176236202ec90f002500be00b836b00260e541eb80db005e08644648904805f0f5c00b801305c2002427885af00ce100c1f880fb1fce182c6e78f111dc217dc108805d0c5600bc1f440fb81ba036c06a8681072a08641b5835101f65a42033c01307ae037406d80d5002e0b840048681072a08641b585af00ce00041a880fb833a02d442b8687052a0c72040c76d20ea162c04040138012004c00b85af038e07b4ab780fa83db0dac2d38193012207b403488a31202114c32c83f125ca4c041ec8481047e153c35985270b9a190c241842c83db02441cb85a7032211ccafb41c7838e002400985af05ae5a420e3c009002e071c00941e38dfa44520e3c397038e061c0d98572838f169c0c888f1025204bc44d41a182c2174207dc013126a23f2047c61105a1022e6b58d8f227e2c4a011cfa301da3f8a009c08b0026008c048956f29f1008e04580170012008c46185eb2daa16bc0ce808f0dde078c2d18013074e03ec0d9850e81f73e7485281f7038d023e00b80090046230c045801327b217ac06496d503660a22011c0fb0b5e022c0ce82e1002e0024009836b0b460fc411993811146023c2ed8713004612649229657046a01c40f783930341023e0048013002e4f64064808f27020b841b5823507260edc0f681b2846b4f8418e8252846703ec00994f883db01c416f86e9046255fa07dc0010122022c17080170012004c9ec836b0b4608cc064823507260edc0f680fb051334ec338808f1f3a08448864235a70202442d7819d27c20c7411a85db0a1e258c129c1ef2cae233211ac0910c0108ce04885ea838f5b4c112968d222e370442b848d00e643d414490a481f71c4c388860f046a5354337408b8116061c1298009002e0dac2d382e100264f640e3834d118608cc03492e526024bdc11f80fb0e2508ce04580170012004c1708253030e071c1a6839706d60b8438987110cca0b3ca4882332d210d361b58397076e59ec0d0c7130e2246f43078665046a068416741c78012024404581872e6e071a07dc665088210e416780fb2d510b461fd866e855714c464642358eaa1d7411a42979272148a129c08b030e0d340458009030e07f40e3d68d24de1ae2045c0170326002404584d681f71d84b389488811f22a404787788103082c34f40679a765a3202dc6770c761c0c376401387ae005c2d78013012201a40449381032624040d9401385c20f5c00480170026016c033849301f602041c9915b2592199c7f3855b0a0a1d540d0c297060503ee129808080cf004c31b83d680b70e64a7480fa80270f5c170848f0012005c1b585af0dc20f5c249915b05c2168c004801703421b5400982d100ce0b3c02d40678726) (ReplayFast.packedGroup 6 0x2e6c16c8c1c85bf0b7c32942b989560b8c22782b90b1609240c9876d0012169c0b185af0f8a4a8c83a86170d7619e48d6444f8572113c2778b130a6f02ac2b6940d241e151c3f7885508da1a3c6c544ef8b22503413f8b0a889f0ae40048c5f00120084124856d12ba21ec3f5885318b22afc0548dc50b4a11b4191844f09de1b0c29b45a592ba21ec3f5856d1b8a0c8c37a84ee8a6f03749bf42f384fe2c32171c24905e6064c29b80ab05c634d229bc00918610bce00485a50b220bca15cc4ab0012092415c8193186209e40c98bcc857314dc0048249004215b42d782b906de1ee4ad581630b06005c37695fa8a6f092401080090ada16942c8823924da251443d87eb226a14dc0fe93c9162916962b685b710f61fac29b8827241e2c4229bc5d1164d12a689f8c5c89470924b588020857334dc15c96fa85e70bcc6c742498b5e068c25584a3049216bc254853701560b8c5c1453780122cd4251c5af0346092401084a304fe008400482490b2615b425585b710f244c48ed85f1184512a6017819c89471694414856d0b2612ac2db85f10c5509669298d3a8493092412c84a30951096629b827f0012096459a453784922df412cc249256e002412c853704fe317a29bcc5b04f22fe212cc8790a3a16bc3df887922623a1c064853707e2024426b42498ada1a6c2d781a3095615b495b887b04b244d433587b90b164f8c341885302c209240048b348cd7002434843fd8b222cd44408b8284b316bc0d184ab256e21e4898859323b621ec4298161001215b401082590b161ee49f1868307fa19ac613824981560924236466b8f72162c9f186970d460db4b1a876d072a164c43c913102c207941a286398f720e543d186ed0dae1d741818267023625221fec7b90b164f8c34b86f884b321ec89a92b700120ff43358009004221e41ca96870442087c46591311382096431c812b83be077409543fda56e00241fe887b226a19ae3358c6104f22ffa1fec02107fa21e237ec3b52ca90ff61ca9687043e0db42c983b50b0a0e4446587470a6e203c1fe817911da05ea37cc36d2c6a21e489888cb0def2704376c7b92b2a1e8c0ef831c82570db425d858502f204ac0bd801d0096245ca0d92632c021c3234dc69b0b2612ac376469b8ada254215ac6d7056912a62b6869b0dda16442548b808ddb16dc2c88b848dd3000c04a46e1a792344a367cce12792305224cc3590d9e1264a1b87e90296210a367d12706b212640a894368d9b483c62c44a38b26128c9388d8a8d3749c45be469197064f2459a45f58bea19de189924a8cd74f2462f4659a672483c60b4639a60a14da31bc6dd27bd18ae43c913123b6343a311d339241e3052251c5930ada16dc92984a28c174ce49078c188c0316944144523862e011a124c44f041d07f670b920f18c107be04e912328dd00be2c58248804300bc64781fd005e07bc01085230ad6143c1248d6a8a47119c0c98b6b2ace3592010c1ef005e0084a9e8d6a804307bc01781fd08ce064c01085058a461412010c1ef005e00240fe846704e215bc62383ad03262cbc9298537004230d2233c57115f507f601781ef08ce18040fe81930fae2daa175c4b505d60d3a300c4670b46002401781ef0c0235ac622860b036e35a2305cd650c0f4efc57d46019aca07f428c446783de54f40178d6b08ce00bc0f7860703de00bc2338f3b0c01181e28292530c03064c5b5446783de00bc004953d1ad60e3c6228afb0b22503c9fd85290a0a119c3f445f7a4a614122e6cc6526722b22017c4ab005d0616abd8b62805f061401785cd0156329c171c56d05c517360178009181100be0f78185005e09c40048c5d0b9a064c2b687d71669173655f964318b100be01781ef0b9a17aea9e8ca88b9b00bc00481850ada16442db887b226a042665393c9181100be00481ef2a7a17dc2e683970bd6042491081b3032604c40618239005e3f7a084c591071e257443c88cb021209c42fcc531187917ae2e681ef2a7a06142f545f783de54f40c285290b9a17ae0c985b910f61fac00485eb04e22c9a2f5c2710ba1174e3f5913f157d174655f843f18b917362b680090fae15ce1388b348a9f2dfc9e48b3289cb14c45b2446f97164f245dc4251a7922fda0c2c4ab030a11bc155854f24420e3c2c881ef04a21ee41b7858322ee1a5c3d187890e661a0cb4295950eda15b42d785b71ca221ec3a188530ae61392237c4ab08dd14761d6853688df07bc12887b90a9e1db42b685b910f6214c237851d0326176c83a86830b9a120c227846d0fae02ac59c45cd84a207bc3dc851d20ea15b423792a30d0616e443d8853296a1d0c2b9c76d09060eb422792eb08da13742e9451d83de09443dc854f0012030c28e82391fbd14762d781ef04a21ee41b785830f121ccc8bb86a30d2e009caca846f00121db42b694b50e8613962d183fb253206740b18397025204c4966829b08b64d4a237c5b910f6214c43c81ef04a21ee42a7876d0ada11bc0b0858b0bb641d434184e518164b34055956489cb07bc12887b920ea1a0c2ed81930ada162c0b0876d259a0eb4227853708da02ac595446f8b7221ec42981ef04a21ee41b7856d001217340618dff0b06083c448917684a306142a7876d0ada07bc12885290b0612ec25182ab24420e3c72885a308de1d0c28e81630326))) (q (ReplayFast.packedGroup 6 0x42e13781cf01160b6c296856d25b20b7c0858099078a0c9c73e42df811609bc2d782df0fce1aac1bb886506b22f321b6c0a1030e036406984c502f24eaa1acc27319090b7e04585af0f8612ac5e686770642432a137d6ed011709bc0458bfd04f2317a0fec30d0efd022e045856d03fa0b7c1ac81cf002214b40c9850486b3073c25c801085bf07f40e7808b00220d642b6858f0a5a16d443e87e5005e345429182de83fb073c045801106b215b42c7852d1b16338c3c98d8f0eda07f21acc4ab0ada0d641b684b9032614b42b68505965257045e344b98a46064c5d8825916510db61ac858f0a5a16d443e87e5005e0db468a402f824600ba1b6c5230326254a1acc5db0b1e14b42da887b226a363c67183610efa1a0c7f381fd83fa3454ae0823983262e120fec58f0a5a16d443c913103262e141ac933d01920b4a045c1cf011607f458984ab0a6e317a0fec239097207f45618279156507f61b6959503f912e6589856d0c160db63f5887b11d635f216fc28504e63292045c08b17fa0a146c5408bad0a15b4151852d0956163c2d9887b0fd6022a137c26f03260b7c0e7856d06da004216fc1cf00220b7c2b683a90bb611ee0c9843f966a09e459243fd8e9a218a16fc1930ada073c00883a90a5a12ac1fe819305bd0db61d48b7d050a2c9216fc1cf002215b42c8852d0b6a21e446591d707520b7c5a9852304320e5443d913506da05842b68b8316920d843be868322d23f9c05782d306a2036c4bd42df895615b400883a9168a09cc4b1426f85be12ac25c826f087e2afc13c8aae887f15b42c8852d0b6a21e446591d7281a308c296856d0b2216d4a06887b0fd64524081897306de305418b847a85bf12ac25c826f039e0b7c21f44ef85e62b0221fc26f162216444138abe870709c455f42df8ada164429685b510f2232c8eb843f281a0e0c612426f895609bc95b839702c6073c16f821900aa0cbe06e832f23610ca6913849103ea077c34f42df897213bc2c8852d0ada16c443c88cb23ae0b7c687851918f10b7e25c84ef04de15b416f8b0b0a322b3a16fc5910a5a15b42d8887b0fd645244b9810305be336c28c8c6a84df12ac25c85910a5a15b42d888791196475c27792b704de1444194850515c50ca62c8856d0b6221e446591d710f6343c34583288a2315b4288843f1a22146463d45119a1e1464563426f897213bc1378510865344d42c8856d0efa0c8c3cb86c3065109be291826f0a8e2c341428ab08a8f164456c87931615144625c84ef0b2214b42b685b10a221476567851784ee2c2a288c87b0fd621e446585911b8a10fc19187971b121b1465344ef89565a1425c84ef0b2214b42b685b110f2232c8eb8ae10a0b21e446591d7087e344a277c36b256e058c0e784ef0432148428286a7059e0a940ef84908a0b148c10c836b072e058c8b48fe703ea08f400a968906a2178402492e5065e0464161426f8a5a15b421f826e89df12e495b839709de2b3c1398aae89df1644296856d0b6221ec43c88cb0fd60dac6e29149087e0c8c081879504de1d0c18b828f1186014c17e9027058912e60e782a309561644581940d1899128eac88878893341ac1da905688f71cf49de43c5ae5e33ba1d4c3911d410d661ac8b84870715b41c188eb10f61fac90786232df6189462e4383897235ea1accca91afa09661c68ea0839f073c12c800906af09ec6224325988a0d5c5b58cfd0b260ae61c1878484b300840e78d20848f0d642b88593070612642da8019078a55a20f2d339196904ae2b895c0805f020c186815880430084017812b05720792095c02f0256073c0c98d65096a1644004832483074fec621402f839e2dac0c180090256073c2c992b71aca31146b5891b005e35a20c1c1cf16d6073c09592b70a0a091c12c812b0b221e3c00485af0b7221e446581830a3a4f6c3df86bd222a1bc4338910c848f096400481cf188628d42c88021048e16e423d88790a3a359a171cb2f06c605bc08182df8e7a2952095c12b004218040f2412b85be064c09581cf16d6494cb9b42df8256008495b926d2e6d087e5499339168d04ae0108601025607960e78d6a815b02b42dc412b8b2204ac0c983a88257008430081cf1ad60b7c01092b706da58d40e7812b0a1e07942fe831c83cb4adc0e780090256143c0f28b2f04f22c7a0f2c02102c20b7c83a86a306da58d41ca876d03ca0d140e7821f10f217dc2dc421f8d2e164425180208257164416f8021256e0db4b1a81cf0b6e21e489888cb025641d434b86f716d504ae2c885b710f244c495b800905be1bbc0e78021048e0b8c43c80090042073c36e8b6b119644c41ca96871382087c110812a894744c431c444f95f64ce466742df804218040e78d6b05be064c2c883a98012073c192cc45281a2bea16fc0210c02073c6b581cf0f72164416f8879226200243778021048e0c94171cb6b23b60b8a192c879039e008437e8b6a85c733fc4f2847b183d0b7e28785b68493037431b41cf849200840e782b98b4e46c42f881d301ba144428b865d04d5073e25582b904f60ae40e78009050e31620e7c2b9049215b401081cf09460b7c1ab8d150616591c416887124da251216fc00918be073e25182b904f6257444287d510fa1f9443c8817070a0024010824905be0c941d491b124da57ec08d85f9039e) (q (ReplayFast.packedGroup 6 0x2821adc1cf002102861c28591074e05842d787c31ab614b41d4809500ca533443d88850e861d3436191350faa2dac6b48cfd11760d6ca8d96af073a333c00c87270d060dcc14783050e1a0b1cb1280a126890f8e1f1844f811635aa1f1c2f307a3022c0e7801107522dac1e1c1931a410bce0e7808b05e62bec6ad8d6b0a5a177c18a8bde85e7022c23382f285ef4fec62342f3811609ac15882f32b2a3482179c2b11a422bec04a887b10f2232c6b591d706d235a43108cfc83cb079457242b1812a21ec3f5844e84d7073c0458d5a83fb2bfc1d48a9283ab041c9ce417b86d655da09ec28d03f90426313817a81af0e741bb81630432035a04ac58f11fd022e09e80950562022c084856d039e07541d382db0a5a163c2da887910be16a417984692362074c37580dd02361d0c27f84fd07ce12dc250845b08b20bdc2a1896f07a209aa17bc1d3236204b446a83cb07c61ce448b42f384ea075209ec08b012a52cc0849669111a0752084c1d5074e022c2d7846b02121f1c8bd8232821311ac0ea83a7011602541d285af0baa15b40e782db0a5a163c2da88850faa21ec89a81f3027a548c36783c307020424afd91b105ee1b84179446b83aa022c04a856d056252cc1d381cf05b614b42c785b5110a1f5413a810b10e911a613d8c0885e731745188c22856339240ea4291839e1d92137c38107850756148808b012a12ac2b681cf03aa0b6c38f858f0b7221e443d885f10a65bb413783b9056246c40e9811b0e8613f42a48c31015611b43478d308563073c045809505220754b7682db0e3e09bc1dc823284df12ac2c7826e83ab02540c9808b012a16b40db856d011602542d68291056214b4255858f0b6621eca9e81cf03aa0da417980dd22f646c40e983b5231609ac1a288051a010bce045953d012a16b414882b10b1e15b429684ab0b6621ec89a8469095650349e482f288d344d43f5810909520e0a1b6c27f1861027615b809d044651fc6d641d5a26a1fac255856d03aa13bc41385d28563073c0db876485230ac41b6856d054614b4255858f0b66022c04a83a5098214142c595cf05221b9436f879b08d2172c32d908f0d3d11a643e87e510f6214c43f858b007a11a434c896f0d061a7c05184bd097211aa148d4b309560a8c296856d0b1e16cc43c881728d20a4418f891285231d0c14845058b5e0db40d244c1812a0db408596ec85630db404a808b039e0ac4a5983b1990a09dc69842b18ada0a8c29684ab0b1e16cc43c8817074a16bcb768377056207cc2ea874302160a4664282a319de32ec091829086db022c04a836d01160254a598095032615b4151852d0956163c2d9887b0fd60ec4567913f194d0ec60458095098214141d8856d054614b4255858f0b66144643e87e515c200bc55743b186d61dbca228251043a1cfc39b83b08a0b54f42b682a30a5a12ac2c785b310f644d45858b112d022b62260c08b2a7a15b4151852d0956163c2d9887b0fd644fc13b8d88877f0dac0e0831725c509461b581c1062e49a204ac5af0346022c2d784c1077e15b40e787650a5a12ac2c785b310f644d404a82510a9e141413f8b368a0b12ac2c78827166909462b6852d0956163c2d98ea10646094413f96eb18b9094643d913518b209e41284095811602542d784c18f52067204ac08b098202549208046812b022c95b953d098202545be8277168902562b682a30a5a12ac2c785b310f644d443c9131289a3a841918ca70ada5bac3bd85510e4e0252260d2b702c20dac04583990ede073c2608219040e1bac42481d2898354f42608b830ada0a8c29684ab0b1e16cc43d913516fa5a0447944c18ada0a8c29684ab0b1e16cc43c9131289a3a841918ca72dd6328a25cc3c909d911be14781150982018a1ecc09d07b1075632c933903aa390a0fec38703f90f66afc9468877f54f4045436d8b5a06da193c5a9036d0c3e89a87eb2a4107063b78371288a086c1cf828f02c653ac0e181c10796049ca34886d1b590b7e1cf8e62812b0e7c3b78371051e05841a8821b29d60c5caae83bf0dce08b403b91b48117022c140809517f9071e32182b6812b073c0458095038e0a042b684ab074e0b6cb0f874d17860e9c2d780990345071e724808a81431b048da40958116257444287d511760284045895d110a1f5445d827b038e30544ae88850faa22ec0e783a705b615b4255961f0e9a32c4355895d110a1f5445d887b0fd653f40e783a705b615b425583d904ea2b645a4809518d5071e045895d110a1f5445d887b226a15b40e783a705b614b41c2859105be071c18a846e85bf022c0e783a705b60b7c1ad895d110a1f5445d856d0956587c3a68cb310f61faca7e8adb07b2042c5a542df811615b40e783a705b614b41c28591061e0062050ccdb05062eda045c08b1a6e022c05082d1986209e45e6426f9862220469a40d7812a1f8c35382cf054a551a04ac219073a0ddc0b09153047a3f9c057809506a2098c06b897a82175b242c2836c814309bc0e7808b0b5e257443c887b119644d408587c5014221dc2d782db23ae15b429681a3013233b41e28cf1210639f2050c08b0b5e042c0e782db12ba21e446591d7095609bc2b682df03460b4467782190b1605841ce8055052a5b2424480a085bf042c045895d10f644d46988cbb2d0234d2168c2d11909) (ReplayFast.packedGroup 6 0x4ce200dc0650036049c08b808b0b5e21840fe4127adda045e00d821f0031006e00c80650116049c08b801b1a460a1c0f98d668037022c00d85af039e02940938cfd0ade025444287d514623482093c1170326022c00d85af039e0294093852d2e2a025443e87e5005e2f7a093d715012a21ec89a87eb0a5a163c67f8adf281e385c7218c1f01461a0c8b48c7104e62ef208bc5af039e05b4052403b8d0e0f6411140198032073c09380110a5a006c032808b0b5e00ec09583b903f900ee2c58011077a1ebc17a8139022e41d4833853d09ba1364201896f205e416c0e6803b079a412c41e87cd063a416414f8e79061a32b200cc08b02f6073c0938011003621fc6908ccf0a5a163c67e835506fe143c00c417b824e064c0e78127002205b600d808b0a5a2dac67e850f2b81049e00d808b039e05b41188065024e16b40cf416d90fe356c296858f19fa34841bf83d315f504ae045801b039e21fc0958ccf1a42207c5b5412b99f22d9c6648d1d023e164c1aa8440824f006c0e7808b1ab6163c2968b6b0256049cab08cfc825732b40958ad4824f041c57d4117824604845a7401b8036049c045818302da0ff200dc16d022e006c032808b0b5e34840db8ff302f506de690817b1a42035c1ab417b84ea323a0b6c1170326006a08bd2d9022e006c237808b16d605ec045806500360a440db887922623ac41c6933d019221ec89a876f02d906de29680950b7215bc28d417b822e0b7c0324117822e4b62093ce5900c9045e08b801b0f52019208bc01b00ca022c0e78117036e1d9409381cf0116019400d81170eca06dc04a8879226207040bd828716a905ee04a88792262019404585af1fe605ea0dbc7650a1e025443d913510f244c43b78b6b04b24cf4064816d9ad23594647834f05a6311208bc08b039e086c6ad8117024f15bc5b696e9103e334208bc09510f244c40b6401b80ca022c08b8127036e07140c1801b1a4107163d58337018e392c369875307960824144401b8ede0dd4a2287af00360c5c725867f0eb20f2c0e282890c3652ea0dbc11700ca049c2d6808b039e067c0db8ae5045a0a1c57c422d8f560cdc0638e4b07961b4c3518766836f15c41588d5a833f06dc0324127822e16bc093819f043f53ec0324127822e019404581cf024e2bd45498ad5103e2b9410f856b0a01087e56a881f15ca1ebc12c917b1591049e04581cf0ae2087c116809510f221ec89887eb2672049a116cd1d048e2d9a10fc571022e019404581cf0f5e356c04a887b0fd6087c12c917b0b99086ea9e8064822f045cb7641c196d2387468f417b9c3a096463f416d9a4238745b54127996a387410f4117ae2a01941cf876f0116073c3b2809510f644d495b816304620da4147944502f605b457e834f157609441df94eb0436045c39f8127079608b20b6c6ef06d20a3c18b87eb23ce0bdc1b481c104a20efc081816d01461cfc403417b851e0c5cb8a817b2a7a2be20bdc3690fd6479c6b3817b05ed08c6b8a81cf01160ac43b2406580ca113a050c52d0b220e2c3a682fb0a8239f2032c08b00ca02840fecd2103070a1c6b240a18306064c0e7808b0142356c296859103fa15042b882fb15bd07f6045809510f2232c8eb8cfc814309ac0c180a100ca064c045846701160e5c0b1836f0eda0ac418b828f288a585c39e867b058e08c48cc41e58b061cf4b1341838116073c0c18d5b011614b42c881e50a8211a417d8b4e83cb0ea404a84a3169d060e050818303ca14b4045846f07a2022c5b541e586b6060e0508065011609ac0c1846703fa0ea404a887910f6232c3f585fb043e2cf429182e283072da457c8571075102860458065014215bc6b38183050e5ba20c1c0a103ca5c52050c0a1011601940e787650a5a025443c887b119644d48eb818305e60a0c6878cff064a33a2141c08b1aca0c3c691828317c10c3e04580950a5a21ec89a8d65069e0c940858c2885e7060c0f2c1930141060e0e7808b00ca02843b2809510f2232c8eb887b226a14b40c18d6903ca33a41928cfa83cb44d43f581631aca17ec1a7832515ca079463f8c29051e22f41b88003061d060e0e7808b00ca1d9404a88791196475c43d91350fd6060c56f8cff19f6385c4398e430bf6028c60f868322d231c20c1c08b00ca073c3b2809510f61fac43c88cb03062bf46b3933905ee17ec66885231921060e045809510f644d443c88cb030617ec1a7809510f60ac41b48317051e311402391e71591060e3f58af903064ce41b58621199902860458065039e02842b78b6d1ace35740e4852d226221e41e340a18116019405083a905e62da2192c3852d5e1bd4a6642f38752022c1428b1e8143073c008971501160f8c1354065811635ac17980a1064a064c04581cf00ca004429683c308d611b4bac835688db333c3bb8cfc88d7150429f8ce9078a552a1e1c2f3064a022c1e1810b06ad0ff60458d20864b0bcc05081cf0116004429683fd1a4211ac2379759064911ae5b5881f199d0ff6aca83fd08d22d1c3bb8b4e88d3049467e43fd88de2dac1e8c12103921fe46678bdf0fca216217dd1d702460ff2050c2fb00cb022c6b582f30142022c1e8846904d614b4032874d08de33f2234c3d10116073c6ad8095110a1f5445d8cce8787022c1e143e387522daa050c08b1ad60f8c179808b039e))))) (q (q (q (ReplayFast.packedGroup 6 0x44d40638ace807716b44ab8ca68047008ca9e802300320b7c0f98c62804700642d7823700460194ac68c6d0ade064c562833718ce00ec04a402380ca5634653856f0b5e563415680a50326025443d87eb04a21ab45678cf3076a008a128c52d0b1e2b3ca078c08846f006416f8c84829b022c66640cf8bca590204ec74d1961008625a8cda8033027401080cf0032006c148869319c20a8c00d8693029a21ec89a87eb018e2b62111c45328e1053604a88eb0ade2b6a00cc01901765b2c00480110a5a16b43b7816308a65b2447c84cb28ee5cc204ec2230036008406785ad02c616bcb768957029a09f4052858f0a5a027411b414d819e088ca9e96ec813b163c2b7809510f61fac89a814d0e4e09445f68e171c86040c051809c84a32adc48d8ad6819f008416f8251058e0ac416382a3001216bc03280cf197e2b74ac688eb19ca00ee01d887a819f32ec37780650a5a563467080cf15b10b1e14d82c70b5e01940c9832d0f8a15bc6ea8cbc858f5b6403242518042094411182b199c6336c2e1857115b10a6e0c98cbe8523008416f8cba84a3008416f822304a20194ac68cba84a3019467182510a5214c46708cc50a162b62128c591046e15bc2da887b0fd60b4a11bcadb281e305a111c02105be064c65d414da88e400455b40d38a9a05340a3902e80a73d547be81431e9100ee2c087eb226a2fb470b90011c86040c05187270d061214017c55f01a5008601d802100a616b43b781630036088c11b825100360a8c2d689570a5a23ac43e87e51a2600bc5fd42518326006c2d689571621088e2b780530042006c151852d0b1e16d443d87eb226a031c01080530076006c2d6876f02c6088c11bc3bf04a2134445742238546163c2b7852d0b6a064c28840c79c2e2fb48008e430146040c393809d8d060bd2010c03b0042014c0c987af03e616bc14880a50a5a08dc2968193003607cc2d6876f02c615bc04a887b0fd644d445784750446385c72180a3108d0086029803b06d21dbc0b180c71c961b7c04e831700410276029803b06d20e941db4021813a36540104237858e36243f584b50e91088e55f82eb1615034e2c0871709d9027632183a502c6027201dc053007616bc15881a48077006c2d781a5052202642d6845302c61dbc2c4856929b60dcc1d2822301a6036401d42238b5a0e940b18dad28fe03fcad495830dbe1b9411182b729221754316823685231dbc14840cf871e15c473e94cd0e8a1d2c36380ce80a7014c16f829b05e60c9400d958d0a2d0c960c982f3853616bc179801a85370c9419496ed05360d6a1bac4c52b010d6e3b2871f003602841ad838f296a53343a183c50d860e7414795810b56061c8e58df106050d6e2b7809919e10cb62e18d30865334dc192c32d03260ca41c1801b0d5a058c19243298b4e0ca400d432d865a058c0c9801b0b5e0d6c13e80a486b71644296835711a621c42dc84b507da16d21abc5fb16150c962d58324865b064c58940238a5a16bc70b80a3298e14f4048802280a7014c03240cf8b2215c42da887b0fd6503c89f80ce800b175c002884d08a24bba067c5910ae216d443d9135299a1dac0ae8367037a1dec37d867c80a7014c156835b055a0d5c196887704ca3bbc43d87eb28221cf40678c5e865b15c415683570eca3bbc43d87eb226a16046c7836706590d5e1ab88770a5a09921adc35b071e15c41ba873d10ee033c132852d299a1b1462c4375871e16443b5857102ba1d941ab94cd296a16d436386c90d8a1d1443d91351b120d9c0de877b0df61cba1adc59106b6503c2d581630eda22bc25f85290a950d6e2c8940f06af14b43b242ad82c609f66ca800104b709f40d9405382d2014c2b8833706ae1d94156835b06ce14b4777887b0fd644d470b825b0ef90d6e2d5816318c21ab4192c45305f651c48c691cb12ca1c3a029c5ab02c60ba402942ad871e1dac377845d0ae205743b282ad06ce14b477794cd296a06f443d86c70d921d1419242ad88a616ac0b182fb231a31743569471055a0d6a1abc16302d216ac112805306ad0d6e00085e886af1d94296858f281d0cde2d5832982c6365417d88ac864b44d437d877b0c061a52187c08b19a10bce1ba82f285f71b5422987db0ab607ec1ef949e85ef17ec68791d716010bd623a961085e71cf443b95a70f890b8eb6c801a85bf0e9cb3742d3982a33849e58ad880a7161c1ba90812cd6569c029855d007e48f2163cc5d28222c42158d42b00350abe89a8688853f0284689429b839e130ca6d81cf08a6131449a800109050a4e56191d715710a46b4c801a851314c44864283851a0e1c40a423184d608c20f3cdf103ce01cc24d426b84d622940bd426b883210942138f84848f3e5cb7c84131f1508c6a468f94845b013c1f2407980f204da009d0050025087e321802684171ac439c86988307160c0c14209866a158a0d7c34505260b520d6c1ad035e14920ffc535273d07f62bc84e883ab0d9c41141cd84320e541b587b919121aac6e5855508f258c20e2d6650fd1070624e849b08b60fd431341b7851e0b320cfc0372596185c3dd836f0afa1db41ca82190d02017402a820b03320abc30283290536003cb44890683070de43c696172c6105ee86f910108423e5a0b6c2190736212a095c0dd112501f63b7807d0eb607fa093c30903aa) (q (ReplayFast.packedGroup 6 0x15c00487650b1e045ca9e876f070e0d841a981612d9602ec2c483a1096a39043418380870f00243b2852d1b1212d42dc887922622e0c4728ca680af045ca9e876f00ae05841cc83a1070e0bac1d5c52d05690e862b78161022e328c5be8f3b1b2a4b421cccc5d04e2329a1c1c4830021015e1c18057070e4efc4988a94870f2cd43258c0880af12d45c180570fae329a1c1d53d18b209c465143538ade069c1a943818b525ae2177c2ef1285093e1278b02857b1fb43f282bc86ff01ac09b436985165a92196c32d1a6d093e1278b1286cb088c579435b86220e041eb4353952a0964567434f952a072458943458d56060a196c4f1078902061bb808085df5d6c17743238b560c8a18bc5ab062d09ae294826a82db1c0c269415786de055a0b2c16502d90ca60b18756864b02946344023853a008a040c16101010bbe1a282ee8647237c2c6431782c617a2183c93d151d0bde5c28591127a2a5211bc58f046d06be661891b198d01ce03981ae84c7164c13185b485eb2d6448d8b5c85e700bc1438c1285a709f416d42c18b56114c3ed82fb07f2125a14fd063220a13d487942378a5608da063c87b0fd609d406342699a520d3c692424f8e9a2b820f0d1350fd65044571834f1a1d06be98292b10c82112a0abc7b92c6904ee26c826880af15bc2b88b10805f015c2d781a3005e0a74011801b00ae16bc02380fd033900be017801a817f16bc0ab40bd87360774350402f8276093c017852d016307cc008402f849e0c9405e856f035e164c2da887b226a21e4898824f0b120584058829d0046015c2d78063022a09f400881391d424cf4b9e8323019202fc3be877b0d061c9c01794710a7a13a427584bd07be0a940f041af849e0c94058829d00460e5402b81af1cc62e120d7c24f02c2015c3c782f504fa2dca05ec0b1035e093c1928589053a008c02b85af053e1ecc41486010aae004409c852d0242419c29e83d5017a0454a60429f82c2563414f82b584fa0042117c5311aa106be058958d00ae2e0a09dc05725b102c600d85af00ae06bc0ce8115016204ec2968010827714a42c084bb2bee5c3404886712b4a5bca058c1af0b5e015c0d188c3053a008c0ce80630162536c08a8dd104fa04e4b9e801d0a1204ec29e8091137504ee2c083d507ea4f7c8d5813b09d906be2d78057033a0a7401181a3072a0da46e881af076a0ad43df806329b616a437588af097e08bc18342b5a9b6045439e862d272d0ac62d1845309c1093e02b92b683c34e0c13381e1049d0a5e2c095c32c1611fc25e81fa84d34bec9994263ac7621ea0f6d5bb0185079620890f681fb086403340d383da5672029c0d300a502f615a81fb0f160eaa04cd05f09f243b202bc01b00ae0a74a79802280af0a5c14e802323620b4c27885af053a008c05e819306e60e840b194bf01320c7c07e822f2b724aec131805704d104ee39f87370c0902f6b76829d0046037400d829d00460e8409d8369076e058c05e821901f61acca4882d4817b04ec14e802311860b4c8d884f1048a51fc47080bd11e104ee00d829d004616bc09d96090f8904ee14e80232362061c09d41af8ede1db43df413b876a0da414e8023074216bc023813b1b5a1efc0f296170c5a06ba09dc29d0046011c1b481630b5e04ec14781e50f7e41cc420971928d104ee16984f1053a008c0238369058204ec03b8047074216bc131834503ca0ac207ec34501f90b7e6c0871285a70b7c0e782d285bf0ab4169c76504ca21da158d6090f7d015ea488056821f043c00e4297853a03740114291852e147a01dcf191ea1008e1588023014a006401d408d8ede16a424f403b803614b41b4829104b215bc2b8803b07260c5c16993bd0e7a2c44a158324807714b4148838d024209642a08ed10e8615bc00d84f10b5e04e401d958d011a0a7e14f8d8e811b0da41cc87b31c8e419c04687a50a7a1b4c2ac947123be07ec7f49490807714b41c68eb1226221e42dc82590ade006c16f88770f5e00ec1c68eb10ff6234c12c857109e20bdc58942df896a3622148c01b0b5e0b7c1948317051e006c179958d06d20c941488095170621ec8f38a9486530bcca9e82f485e7006c2d782df05e616bc0ce8325862e57a2179c2f305eb2d4c0508b8485e70bcc17a801b28564ada17ac56f012a21ec89a8b7d069e2cd2179d4fb17050b7ea15819c85a7040c1c6858f09e20964090854110663b441828743268a37648da408b88ba022a158c0190562187a163c1cf0b5e374413e42b180320aac95b42af84fa073a155c1f3039d0a462b78571152d094625a87d6846f15bc1a784af2725086eac6821a814b31ac00c8023003616bc0ce80a52b1a2d141b48ca70ade08dc60482a30d5a518cabb83a9195108deac68ca70ade0d9411b8c79051e0c5c12888bf0e6109461c9936b0bd508de2b789c72b821fdc29482af0555029600d92b7014a2d146518ca70b26246ca158c0883e7058413e40a58b5e067401dc13529b60da439e88770c5a04541da939680474b6400cc01918d6006401182370076019401d82ad04a207cc0c982a304a20da4052887b19522b3c0508c79051e0c5c8f38353194d09462968c9683e70ab40c980a510f61fac063cacf28223022052c5b9096a2b344758c948077045c2d685af12ae0ab40528193007615bc04a887b0fd6) (ReplayFast.packedGroup 6 0x8c0328161018e14b402b40c7804602b43ba8361012a15bc2c8802f00ca058400c85b5037a21ec34191350202041413e80c6820b02542c880ad0eea00640118065005e0d840de86830ade16d4080887910be1ddc1d4810502c2114c111800101ba16ac8d89607115e1f6c08d84b709f60f9c250860507be53d405b88d519ce33b411b8c1a820b0bd459641018b120ddc10c80bb2d92090c2298100818f09a461540b1a9e64b62056cd350046019400c83ff25b1025608b80b1015a0254082802300ca058440d40958ade025443e87e50a5a008c0c980c71709045e05881170046086c6c741359036004208bc0230162019469c85af10b502c601180ad016212d46c540b18162008c11c852d0b7221f43f28023018f048442c8bfc815b008c69b404d86ee0864b6580bb0476231c02640a586ee0584052409f84320e6c3f182a5013d029645386dd013f08641cd87e30ce6077c37482cf0479006604f81630046045c032801902ce086c02b4019822e008c0328135013e16ac056801902c6069c29680a502ce086c568858105f60d840de918d0d06031a0b3d6ed026b045c04f85ab02c6008c032858905f61f6c0b34117813e02b40b18023026a1644032811704fa074c1518c95159624f460141d3813e045c0568019034e2b341428a9c822f04d404f801902c6064c15782db0eee045c119809f0326058c15782db015a00640858c6f011a31ea09ac09f015a058c0118ca503a6029409a806483a7008c0c98287190d04d613e8c9a815b008c03280ad013e00640b185ab026a064c0e9821b0b0209f417d8765231a069c29680c70d061ab40f98361037907ce1388ac083a7008c032809f02c609f40e9827725a1074e0e982890046019404f8163026a064c1cb80ad071e16443b580190b6a16e42a285710ade12d45868aef0eda0dbc111929306ae1ad47f488cf157a0da41a841d3813e04d40c980ad003221e443d88cb0fd650841ab41358b5e069404f85ab004601940b185890fb604d417d8166826b027c0118065026a058c13e82db0a5a16e419184b5012a15bc6c44135804601942c4809f0b5602b41c785910032058c43c888511961f543cb88bb0d861f6c09a8167a31a472c06381fb07e6000418b80b707c24672063d2bd04460f8406341358bf634c2063c001062d02b604f80ad0eea008c032816300ae008c0328453013e16ac0638019015a0d842b78163034e025443d91350efa1a0c1118001115e12fc13b8b0f05f64ca4a4f804b06e9031e04f8193013e00640568775004601940b1827d0eca163c296835b1a6d02b604f80ad0326008c032801902c609f46be8023034e2c4a056c1d3026a059c0118065013e00640d38b1515da1aa405680c705120d920e9c02300ca027c0b182d2826b059c01180650b02027c00c8163026a34e4137882d10e20a246aa83d505824af20b3c5af034a008c08b8d39050e363209ac02300ca1f7c04f4117813e02fe011832300c902b61d3809f004616bc6ea82e90f89027e04f80ad1689027e95b809f015a0b8c2b940a5814a008c0d38ad2815b4adc0568161026a02fc08b83a90ade329a09ac161017e04d405682590ade09c462e413585c6027a05fc2af002102b600d80bf013f02b404f8b7c815b02b42c881350546027c0b381d3060e2caa0e9c0230b8615c417b8a8c82cf04d405840ad826a0a8c00d809f00462ddc59c81f3096a008c54c8571015a096c2724135813e059c09a8b4482cf027c0118b84826b12d42fd88d310e23a9a04fc09f194616bc0ce8135016302c400d4135896a009404f8117804632a204fc09f2ace045c2b78d89003623943fd88d3013e045c2b88135013e559c1388c58826b04d41ab411791ca1fec469809f27b61b0c06693910e86559c00d8f3b0a524b442d1827d262a1f440b380de813f239489888790036008c04f81170ae22c3c1448d4f11f2154a08bc0231e761f5c2588d4f04b614b46bc409f91ca44c443c801b04a212d42b88ea70162008c582828904b62bca011c023022e027c00c41a18dd60e8ca83418183a61bac177409fac12006a046c56f0b1e0d5400d83110a5a0254b6580bb07ae21ec081832b102644d4153877d03725a5a011c0230b5e0694046801b0cc2045a046c08d0556045c04f83610ade023401182db012a21ec89a877d0d06006c22984752e4d027e04f8b8300360604b048ca68303008c13a8d34813f008c69a83550b5e164c40f82b91af6027c689411780464b62046d6ed0047023401194b300460604046c11700465874017808d03420e1c60a893116910e1e046953d005e336a0d0c02f19c1023604681178046582408b408d8046587404680230303060408b408d811a1d9408b81a1256d023604684b50b1e14b42dc887d0fca0e1cb6e8b35024221645cc4387811a12d429685b910fa1f945c1852d024221645fd408da56e008ca9e808d0eca2df42c981d30be21d0c2e78d0e811b045c2c48161004654f41c38095051215bc6a692930dd6023405b843c870f54f45be81210a5a21f41c0c7e510b22fd20c0c21906d61dbc2d4890303a61bac06d84910c120f3c37990310d661952011c0230302006a011c1170046058c02b80230032064ca9e81a70a390d4e13b8ace845f096c117405784fa1d92011c057014a008ca9e8ce10ade2d241288cda80af))) (q (ReplayFast.packedGroup 6 0xaae002947c8553001462842a7800a3012151c00519410a6e0028d82852700146b14291800a2c22144c0051ac109f60028c7484df001467a426b800a33aa134c0051a11098e0028d0a84b700146864259800a3122128c0051add09360028d70847300145ab4237800a2de2119c0051a5908c60028c10845f0014665422b800a32da114c00519a9089e0028cd68447001466c421b800a3082102c00518a9080e0028b3083e7001462041e1800a314a0eac0051751074e0028b94839f001459041bd800a2f2a0dac00517e106be0028ae6835b001457b41a7800a2aaa0c7c0051afd06160028b7a82f700146974167800a361a0a6c0051b0904d60028c56824f00146a4411d800a351a08bc0051915042e0028c38820b0a4436a949c820314ec27540cb840a080c6dd40c781ba066a04fc6830d4e00ac04f40bf8ee21dcc01340b386664c6a058c06f080102b60028b068143089c114822b1f8102762468502804300841b68d30812b0014a50408d846209ac046817b083a4392046c4292eb9022e0028c8080cb0014af88c2c809b256c07580f31e6d00be0028bee804b001464f4023800a5b12010c28704f6316200fc59d0ad1006e00282b280331cb4002c02f0032008c002806529e60082004cfe70129001600280090eea01342c8801f003600940a68c13281e209412681ae804b006c00f8009000a4efc60a401b803e002400d8024803f001400f808d15ad01360128009000a007c0118add19be4efc60c801b854614b408e4009800a007c00c85af015a15c4012804d0b22006c66e830f096a24f460b82a300123a04050808b1695006e0268591015a001400d8cdb127a305200dc02506de01342c880ad0ae2001400f80190b5e0a8c00d80b30d6a14b404e91530b6a39f40518448809b001402640ad800a007c56c408d850a2a7a045c0dd02c60cbc4558329016232ca002c08b000a14a400c808d0ae202b42c8801b0a5a1d942c084bb045e0aec0ea887b0b6e12c425a8d4b08a6063ca7986dd030902b60468023244214b400d87650576363a046c01f0a5a1d9400d853104b62bc2045c02506de001400f85af011a022c3dc967b0339022e056808b0a5a164415182c70201022e00c8023244214b400d82a3011502b600f852d0546006c5818abf06ba14c45788ae1051a0c24082881101590236012821b004a0dbc3b680050a5202342c880bf0546032c00d8587020218b40634101a5a224f4a3a40cb817e00941b7876d000a14a400f8583003618b458180c7897600840b181310b4e15a493a84550eba24a205fc52d00090236012836f000a006401180bf2442031c296801b0117022c2c980cb1709022e12d8023189e24f49684005822e164404681170202022c0938591021615bc2da887b00360d8489a877b05461ca43958879037a006400f8ae1000a0412093c1010116045c085856f06c216442da887b10f2232c0de8019004a007c01191d700ca0ea45488127052653cc0f0412782c613c43418019072a08641b58fe7065e0d4208bc101011602fc09a85710032008c68b81272b82046c8d88b86811704040458116823b0064151836b0e9e3bba045c571023a022c09ac023034e1d940e782bb0d0a12c46a9411d8ae2006408e808b8b22022a08ec35f0ae2008c0d381070eca098cb588b86822f045c2b78025017e16442da887b226a007c1b081bd0d0621e4898811d157e0bac585802300ca00643bd872b0e520016a7985910b6a21e4898801f00460d3c0028a94823b008c032801f00320a8c7f38095069d045e080810b803e2c42058c21906d614840ef84871fce02c2082c02300ca44c44e38b0b157e2c0c15682f6820304042c8808d004a086c00f80211616007c00c84b50b7221f43f291b10236216455741018032008c05f857106be00941b78065020e1a1410d8263096a2e04065c0dd11b9031e0d382a2817f008c00f8b1281671db435a80b1833a02560b1839b04320dac8b48351017202cc14a8489075e0072046c571011737f42da4025803e5bb2010d2b7003f008c0328019004253cc012808b003e09ec179408b804a0234010801f005e0a8c050810b050e32ba012c02300ca058415a80210326009405085910042007c017802300ca006465c8cab0116303448d83ff1979022e0858020804b008400f802f00460a6a010c01f005e2d2400c802300ca008404680250042007c01785af0346086c67040258ade022a010c08d004601940b082b5005e007c5a4801f005e0084012408d803e00bc026c02319c5007e00c802300ca0234a79802300ca058413e801f062200442c7852d009a0e141eb80b1012a3622058c02300ca00641ff808d90ce007a026c01f0046013404a8d8d011a09ec62d4095850e007a026c01f009a02fc01182871701015e1438bf8809b222c00fc09500ae0064026802300ca007c23d408b8752022a04ac04d0046019404a8161026a14b40e483a902421fe43f288590369022e49b8010800b16442da8879119644c43b5808b02be0e44743961927b647ac0d680cb023a18bc33a8004809b008c03281610756008c032816104fa015c0c9804d012a00445be81c902420e043fc404d804601940b0827d0032025402b84b5004601940c98011005e0134012843e815b57dc15495e080af015c00c80230162019202bc0ad0eea) (q (ReplayFast.packedGroup 6 0x3a1cb60952b0192323467b86dd02cd05ae08e81a51aa21eec0cc8af1035e375461e8363014e05ac3f49131038905ae0b581070309071608e81a51aa21eec0d7819716c605ec6a9931f08a615f43b68e87039203246a193f11bca2f5a0d7c11d034a354413b8c8d033e09fc61e41a5823a06940d6c19716c506960bd8d53023a559c64681a52c1e05720d2c11d187a4efc0ae417b823a04f40bd8d1a830b21dc662417baa7a092c6a582771919059e133871303be239c337415d83322bc20adcfb31f5a13d47db413d85022f5a09ac7eb0d5a194470b41238e02448208bd6f107c902ae4918d648147160405f802703f6137c2dd409584320682045c0ab0536028c09e818f034a045c04a808b0036048ca7f813504f608e40ad817a826b080c00282e2824708ac13d8230822f068c09195390036045a091d539053a0c6c4b682bb000a0b6c00c8763202222d482b812304d102ae14d80a30346063c05583b9034902ae002801b01d60aec00c87630636432204ac26b04f6086a032c09500c9028e09e818f01461ecc3dc818502ce098c00d82270eee0712051c13d031e02ac13181851c5a063c00d8227051a064c148835f020e05740b3830b071604d415181ad06621f4c0b591490146029c149895f040906b60c7801b044e04d48c482a2826b059c1c5830b06120a340c9829106be041c0c78135040a0dac0d68215035e05ac3f4881707d20716002824c835f081405180a904820aa414941ad86be0a341858167071604d4102815d06620a0c3e981b902d645240519511052504d60ae80a7042e1fc2055c18f2b2a063cb4280ab027a0b4a055c169033a09a40c7958d015608c40f985f30fd2205ca9e8005026a0fa412c40ab85720d8c0c7958d02d202ac1b7828d2ccd04f60c7879f053656540d781ad2d0a04f413e8271043504f62cc811f23b61fe440c8025005e04f411441afab2a0c740ab41adaa7a096c00d81d10445057e1c4815f0a4a0854ac441ab848e0bdc0f283071f19069e2ee86688313362c8f58b7c82fb08a4189802e803f15ec229801e81af035c0d2415b8eee001416d40ab8156029c0d6412f8c7e4fca027c04f0cc504a63198f5a824f14d4218404f8cbe013c89b411b8af24b3203fc3bb000a01fc357410b988a181c6b440f5a0ce225c82140e7a15e42e42058f7480ff171ca4e403d86ee5a82002c00502c601fc10783ad08b6039c01e80f502260afc9fc834d093503d607a807f000a1eb439c8733007a0eb4302849a81eb01fc00287ad12de058c107845b05ae0dec3b68585002e006c07a816302520624173871d26a503d603f80050f5a00f407382d7075a12ec2d38527245e126a01ec0050326006c03f82d70636058c107845b075a161400b84bb0576169c06c818702f210c40d9852712de1eb426c92db007a18f45d2811c81cf058c03f820f08b600141d682d706f61db42c28017055a006c2d380232546366431487330e721b5428380d901ba07bc0c6817906a225bc327871c80ff01fc8d8800503260aaa03fc005032612ec2c2807f01ce116c0b18017003604c4097831b02f20a8407a83a50baa23bc4ba846511f503d615d87c32196061c80980e901ca3df496d8fcc81cf169c0b184a480ff169c1f881b30bde06aa002c01b00fe042c77581310192039c0d9811b06ce03d4002822f010a371405484a70db503d6b2587ef0fba047404282890152129c07a411b866e008a085c0e7055a0a2403f81a5072e0ae413483090236041c32396432bea1a0c0c782b900fe0ab4134964b051a0c241b081d7020e58e40dc87e902ba06943b4953d021649b401281e1061a4df2085c12702160e2c187411b8152592c3f787dd094e021407a947926f1045e1928275045501fe03f82ad0511039e16381a480ff008c15c817d034e06bc14d845d01860d7c6e287ed0fca1fbc3ee85750152056cb34810706be01fc8d880dd034a055c936811b060a055404280e7024e09bc6e9838b038901fe0d283970f720dbcad58305022e046c480815500fe098208bcffb019203d404281b3022d056eb34835f1b8a1fb43f281070b4e129c0e981a50f720dbc07995ab060a05540ad811b0a52045c082c3f10209045e0858271022d074e8d881a502ae1b74afd87b905bd06be0d396b103aa09c40e941a7834a5a1414d417dab1e06bc148968502fa2afc13c81a6861f1494186c36b29c90c2e3b5876902cd07160ae8309051a071499c42439076090a183c2f7081e3e7a17bc24703ca10942068f8e83cb10a421381e4848f091cb7c842b082a43ba175c2eb179906de1b881b685eb0b34147831e85d3253c85f411185d20df440e811081ff03fc09b42f3862a0c3467742efa16a431c2308fc885d70c541858bc285d30df4174841d080a3e3a174cf8508224362171c231026a09643bb821a85b30f141968d2a857b041c15e8bec839f1edc41b41a7834e064c0e742d3846e0b1e0c980ac82a71764aef403b858e00ec0a981511e810b1e7a59055029e40a201ac0350bda0d2c19c802b0d0647c2153c34900060b120eac1d504f20a9a0e8c1d1058316640a641d1851a047c1c4830923b61fe440c82d9005e0c740e8802502ae008a0e9c27303a50aee11983110573006c11442b58c26186438a42b3866a55d20b7c16f02d615aca294005800a2532157c00516a1) (ReplayFast.packedGroup 6 0x9f400e805b24b255bc03482db0ec6013480880eb2191016e00e805904fa0aac047805b00ce01fc04b819525ca00fc1fa828280ff14e444e405b803a0164b7082ab011e036445193092602025c11f853907e21d0402d807e803b0c7c00e409782ce0c7c16d8763009a05ea034c59d0a720412033cffb048a0fac29c83f105461d0202cc0590492577410c802080b302fc0478067004218dc06d8167063e01a402c80ee80d3059c18f925925ca06cc0d54067817e46940cd8167063e023c1bb806701d6007492c95cd0a7606cc03483f5201e0b6c3b1826b1fd9019e0cd8377043246940b3831f011e0ac406d95cd01de3dd4033926f20660b0c0a781390a72430a039d019204613d47fa404d84ea0a04196401d809a02dc0268135011e007402cc53b00e6016417080970d3a4b74051844502ba0f6c1ee96ad0cca1c2490e83c1032a02e4ac3803a81730ddcb6992230e6e596a051c0970af214ec96e81cf0d3a16741f98493091a028c08081fd07b65ab425e83c081471c6c051818b059e1c3a051c6670e1258dc36583c103d9016629d83d5088a543c0468059052e199c2ce84530fb6028a00ec04d011e14ec0398135012e008406e83d501721114a87805900ea244400e84bf003d037613e80210432023c29d804d026a025c34e80dd01b6068496e819b0f8200ec4898291027d05ae0b9803a826b059c07740b7ad760aaa047c1350122013405b808502ce0c7c0778f75012e085c10d92dd1aca023c2e3853502d63dc40748965039a3dca0b5c2b51a09023e18f8f77007606040eb81fb00e2061c7bc8f7305b6023c09f40b7816e04d615580bf80ca0864aee81a2816f02dc010827d0432059c04880672bba066a033c067017603ba05bc091009a02dc982805905760a2c2bd8167063e0b2c0b580ef0b3611dc1fd80be816f0c7c15d828b2dc20244026816701de05aca79819b016e15ec29a81d902ba5764ab681348577059c04882bb063203bc05d86ad1fce01342bd82cb033616840428f75057e3dca165c4932a1a1c3a15fcda503ae07347bb89671ee10aee048804d05760afc8dd8493058f171c0ae42bf85760c7c38382cb0cde18fc4a042bbacfe52bc31d866f063e0b2a158c1a3009a40340718fc7033605cc819913b20a6051486185c7109d0ab61568bf5050234c2156c287050a2f32079c0f31e9d0a8623e82a0809b0c7c0b3804c855320341408358854f405427a8ff08547561495a42a18e12023214dcfcf1fb6088c7ec413fa26e04fc0fe429398624e9c698429186f21e04b18428b80422784b704289807e010c15942838b3a492490f920284fb22341d8427597861d345fe414983f60522120d32704824c7a139c06f25c909c62cd95d284df24ec13590bb09f24332135c4f505d1099e97d92951d7245e2131c53907e24ad212dd56f093610dc9aa425982a23dda126c6452959091e0ae84d9022109063099210843f1c6410f422b9aea08ac5f3423d9aca328c6c58b7d161620846c4422f845e2c920e3c1c70f4d08e634f823e84633f547ec84f51f7d08be1158b7c81931084064422b8cae0322113c4230191088e20f80c88437129c06442178966032210ac41d0191081620d80c88407109c06441fb8a5e03220fac417019107ce20a80c883df104c06441e5882203220efc40f0191075e20680c883ab102c06441d3881203220e8c4070191073620280c8838b10a40644181884a0322094c3470301017e02f812882e30cec1534151883203220a4c26505b64f8c3b241438a6a0572042c085019100ee01d814881e703ac79a40ed81da03be0b8972c81db03bc07980ed1f7503be0a1815101dd050e7a280f11e4100ee0a1803a81df3cacb9c40e98222124c389409d813a1002070c0e101d203bc7d841b9908a3d2a0d8c5c7254641d40cc85bd0eda135443b853b09b21ccc0d8863f01cf03242fa83210122039a0d7c167117a17d20a4c03b116e05140a48f42828f5d4c0a38145029e3d3a0d6c64d0c8204420a5c0e70191051e81e902b02923d12046c08d089a03220a1c1430296051c7a3417d88c653b208cc4bf09d900260b4819d001203460128273005d0126041802e8013058c1b583930572041c00d816904320734290817d0012027c7f3823d00920d440dc808305165a542bb81b4813f0864353809f01a20b52024c21906d645a47f3823d03ea18d4b4480490bc204647a140098d5a00220d5c763035605ea05fc6a5017e07ea0b5c76302d606ae16c81a5850209ec5cc40bf817e5aaa0c2c269061208a20bdcfcb01e243220b8c0f301da3f1a0b5d0c901e63dea0b3c2f305d503a607480e51e4d039e07393f51ee210448564087810e03220aec44b0356032209ec2ef1f8a117c7e34111888e0444064410986e6042209ac2b12da9047625d883a8193032409e8d1a819304740ae81671aa205ac6a5817b1aa604740648c3d032e2d8c2408c8d2d8220843fb81351a79032605381671aa20d9c2bb816b1a9605ec6a9811d0b3a061469e819716c605c43f491311d0e5b04064960d1919061608e81ad08ba05ac6a5811d044a059c6a885770f7a05ec6a993fb10421fa46469131072a1b7474387130e22032430783f70d7d059e0c2816715e106160cc811c82cf05ec6a9811d032e2d8c2be816b1a96322461e958d1a7a1ef490787e92262)))) (q (q (ReplayFast.packedGroup 6 0x1edc00241138f620012086c59f000903e63de800481eb1eec00240e78f6a001205dc197000902c62e480048117171400240818b82001203bc5bf000901c62bf800480db15ec002406780ce078c88640538b7a0012016c203223100a6002857f02c2065410c8377009200a4045802d2b9a014cad896cb007a215c036839b052a0d442b082dd0bea00147138da7029e3a642e38ea480db00149588319027217640b581ad0a760f92029c02d114e05e2016c00500a6012401481dd10fe0c6403b807b01160ddc0ca8161005a136c29d80e6805b0b6c016807104dd014e002802900da01dc02481dd06320ddc0ca95b100a60202045c005005201241bb81950afe022cad896cb007a20d405880bb03ba01dc18c80810a72045c07340bb800a02c448e92b10c82050a058d30500f62472045c0050052022c03d80770976049a045c10d10ae0ddc08980b081030ecc01d40298052012400e407181f2081a02ac5c70009014e2e38052808314d4002402d85b604e43b1826e8053001402081650736058410c805506ee00a401695b110ae01c43ce402d800a0104024816502c208641cd83770fc60654b64820b039608641d9802c805300142bf91fd00820ddc0b2816104320e6c3f1820b039600a4016c42d047100a6002811f000a01049d3804906420bfc016816502c208641cd83770fc615fcad888570102228c13680290b7e171c49781ea810300141bb95b102d6171c9db80810c92091a020c39b029a001404580490bea0c841bb95b1015e15fc01e816101760104444850c808300141bb808b2b6205840ca80490afe00f405783210bea02ec103804101ea00ec451812881eb084c0024041800a0a542cf83eb00f20bc48e991c70b8e0104338815c817708641cd87e30f823a941a8829501ea02ec985879c81770e6c17f80530ebe228c05d40f5800a40dc444905900a60514048853901e9053636e8672823f01240ca83b28117044c0454103a33e001205dc64304d9022e0458377017602c207bc5f501ad03461638004816308649d29152815b21bc002408b800a0124190816104320e6c1bb87e3032a0ecc056808b05fe0be414a8947000a190c068823f263a5b5c05840d1800a190c9b7883f0c3202c632f81eb22f61d7a056c673054a1a9c8a9408b88e601242fa8321011619c405684db01b102b600280f708e601240ca83b3043202b403c815c8117001407b8473009206541d9839b043214ec056930b011609b2056c00506ee15fc0b0859b0976115c121408b800a065403c804080930664002402f892a08341004025a63a252c0464023a286002c940401b9f5644540f290fe80331cfc10f401181620232002c005005d00266f891bd0935001601180050012067405280d0800b05f4011953d0036001411480ad046e05f401186ef0116006c0028229033a5b64134828d0e86006400883610092061408f80250fc205540ac81030a521614b6484bb09d2139c92893b4804b047c3b4817d02fe00941ca815e815b09a411b82c10b9d006600d818502fa13c4157813900321d8c24c400582fa008c377808b03260ae4056964b029a09a43f4881707d20014128417d80ae068a0bdc7f5177d01260cc804882ef15f43db85c881bb080c0eb81511efd02de05b80dd1dce14546d840dd840606046dc40b781ba36d2034c0b700d105ce1c48e0a8013008c02b8193015a0024017c02f04f2078209fc61501dd04f62bc853b09b6131c26c9552826f064c02b4135802a5a2409b4131842e086c6b2412da15e430c0648f7480d301a4871412b86664e12091c12321ba3e040f990d48247048c06481d521d9048e7c581d11f2904160a882151f56171c7d04101912a343a077c2f50641037677181c51df5035e06b8f7d219607940e290c125aa434206cc0dd01b208541028f7881bb42bc7ba8227218903667b881c52165035e7be90b7042a432a05fcfa103ca43e205cc877182902de05b81cd03ca3e2205bcf93042a436a055c1a724cd028e10a820321cd027e881910903de43c204cc2ef02fa04f204bc1c70f49025688190f1296e4182047d11b038a441a039c07321d2441c10a8fa280e701cc87182031f1101ce0a880c91f3901a67ce81d521e9019e37f812280cb124c44f8dac80b70694168405780ae0a0411982a900ce086403285a100ae0074034807300b604c40ff405b803a0aa404782db03f654e4142828100b60af466d408f82c601fe00088bc80e70e748d091b12d6204b42004069855201943ba8067296654e4428406780ae09e41408c3080cb015c13c8285050201941498c3280cb015c142828105520194a9c8d3280cb0aa410c80650039015e02b8bcc80cb0ca40c186b10255015e13d8b9900ae54e41544057850e019403382a902c600740108bf7043206543b6817703062ab40d780570d6a0e14055406580ce0aa403281bd036a08641438345031d019e5e682a9003a0a1c033806501ae063a033c27b05520074156839d02c601a45cc8219032a2abc41c8067176d01a64f08bfc80cf22f41b89491013e3f9a02dc19515460a145744059854e406a026c04d01d60a7c04c84f709e64172026c073009a13dc27c9016809b384c7f7401d809a016c02c801c80b70aac04a806480b301341458095009a023c13e87b10db227f412d404d811e0c7c0b380590556) (q (ReplayFast.packedGroup 6 0x61c26b4019863e0e740b18053028a047c97a8649001e0642009c019028a0244016803b0222010408f819b02c2045401f804b0c925d24318800f0025012e01f8145005a066c02a804100a602440889145007600040318161063e012cb70839b0d4201e425f801f0c9d012e0318161022201fc6e0848d09ad00fe0a28091005a00ec0cd8373022a018c0b08019063e010408882db00a6047c8e1824d0c8a122c01f80bd010a00440908b1a807f069c17282b70c62183410e897c80330c7c0a28091005a00ec088805300aa01048bd839f012652f412a86df003201940cd816100c604541b980ef00be070c7fc402d80aa0514048802d00a602ec01f80670082021404383e10096179c098806f00723d3a043c145012200b402980850092021c6e68001098e047c2b48967243d021e0a280912d2101be7cb80f11e59019e0a28715056a1c4c3418fc30056098403382fb07c9019e36e9380807f00b405d84d9006e0514048867125aa184c96085e30c761c447e18261007e0f849c0816d0d7d00fe0ca9280805b051401683210bea024406b402d807e136c26384d9005a0c7c09d817106e20b241a3801e80bf043404b402d807e00b402084db098e13640a28091051e01bc1668003010e017c8a280670d0600ac00f406781a6019c5fa4087acfe4bea037c3390676007a02fc08700de017c0f28fa6810f443487a81f51f3900fe016804109b613640a280910fb200fc190831f01de06dc1b980c3010a3ccc55380c51f4e3e748a2805f83be01ba01fc1450122017a016c4db09b2051404886710c2619bc2f1863b005a1f6401f805f827a03da01fc321063e21dc0db86bf0e2100e61158121045d00ce04c8c44805b0f7c0a2866f25aa074200dc7150e261a0c01582fa801700cc01681e503e6440c005801a8067002c01690f1040602fc00dc055003500b60058f911f32075c04380be8017002c01680551f56002c016821500aa4452016c3c9020a00fc0648f98801706ec019800b00be00e403684532586022c01692cd12ca06f2045c08b258500e6019803900bf3c2c75d86130da100e6005803921c2028c02a90ea8073049c0058033037600e408d81bb0046047c88485690406131c88c40398fb2002c019848d091602548a28023221207c4101911909b2136c84a9025223a42a488f904500be221c01c4095891a002c0198041012a00b60169108812b4a040258260801700cc0dd8f871f4a36fc309809507ca047c005804b22863cbc25d88a11e7a03947cc40959b7e06ec0368453003e131c0d981491f4100ce01980871f4206047cc408780aa3eaa019c1c5013a021c0688041228a033c3ec84db023e1364263903f0282071428a83e703763bb485180332222025445080390c8a407c3ff910f105e3f92067c1bb019d03460e285152205033e776808a813b0714870408b898e007a03bc63f02aa114c0ed92d5293d01be87e81c51f25018619086a1063d013e02780611f26075c7ce4061840607cc87a404fa20e3e8c0f290fa8087047c0be403fa1ce0414881403b8bea0c8406c40119e9e3d341028f52801f01d404e400d801a048c068400d80ee022c02a86830002048c00687810022010c027806f0a6600ec20091c3019e00ac06f900524f200fc078800e80870034091808b00aa000403080428023013c008806180ee022c02a8932809f0034091808b00aa0004021c0b7011a3f0c26688a104c10046008803b83f60992008c00d0f02048c03b808b00aa000400881130e0a013c8a2803b00de0c04200812f0086033a01dc08d099a00ea021c29d044a4414771853321ba037c268900524f2010c01f8289007a4a44019829b028e0cfc0df8061060602a412740df8ad236440da845b021d013e25d893300773b8c0468fc311423f64071901a80230154771800d0f02185c09180770116000435b86790ad2185c35b867911d2137c25d8010801b048c02a800d0bb21864046806f02be1002007cfd1040a3f82006c0550116048c00780f9022e1c14048808d0fb24dc48d98fc326ea013c006800b0a2640148a28401025e0acc0a380df031a061c6f5803a828f1e841998672801f048c03b8055012202349b891b3009e56cc007800b23861274098930b028d048e384867081a30154091853301a1054659d817c824705440bb40dd8246037409181cf1f0607347c641d18c7606520e7c12303ca085486b415182a206040e7415183a2075c0a890d883a3437c0e890ee839f05dc0f7822321a904760a6811c839712ec0da412d825a072c10a825883973dc410190b0823b047c08e417782ee437486b81df21c905de0bb90ed03a644020bbc1cd040a43da002c177000904f609e8004820b041400241c784ce00120dec241000906d69528004836709c400241b184c600120d7c2a3000906b62ca8004835706c400241a583fa00120d1ced50009068695a8004809f013c002411b8236001200fc01f0009067e0cf8004833b120400241998f060012018c0310009065e1258004832b25040024193a2a200120c7c9250009062e4c38004830b1cd400241838d5e00120bfc69d000905f697e800482f320240024165901600120afc65f000900de01b800482b34c9c0024155a63e00120a7d2cb000905362cd8004828b14ec00241438a720012093c59d0009047e2bc8004822f) (ReplayFast.packedGroup 6 0x182003c12b016648240e1829910ad0006002801b0002002400580110eca2034003831f02ce04e404181b8800f006c0168001001201340f3800b024e0044406819b000e004c1fa91a5003240140e084e9091e1cdc1e0400786ee0c8400388b1004a521a00cc02d03360ddc00d91e3116a48ac11d8035022a0092009c49b02ba4e04333804b0782045400997128023049c1f8889929f2491409988b88013000407c817e800301340168001001203e4022871080130024000804d005a049c015866f2582003430a8611047e582c6e04009803601540084001803600240058019005a006c05b808d000200f430e811f03360ddc02783b3022a133c19085f511420382027c1272b663704a43404d805a006c2ec86d5009e013400c800b011a00f608f83e5045a00f40cd404f803619941f98008809b18fc24d93812502002c033402d805a5b82021c0f900850016093800b000900d6a43818b0642082200dc00b003600b607c80268037024400d81a907ea4b94093802b25ee4c04ab7802d0e4a4014273402d8e0a08fcb70401baade024402796330936068407c81af088646ac0938035000a1d94016804d00364e341d98012809f58cc048806b06fe02241f881b10286094a01ac1432c0500ce3ec81fb212500be0a281cb07b6005e08f84e3002e23ba013c17f00470244008c00b009e01cc0088023004e44341018fa6804f14540c08f9c8047013c0398011011e3e8a008c18302aa008a007c14d0286068a004c00b02b9001e46b802f0c8201440048011004e01ec982839b000e020421a91bf1166515c00082fd001e576a003c051005e235c0048027260a0e6c029801125aa01ec08b80f90e12001c01a8033018e4602019c8d725aa00bc0038033062a34845758d352bea30c2019c0c3006500d6052803480a70354a0c403580e204dc01a85f5051e56ec0844035825a00cc1f880c10bce05aa013c02f11ae014400480110e121b8c07c80070c82126c06d964904ba095c01a805300ce031c30980a5004e5ab43f1817501d9014e02880550021014601788d722b61b746f8800b035d0046017800711ae1904388860f1cda00449a080428023183c004815109360044b248051018e06740ab95ae80a3183c05281ab2b5d012e1909657005d007e00380650096014c0d492d5003e01d41fa815900a201bc03488cc80df0f7c02940698c0a156c1da827c80a3049c3ed800b016d007e025805325aa0f540058065000200d400f80070096014c0d488cd08a6049c7b483b5110601a403782031ebe01440e381e9097e0cf40cd406fa14207dc0fc40699ed2060410881f880a7012c036919d04e6014c03280550119014e961804b00ca18fc0ed404b832a014c96192c90095014e032805503264c3c0ca806502ba1c1c309863b015a19b2025c19300da46749848110800f001c0348df100a6193482491b1009603f40cd404b80b6001e034807b00f2422c326806f000e049c0368035009610e4058404b80d201ec03c908b0c9a01bc6f8845300da10bc03b8503009501e6034806d00f61934037919d00164b94046407781960fbc10885fe80df01dc9a188030c1e4b0a029c06900a64b5402980690c9a01b4961919d0c1e4d04307806f024e01b405882a128b501be97f806880a7001c034807b00da235c84592e52339001e034800700a501a60c9915b0329019e22280dc80cb002c0aa4059823e039c0868058809b4c4c3b2837f0099017e08f8059801602c2029d2c31d72040a025d1450326097c0ca403f97322fec5578e0117f62fd43468b9880774c1403a8942806708fc01940398d9a3592019c0a1006500b6089810d031d00ae8d280b080370984219801b046203ac0ad401b81c603c402c401981f21c4a009c4bd0e320692001c36b043208ec00191690d060e54a3980468023049c24b400b808200fc0a28091005a00640888013009202ec0298055023e00ac005801100361c4c074803b238500460888011295a012c4744011810a004401c8fa680974514a56824d08a646740a984911b8100ae0158145012200b400c81110026012405d804100aa047c341804b0abe159445092c30d061c540488131010a098447a8135007203ca025c05500321a0c38a802b028a02440168111002602ec0208053023e527c098800109aa132c08c80790d7100ae016856700561a0ca4f82e0807f0514048802d003204440098037029e1a0c2648055023e1db4015803e8033004c0a28049008201540168091023e00643078069012225948a192bd007700541304019828a02449a1802d00aa01a2009c055005a0514048806900320c8401d819b06e6045400981450c7e4d0c931813e8077006418f80130082051401d88b312ca4a2201dc055028a00b404880688033015401681450122010400c914500d100660a280130ce2014c02a802d0122010400c814b0bea059c147804b0076066a025c1450ce20154031922d022a0dcc93182c50c763ae4388403b873a46d4055926727d255ccb704019828a004c02980550122010445989650c7e498c33780f70c2a5194b028191131d004e02a802d028a0244020811f022200ec00980d902ce0a3c00c834106860e740cd922d099200fe45084d680330a3c8a293dd2b35004e0a28001028a0244016803b02220c7c009839d0082451402a80190d42))) (q (ReplayFast.packedGroup 5 0x1c5858b7d1aca003c0098037029e185c1b780f51b1602a41ca800b0072030c35d87e91bfe088495d9131119659cc0e4818905da008c6ba40138002000c0068d8b1aca2df40038b0b1b1208f4afa960f18b1003e000832701ce065c6c48ca3227e03341c687e922623ac40b981010ec900360cd80078002000c0248d308007000c0248b5b0002000c02480210002000c0248007003a00040018049001e348425680071a6a1a2c009801504fa0ddca43816122f6081c014800d08e10056000837700921dbc0b080b5015e0aa41d1917b0dd6081c014821900361a1c3388055001a00ec04f4013800601241bb80070ede058400983b3016a005415483a3040e00a4a6f850902510056001800702c200ba009c0030092003c6908d350d160ddc2568007002a00040a184f102c2004c012801700320c6c43f83db29da3f7200ac0491a420b6c2cb8063197600a4b40817b1909003e0018049003e2f32003c0010006012400387c1004d001e0008003009234dcab38c8500421db40248029003633bc09285fd05b5000e0cd80070006002c13b82851759000e0018a951706590c0164003800e066c018800f0006590c02c8d6b0056559c647400380062c4c0cb83528007000457d9567159e0e5410c954f2d0e0b8445f968115b2011c291800301f6005447495d52935003e0cd801f155e007c0188199001e00cc0cb8bfc8067007c5d6400f82f244c40cc801f289a1d9400780e717f900c61428bfa800f066c00380330062042cb21827f18b900c60008030806709fc55f4031803e00fa003c00701ea00c4019912901862bec2568fde8067007c557403181ea09fc019803106be02e2019c001064e317c1c8814f006e185c07a87e922620594758912901861aec6268dff08b2083a018c03701ea371405c8c45020e055426c816e800f2a5459a93bf014e2e0c07a8007005b2dac00f8b248037058400d402b95f635a40858d6b2c1e2daa011c743030a008a012c1610ede0e0c0208115005e08d200ec03104f9006e45e8028802700040bf80130f81003e00780228033010408e4013823e01f2008c00117e9002e0d6819e801303d443b4007895a11740b480c31fbd0006093800101f2017a000c0050336000402d80a50039001605d80568003000405d82a88003049c016800100da114c35696d9257a49f46e080050e2a03e40cd40058daa1c1c960843b02a9000600580430016000400d812700561c1c0ae848b1be200b43828fe7011a0174002800702361d94019880c800f000400d812700561c1c0ae848b1be200b43828fe700ba0134b4183f5101a026c19091a5033615a4953800701fe) (q (ReplayFast.packedGroup 1 0xa1c0008281002100060018001003e0042000c001000635940068b7d000e2c2c0078d8b0026002c65196c10fee1fac2f9800919b5002e000800d0006) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39160 : (runProg 6 (evenMask 217) (s39160,get4 s39160 0) p39160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h64 h72 h76 h80 h84 h103 h104 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z7087 u104 104),(R u1 Z3 1)⟩,⟨(R u24 Z1000 24),Z4520,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1815,Z5420,Z1815,Z1815⟩,⟨(R u49 Z2526 49),Z6114,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),Z3762,(R Z7523 u104 104),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z4727 u60 60) u124 124),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z1972 u104 104),Z5537,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2731,Z6426,Z2731,Z2731⟩⟩,⟨⟨Z455,Z4183,(R Z7797 u104 104),Z455⟩,⟨Z1411,Z5179,Z1411,Z1411⟩,⟨Z2215,Z5693,Z2215,Z2215⟩,⟨(R u24 Z2859 24),Z6640,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z746 u16 16),Z4346,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),Z5309,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5864,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3195,(R Z6840 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R (R Z7151 u64 64) u104 104),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z4576,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,Z5449,Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6164,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3821,(R Z7606 u104 104),Z244⟩,⟨Z1322,(R Z5076 u84 84),Z1322,Z1322⟩,⟨(R u103 Z2029 103),Z5579,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2770,Z6524,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z519 12),Z4215,(R Z7836 u64 64),(R u12 Z519 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5203 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2238,(R (R Z5722 u60 60) u124 124),Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z6714,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4384,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1593 93),(R Z5328 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),Z5978,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3258,Z6864,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R (R Z7271 u64 64) u104 104),(R u65 Z63 65)⟩,⟨(R Z1145 u88 88),Z4615,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1864,Z5476,Z1864,Z1864⟩,⟨(R u113 Z2605 113),Z6270,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3874,(R Z7704 u64 64),(R Z296 u72 72)⟩,⟨Z1352,Z5100,Z1352,Z1352⟩,⟨(R u109 Z2121 109),Z5612,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2786,Z6560,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z567 12),Z4248,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1491 93),Z5230,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),Z5775,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2994 u124 124),Z6748,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z926,Z4420,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5359 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2473,Z6014,Z2473,Z2473⟩,⟨(R Z3312 u124 124),Z6948,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R Z7372 u104 104),(R u1 Z101 1)⟩,⟨Z1194,(R (R Z4699 u60 60) u124 124),Z1194,Z1194⟩,⟨Z1937,Z5508,Z1937,Z1937⟩,⟨(R Z2653 u60 60),Z6380,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u8 Z354 8),Z4134,(R Z7743 u104 104),(R u8 Z354 8)⟩,⟨Z1390,(R (R Z5135 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u106 Z2180 106),(R (R Z5650 u60 60) u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2828,(R Z6600 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z5273,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3047 u124 124),Z6801,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z981,Z4470,Z981,Z981⟩,⟨(R u106 Z1756 106),(R Z5388 u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2510 113),Z6058,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3432,Z7016,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R Z7099 u104 104),(R u1 Z16 1)⟩,⟨Z1004,(R (R Z4542 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1821,(R (R Z5428 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2530 49),Z6128,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3767,(R Z7541 u104 104),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u24 Z1223 24),Z4732,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z1976 u104 104),Z5542,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2743,Z6436,Z2743,Z2743⟩⟩,⟨⟨(R Z484 u42 42),Z4188,(R Z7803 u104 104),(R Z484 u42 42)⟩,⟨(R u12 Z1416 12),Z5185,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2221,(R (R Z5699 u60 60) u124 124),Z2221,Z2221⟩,⟨Z2877,(R Z6652 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4358 u60 60) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1565 29),(R Z5313 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),(R (R Z5869 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3207,(R Z6847 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7177,Z35⟩,⟨(R u24 Z1108 24),Z4584,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1837,Z5455,Z1837,Z1837⟩,⟨(R u49 Z2577 49),Z6194,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3842,Z7618,(R u8 Z262 8)⟩,⟨Z1330,(R Z5082 u84 84),Z1330,Z1330⟩,⟨Z2044,(R (R Z5585 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2774,Z6536,Z2774,Z2774⟩⟩,⟨⟨Z551,Z4220,Z551,Z551⟩,⟨(R u29 Z1472 29),(R Z5207 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2242,Z5741,Z2242,Z2242⟩,⟨Z2953,(R Z6723 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4402,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u24 Z1617 24),(R Z5335 u84 84),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5990,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3263,Z6876,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R Z7312 u104 104),(R u65 Z67 65)⟩,⟨(R u24 Z1153 24),Z4620,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1868,Z5494,Z1868,Z1868⟩,⟨(R u113 Z2615 113),(R Z6292 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3879,(R Z7710 u104 104),Z300⟩,⟨Z1356,Z5106,Z1356,Z1356⟩,⟨(R u106 Z2165 106),Z5619,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2805,(R Z6567 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u12 Z574 12),(R Z4253 u84 84),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1495 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z5782,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3015,(R Z6763 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R Z932 u84 84),Z4427,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1712,(R Z5367 u84 84),Z1712,Z1712⟩,⟨(R Z2482 u104 104),Z6022,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3318,Z6987,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R Z7394 u64 64),(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),(R (R Z4710 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1946,Z5516,Z1946,Z1946⟩,⟨(R Z2675 u124 124),Z6392,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 Z360 8),Z4147,(R Z7753 u64 64),(R u8 Z360 8)⟩,⟨Z1395,Z5144,Z1395,Z1395⟩,⟨(R u106 Z2185 106),Z5654,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u103 Z2832 103),(R Z6608 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z671,(R Z4310 u84 84),Z671,Z671⟩,⟨(R u93 Z1527 93),Z5281,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6811,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z986 u84 84),Z4479,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1787 u39 39),(R Z5406 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2514 113),Z6066,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3451,Z7054,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,Z7126,(R u65 Z22 65)⟩,⟨(R u24 Z1008 24),Z4548,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1825,Z5438,Z1825,Z1825⟩,⟨(R u113 Z2550 113),Z6136,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3794,(R (R Z7545 u64 64) u104 104),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1286 93),Z5061,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2021 103),Z5557,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2754,Z6496,Z2754,Z2754⟩⟩,⟨⟨Z502,Z4195,(R Z7809 u104 104),Z502⟩,⟨(R u12 Z1425 12),(R (R Z5190 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2225,Z5703,Z2225,Z2225⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6672 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z776,Z4366,Z776,Z776⟩,⟨(R u29 Z1569 29),(R Z5318 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),Z5954,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),Z6851,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z7207 u104 104),(R u1 Z39 1)⟩,⟨Z1128,Z4602,Z1128,Z1128⟩,⟨Z1847,(R (R Z5461 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z6210,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z282,Z3850,Z7690,Z282⟩,⟨Z1341,(R Z5086 u84 84),Z1341,Z1341⟩,⟨(R u8 Z2048 8),(R (R Z5595 u60 60) u124 124),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2778,Z6542,Z2778,Z2778⟩⟩,⟨⟨Z557,Z4238,Z557,Z557⟩,⟨(R u29 Z1483 29),Z5217,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2260 12),(R (R Z5747 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z2972 u42 42) u60 60),Z6729,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4410 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1644 80),(R Z5339 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2456 u64 64),(R Z5998 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3298,Z6890,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,Z7344,(R u65 Z71 65)⟩,⟨(R u24 Z1158 24),(R (R Z4682 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1894 u39 39),Z5499,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2628,Z6362,Z2628,Z2628⟩⟩,⟨⟨Z340,Z3883,(R Z7722 u64 64),Z340⟩,⟨Z1360,Z5113,Z1360,Z1360⟩,⟨(R u106 Z2172 106),Z5623,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2817,Z6574,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z581 12),(R Z4276 u84 84),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1499 93),Z5253,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3037,Z6772,Z3037,Z3037⟩⟩,⟨⟨Z941,Z4446,Z941,Z941⟩,⟨(R Z1736 u42 42),(R Z5376 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2496 49),Z6030,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3333,Z6994,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3738,Z7494,(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4715,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1950,Z5523,Z1950,Z1950⟩,⟨(R (R Z2679 u84 84) u124 124),Z6406,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4155,(R Z7771 u104 104),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1402,(R (R Z5154 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2189,Z5661,Z2189,Z2189⟩,⟨Z2841,(R Z6616 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z695 u16 16),Z4319,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),Z5299,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z5855,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6829,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z992,(R (R Z4503 u60 60) u124 124),Z992,Z992⟩,⟨(R u103 Z1796 103),(R Z5410 u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2518 113),Z6078,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3456,(R Z7060 u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z7143,(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z4556,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z5442,Z1829,Z1829⟩,⟨(R u113 Z2554 113),Z6148,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R Z7580 u104 104),(R u65 Z226 65)⟩,⟨(R u93 Z1299 93),Z5072,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5575,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2763,Z6508,Z2763,Z2763⟩⟩,⟨⟨(R Z506 u76 76),Z4203,Z7818,(R Z506 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5194 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2234,Z5708,Z2234,Z2234⟩,⟨(R u113 Z2921 113),(R Z6706 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z819 80),Z4374,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2398 45),Z5962,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,(R Z6858 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z7250,(R u1 Z43 1)⟩,⟨Z1140,Z4608,Z1140,Z1140⟩,⟨Z1854,Z5468,Z1854,Z1854⟩,⟨(R u49 Z2591 49),Z6254,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,Z3861,(R Z7697 u104 104),Z292⟩,⟨Z1346,Z5090,Z1346,Z1346⟩,⟨(R Z2107 u42 42),Z5604,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2782,Z6550,Z2782,Z2782⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4243 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1487 93),Z5221,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2273,Z5752,Z2273,Z2273⟩,⟨(R u106 Z2989 106),(R Z6740 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z883,Z4415,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5350 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6006,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3305,(R Z6900 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3679,(R Z7352 u64 64),(R u1 Z90 1)⟩,⟨Z1187,Z4688,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5503 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2649 u60 60),(R Z6370 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z4123,Z7735,(R u103 Z344 103)⟩,⟨Z1381,(R (R Z5124 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u106 Z2176 106),Z5646,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u103 Z2821 103),Z6584,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4292 u84 84),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1503 29),Z5264,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),Z5803,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,Z6795,Z3043,Z3043⟩⟩,⟨⟨Z960,(R (R Z4459 u60 60) u124 124),Z960,Z960⟩,⟨Z1751,(R Z5380 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z6046,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,(R Z7009 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7514 u104 104),(R u65 Z129 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z4722 u60 60) u124 124),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1967,(R (R Z5529 u60 60) u124 124),Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z6414,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4176,Z7777,(R u65 Z440 65)⟩,⟨Z1407,Z5161,Z1407,Z1407⟩,⟨Z2209,Z5674,Z2209,Z2209⟩,⟨(R u24 Z2847 24),(R (R Z6628 u64 64) u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u80 Z712 80),Z4328,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1535 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5859,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3180 u64 64),Z6833,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u24 Z996 24),Z4511,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1800,(R Z5414 u84 84),Z1800,Z1800⟩,⟨Z2522,Z6086,Z2522,Z2522⟩,⟨Z3463,Z7082,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,Z7088,(R u1 Z6 1)⟩,⟨(R u24 Z1001 24),Z4531,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1818,Z5425,Z1818,Z1818⟩,⟨(R u49 Z2527 49),Z6116,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),Z3763,(R Z7531 u104 104),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u24 Z1219 24),(R (R Z4728 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z1973 u104 104),Z5538,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2734,Z6428,Z2734,Z2734⟩⟩,⟨⟨Z459,Z4184,(R Z7798 u104 104),Z459⟩,⟨Z1412,(R (R Z5180 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2217,Z5694,Z2217,Z2217⟩,⟨Z2867,Z6644,Z2867,Z2867⟩⟩,⟨⟨(R Z747 u16 16),Z4354,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z5866 u60 60) u124 124),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3199,Z6841,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7156,(R u65 Z31 65)⟩,⟨Z1091,(R (R Z4579 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1834,(R (R Z5451 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2574,(R Z6168 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z247,Z3823,(R Z7607 u104 104),Z247⟩,⟨Z1323,(R Z5077 u84 84),Z1323,Z1323⟩,⟨Z2041,(R (R Z5581 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2771,Z6528,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z522 12),Z4216,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),(R Z5204 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2239,Z5723,Z2239,Z2239⟩,⟨(R u113 Z2939 113),Z6715,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4386,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),(R Z5330 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5980,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3259,(R Z6868 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R Z7277 u64 64),(R u65 Z64 65)⟩,⟨Z1146,Z4616,Z1146,Z1146⟩,⟨(R Z1865 u104 104),Z5477,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2612 113),Z6286,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3875,(R Z7705 u104 104),(R Z297 u72 72)⟩,⟨Z1353,Z5101,Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z5613,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z6564,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z568 12),Z4250,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1492 93),Z5231,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,Z6753,Z2999,Z2999⟩⟩,⟨⟨Z927,Z4422,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2474 80),Z6016,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3313 u124 124),(R Z6951 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R Z7375 u104 104),(R u1 Z102 1)⟩,⟨(R Z1195 u88 88),(R (R Z4700 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1940,Z5510,Z1940,Z1940⟩,⟨(R Z2654 u60 60),Z6382,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4135,(R (R Z7747 u64 64) u104 104),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1391,Z5136,Z1391,Z1391⟩,⟨(R u106 Z2182 106),(R (R Z5651 u60 60) u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u103 Z2829 103),(R Z6602 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4303 u60 60) u84 84) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),Z5809,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3048 u124 124),(R Z6805 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z983 u84 84),Z4471,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u106 Z1758 106),(R Z5389 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2511 113),Z6060,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3433,(R Z7021 u64 64),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R Z7106 u64 64),(R u65 Z19 65)⟩,⟨Z1005,(R (R Z4543 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1822,Z5430,Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z6130,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3769,(R Z7542 u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨Z1254,(R Z5057 u84 84),Z1254,Z1254⟩,⟨(R u103 Z2015 103),Z5546,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2748,Z6440,Z2748,Z2748⟩⟩,⟨⟨Z491,(R Z4191 u84 84),(R Z7804 u104 104),Z491⟩,⟨(R u12 Z1419 12),(R (R Z5187 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2222,Z5700,Z2222,Z2222⟩,⟨(R Z2887 u104 104),Z6656,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4359 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1566 29),(R Z5314 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2365 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3208,(R Z6848 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R Z7180 u104 104),(R u1 Z36 1)⟩,⟨(R u24 Z1111 24),Z4587,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1838,Z5458,Z1838,Z1838⟩,⟨(R u49 Z2578 49),Z6196,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3843,(R Z7622 u64 64),(R u8 Z263 8)⟩,⟨Z1335,(R Z5083 u84 84),Z1335,Z1335⟩,⟨(R u8 Z2045 8),Z5587,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2775,(R Z6538 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z554,Z4231,Z554,Z554⟩,⟨(R u29 Z1473 29),Z5208,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,Z5742,Z2247,Z2247⟩,⟨Z2964,Z6724,Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4406,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5336 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5992,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3292,(R Z6877 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R Z7319 u64 64),(R u65 Z68 65)⟩,⟨(R u24 Z1154 24),Z4678,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1869 u104 104),Z5495,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2616 113),Z6350,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3880,(R (R Z7711 u64 64) u104 104),(R u8 Z302 8)⟩,⟨Z1357,Z5109,Z1357,Z1357⟩,⟨(R u106 Z2166 106),Z5620,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2810 u39 39),(R Z6568 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4254 u84 84),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1496 93),Z5245,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3016,Z6768,Z3016,Z3016⟩⟩,⟨⟨(R Z933 u84 84),Z4431,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1733 u42 42),(R Z5368 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2490 49),Z6024,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,Z6990,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R Z7397 u64 64),(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),(R (R Z4711 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1947,(R (R Z5518 u60 60) u124 124),Z1947,Z1947⟩,⟨(R (R Z2676 u84 84) u124 124),Z6396,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4148,(R Z7762 u64 64),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1396,(R (R Z5145 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u106 Z2186 106),Z5658,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u103 Z2833 103),(R Z6610 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4312 u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,(R (R Z5815 u60 60) u124 124),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6812,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z988,Z4494,Z988,Z988⟩,⟨(R Z1788 u39 39),(R Z5407 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2515 113),(R Z6070 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,Z7055,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R Z7127 u64 64),(R u65 Z23 65)⟩,⟨Z1009,Z4551,Z1009,Z1009⟩,⟨Z1826,Z5439,Z1826,Z1826⟩,⟨(R u113 Z2551 113),(R Z6138 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3799,Z7546,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1287 93),Z5064,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2022 103),Z5572,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2756,Z6500,Z2756,Z2756⟩⟩,⟨⟨(R u106 Z503 106),Z4196,(R Z7810 u104 104),(R u106 Z503 106)⟩,⟨(R u12 Z1427 12),(R (R Z5191 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2229,(R (R Z5705 u60 60) u124 124),Z2229,Z2229⟩,⟨(R (R Z2891 u88 88) u104 104),Z6680,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z806 80),Z4367,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1580 93),(R Z5321 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z5956,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3233 u64 64),(R Z6855 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R Z7240 u104 104),(R u1 Z40 1)⟩,⟨Z1131,Z4604,Z1131,Z1131⟩,⟨Z1848,Z5462,Z1848,Z1848⟩,⟨(R u49 Z2588 49),Z6216,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z283,Z3853,Z7691,Z283⟩,⟨Z1342,(R Z5087 u84 84),Z1342,Z1342⟩,⟨(R u8 Z2049 8),Z5596,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2779,Z6544,Z2779,Z2779⟩⟩,⟨⟨Z558,Z4239,Z558,Z558⟩,⟨(R u93 Z1484 93),Z5218,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2263 u42 42) u60 60),Z5748,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u106 Z2978 106),(R Z6730 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4411 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,(R Z5342 u84 84),Z1645,Z1645⟩,⟨(R Z2457 u16 16),(R Z6000 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3299,Z6892,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z87,Z3672,(R Z7345 u104 104),Z87⟩,⟨Z1160,(R (R Z4683 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5500 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2640,Z6364,Z2640,Z2640⟩⟩,⟨⟨(R u103 Z341 103),Z3885,(R Z7729 u64 64),(R u103 Z341 103)⟩,⟨Z1368,Z5114,Z1368,Z1368⟩,⟨(R u106 Z2173 106),(R (R Z5640 u60 60) u124 124),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2818,Z6576,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z585 12),(R Z4277 u84 84),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1500,(R (R Z5255 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2316 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3038,Z6773,Z3038,Z3038⟩⟩,⟨⟨Z957,Z4447,Z957,Z957⟩,⟨(R Z1737 u42 42),(R Z5377 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2497 49),Z6031,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3337,(R Z7000 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7495,(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4716,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1956,Z5526,Z1956,Z1956⟩,⟨(R (R Z2680 u84 84) u124 124),Z6408,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4156,(R Z7774 u104 104),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1403,Z5156,Z1403,Z1403⟩,⟨Z2197,Z5666,Z2197,Z2197⟩,⟨Z2843,(R Z6620 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z708 80),Z4322,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z5856,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6830,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z993,Z4506,Z993,Z993⟩,⟨(R u103 Z1797 103),(R Z5411 u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2519 113),Z6080,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3458,Z7061,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R Z7145 u104 104),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4567,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5443,Z1830,Z1830⟩,⟨(R u113 Z2555 113),Z6150,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,Z7582,(R u65 Z227 65)⟩,⟨Z1304,(R Z5073 u84 84),Z1304,Z1304⟩,⟨(R (R u103 Z2026 103) u104 104),Z5576,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2764,Z6510,Z2764,Z2764⟩⟩,⟨⟨Z512,Z4206,(R Z7822 u64 64),Z512⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5197 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2235,(R (R Z5714 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u113 Z2927 113),(R Z6708 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4378,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5325 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z5966,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3242,(R Z6859 u104 104),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z7258,(R u1 Z44 1)⟩,⟨(R Z1142 u88 88),(R (R Z4611 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1858,Z5469,Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6256,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,Z3866,Z7698,Z293⟩,⟨Z1347,Z5093,Z1347,Z1347⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5605 u60 60) u124 124),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2783,Z6552,Z2783,Z2783⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4244 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1488 93),Z5224,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u106 Z2279 106),Z5757,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2990,Z6741,Z2990,Z2990⟩⟩,⟨⟨Z906,Z4416,Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5353 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6008,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3306,(R Z6909 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R Z7361 u64 64),(R u1 Z91 1)⟩,⟨Z1190,Z4691,Z1190,Z1190⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5505,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2650 u60 60),(R Z6372 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4124,(R Z7740 u64 64),(R u103 Z345 103)⟩,⟨Z1383,Z5125,Z1383,Z1383⟩,⟨(R u106 Z2177 106),(R (R Z5647 u60 60) u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2822,Z6588,Z2822,Z2822⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4296 u84 84),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2320 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,(R Z6798 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z962,(R (R Z4460 u60 60) u124 124),Z962,Z962⟩,⟨(R u106 Z1752 106),(R Z5381 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2507 113),Z6048,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3393,(R Z7010 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,Z7516,(R u65 Z130 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z4723 u60 60) u124 124),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1968,Z5530,Z1968,Z1968⟩,⟨(R u113 Z2714 113),Z6416,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4178 u60 60) u124 124),(R Z7781 u64 64),(R u65 Z441 65)⟩,⟨Z1408,(R (R Z5162 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2211,Z5676,Z2211,Z2211⟩,⟨Z2852,Z6630,Z2852,Z2852⟩⟩,⟨⟨Z722,Z4332,Z722,Z722⟩,⟨(R u93 Z1536 93),Z5305,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),Z6837,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z997,Z4515,Z997,Z997⟩,⟨(R u103 Z1808 103),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2523 49),Z6088,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,Z7084,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3496,Z7089,(R u1 Z7 1)⟩,⟨(R u24 Z1002 24),Z4538,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1819,Z5426,Z1819,Z1819⟩,⟨(R u49 Z2528 49),Z6118,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3764,(R Z7539 u104 104),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4730,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R Z1974 u104 104),(R (R Z5539 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2736,Z6432,Z2736,Z2736⟩⟩,⟨⟨(R u12 Z460 12),Z4186,(R Z7801 u104 104),(R u12 Z460 12)⟩,⟨Z1413,Z5182,Z1413,Z1413⟩,⟨Z2219,(R (R Z5695 u60 60) u124 124),Z2219,Z2219⟩,⟨Z2868,Z6648,Z2868,Z2868⟩⟩,⟨⟨(R Z748 u16 16),Z4355,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z5867 u60 60) u124 124),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3205,Z6842,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,Z7158,(R u65 Z32 65)⟩,⟨Z1095,(R (R Z4580 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1835,Z5452,Z1835,Z1835⟩,⟨Z2575,Z6180,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z249 8),Z3825,(R (R Z7611 u64 64) u104 104),(R u8 Z249 8)⟩,⟨Z1327,(R Z5078 u84 84),Z1327,Z1327⟩,⟨Z2042,Z5583,Z2042,Z2042⟩,⟨Z2772,(R Z6532 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z531,Z4218,Z531,Z531⟩,⟨(R u29 Z1469 29),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2240,Z5739,Z2240,Z2240⟩,⟨Z2942,Z6718,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4388,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1595 93),(R Z5331 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2420 109),Z5986,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3260,Z6869,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,Z7278,(R u65 Z65 65)⟩,⟨(R Z1147 u88 88),Z4618,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1866 u104 104),(R (R Z5478 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2613 113),Z6288,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z298,Z3877,(R Z7706 u104 104),Z298⟩,⟨Z1354,Z5102,Z1354,Z1354⟩,⟨(R u109 Z2128 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2796,(R Z6565 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z569 12),Z4251,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1493 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),Z5777,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3011,(R Z6756 u104 104),Z3011,Z3011⟩⟩,⟨⟨Z928,Z4423,Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5361 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2477 80),Z6018,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3315 u124 124),Z6982,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3721,(R (R Z7376 u64 64) u104 104),(R u1 Z103 1)⟩,⟨(R Z1196 u88 88),Z4702,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1943,Z5512,Z1943,Z1943⟩,⟨Z2660,Z6384,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z357 8),Z4136,Z7748,(R u8 Z357 8)⟩,⟨Z1393,Z5139,Z1393,Z1393⟩,⟨(R u106 Z2183 106),Z5652,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u103 Z2830 103),(R Z6604 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z5276,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3049 u124 124),Z6807,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z984 u84 84),Z4477,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1761,(R Z5404 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2512 113),Z6062,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,Z7029,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R Z7120 u104 104),(R u65 Z20 65)⟩,⟨(R u24 Z1006 24),(R (R Z4544 u60 60) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1823,Z5432,Z1823,Z1823⟩,⟨(R u49 Z2532 49),Z6132,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3771,(R Z7543 u104 104),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1255 29),Z5058,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),(R (R Z5548 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2749,(R Z6448 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u106 Z492 106),(R Z4192 u84 84),(R (R Z7807 u64 64) u104 104),(R u106 Z492 106)⟩,⟨(R u12 Z1421 12),Z5188,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2223,Z5701,Z2223,Z2223⟩,⟨(R Z2888 u88 88),Z6660,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4360 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1567 29),(R Z5315 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z5871,Z2382,Z2382⟩,⟨Z3209,Z6849,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,Z7181,(R u1 Z37 1)⟩,⟨Z1114,Z4588,Z1114,Z1114⟩,⟨Z1840,Z5459,Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R Z6202 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z3847,Z7688,Z267⟩,⟨Z1336,(R Z5084 u84 84),Z1336,Z1336⟩,⟨(R u8 Z2046 8),Z5589,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2776,(R Z6540 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z555,Z4232,Z555,Z555⟩,⟨(R u29 Z1475 29),Z5211,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2249 12),(R (R Z5744 u60 60) u124 124),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z2969 u42 42) u60 60),Z6725,(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4407,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1638 80),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2424 109),Z5994,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3293,Z6885,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R Z7331 u64 64),(R u65 Z69 65)⟩,⟨(R u24 Z1155 24),Z4679,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1870 u104 104),(R (R Z5496 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2617 113),Z6352,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3881,Z7716,(R u8 Z308 8)⟩,⟨Z1358,Z5111,Z1358,Z1358⟩,⟨(R u106 Z2170 106),Z5621,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2815,(R Z6570 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u12 Z579 12),(R Z4256 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1497 93),Z5248,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z5784,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3018,Z6769,Z3018,Z3018⟩⟩,⟨⟨Z934,Z4434,Z934,Z934⟩,⟨(R Z1734 u42 42),(R (R (R Z5370 u60 60) u84 84) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2492 49),(R Z6026 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3328,(R Z6991 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7490,(R u65 Z117 65)⟩,⟨Z1200,(R (R Z4712 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1948,Z5519,Z1948,Z1948⟩,⟨(R Z2677 u84 84),(R Z6398 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4151,(R Z7769 u104 104),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1400,Z5147,Z1400,Z1400⟩,⟨(R u106 Z2187 106),Z5659,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2835,(R Z6612 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R Z693 u16 16),Z4314,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),Z5283,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),Z5853,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6813,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u24 Z990 24),Z4498,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1789,(R Z5408 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2516 113),(R Z6072 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3454,Z7057,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R Z7137 u104 104),(R u65 Z24 65)⟩,⟨Z1042,Z4552,Z1042,Z1042⟩,⟨Z1827,(R (R Z5440 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2552 113),(R Z6140 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z194,Z3800,Z7552,Z194⟩,⟨(R u93 Z1292 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2023 103),Z5573,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2757,(R Z6502 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u106 Z504 106),Z4198,(R (R Z7811 u64 64) u104 104),(R u106 Z504 106)⟩,⟨(R u12 Z1430 12),Z5192,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2230,(R (R Z5706 u60 60) u124 124),Z2230,Z2230⟩,⟨(R (R Z2892 u88 88) u104 104),Z6696,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z807 80),Z4368,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1581 93),(R Z5322 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),Z5958,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3234 u64 64),(R Z6856 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7241,(R u1 Z41 1)⟩,⟨Z1138,Z4605,Z1138,Z1138⟩,⟨Z1852,Z5464,Z1852,Z1852⟩,⟨(R u49 Z2589 49),Z6224,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z290,Z3854,Z7692,Z290⟩,⟨Z1343,Z5088,Z1343,Z1343⟩,⟨(R u8 Z2050 8),Z5599,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2780,Z6546,Z2780,Z2780⟩⟩,⟨⟨(R Z559 u76 76),Z4240,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2269 106),(R (R Z5750 u60 60) u124 124),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2979,Z6732,Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4412 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1651 80),(R Z5348 u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6002,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3300,(R Z6893 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z7346,Z88⟩,⟨Z1167,(R (R Z4684 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z5501,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2644,Z6366,Z2644,Z2644⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z3963 u60 60) u124 124),(R Z7733 u104 104),(R u103 Z342 103)⟩,⟨Z1369,Z5118,Z1369,Z1369⟩,⟨(R u106 Z2174 106),(R (R Z5644 u60 60) u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u103 Z2819 103),Z6578,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4278 u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1501 29),Z5259,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z5788,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3041,(R Z6778 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z958,Z4452,Z958,Z958⟩,⟨(R u106 Z1749 106),(R Z5378 u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2502 49),Z6034,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3339,(R Z7001 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,Z7496,(R u65 Z127 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4719,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1957,Z5527,Z1957,Z1957⟩,⟨(R u49 Z2682 49),Z6410,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4167,(R (R Z7775 u64 64) u104 104),(R (R u8 Z375 8) u16 16)⟩,⟨Z1404,Z5159,Z1404,Z1404⟩,⟨Z2198,Z5667,Z2198,Z2198⟩,⟨(R u24 Z2844 24),(R Z6624 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u80 Z709 80),Z4326,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1533 93),Z5301,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),(R (R Z5857 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,(R Z6831 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u24 Z994 24),Z4507,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z1798 103),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2520 113),Z6082,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3460,Z7066,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R Z7146 u104 104),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z4568,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z5444,Z1831,Z1831⟩,⟨(R u113 Z2556 113),Z6154,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R Z7587 u64 64),(R u65 Z232 65)⟩,⟨Z1307,(R Z5074 u84 84),Z1307,Z1307⟩,⟨(R (R u103 Z2027 103) u104 104),Z5577,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2768,Z6512,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z513 12),Z4211,Z7833,(R u12 Z513 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5198 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2236,Z5719,Z2236,Z2236⟩,⟨(R u113 Z2928 113),(R Z6712 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4379,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),(R Z5326 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5974,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3243,(R (R Z6862 u64 64) u104 104),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R Z7265 u104 104),(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),(R (R Z4612 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1859,(R (R Z5470 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R Z6262 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3868,Z7699,(R Z294 u72 72)⟩,⟨Z1348,Z5098,Z1348,Z1348⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5606,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2784,Z6554,Z2784,Z2784⟩⟩,⟨⟨(R Z563 u76 76),Z4246,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),Z5226,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5758 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u106 Z2991 106),Z6743,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z907,Z4418,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5354 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2468 80),Z6010,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3310,Z6921,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,(R Z7362 u104 104),(R u1 Z92 1)⟩,⟨Z1191,Z4692,Z1191,Z1191⟩,⟨Z1924,(R (R Z5506 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2651,Z6376,Z2651,Z2651⟩⟩,⟨⟨(R u103 Z346 103),Z4130,(R Z7741 u104 104),(R u103 Z346 103)⟩,⟨Z1388,Z5126,Z1388,Z1388⟩,⟨(R u106 Z2178 106),Z5648,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u103 Z2823 103),Z6596,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4297 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5266,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),Z5805,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3045,Z6799,Z3045,Z3045⟩⟩,⟨⟨Z979,Z4463,Z979,Z979⟩,⟨(R u106 Z1753 106),(R Z5386 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2508 113),Z6050,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,(R Z7011 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3760,Z7517,Z139⟩,⟨(R u24 Z1216 24),(R (R Z4724 u60 60) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1969,Z5531,Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R Z6418 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4179 u60 60) u124 124),(R Z7786 u64 64),(R u65 Z446 65)⟩,⟨Z1409,Z5163,Z1409,Z1409⟩,⟨Z2212,(R (R Z5677 u60 60) u124 124),Z2212,Z2212⟩,⟨(R u24 Z2853 24),Z6632,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z724,Z4334,Z724,Z724⟩,⟨Z1553,(R (R Z5307 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2358 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3182 u64 64),(R Z6838 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z998,Z4516,Z998,Z998⟩,⟨(R u103 Z1809 103),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2524 49),Z6096,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,Z7085,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R Z7094 u64 64),(R u1 Z11 1)⟩,⟨Z1003,Z4539,Z1003,Z1003⟩,⟨Z1820,Z5427,Z1820,Z1820⟩,⟨(R u49 Z2529 49),Z6120,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3765,(R Z7540 u104 104),(R u12 Z161 12)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4731,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1975,Z5541,Z1975,Z1975⟩,⟨Z2742,Z6434,Z2742,Z2742⟩⟩,⟨⟨(R u12 Z471 12),Z4187,(R (R Z7802 u64 64) u104 104),(R u12 Z471 12)⟩,⟨Z1415,(R (R Z5184 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2220,Z5697,Z2220,Z2220⟩,⟨Z2871,(R Z6651 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u80 Z755 80),Z4356,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1564 29),Z5312,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z5868,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3206,Z6843,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z7165,(R u65 Z34 65)⟩,⟨(R u24 Z1107 24),Z4583,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1836,Z5453,Z1836,Z1836⟩,⟨(R u49 Z2576 49),Z6192,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3830,Z7612,(R u8 Z261 8)⟩,⟨Z1328,(R Z5079 u84 84),Z1328,Z1328⟩,⟨(R u8 Z2043 8),(R (R Z5584 u60 60) u124 124),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2773,Z6534,Z2773,Z2773⟩⟩,⟨⟨Z550,Z4219,Z550,Z550⟩,⟨(R u29 Z1471 29),(R Z5206 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2241,(R (R Z5740 u60 60) u124 124),Z2241,Z2241⟩,⟨Z2946,Z6720,Z2946,Z2946⟩⟩,⟨⟨Z830,Z4399,Z830,Z830⟩,⟨Z1606,(R Z5334 u84 84),Z1606,Z1606⟩,⟨(R u109 Z2421 109),Z5988,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3261,(R Z6873 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3653,(R Z7289 u64 64),(R u65 Z66 65)⟩,⟨Z1148,Z4619,Z1148,Z1148⟩,⟨(R Z1867 u104 104),Z5479,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2614 113),(R Z6290 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3878,(R Z7707 u104 104),(R Z299 u72 72)⟩,⟨Z1355,Z5103,Z1355,Z1355⟩,⟨(R u106 Z2164 106),Z5615,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2802,(R Z6566 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z573 12),Z4252,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1494 93),Z5238,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2303 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3012,Z6757,Z3012,Z3012⟩⟩,⟨⟨(R Z930 u84 84),Z4426,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5362 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2480 80),Z6020,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3316 u124 124),(R Z6984 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R Z7382 u64 64),(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),Z4706,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1945,Z5515,Z1945,Z1945⟩,⟨Z2666,Z6388,Z2666,Z2666⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4146,Z7749,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨(R u106 Z2184 106),Z5653,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2831,(R Z6606 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4308 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z5279,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2326 109),Z5812,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3050 u124 124),(R Z6810 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z985 u84 84),Z4478,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1765,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6064,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3439,(R Z7030 u64 64),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,Z7121,(R u65 Z21 65)⟩,⟨(R u24 Z1007 24),Z4547,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1824,Z5434,Z1824,Z1824⟩,⟨(R u113 Z2549 113),Z6134,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3793,(R Z7544 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1281 93),Z5059,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2019 103),(R (R Z5556 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2750,Z6494,Z2750,Z2750⟩⟩,⟨⟨(R u106 Z495 106),Z4194,(R Z7808 u104 104),(R u106 Z495 106)⟩,⟨Z1424,Z5189,Z1424,Z1424⟩,⟨Z2224,(R (R Z5702 u60 60) u124 124),Z2224,Z2224⟩,⟨(R (R Z2889 u88 88) u104 104),Z6668,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z759 80),Z4364,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1568 29),(R Z5317 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,Z6850,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R Z7187 u64 64),(R u1 Z38 1)⟩,⟨Z1127,Z4599,Z1127,Z1127⟩,⟨Z1846,Z5460,Z1846,Z1846⟩,⟨(R u49 Z2586 49),(R Z6204 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z281,Z3848,(R Z7689 u104 104),Z281⟩,⟨Z1337,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1337,Z1337⟩,⟨Z2047,Z5594,Z2047,Z2047⟩,⟨Z2777,Z6541,Z2777,Z2777⟩⟩,⟨⟨Z556,Z4234,Z556,Z556⟩,⟨(R u29 Z1476 29),Z5213,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2251 12),Z5746,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z2970 u42 42) u60 60),Z6726,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4408,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1642 80),(R Z5338 u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2435,Z5996,Z2435,Z2435⟩,⟨Z3294,Z6887,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,Z7343,(R u65 Z70 65)⟩,⟨(R u24 Z1156 24),Z4680,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1871,Z5498,Z1871,Z1871⟩,⟨Z2626,Z6360,Z2626,Z2626⟩⟩,⟨⟨(R Z326 u39 39),Z3882,(R Z7717 u64 64),(R Z326 u39 39)⟩,⟨Z1359,(R (R Z5112 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u106 Z2171 106),(R (R Z5622 u60 60) u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u103 Z2816 103),(R Z6572 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4270 u84 84),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1498 93),Z5249,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),Z5785,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3023 u60 60),(R Z6771 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z936,Z4435,Z936,Z936⟩,⟨Z1735,(R Z5373 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2493 49),(R Z6028 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3331,(R Z6993 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z7493 u104 104),(R u65 Z118 65)⟩,⟨(R u24 Z1203 24),Z4714,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1949,Z5521,Z1949,Z1949⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6400 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z366 8),Z4152,(R Z7770 u104 104),(R u8 Z366 8)⟩,⟨Z1401,Z5153,Z1401,Z1401⟩,⟨(R u106 Z2188 106),(R (R Z5660 u60 60) u124 124),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2840,(R Z6614 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z694 u16 16),Z4316,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1530 93),Z5298,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6817 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z991,(R (R Z4502 u60 60) u124 124),Z991,Z991⟩,⟨(R Z1791 u39 39),(R (R (R Z5409 u60 60) u84 84) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2517 113),Z6074,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3455,Z7059,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7138,(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z4555,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5441,Z1828,Z1828⟩,⟨(R u113 Z2553 113),Z6146,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R Z7556 u64 64),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),Z5071,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5574 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2762,(R Z6504 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u106 Z505 106),Z4200,(R (R Z7814 u64 64) u104 104),(R u106 Z505 106)⟩,⟨Z1440,(R Z5193 u84 84),Z1440,Z1440⟩,⟨Z2231,Z5707,Z2231,Z2231⟩,⟨(R u49 Z2895 49),Z6704,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z813 80),Z4370,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1582 93),(R Z5323 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),Z5960,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3235 u64 64),(R Z6857 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R Z7247 u64 64),(R u1 Z42 1)⟩,⟨Z1139,Z4607,Z1139,Z1139⟩,⟨Z1853,Z5467,Z1853,Z1853⟩,⟨(R u49 Z2590 49),Z6240,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z291,Z3857,(R Z7696 u64 64),Z291⟩,⟨Z1345,Z5089,Z1345,Z1345⟩,⟨Z2083,Z5603,Z2083,Z2083⟩,⟨Z2781,Z6548,Z2781,Z2781⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4242 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1486 93),Z5220,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2270 106),(R (R Z5751 u60 60) u124 124),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z2982 106),Z6737,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4414,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u88 88),(R (R (R Z5349 u60 60) u84 84) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6004,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3304,Z6894,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,Z7351,(R u1 Z89 1)⟩,⟨Z1186,Z4687,Z1186,Z1186⟩,⟨(R u109 Z1906 109),Z5502,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2647,Z6368,Z2647,Z2647⟩⟩,⟨⟨Z343,Z4122,Z7734,Z343⟩,⟨Z1380,Z5123,Z1380,Z1380⟩,⟨(R u106 Z2175 106),Z5645,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2820,Z6580,Z2820,Z2820⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4280 u84 84),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1502 29),Z5263,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z5802,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3042,Z6793,Z3042,Z3042⟩⟩,⟨⟨Z959,(R (R Z4458 u60 60) u124 124),Z959,Z959⟩,⟨Z1750,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1750,Z1750⟩,⟨(R u49 Z2505 49),Z6036,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3341,Z7002,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7500 u64 64),(R u65 Z128 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4720,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1960,Z5528,Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z6412,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4174,Z7776,(R u65 Z434 65)⟩,⟨Z1406,Z5160,Z1406,Z1406⟩,⟨Z2199,(R (R Z5669 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2846,(R (R Z6626 u64 64) u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u80 Z711 80),Z4327,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1534 93),Z5302,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),Z5858,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3179 u64 64),Z6832,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u24 Z995 24),Z4510,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1799,(R Z5413 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2521 113),Z6084,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,(R Z7067 u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3593,(R Z7147 u104 104),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4575,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z5445,Z1832,Z1832⟩,⟨(R u113 Z2557 113),Z6156,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3820,(R Z7597 u104 104),(R u65 Z233 65)⟩,⟨Z1321,(R Z5075 u84 84),Z1321,Z1321⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5578 u60 60) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2769,Z6520,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z518 12),Z4212,Z7834,(R u12 Z518 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5199 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2237,Z5721,Z2237,Z2237⟩,⟨(R u113 Z2933 113),Z6713,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4380,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1592 93),(R Z5327 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),Z5976,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3245,Z6863,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R Z7267 u104 104),(R u65 Z62 65)⟩,⟨(R Z1144 u88 88),Z4614,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1860,Z5475,Z1860,Z1860⟩,⟨(R u113 Z2604 113),(R Z6264 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3873,Z7703,(R Z295 u72 72)⟩,⟨Z1349,(R (R Z5099 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5607,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2785,Z6556,Z2785,Z2785⟩⟩,⟨⟨Z564,Z4247,Z564,Z564⟩,⟨(R u93 Z1490 93),Z5229,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z5760,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2992 106),(R Z6747 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z908,Z4419,Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5358 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2471 80),Z6012,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3311 u124 124),(R Z6924 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R Z7370 u104 104),(R u1 Z100 1)⟩,⟨Z1193,(R (R Z4698 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1936,(R (R Z5507 u60 60) u124 124),Z1936,Z1936⟩,⟨(R Z2652 u60 60),Z6378,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z347 u72 72),Z4132,(R Z7742 u104 104),(R Z347 u72 72)⟩,⟨Z1389,Z5129,Z1389,Z1389⟩,⟨(R u106 Z2179 106),Z5649,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u103 Z2827 103),(R Z6598 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4300 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z5271,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),Z5806,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3046 u124 124),Z6800,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z980,Z4467,Z980,Z980⟩,⟨(R u106 Z1755 106),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2509 113),Z6052,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3412,(R (R Z7015 u64 64) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R Z7521 u64 64),Z141⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z4726 u60 60) u124 124),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R Z1971 u104 104),Z5533,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2720 113),(R Z6420 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4180 u60 60) u124 124),(R Z7790 u64 64),(R u65 Z447 65)⟩,⟨Z1410,Z5164,Z1410,Z1410⟩,⟨Z2214,Z5678,Z2214,Z2214⟩,⟨(R u24 Z2856 24),Z6636,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z745 u16 16),Z4336,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),Z5308,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3183,Z6839,Z3183,Z3183⟩⟩,⟨⟨Z999,Z4519,Z999,Z999⟩,⟨(R u103 Z1810 103),(R Z5417 u84 84),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2525 49),(R Z6098 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,Z7086,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39160 ok39160)
