import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s40785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309881) (lf 108857020432440) (lf 57349)) (node (lf 57727112224777) (lf 6641584558137745408030) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663115) (lf 85222083723284) (lf 1663115) (lf 1663115)) (node (lf 9150666052579048063176) (lf 675621311724306452) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731907719) (lf 3285391) (lf 134148203937872) (lf 9731907719)) (node (lf 16308936883) (lf 8855301938875533361192) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 138004279394360) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 747680006884605974) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 7379517363785671557136) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564861) (lf 8855301945472603127860) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 747672310840082440) (lf 1827019) (lf 1827019)) (node (lf 136905775308983) (lf 135250937036836) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10671546511) (lf 98967723868206) (lf 10671546511) (lf 10671546511)) (node (lf 112713432342661) (lf 112163608428616) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 9395896332) (lf 7315693637) (lf 7315693637)) (node (lf 141303419248833) (lf 1062940778773020710) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1099005860212703288) (lf 1409392645)) (node (lf 15772000427) (lf 9297969747952281223198) (lf 15772000427) (lf 15772000427)) (node (lf 990904631520952460) (lf 1130537656955863062) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722662989) (lf 747678907372978196) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13624254603) (lf 3187075) (lf 1099005860212703320) (lf 13624254603)) (node (lf 134702322458773) (lf 9150539916047970631720) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232775720983) (lf 1130531063107223622) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395719213236274) (lf 891795194289520662) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10182981059645083369476) (lf 8855355968876922372112) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548349) (lf 9298113875234985246772) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 140746615619592) (lf 15101305045) (lf 15101305045)) (node (lf 66528306077785) (lf 1153029267752779812) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10773132750418941878276) (lf 105565330604086) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1468229558448218118) (lf 9298167931624653324364) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1892455) (lf 9076689873965052117004) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 15972810808) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 3260753) (lf 1098986069003206724) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 9150548917749667250206) (lf 103915460010125) (lf 103915460010125)) (node (lf 130856783495310) (lf 140748629696550) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507057823949) (lf 81369766494228) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828891648401546) (lf 109960827043856) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407855638) (lf 7379562415175108132908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 138004682096728) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676557187076642734132) (lf 82469278318614) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10256777044238822162438) (lf 100066161770526) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 9150503894947532996662) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1098953083654438920) (lf 1843297) (lf 1843297)) (node (lf 136905708437736) (lf 1153055656032239652) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1026915284316102788) (lf 1572928) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 40136939708425) (lf 1130511267736879112) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 6125057700878335901710) (lf 16040911047) (lf 16040911047)) (node (lf 3277079) (lf 135253218738246) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 1071965570347958342) (lf 10134610055)) (node (lf 131403384971431) (lf 7896017203845363302440) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 15973179502) (lf 1728595) (lf 1728595)) (node (lf 62129856897071) (lf 1071938082557329428) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 96217938911371) (lf 7822176171160722800656) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737953558569) (lf 8855446056262632734764) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691900407449987498056) (lf 6051171642093026263048) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 134705544077493) (lf 7305658340891777351716) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782145159) (lf 112161460944936) (lf 118209782145159) (lf 118209782145159)) (node (lf 175926223028280) (lf 8855392024062220468288) (lf 175926223028280) (lf 175926223028280)) (node (lf 942183) (lf 9076473701182937939980) (lf 942183) (lf 942183)) (node (lf 141304224653501) (lf 140748628885542) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 127005338427527) (lf 136353669906516) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745161) (lf 137998105182220) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803303) (lf 127552879132686) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309863) (lf 130857453863016) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 1107994367903711288) (lf 1106053)) (node (lf 128104447402149) (lf 7822176178857304195102) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 137998642118676) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 6125057704176870785044) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 92918464454789) (lf 3482023) (lf 1071984262045827152) (lf 92918464454789)) (node (lf 1089971177462849682) (lf 7896107275837910876200) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 117112149942421) (lf 891820488761327684) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363565) (lf 10066788374) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79724123619464) (lf 9150404794865009737744) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056381) (lf 7822320306140008218676) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 107761266884616) (lf 2056403) (lf 2056403)) (node (lf 1117028513516142774) (lf 90165859516452) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1302673) (lf 136351119769646) (lf 1302673) (lf 1302673)) (node (lf 125908377247941) (lf 116561655005256) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 134149814779916) (lf 6778560549) (lf 6778560549)) (node (lf 1157563658807279808) (lf 8707908129171172032550) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 140753326932024) (lf 4630683653)) (node (lf 1053937981860438154) (lf 100066161770526) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1062970472097415308) (lf 137999715598372) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722466349) (lf 9932570644) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 3416479) (lf 1099008059235991640) (lf 1155085)) (node (lf 1098977826827436180) (lf 9150548923247225389096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426780905495) (lf 10402594896) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 1062931982679736342) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 9150539902853831098384) (lf 12147925125) (lf 12147925125)) (node (lf 4094074925) (lf 7527136373262611120182) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1153029265873731592) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543863466164312) (lf 9002902910864219226148) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10773348927599370608644) (lf 117659958689846) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15503794375) (lf 138552156323916) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 1098955282677628940) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 108864805060676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 1071964470836396100) (lf 2617319431)) (node (lf 846771849111306380) (lf 7822194198753371848744) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388905489) (lf 13154607172) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057627309) (lf 882786896731209748) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 17043571204107) (lf 123154966773776) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015642742935) (lf 9150449846254446313516) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 1130533264412213352) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104664576213) (lf 1044917583902081046) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 116558836432926) (lf 14429642899) (lf 14429642899)) (node (lf 12953575607) (lf 9298276005921082507318) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 1153055654153191432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1007731) (lf 11140792358) (lf 1007731) (lf 1007731))) (node (node (lf 30239724216359) (lf 131954818023496) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 85221278679048) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 7305649321597894688782) (lf 15503777959) (lf 15503777959)) (node (lf 3408159) (lf 15838576720) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 1044943972181147718) (lf 13355901063)) (node (lf 131403384938639) (lf 98967321215016) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 16510050422) (lf 14295916691) (lf 14295916691)) (node (lf 16175194347) (lf 6125057705276382412822) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671480967) (lf 7822194185559232315408) (lf 10671480967) (lf 10671480967)) (node (lf 66524816023605) (lf 7379517380278345973806) (lf 66524816023605) (lf 66524816023605)) (node (lf 761931) (lf 8559928836122088685576) (lf 761931) (lf 761931)) (node (lf 9150688575524852891828) (lf 9002758795676143108132) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1237129) (lf 138549740404776) (lf 1237129) (lf 1237129)) (node (lf 140750441922748) (lf 9150548936441364922432) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 7231862344203410636812) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131196) (lf 9002893904764476096550) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1035923583082487942) (lf 136353804124246) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147913) (lf 1130537656284774412) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 78070694739982) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391789) (lf 130857722298476) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 134148203872312) (lf 1204359)) (node (lf 127554691580068) (lf 7084324430306089467934) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114947084) (lf 1130538756333289492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 7305649324896429572116) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490069641) (lf 3277173) (lf 1099008059235991632) (lf 13490069641)) (node (lf 64325255864341) (lf 109962437656616) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 138001863344196) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731837160) (lf 10067050518) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10134659219) (lf 9150449830861283524624) (lf 10134659219) (lf 10134659219)) (node (lf 2056383) (lf 109963242962996) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 127552476479496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1112522164304265398) (lf 1107975676205924388) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1843345) (lf 109963242962996) (lf 1843345) (lf 1843345)) (node (lf 1026937276964864197) (lf 117661166649416) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638241445) (lf 1062926485121597452) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 1153049059096592422) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 891820484265033796) (lf 11074084997)) (node (lf 11068316684945203691532) (lf 9150485867354883948574) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040845511) (lf 1130538757407031332) (lf 16040845511) (lf 16040845511)) (node (lf 110016824868412175078228012) (lf 9932832788) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112711552835723) (lf 3539325) (lf 140753998102616) (lf 112711552835723)) (node (lf 31339772796951) (lf 9298275998224501112872) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164759) (lf 138004547862608) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007157) (lf 882787996242837526) (lf 2007157) (lf 2007157))) (node (node (lf 954862087049461892) (lf 9298122862643030704144) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559213) (lf 8855301946572114755638) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 9002902895471056437256) (lf 6510338135) (lf 6510338135)) (node (lf 13872496542763149099064) (lf 1098968476817227812) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 99517145063557) (lf 1490998) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503909063) (lf 9298239993616737894484) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 1107962482066653196) (lf 7986798663) (lf 7986798663)) (node (lf 3326217) (lf 129755526299716) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3178841) (lf 8707908145663846449220) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 7822203205952626606120) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 1269840) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127393965) (lf 81369766690836) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25840603750407) (lf 1179664) (lf 25840603750407) (lf 25840603750407)) (node (lf 855784546461073558) (lf 8855355984270085161004) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287332425) (lf 1130538762775740532) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104933028053) (lf 1107967979624792086) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159239) (lf 138549069316126) (lf 12282159239) (lf 12282159239)) (node (lf 12819292319) (lf 8855337980866691924032) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401323098192) (lf 7231790286609372577804) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2072701) (lf 17181229094) (lf 2072701) (lf 2072701))) (node (node (lf 10847144912193109417990) (lf 116561923440716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874309) (lf 1130533257969762312) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 9076536752677232869390) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 2097232) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541129293831) (lf 3178857) (lf 8781695123058330501190) (lf 22541129293831)) (node (lf 1071961176664260750) (lf 7822239234749645635624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771796639890) (lf 107762541953080) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16175194287) (lf 7305649325995941199894) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 6715425569931664982032) (lf 1187857) (lf 1187857)) (node (lf 11511308765289750364200) (lf 7896107279136445759534) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 778267) (lf 90169080578056) (lf 778267) (lf 778267)) (node (lf 66528440148023) (lf 107763145932836) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302683) (lf 105564659515436) (lf 1302683) (lf 1302683)) (node (lf 46734143692805) (lf 131954281152576) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990891) (lf 9076536751577721241612) (lf 1990891) (lf 1990891)) (node (lf 141304224751857) (lf 1153030367398641702) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 31338833174565) (lf 136354475212896) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044945627757707400) (lf 10403037198) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388457) (lf 1044913185855504398) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457327) (lf 891820483057057848) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 872488965) (lf 3547567) (lf 134148203937848) (lf 872488965)) (node (lf 127554691563656) (lf 95668115193886) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306960629957) (lf 85222217941014) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 9076536755975767752724) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3342711) (lf 140753863868496) (lf 1006739467)) (node (lf 134702322573477) (lf 9298077839840896450600) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098995421161226388) (lf 138001997496390) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753663525096) (lf 134150485868566) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161207443) (lf 7896107262643771342864) (lf 14161207443) (lf 14161207443)) (node (lf 1400987) (lf 9298077846437966217268) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 17180983304) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393785) (lf 8560172045895129923620) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839556) (lf 9150539935839179931724) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443547845) (lf 8560172032700990390284) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 655416) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3539277) (lf 1153030369411907652) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 7896161313535881281566) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130856783528134) (lf 91269867438118) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127639757) (lf 17181081620) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835717) (lf 94567664025616) (lf 1153055660864077932) (lf 112711552835717)) (node (lf 65424767508503) (lf 7822230229749414133804) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951430) (lf 17181925456) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329169461) (lf 891795195497594902) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 136349106503696) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 8855337975369133785142) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 1098953083654373384) (lf 1843423) (lf 1843423)) (node (lf 141303956283625) (lf 9003056033251550101540) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 125905692565637) (lf 117660629778496) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 136353804124246) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 6051198666989325418510) (lf 16577798375) (lf 16577798375)) (node (lf 3195157) (lf 13288276038) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597689991) (lf 3342681) (lf 1153055658179723332) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 6715425583125804515368) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12396716473473078755400) (lf 15570526312) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007368015970476) (lf 1107966880113098772) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96216999387271) (lf 6715371526736136437776) (lf 96216999387271) (lf 96216999387271)) (node (lf 1107989974220062870) (lf 8855392013067104190508) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103972048137830297584173128) (lf 7305541231908302716936) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905641074869) (lf 9076897045045469675542) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118208171532435) (lf 98967321215016) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702584) (lf 7822338327135587500096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 82472767504396) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 91265371144230) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100616656707719) (lf 138552156323916) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 1130484879725854732) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 8560036925811680657422) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309861) (lf 16375513176) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3309929) (lf 1153055658313941062) (lf 79791760605864921497911300)) (node (lf 3691421747) (lf 100066832859176) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 10402529336) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 9002749780780306956310) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 9150395787665754980368) (lf 44531361882121) (lf 44531361882121)) (node (lf 499763) (lf 8264961099116549947444) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 1153011673687425032) (lf 1810635) (lf 1810635)) (node (lf 136905775538391) (lf 127554355527716) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10551816850382935736334) (lf 131952938975276) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11953940565910847266820) (lf 7896125307828606435400) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7852597349) (lf 747674509326467084) (lf 7852597349) (lf 7852597349)) (node (lf 141304224686273) (lf 1098969576328790054) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 57728185999399) (lf 1966192) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679563) (lf 1130493676355878932) (lf 1679563) (lf 1679563)) (node (lf 136905372803273) (lf 1098956382189322254) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178809) (lf 1071964470836232248) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155653) (lf 3326265) (lf 108857557303352) (lf 155653)) (node (lf 57728185999369) (lf 6715371534432717832222) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772246155) (lf 137998641856532) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052579048063144) (lf 7231799298206673846292) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11342520455) (lf 3309935) (lf 135247849783376) (lf 11342520455)) (node (lf 12282388627) (lf 105564391079976) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 138004547862584) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662138960) (lf 747680007421476886) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731956877) (lf 7822239221555506102288) (lf 9731956877) (lf 9731956877)) (node (lf 1548467) (lf 9150449850652492824628) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 9002758780282980319240) (lf 2056415) (lf 2056415)) (node (lf 135805995245751) (lf 17181212708) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14966579351) (lf 109962840309806) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 7896161336625625464904) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 9395961868) (lf 7315693605) (lf 7315693605)) (node (lf 1157563659344281824) (lf 1098969576328855590) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 1108013059601662008) (lf 2483134469)) (node (lf 11745452171) (lf 7084369466302363254814) (lf 11745452171) (lf 11745452171)) (node (lf 1062962225558880396) (lf 140747891458070) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722662957) (lf 747678907909849108) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11476787339) (lf 3219847) (lf 1108013059601662040) (lf 11476787339)) (node (lf 846776247694688404) (lf 9298113868637915480104) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 65426915254343) (lf 1130533262130511942) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 82468741251094) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925139) (lf 9150503874056812068880) (lf 12147925139) (lf 12147925139)) (node (lf 4362575925) (lf 116560312827956) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 882780299124572168) (lf 15101305037) (lf 15101305037)) (node (lf 66528306077753) (lf 891802892078989348) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10773348927599370633253) (lf 109963377180726) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 12027736550504451858438) (lf 9150666036628746534988) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449944167) (lf 76971720179724) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 16375513144) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3293521) (lf 140750642348100) (lf 1105927)) (node (lf 130304812884133) (lf 117658348077086) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978770662473870) (lf 1269816) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057823917) (lf 1044916484390191124) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891447050372) (lf 112159850332176) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100617327796375) (lf 7527136367765052981292) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 138005084799064) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 1044917583902015510) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10256777044239291965446) (lf 105563719991326) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592287) (lf 9150539923744552026166) (lf 4362592287) (lf 4362592287)) (node (lf 53332690018385) (lf 140746615881736) (lf 53332690018385) (lf 53332690018385)) (node (lf 140754200477928) (lf 11140530214) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1026919682362613892) (lf 112163608428616) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 48933703852103) (lf 1130512367248523272) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 90169483231246) (lf 16040911015) (lf 16040911015)) (node (lf 3293463) (lf 17181491270) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 1098987168514834502) (lf 11208351879)) (node (lf 131403384971407) (lf 8264952085320225423400) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 16846274670) (lf 5839167571) (lf 5839167571)) (node (lf 1648379043718709350) (lf 1098959680724205588) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 10671480971) (lf 9150341744470226436112) (lf 10671480971) (lf 10671480971)) (node (lf 66524816023607) (lf 9298276000423524368428) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691900407449987481672) (lf 6124958618387998687240) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 9298276040563618513108) (lf 747687704002871332) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7896026205551422750854) (lf 116559507521576) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926223011896) (lf 9150539929242110165056) (lf 175926223011896) (lf 175926223011896)) (node (lf 942187) (lf 6125057699778824273932) (lf 942187) (lf 942187)) (node (lf 139104664527069) (lf 882796791798988838) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 127005875298439) (lf 138552693194836) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485861384) (lf 85221547114508) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 129751902421006) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326247) (lf 134155988795496) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 5906235448) (lf 1138821)) (node (lf 128104447402121) (lf 9150341752166807830558) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 1130531059751780372) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 90169885884436) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11342520453) (lf 3539313) (lf 1099005860212703312) (lf 11342520453)) (node (lf 1482805) (lf 8855337967672552390696) (lf 1482805) (lf 1482805)) (node (lf 134704470319253) (lf 1130512371275055172) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419363561) (lf 107762206408726) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1204243) (lf 9297978747454954586128) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 7896107282434980642868) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 108860778528776) (lf 1728667) (lf 1728667)) (node (lf 1117028513516011702) (lf 1044925280483213348) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1581215) (lf 1425454) (lf 1581215) (lf 1581215)) (node (lf 117111747289221) (lf 8855401035659521736776) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 17181016076) (lf 15906709733) (lf 15906709733)) (node (lf 1157561459784024256) (lf 8781695105466144456742) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 1108019656671526968) (lf 4630814725)) (node (lf 1417261) (lf 7822284265248361283614) (lf 1417261) (lf 1417261)) (node (lf 16040681671) (lf 891802896575283236) (lf 16040681671) (lf 16040681671)) (node (lf 68726792233005) (lf 107762072190996) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217707533) (lf 3441021) (lf 140753326932056) (lf 42334217707533)) (node (lf 9002857884217955877012) (lf 8855446054063609479208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 16845045840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 1098960780235571222) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408773) (lf 9298113855443775946768) (lf 14295408773) (lf 14295408773)) (node (lf 8389107765) (lf 7822284278442500816950) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 891787498379329544) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164280) (lf 1153030367264423972) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99517413531813) (lf 131953610063926) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512007) (lf 9298122900026426048596) (lf 13490512007) (lf 13490512007)) (node (lf 7986864231) (lf 140746884251660) (lf 7986864231) (lf 7986864231)) (node (lf 3227913) (lf 13153992772) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 1098986069003272260) (lf 4764803079)) (node (lf 1062952877763674276) (lf 7895981175048344272936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192781) (lf 16845930564) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 891794095985967124) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 17043571204103) (lf 131951059927056) (lf 17043571204103) (lf 17043571204103)) (node (lf 135802505322663) (lf 7527172396562072010796) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 1130534363923857512) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576181) (lf 1062931982679998486) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546503) (lf 117658348077086) (lf 10671546503) (lf 10671546503)) (node (lf 12953575599) (lf 7527172407557188288576) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 6051171644292049518604) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2072827) (lf 127554489745446) (lf 2072827) (lf 2072827))) (node (node (lf 10846928735012546469894) (lf 136352864600136) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 48933166964745) (lf 137997836812296) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 738668410120208398) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 15972810832) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 1071965570348023878) (lf 13356032135)) (node (lf 855780147877691534) (lf 7084369471799921393704) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 16846340214) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 90170020102166) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745222791) (lf 7895981161854204739600) (lf 11745222791) (lf 11745222791)) (node (lf 66524279119913) (lf 7896026214343152943150) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007709) (lf 666607517010395144) (lf 1007709) (lf 1007709)) (node (lf 9298262528114529304756) (lf 9076545771971115532324) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1220745) (lf 1376296) (lf 1220745) (lf 1220745)) (node (lf 1613893) (lf 9298122889031309770816) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 7305649320498383061004) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345000124) (lf 1153029267886997542) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1035927981128999046) (lf 138552827412566) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595131529) (lf 738668406630473742) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 78071231610894) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457325) (lf 135255768875116) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 135247849717816) (lf 1204363)) (node (lf 1044928033423917192) (lf 7379472335485979164702) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114897932) (lf 1130493676490096662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 738671708655091732) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490266249) (lf 3309941) (lf 140753326932048) (lf 13490266249)) (node (lf 64324987297813) (lf 7822338313941447966760) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 1044942876092203076) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507124990184) (lf 127553416003606) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013707411) (lf 105562780467216) (lf 12013707411) (lf 12013707411)) (node (lf 1466539) (lf 7822338320538517733428) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 129751499767816) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 140748494667812) (lf 2039929) (lf 2039929))) (node (node (lf 1843393) (lf 112162266251316) (lf 1843393) (lf 1843393)) (node (lf 954875284611965060) (lf 136352864600136) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443613413) (lf 140746884055052) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 1153055656166457382) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 8560181070686570725444) (lf 13221568645)) (node (lf 11068532865973856059428) (lf 109961766567966) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14966907023) (lf 140748495478820) (lf 14966907023) (lf 14966907023)) (node (lf 139104396091627) (lf 127553281785876) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95117487743109) (lf 3383707) (lf 9076897090125446414440) (lf 95117487743109)) (node (lf 34638441930775) (lf 136350717116456) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068487) (lf 138005084799056) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867093) (lf 9076680872263355498518) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 9150593946049359642640) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 9150449851752004452406) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 1153030365385375752) (lf 6510338079) (lf 6510338079)) (node (lf 141303956300021) (lf 1107975676206186532) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 125906229469349) (lf 109964048269376) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430036103) (lf 131955623329876) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 140746884317196) (lf 7986798631) (lf 7986798631)) (node (lf 3244303) (lf 134153572876356) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617434119) (lf 3211609) (lf 9003056050843736145988) (lf 2617434119)) (node (lf 1062952877763625100) (lf 9150368779262130241576) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750363153) (lf 2056272) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167116) (lf 1044916484390387732) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961448974183116652550) (lf 7379409277394614468624) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1107989974220161190) (lf 9150503889449974857772) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 140753864188020) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028021) (lf 140747555405846) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429642887) (lf 1294366) (lf 14429642887) (lf 14429642887)) (node (lf 12819226783) (lf 9150485886046581620800) (lf 12819226783) (lf 12819226783)) (node (lf 17248821471) (lf 666609716033650700) (lf 17248821471) (lf 17248821471)) (node (lf 14020088513050675347548) (lf 882796790993584166) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 100617059377319) (lf 117661435084876) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 1130537656016338952) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 91268994875406) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195173) (lf 15570108504) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133315338247) (lf 3211625) (lf 9003056051943247773766) (lf 40133315338247)) (node (lf 1071961176664227982) (lf 8264961092519480180776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 138001863180344) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 738672808166719510) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 7084360451406527102992) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511308769138242404392) (lf 7527091336166825705524) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 104576584825608356753915930) (lf 7231862342004387381256) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798705064518622036022) (lf 108862657576996) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 1269907) (lf 109962706092076) (lf 1269907) (lf 1269907)) (node (lf 11953940565911115726917) (lf 9298276011418640646208) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 133056612319460) (lf 1153011673955860492) (lf 133056612319460) (lf 133056612319460)) (node (lf 141304224751841) (lf 91265371340838) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 22542605918217) (lf 1835104) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 16845488142) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 1044913185855569934) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195187) (lf 107757508788280) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1409359877) (lf 3178821) (lf 135247849783352) (lf 1409359877)) (node (lf 3154485291) (lf 7527082316872943042590) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 137998776074262) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 91269397528596) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3424633) (lf 140753998102608) (lf 5033271307)) (node (lf 134702322573461) (lf 112161460944936) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 108862053744710) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 135249997512726) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 8855337954478412857360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056363) (lf 112162266251316) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 882780298319167496) (lf 6241820749) (lf 6241820749)) (node (lf 66528440295513) (lf 8781532974780047196196) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 29140078370853) (lf 136351522422836) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 9298113888429124780108) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 891789697402585100) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 720952) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 107758045757508) (lf 11074183301)) (node (lf 95119232770189) (lf 9150539910550412492830) (lf 95119232770189) (lf 95119232770189)) (node (lf 122059348295822) (lf 91269867634726) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104127639725) (lf 882786895388934164) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774698310208405636) (lf 98965710602256) (lf 1153056760509939822) (lf 774698310208405636)) (node (lf 30239992635415) (lf 98967589650476) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 127553751547992) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582389332) (lf 8560181045397803286550) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10256632915856606773254) (lf 138548129792016) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1135012671898681516) (lf 9150485880549023481910) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1827031) (lf 1107960283043332104) (lf 1827031) (lf 1827031)) (node (lf 1153058410315284712) (lf 9076843009546522525732) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 125906229436549) (lf 131954281152576) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 1130493675550572552) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 81373390077966) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 127556637229126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 108857557385286) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 7084360464600666636328) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396644407632368042000) (lf 16846225512) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298226494919463764140) (lf 140747421122580) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731956871) (lf 7084306408210998558736) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558581) (lf 9150539918246993887276) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 630578719991365640) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664461525) (lf 91270471270436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145171) (lf 100066832859176) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702584) (lf 8855355995265201438784) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 7305586270103599759372) (lf 876645) (lf 876645)) (node (lf 141304224719069) (lf 1044926379994841126) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 127005875314855) (lf 1671244) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333810761) (lf 10403020812) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807751456828358694338600) (lf 9529917454) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326245) (lf 16509747288) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152082650513412) (lf 3342697) (lf 127550328864848) (lf 9740205152082650513412)) (node (lf 11289920813158069854226) (lf 7822284270745919422504) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48933972254741) (lf 16844980280) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 9076536757075279380502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851340) (lf 9297969740255699828752) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 499755) (lf 9297978767246163886132) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 91268592222216) (lf 2056413) (lf 2056413)) (node (lf 136905775538359) (lf 129753378816036) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10551960965571011592206) (lf 136350985551916) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953940565911115702276) (lf 8855355999663247949896) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7047258181) (lf 1153012773467504652) (lf 7047258181) (lf 7047258181)) (node (lf 141304224555201) (lf 1107976775717748774) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 57727112241161) (lf 138555109113976) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 1130494775867523092) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803241) (lf 6051207677487115059220) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211577) (lf 1098986069003108408) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 1044943972181000248) (lf 155655)) (node (lf 10920940896786378424328) (lf 7084306415907579953182) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1679437) (lf 1130511268542185492) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 675621313334919188) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13490004103) (lf 3342703) (lf 17180590160) (lf 13490004103)) (node (lf 16308953267) (lf 7527172394363048755240) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 138005084799032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792527921232) (lf 8560036930209727168534) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9731956873) (lf 7896026197850478526480) (lf 9731956873) (lf 9731956873)) (node (lf 1548459) (lf 9298023803242437673012) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 1153012773199069192) (lf 1826971) (lf 1826971)) (node (lf 135805189939383) (lf 882795691481956388) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12819095695) (lf 112161863598126) (lf 12819095695) (lf 12819095695)) (node (lf 117111478853765) (lf 8855392028460266979400) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 127552744914956) (lf 7852564549) (lf 7852564549)) (node (lf 1157563659344281792) (lf 1107976775717814310) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 140753058463800) (lf 4630618117)) (node (lf 15772016811) (lf 7896026205547059920926) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097464460) (lf 11007123492) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930637) (lf 8560036929110215540756) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3375485) (lf 140753058463832) (lf 13624270987)) (node (lf 1098981675319574692) (lf 116559507521576) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106488855) (lf 1130537660177088582) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 82469278122006) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295408787) (lf 112159850332176) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 8855446060660679245876) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 882780299661443080) (lf 16980386013) (lf 16980386013)) (node (lf 66528305946681) (lf 8560181053094384680996) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10773348923201055662084) (lf 112162400469046) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1468229559387742214) (lf 131955086458956) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7986815079) (lf 1044912086343876620) (lf 7986815079) (lf 7986815079)) (node (lf 3383707) (lf 16509747256) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3342673) (lf 1044942872669519940) (lf 1006706695)) (node (lf 130303739076749) (lf 9298275992726942973982) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 1007672) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091597) (lf 1098959680723943444) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828891648401540) (lf 116557896908816) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135801968418983) (lf 7896071249239915102252) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 138005219033176) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641320661) (lf 1107967979624726550) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671546515) (lf 109961766567966) (lf 10671546515) (lf 10671546515)) (node (lf 4228309023) (lf 116560447045686) (lf 4228309023) (lf 4228309023)) (node (lf 53332555800657) (lf 9003056017858387312648) (lf 53332555800657) (lf 53332555800657)) (node (lf 140754200461544) (lf 107763280150566) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1026919682631049348) (lf 116561655005256) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729796874311) (lf 85221278613512) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 738668407972724750) (lf 16577781959) (lf 16577781959)) (node (lf 3326231) (lf 720976) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 1107994367903793222) (lf 13355835527)) (node (lf 105015105872015) (lf 9150395800859894513704) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 16375832692) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143666995246) (lf 140747421188116) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222795) (lf 9297915697060171284496) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136297) (lf 136350985551916) (lf 66524279136297) (lf 66524279136297)) (node (lf 778333) (lf 78074452492296) (lf 778333) (lf 778333)) (node (lf 9298276040563618513076) (lf 8560036937906308562980) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237141) (lf 131952670539816) (lf 1237141) (lf 1237141)) (node (lf 17248559295) (lf 9298113881832055013440) (lf 17248559295) (lf 17248559295)) (node (lf 1594336947366314084) (lf 90169349013516) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 139104664527037) (lf 882796792335859750) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 819750800968704134) (lf 1736788) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128106595147973) (lf 137998105247756) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 17181032462) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457321) (lf 135255500439656) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 127550328799288) (lf 1204357)) (node (lf 128104447385737) (lf 9297915704756752678942) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 1130533258775068692) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 738671706507608084) (lf 1925227) (lf 1925227))) (node (node (lf 13490004101) (lf 3359091) (lf 1108013059601662032) (lf 13490004101)) (node (lf 31339638464533) (lf 9150485872852442087464) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 138001863278660) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347177) (lf 108861718052886) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1543675923) (lf 7527136352371890192400) (lf 1543675923) (lf 1543675923)) (node (lf 1564843) (lf 8855337974269622157364) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 9127460872) (lf 2056395) (lf 2056395)) (node (lf 9150697582724241866934) (lf 1062939679261130788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1843359) (lf 100067638165556) (lf 1843359) (lf 1843359)) (node (lf 125907840311429) (lf 9150548940839411433544) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 882782497342423052) (lf 16443580645) (lf 16443580645)) (node (lf 9482761497348356702400) (lf 9003056034351061729318) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 140753863868472) (lf 9463472261)) (node (lf 59926403964965) (lf 7896071241543333707806) (lf 59926403964965) (lf 59926403964965)) (node (lf 13624729743) (lf 1130512369127571492) (lf 13624729743) (lf 13624729743)) (node (lf 110016824881924623630630988) (lf 108861583835156) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 95117487743115) (lf 3473789) (lf 1108019656671527000) (lf 95117487743115)) (node (lf 1098981675319459988) (lf 9298239969427482083368) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116164807) (lf 127553751547984) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 1107967979624529942) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295670933) (lf 116557896908816) (lf 14295670933) (lf 14295670933)) (node (lf 8389107757) (lf 7896071254737473241142) (lf 8389107757) (lf 8389107757)) (node (lf 1135030266232471756) (lf 891787498916200456) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 13872496543863466033208) (lf 1044925280483475492) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 95119098552453) (lf 136351656640566) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 117661971955796) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 1044912086343942156) (lf 7449927751) (lf 7449927751)) (node (lf 3260681) (lf 13154058308) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543626759) (lf 3359063) (lf 1107993268392230980) (lf 1543626759)) (node (lf 1062944631225090188) (lf 6641611585233067819048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 13288824902) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590573) (lf 8560181044298291658772) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 25840603766799) (lf 136349106503696) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802505322647) (lf 9150485875051465343020) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769431) (lf 1130537662458789992) (lf 66526963769431) (lf 66526963769431)) (node (lf 134706483601589) (lf 1071939182068957206) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282224791) (lf 131951999451166) (lf 12282224791) (lf 12282224791)) (node (lf 12953575583) (lf 7822320312737077985344) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 78074720927756) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056435) (lf 134151559610406) (lf 2056435) (lf 2056435))) (node (node (lf 10847144907794660253702) (lf 138551887888456) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57729259986953) (lf 1044920334828765192) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 8560027918612425900046) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473695) (lf 16375513168) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 1098987168514900038) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 7379517376979811090472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 2097307) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 738672806019235862) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745353871) (lf 9150359758868735950864) (lf 11745353871) (lf 11745353871)) (node (lf 66524816023593) (lf 100067235512366) (lf 66524816023593) (lf 66524816023593)) (node (lf 778315) (lf 675614716265152520) (lf 778315) (lf 778315)) (node (lf 9298276040562678857908) (lf 1153012775078117412) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10067542152) (lf 98967589650476) (lf 10067542152) (lf 10067542152)) (node (lf 46734412161093) (lf 8855446067257749012544) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 738667310608580620) (lf 1925351) (lf 1925351)) (node (lf 9445872513899808129212) (lf 891803991590617126) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1035927981531652230) (lf 1753174) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127556839325892) (lf 738668412469018638) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905372803301) (lf 882783598196326414) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522861) (lf 17181802604) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 80273610948740) (lf 3506497) (lf 17180524600) (lf 80273610948740)) (node (lf 1044928033423917192) (lf 9150359766565317345310) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871749) (lf 10403102742) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 8560027921910960783380) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454313395251101828) (lf 3252619) (lf 140753461166160) (lf 7379454313395251101828)) (node (lf 93091568025198314593337380) (lf 8855355982071061905448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 1130531062973005892) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753663541484) (lf 129752439291926) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161191059) (lf 7527172381168909221904) (lf 14161191059) (lf 14161191059)) (node (lf 1466523) (lf 8855355988668131672116) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 130851011411976) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393833) (lf 7305793448880598712356) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15101075601) (lf 116560312827956) (lf 15101075601) (lf 15101075601)) (node (lf 1026932878649892996) (lf 138551887888456) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676933) (lf 882782498147827724) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 13153894456) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 9002902928456405270596) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 9150503881753393463326) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040648847) (lf 11141341222) (lf 16040648847) (lf 16040648847)) (node (lf 132507057873101) (lf 129752305074196) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112709673787525) (lf 86871082516496) (lf 1153055660595642472) (lf 112709673787525)) (node (lf 31339772698647) (lf 138549740404776) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 138005219033168) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727597867061) (lf 1153029266813255702) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47830836371475) (lf 9298167898639304491024) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685058221) (lf 9298023804341949300790) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 74772696924168) (lf 6376054815) (lf 6376054815)) (node (lf 136905775554793) (lf 140748494929956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517413499013) (lf 112163071557696) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 136353669906516) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 1153049057351761932) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 17181474884) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764917767) (lf 3277145) (lf 1153049061109858372) (lf 4764917767)) (node (lf 1433647) (lf 9297942731852075089960) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 1269848) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368016167084) (lf 1062930883168305172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96216999387275) (lf 7526983229984559317008) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107989974220161174) (lf 9298077842039919706156) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426865737) (lf 76974940848136) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641205973) (lf 9003056025554968707094) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429905047) (lf 94569274638376) (lf 14429905047) (lf 14429905047)) (node (lf 864796144030826654) (lf 9298059838636526469184) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821469) (lf 666609716570521612) (lf 17248821469) (lf 17248821469)) (node (lf 14020088513050675216444) (lf 891803990382542886) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 96218610196615) (lf 131955086458956) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745221) (lf 1130538755527983112) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 747675608838094862) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227941) (lf 15838576728) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926016521) (lf 3228009) (lf 9076843028238220197958) (lf 40134926016521)) (node (lf 8781505959233624260750) (lf 8855256902879259574312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 108862053597240) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040911023) (lf 8560027923010472411158) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 7527082309176361648144) (lf 44531361898509) (lf 44531361898509)) (node (lf 11511308769138242388008) (lf 7822239241346715402292) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1827037) (lf 738665111585325064) (lf 1827037) (lf 1827037)) (node (lf 113038991888536552793096246) (lf 11006509092) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1269899) (lf 112161729380396) (lf 1269899) (lf 1269899)) (node (lf 11953868503918762827780) (lf 138551351017536) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1876069) (lf 91268860657676) (lf 1876069) (lf 1876069)) (node (lf 141304224751809) (lf 1044926379995037734) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 57727112241189) (lf 136355548954736) (lf 57727112241189) (lf 57727112241189)) (node (lf 127556839325832) (lf 85221681070094) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899561) (lf 1062927584633487374) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391797) (lf 107758045659192) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 2483101701) (lf 3195205) (lf 17180590136) (lf 2483101701)) (node (lf 11745468587) (lf 7822230222052832739358) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 1130511268676403222) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 7231871355800711905300) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3449251) (lf 1062977062656868440) (lf 9597722763)) (node (lf 103915996881045) (lf 7896161319033439420456) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653250196) (lf 138001997561926) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986913395) (lf 17181098006) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 9150485859658302554128) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 8855392017465150701620) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 74772159856648) (lf 8389369941) (lf 8389369941)) (node (lf 66528440295481) (lf 9002893903664964468772) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 29139809902597) (lf 138550545711156) (lf 29139809902597) (lf 29139809902597)) (node (lf 1468229559387750471) (lf 116561923440716) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15369543845) (lf 891789697939456012) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 15570108472) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 1044942872669454404) (lf 13221666949)) (node (lf 130303739125925) (lf 9298113863140357341214) (lf 130303739125925) (lf 130303739125925)) (node (lf 130855441318030) (lf 137999850012710) (lf 130855441318030) (lf 130855441318030)) (node (lf 130307900154029) (lf 891794094777892884) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918813498284261508) (lf 100065222246416) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633159703) (lf 7084369473998944649260) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 138004279394392) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434676557187077582258228) (lf 8707754997987748134934) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10256777031044682629126) (lf 92369580261406) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 140746615816200) (lf 14967038111) (lf 14967038111)) (node (lf 1153058410315284712) (lf 1153049058962374692) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 810742502202318980) (lf 136352327729216) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 48933166964805) (lf 10402988040) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 666610816082149390) (lf 15638257831) (lf 15638257831)) (node (lf 3162391) (lf 129755660517446) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 1044943972181082182) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 7379508369780556333096) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716465226405969936) (lf 15838961772) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9298240007367613317292) (lf 1044916484390453268) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671497359) (lf 7379454313390888255504) (lf 10671497359) (lf 10671497359)) (node (lf 31339772813353) (lf 9298113870836938735660) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691900407449987498068) (lf 630578720528236552) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 139104664461493) (lf 747687701855387684) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488007) (lf 105564391079976) (lf 100615985488007) (lf 100615985488007)) (node (lf 1441187619047702584) (lf 9150503900445091135552) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 675616915288408076) (lf 942181) (lf 942181)) (node (lf 141304224719037) (lf 1062940778772758566) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 100617059360903) (lf 117661971955796) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852041) (lf 16845471756) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807751488355205487591464) (lf 9530114062) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162407) (lf 2097240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152083120300038) (lf 3244397) (lf 129749620555856) (lf 9740205152083120300038)) (node (lf 12282405043) (lf 7896071247040891846696) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 10402594872) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946257) (lf 91269531746326) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250851336) (lf 98965710602256) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 516139) (lf 7822284277342989189172) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 7231871349203642138632) (lf 1810587) (lf 1810587)) (node (lf 136905775440087) (lf 130852890460196) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10551960982613777399830) (lf 138550008840236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 9150503904843137646664) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 9395699724) (lf 7047258149) (lf 7047258149)) (node (lf 141303956250849) (lf 140748629082150) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 31338833158153) (lf 2031736) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 10403086356) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 6124994653782087483412) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227961) (lf 1107993268392067128) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3391803) (lf 1098987168514752568) (lf 1161938600137375748)) (node (lf 92919941079177) (lf 7379454321087469649950) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 1130512368053829652) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 9002686729286012026900) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9731907717) (lf 3457393) (lf 1062977062656868432) (lf 9731907717)) (node (lf 16308920467) (lf 7822320299542938452008) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 138005219033144) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107241) (lf 8707610882799672016918) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731940489) (lf 8855256889685120040976) (lf 9731940489) (lf 9731940489)) (node (lf 1548443) (lf 7527172400960118521908) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 9127264264) (lf 1728715) (lf 1728715)) (node (lf 1117028513516142806) (lf 891802890870915108) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 8191210140077751713934) (lf 131953073193006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907571875973) (lf 9298113886230101524552) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 130851279847436) (lf 7852564517) (lf 7852564517)) (node (lf 1157563659344150720) (lf 140748629147686) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 1099008059235991608) (lf 2483200005)) (node (lf 15771984011) (lf 9150404802561591132190) (lf 15771984011) (lf 15771984011)) (node (lf 8707854107422429315212) (lf 16845668388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 9002758786880050085908) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 1071986461069115480) (lf 7453250302387237781643)) (node (lf 1098981675319574676) (lf 8855401018067335692328) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426915254295) (lf 1130538759688732742) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 1044917583901818902) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 7896161305839299887120) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389140541) (lf 9298276004821570879540) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 8560172030501967134728) (lf 14832804045) (lf 14832804045)) (node (lf 66527500640313) (lf 8707755005684329529380) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10773348927599102173188) (lf 116560447045686) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14430052551) (lf 136353133035596) (lf 14430052551) (lf 14430052551)) (node (lf 7047274567) (lf 1062926485121794060) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 2097208) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1062957271447437380) (lf 1543577607)) (node (lf 130304812884109) (lf 7379472340983537303592) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843418185) (lf 2056248) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091565) (lf 882786896194338836) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 117657408552976) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 8855301941074556616748) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603593) (lf 17181139032) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641320629) (lf 140747555340310) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159251) (lf 112160789856286) (lf 12282159251) (lf 12282159251)) (node (lf 4228243487) (lf 9150666024534118629430) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 1153049057083326472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1024123) (lf 11140726822) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 117661166649416) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 137997836746760) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 7231862345302922264590) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 15570108496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 140750776565830) (lf 11208417415)) (node (lf 131404458746023) (lf 9297969753449839362088) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309199059) (lf 16846323828) (lf 16309199059) (lf 16309199059)) (node (lf 1648378493627318318) (lf 9003056024455457079316) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 96217938911367) (lf 92368640737296) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737953542185) (lf 7084369475098456277038) (lf 35737953542185) (lf 35737953542185)) (node (lf 761939) (lf 639585919246123016) (lf 761939) (lf 761939)) (node (lf 9298276040563618382004) (lf 8707610890496253411364) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10134659209) (lf 136350717116456) (lf 10134659209) (lf 10134659209)) (node (lf 17248559293) (lf 8855401031261475225664) (lf 17248559293) (lf 17248559293)) (node (lf 1892581) (lf 738667308461096972) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131228) (lf 8560172046994641551398) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1035927981531660455) (lf 131955757547606) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 110514274869385) (lf 1130531059214909452) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 882783596854050830) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375405) (lf 17181769832) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 129749620490296) (lf 1138823)) (node (lf 92919873962120) (lf 92369580261406) (lf 92919873962120) (lf 92919873962120)) (node (lf 100344827885064449117683724) (lf 1130537656821645332) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 7231862348601457147924) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342585993) (lf 3195253) (lf 140753058463824) (lf 11342585993)) (node (lf 64325255864357) (lf 9298059825442386935848) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 107762542116932) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731837160) (lf 10066984982) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3422740499) (lf 7822284257551779889168) (lf 3422740499) (lf 3422740499)) (node (lf 1564827) (lf 9298059832039456702516) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 9127526408) (lf 1663131) (lf 1663131)) (node (lf 1117028512710705334) (lf 1098968476816965668) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1581201) (lf 105565196386356) (lf 1581201) (lf 1581201)) (node (lf 125908377182341) (lf 9298122893429356281928) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241477) (lf 76971183112204) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 9076843010646034153510) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 891820483728162884) (lf 10000343173)) (node (lf 59926403915789) (lf 9150449838557864919070) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681615) (lf 1130537657895387172) (lf 16040681615) (lf 16040681615)) (node (lf 110016382146554406048989228) (lf 9932767252) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787531) (lf 3506557) (lf 140753863868504) (lf 112709673787531)) (node (lf 1499191) (lf 131952670539816) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 138004279394384) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 7305793441184017317910) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283269) (lf 9150548910053085855760) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559221) (lf 8265006136212335362102) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 8560181037701221892104) (lf 1826911) (lf 1826911)) (node (lf 13872496543862660726840) (lf 1071946878650351652) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 125905692598437) (lf 138550679928886) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 9150666041026793046100) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 1062926485121859596) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 127556503011396) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 140750642413636) (lf 2617368583)) (node (lf 1062952877763674252) (lf 7379481348182792060968) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843418129) (lf 16845946950) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307497500845) (lf 9002902902068126203924) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25840603750411) (lf 138548129792016) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968320663) (lf 109962706092076) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 1130537662727225452) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104933028069) (lf 1098960780235833366) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429708439) (lf 136350046027806) (lf 14429708439) (lf 14429708439)) (node (lf 12819292335) (lf 7896107289032050409536) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315920) (lf 6051198665889813790732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056427) (lf 135251071254566) (lf 2056427) (lf 2056427))) (node (node (lf 10847144912192706764806) (lf 1638472) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 48933703852101) (lf 1130531058946473992) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642313) (lf 9002749776382260445198) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 16509747280) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3195235) (lf 140750776631366) (lf 1122313)) (node (lf 1071952929991475342) (lf 7527091329569755938856) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 2097403) (lf 16309182611) (lf 16309182611)) (node (lf 132507192058031) (lf 7231862349700968775702) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6420178585566483398790) (lf 9150368766067990708240) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11511056563710617616424) (lf 105564793733166) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1007711) (lf 1153003977105915912) (lf 1007711) (lf 1007711)) (node (lf 2023543) (lf 11006312484) (lf 2023543) (lf 2023543))) (node (node (lf 253979) (lf 100067101294636) (lf 253979) (lf 253979)) (node (lf 42336097181701) (lf 9298239982621621616704) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990887) (lf 8560027917512914272268) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 8560181054193896308774) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1384489) (lf 131956428636256) (lf 1384489) (lf 1384489)) (node (lf 110514207752328) (lf 747682759824424974) (lf 110514207752328) (lf 110514207752328)) (node (lf 132506789388489) (lf 78071231807502) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359023) (lf 17181868148) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1089541) (lf 3522881) (lf 127550328864824) (lf 1089541)) (node (lf 127554691580040) (lf 7895990176750040891422) (lf 127554691580040) (lf 127554691580040)) (node (lf 112713566560397) (lf 16845553686) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 8707601874500905631764) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3309943) (lf 1108019656671526992) (lf 1138699)) (node (lf 99517816152213) (lf 9150503887250951602216) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 1130537660042870852) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753663541480) (lf 130851950936086) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013723795) (lf 7822320286348798918672) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 9150503893848021368884) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 134149546344456) (lf 6510321741) (lf 6510321741)) (node (lf 66528440393817) (lf 882795692824231972) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 123158188507280) (lf 117659824472116) (lf 123158188507280) (lf 123158188507280)) (node (lf 1026937276696404100) (lf 8855392030659290234956) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906676901) (lf 882782498684698636) (lf 15906676901) (lf 15906676901)) (node (lf 3260675) (lf 13288128568) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 9076689904751377694788) (lf 11074117765)) (node (lf 11068532865973856059404) (lf 112160789856286) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040845455) (lf 16845684774) (lf 16040845455) (lf 16040845455)) (node (lf 132507057873069) (lf 134150351650836) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552868493) (lf 92368640737296) (lf 1153056760107286632) (lf 112711552868493)) (node (lf 65424767508519) (lf 7379508371979579588652) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 17181139024) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305913909) (lf 891795194960723990) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30238650327047) (lf 9150666003643397701648) (lf 30238650327047) (lf 30238650327047)) (node (lf 16980091061) (lf 7896107283534492270646) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 1044909887320621064) (lf 15101321431) (lf 15101321431)) (node (lf 141303956300009) (lf 8707908128071660404772) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 125906229502117) (lf 116561118134336) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789254) (lf 138552693194836) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040927463) (lf 1153051256375050252) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 13288210502) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3293529) (lf 1153051260133146692) (lf 4765048839)) (node (lf 61026049777679) (lf 95668786282536) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192721) (lf 2056280) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855504637150434525356) (lf 1098959680724140052) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731956875) (lf 6641584550441164013584) (lf 9731956875) (lf 9731956875)) (node (lf 1107986125593821334) (lf 112161729380396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769417) (lf 7231754255613330292744) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641205941) (lf 9076843001849941131286) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 100615985488019) (lf 95668786282536) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 6051207673089068548108) (lf 140752589668572) (lf 140752589668572)) (node (lf 14020088513050138345532) (lf 91264834273318) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005338443943) (lf 136353133035596) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 140747891343368) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205487820872) (lf 747675609374965774) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260709) (lf 15972810840) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205138888510980100) (lf 3260777) (lf 9076897071433748742214) (lf 9740205138888510980100)) (node (lf 1466419) (lf 9150404808059149271080) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 138001997414456) (lf 51133264076821) (lf 51133264076821)) (node (lf 1080995317913796782) (lf 8707601875600417259542) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 44531361898505) (lf 7822230214356251344912) (lf 44531361898505) (lf 44531361898505)) (node (lf 516157) (lf 7896026217641687826484) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 9002749773083725561864) (lf 1810643) (lf 1810643)) (node (lf 13798705064517816729654) (lf 11006574628) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 1302559) (lf 117659287601196) (lf 1302559) (lf 1302559)) (node (lf 11953940561512800755716) (lf 7822338331533634011208) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315726437) (lf 7231871351402665394188) (lf 7315726437) (lf 7315726437)) (node (lf 141304224686305) (lf 1062940778772955174) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 31338833174537) (lf 138554572243056) (lf 31338833174537) (lf 31338833174537)) (node (lf 127556839309448) (lf 1130485979774369812) (lf 127556839309448) (lf 127556839309448)) (node (lf 128108474212521) (lf 1071934784022446094) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424567) (lf 1062957271447273528) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 4630585349) (lf 3227973) (lf 1062977062656868408) (lf 4630585349)) (node (lf 11611234443) (lf 9150395795362336374814) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097464516) (lf 1130531059885998102) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 7305658332095684329492) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3539321) (lf 1071984262045827160) (lf 11476770955)) (node (lf 134702859460773) (lf 8855392010868080934952) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 1044943975603830854) (lf 1761367) (lf 1761367)) (node (lf 7852679219) (lf 882787994900561942) (lf 7852679219) (lf 7852679219))) (node (node (lf 1243039678052057092) (lf 109960827043856) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9224227824150015983770) (lf 9150539922645040398388) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 74772696727560) (lf 8389369933) (lf 8389369933)) (node (lf 66528440164409) (lf 9076680879959936892964) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 55528894341157) (lf 1474612) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468220762355195910) (lf 8855401037858544992332) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9003074085041038983332) (lf 8560181039900245147660) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3449251) (lf 15838576696) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 1062957271447371844) (lf 13221798021)) (node (lf 130303739125901) (lf 116558836432926) (lf 130303739125901) (lf 130303739125901)) (node (lf 130856783528078) (lf 1130533259983028262) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104396091621) (lf 81369229623316) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7527046280383705464964) (lf 105562780467216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407855654) (lf 9150404810258172526636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 138004547862616) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434528969722038816768052) (lf 9002902903167637831702) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10256777044239291965458) (lf 98966650126366) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362592311) (lf 7822338321638029361206) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 1044909887320686600) (lf 1826975) (lf 1826975)) (node (lf 140754200477940) (lf 1153051257985663012) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1026919682631073957) (lf 138551351017536) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259987013) (lf 16845438984) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 6051207674188580175886) (lf 16577847527) (lf 16577847527)) (node (lf 3211543) (lf 130855172161606) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 1062958370958999622) (lf 13355786375)) (node (lf 96218744414351) (lf 7822230227550390878248) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078722576) (lf 16846258284) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1957999) (lf 1062930883168370708) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 7527028265980833103888) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136309) (lf 116559775957036) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495457864) (lf 8559919828922833928200) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139104664330421) (lf 7231871364596804927524) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782210711) (lf 109962437656616) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926223028284) (lf 7896161332227578953792) (lf 175926223028284) (lf 175926223028284)) (node (lf 876647) (lf 675616915825278988) (lf 876647) (lf 876647)) (node (lf 141304224653533) (lf 1098969576328593446) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 127005875364007) (lf 131955623329876) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 85221546852364) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205353373736) (lf 9530179598) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260711) (lf 129757942218856) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205152083120300036) (lf 3162479) (lf 130849266401360) (lf 9740205152083120300036)) (node (lf 12148170899) (lf 8265006128515753967656) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 16845045816) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 747680005273993238) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250834952) (lf 7084369458605781860368) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 94905178124558540946620442) (lf 8265006135112823734324) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 747672310303211528) (lf 1827027) (lf 1827027)) (node (lf 136905775440055) (lf 134151425392676) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10551960982613777399822) (lf 1409068) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 9298077857433082495048) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 108861046964236) (lf 7852630117) (lf 7852630117)) (node (lf 141303956250817) (lf 1044926379995103270) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 57728185999397) (lf 2064508) (lf 57728185999397) (lf 57728185999397)) (node (lf 1925323) (lf 16845537300) (lf 1925323) (lf 1925323)) (node (lf 136904835670185) (lf 82473304375316) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277113) (lf 140750642249784) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p40785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb43cfc79f11351d4e28c87529aa3008c0158d50a2ff2284413517d89fa143c21047538e8e1d4a8bcc74d22f145ee2bd83d106ed45e63528510a2ef0a342be8027034d45d62bd83d50bb51f7617887dd11421fe28b9c21d014603ba8b8c6df0ed503160a7853d030d0306060800b018945be274854aa2db149c1be8420a2d717e434c479986821e628b4c6db0d9215ca8b3c32d0c561d5a8b2c3270a3214c48b1c54d09d30d7c209c86710d22052207c40f09d2104a8b0c74b0a521b443b7515f8956213c3e5476d8a561db28aec74b0ed61db435185930ae51e5601e83928f27001c3ca8792a22f12dc88b4fe59fa63e7438f8fe4a2b7456c7cd871d1fb5456e393871b1f4945562c78390a29f16441048604a29b15f40d2407180e203e48a7514185aa12f413e8465026101c607c804b00e23eda898c487091a144288dc541032d445e1679140a213028c12f80eea1e30a1418f4c3d8a4e109261dc6d90e811ffe13e82d280e301c48aa4799864e0d7a08fc11f2016403438d9012823f047c83d871f2119047e393871d210501ce3e987fa80e3172408f80f900e201cc0228ddd187a3eac88482cf05920b0c7e78f9918a2314c021816502aa051c7178fc5076e1c7c216843508660f947e58fc70b5630ec77a859d007e452c051831f222e43c433c86930bba090c43b81c50f320a2c3ff82f0a1e331446298fd106ce1e243c285550e82144435290f0a22f0cdc19c81c4a21303e461e8fab008a37742e4811f00e201cc078806f008644740f5826904be09940b28e2f1f323f1488483e504120edc77a849f096e0a347e7871f167643d423e8fd10e723f32884cfc51f323f2c12a818118a2314c8a68fc690ab1e6442a84de987b03e42e4811f00e201cc0378043187a44740f482cf1f9e3e641b585c9008605940aa8e2f1f8a0edc38f83f7223644c261ec0f9008a37740c08c5118a6172408f807100e603c4037825f04ca445c16781d305863e647e7831f06d6010c0b281551c5e3f141db847b0e3e0fdc88d8ef50b2230f414581bf04860cc40cb8fc90a8210348844c3d800a000461e82f0a2371624000847b051a0de488d82f0a2b3275c055897aa2af22043ff411f81f2047c8a7c0471d1d047e07c804b023e3eda8a5c03f00293de623285109bab0a6414f831e98770a3461d4c3d82421ee43fd4c3b8002168c393857d2295047e08f82af01f201c403980f1009201140378043229e44747b18c3b1baa30f40c080ef085a10cc0b2800b002638847ab8f7302c6127c25b84af074e3dec288871f1ef20e5c2cc858f0b3a1d0410a8a8ca29f453c8aac0f900923d1a8a9c59508320e627bcc473091a43d41488f78a2a3149c288514f823e03e4038807301e2011403781651bba0abc02185c903d602a412f82691f5638bc7cc8fc518a631448a78fc707ca163c10483b71dea10b4219849f096e12bc1468fcf0a221c7c87a847308fa0e447e684191f921874126822f0ae62b343638ab6a1eb001400090f48f73228c3dc514f84d23f2c6288c531f32099412f8181055e010c2e481eb04aa172c8a6c7270b46086401f842d0866039400a811702320c7c288914d1f9215dc33d860f0bb61994438887f914221fa8a6c03f0b3a10641218399038a1484449c32f032d1e6e3cd8892a297176c0d391498fa621ca8a3c59d007e0e528a2c85d104543d609090f509bd450e42987d391461f4a8a0c6a30e191f6e089831e8f3b1e743ed40a782ea029a88bc0f900e201cc0b28049009601140218005000237747db8f471c5e3e647e284350b9211ec7e581eb22823f1c1048ef50b120a3488b8378a28300042bd85a30e4e176c89fd0f306f144f62328162a27721dc89cc88110a944de1488b1ea26b148c899c3f9084144a60d680148f8f004c0b147bba2521f1a08fc2af01f201cc02380490096010c00280011f6e3a3c7a381650b9238bc7e281eb08f6047c3dd879910420de42bd85891f8e44c61048ef48f4b1f1c3d2885f0a9944be28c89cca25b171c0f5512b81da09c2894c8b310bd449e092812b0029449610e8270a247149c24a5121a206153288fc18b12a544762e481eca237207445187faa233148c210511782424456410911391021eea43ec89510f9444629289d8a21f1a8c371510da1ee136a87ad0f50f71442e3a5876ca213000427190f706e9441e451881ca20b17240f5484d916621323f4c8a90fd1440e4538860909f1e7c427510192a643fe0c589c0a1fb208c42e87d8a1f714ac21350f98662437287bc81d21eb228c42950f3903a228c43950f1890e11c2877c6b506561d52876c19b1df143ae3088654a1d3087413650e78b721802872c21d0c9e438e0d7824aa1c31634372856f0c01182e2b387088c1318242b3860aa1bf16fc3844887825e0e2c24e47a18f42221a86ec21d049d436e1fe8510a1b30c1413650d78e960ce4328876ea1ab432c1ad50d383560cd412447f591521fd2868c4630955433e13e90cd843a0cd418f50cb914e203a864c599072d21b63e8881791421f723d1c7a3102d1e463c8886d0ac91fc644487f08fdf22cc3f750c782220052862c465092d229e45488a6a18705bc1a1835f02fe4306406836391661f1a1b0c33504950bde1b182f706c115460b78533068605f22a7c55109ca153a85fc61d0632144285ec3ff0871) (ReplayFast.packedGroup 6 0x45de0ff9176a29f16f48a7510980c64422888c5232221046e0b9811a8d5f1d34357461d8e9e18723b5c74b0ed51da63a587688ecf1d2c3b3418782e2061a3b7c74b0edd4ace03392b2a3c717148f1511d80d6447286bc52b21ad4b567708f150b524892969c313061a0b4a908c5a724220e72968c46509714b3e0a28014a44b0f5491251978f161b443c442538b52465c0e7424d849a0c1412952cd89f210fa246c0330b3213041ca848d090e1102965c6710d254b2690590f709c5033e067813aa58f014c92087df23c94a9e1ea92a6a58b15ec1ea9250a58700a495352c18c22194a91fc595247d433e1a790ce8fc7202c3f1529783f24a5a95fc4f709714af61fe8424a5770fe421252b98b7e1c1a95bc61121794ad63088572a44b00a48ba90f3254d21be0fc92248f8b21bc3e2407f83f21c7403f9197a32e176a959c2cf22594ac63c98828a55f14ec25e5265a4ca0502956c53f25570fe421c52a990c221264548848a54f15ec8ff52a5894a2a22951d1790a224a8608c8470a53f004c098529d8a7e065a94dc1150a21475690b8706891f123c8ea529984ae073294bc5a924954a5619b831ea52703cc03c529180ce0b3c8dc522f8b2648ba947c5a707414a3600d807aa517039400a5289894a0e8a943c0a10a214a162d39212a507184c2885281a1e6476293fc5930c221d64329487b90f61ec293ec6f700f548162599204a4f710cc28851e380d212dc1db488580a6478a37ac527092d199e2d782570c1e073c44286668b6707dc02485b30e321bd2220c3f90a2110f621e850108811f760fb82b70fba01fa93cc665110b1f8c4058884900b22cc40282fea4ef17d42b952358b7648d293ac10d24e711ec0148120a4e314e42ab526f8d461c1a930c4a524c149b630886870cad49ae148847f024149a62ac83a0a4c307dc2da9261056a48aa480c08f12011bd603f869d0dea21bc3f1449d8e020b5a24cc49909ee1272923c057248d499e086847b0282137c932c7c510162162931c701097d498690f83a2a4bf16e4301525d8a0e140425c525b862609aa92cc58d0c0d495e182826aa4ab16f4105925387d648e2928c02908f604341bc814110361ef645087bca49f00d4098524d8ab2492e15a81cea493141c25c523f807248fa411c82f10461bd2923d229243e01fa922c3f9087d207640e847b1146214c27152438c1e18ba920c10d0281487e90f882ea47f10741ca523d8836105c28852358b1e48d2902c4ad0a21220629d85108f831f044409204910700d405e47af858a0b2c18f46638f5e220c33148998ab2464a44bc3e50c0921be40588988acb228c43785649047217444b479b803e11e490586bb0f36208a91dc5bb07ca48e62c78606910721744415237800605028d5c04900ff16cc8d5407d80fa000403f523587ca1802919c01f06f148c69068652a45f1a8c3ac86e2a333089418f46f7a3322072379c6f70ac21bca916c01f241548ae2da81cea45316c425183a2a44f00f40b65225856a1c8c14887dd23c9488e2d482b50e4e47948cb9214a443441c414521f90ba1f8290ec501083d486e413881aa43316fc86f92178ae219da90ac5770bb5484690885daa4270e84908d17f10e1483e32a920d8ae21b8a905c58508f20de2904c7b1101620c41d052078a72065a902c82d073d13061f39188897f12fc27f84c0a407119425e52018d4616642b951ff88f60de28fed1f3028147ee00f807aa3f300d48d851f7857a47928fac3a3027a47ce8f0882ca3e316c425483a2a3df4764025887900f647b642e87aea3d7171416cc05f076d0b5e16b830b05b147a637182810cb9479e15b81f9039e465c2ee47b3912a1eca8f2c5a900a6073a8f1c10d056a073c0a087df8fbe478644087c0855b06c409782a9855a0c0c15451df8a760e9c25c510580d644128eec14f0a7a12f26c3c3430a6645ba376c3f908751b9e6c28d810cfe361a32ec6ed0ad61b9a32cc65d0ad21962456c7470a3e02ac8b3862b046e22b43f5c8890fd52d9635a86b716c9476e2208439014a03ba3f6c8190fd947662d385daa3af16740e251d5891214428e9c09d0175474635186e4a39f1a8c2cc86e4a39b0d441a981eca3930d3c16851c7a38247248e3907aa397159c2b48676a393470480651c78e4a422a8e2d07f20f619ec83e487b901621ea8e1c59521d5209e45088270741008e011822f034947068e090810e46402a8e0c7270e4240428dfc6a321bd46f604e80ee817f027405f470f8e961e1a385c70b0ade1c3a8ddcfc91f9619ec7e351b98b8e07b28dbc34b22492276290852307311fde44e87f6a36b092c129821f017946ce3848707059e12ea8d8c09d017946be0ba80bca317119c357488f9146223a8add18b1f8d3f968ad8fe4a35b087c00a51938096464a8d5c2b7039d46a62da83a0a05740ac3918721203540ae81587272159469e02b83a2a34b1f5c448c8811121468e13e831e8e2f1c6438b9016a343170c2b9519f902e1e9a8cec5390875466e02c917291ef466c47d86b311ed466e35a86b71255466645187a8a32f205c438484390ba210a8cad17f1075464e1d080792323209c45087a6a31f0874135518d990a0a34607484b913a212a8c5cfcd0e2a3f3a8c4c033072d461e2b9874d0d5214428c2c5b70c05460e87e81a8a3030d041ad489b9156)) (q (ReplayFast.packedGroup 6 0x20b48bf913910e22fb40838095123237140f784570e4e17725f6c4e10e4e3712578c88900ba2de42a1809b005a05a477a8107012a07bc7798e6b1dee01442528919073e20b48bf8ef91dde44e443887270bba115c27049019ce6128c73d488996f2150c04d816902d6041c4448dbf1b7237146e68dc11b964be46e448899dea10f44448e6d1e0e38347858f091dba46a42da84a5021a20a448c88a9220e033441b8af11e0a19c491f8b8b0d023c32444cbed009a22247708ee51c123b8c25285a7021a1c9c1cf8919105a478489c924109c20abc22b8b8b1152033433889009113013415a8889167607e47928e15235212946a5c82d23c24902444c2b5243e3c947918e110e4e222479392d497db39cc7388dfb1cea39a439381f90b5246a4912917f1cde21c491f92151ced2fae15a921e96f3017c87790bf013600b4083821101292cde21f8ae987f229b605080bc923f3c147068f0b1e1248bc912490195d204e457845458d1618022a1c5430a89228e105805d01291f3e2dc873524dd15169778ef48a87026c083802d1dea017c85f9167012913ce2e181eb002a11d6141811a856747bc777409b813605a477a82b308ea352c6e38dbf1b96102459b8dc9094a2de40b58db908f62e0c29384950a0e108223ac16b08ea4b6477a809b056605a44599223092a44cc77b816b25b2150c02684f3094a2de4971854525ca24622a2c4a502d6023c0c78a89169e0b846b744f39e2a35ac2798e108a87355c7378dfb09e7102423d8b7688eb3bd40b4809b056611d4279804d087a4b942a18f231e2e3cb46b680252586169c90d4543856613cc026816b1de6129448c808f0102353c2e181eb055e35ba279cd571cea39c473785a700a2009490d92c288eb3bd404d82b302d2017c8f590ef02d60b5c279804d0a863c5c7968f331dc611d47844543809a15142a180f51ad2359c6b884751ac5151679d8ee5057a247a2a1c5431e0a38347888edd0af60af42a245438a863b7c7048eeb0af60ae42a2c4a724a1150e15a81f9120229b2279ce751cda39bc73d8e690af6013c03f44758af601fa159d1b300be42fc9708f1707a23cb204dc1691146352c92980331dea372c04d92a51b99026e6df8beb17da00cc59b8dc900aa12942d383a3105220b48f091391b9e150c2a2816b1b723714086802124821c9c09e87930566137c04d817f08ea1f3c2794dcf89c2136c39084731b9d2cde6df805f23d643bc6e88dc1057a129c16b8b36914700cc45192a58b1e0e541cb92d925d5247e2538b368bbf0e541c98599092d17762ef85590bb9228e0b588a324a605a477a843d1de601446a7805d0b86247c04781eb055e479e7358ef71adf12941cf882d23c24904705491fa5ca247a6a7c16b1a9e03d448f808f1ade39a47728ee31dba479c9524d6f80a246a441887e31cd63bbc94b8ef89a9f355c6b78d631a9e359c6b692f983f20ad425292c6a5ef165495d4b3b9e123cb40fc8ee29463124486448a380be4b6c01983b70ace0e541fc843f0a7214fc27f83970a4e101487791eb24a605a477a816b092e084416b809501e2063c4518e6b1fca2cec518522fa45e3c4438d8f0a96772e3409c8b3a91470b5c10884730e261d0c8cb867908ba210489c8e6b009a228c26f92f9094e4bdc50348a39e123cb479988a31dc54be610884df0272129c53692f7a3de3c42976c71d11454b6602f90bea4a74bb402f808300664b642c78397072a149c21e85b724a6181434384250a0e185c2b986c525eb05ac24b52f382ea4bc60b98014a5df3bcc1e18ef6a5db4b6485f80330b1e0e541cb92eb82d6149c21e922307f216dc24b84250d0e184430086c50ae54b6696c8ef4985b0ff40534c2b985630b428852e988120dda934d26906ed4b9e2c586870c094b9607a8d64a5c73c142048d66a5c30f6c1e78f18a27f4b742bd8029227d3c9e91f8f26a5bf100421f52dd8af6176296dc5c1076d4b6677b83db1df1487e8d4921f24554b0e204917aa4c31d143518742a49b16541ca522f8e3e1c9c79d522389fe141c21d51f5880200528b3c21121de459a6e7c3970b32373a8b3d1671e460f1479651ef9df2479e0fc8edaa3ab170c0f451b3a3663c8c1dd8f16a3670f3c1e18f14916713d445951718a721bb28b3c3db07863c92877c5c9076d42fe2dd83b6916713e421d48ad8b8e46ca246c3e70919199e0278666915301548fa479b87ae1e6a451c5a923cd22861e691ee80ff16a403f48958b7e47523eec0490fb9223602b9260911307e49114887865a22b2434c74f217d16ce15b85b290cf014c92647178e2a1c5a42ec74722cd216e3a5917090af149c443417982de05e20bfc16f02fd05f60b7817c82f705bc0bd483f8e8e43ba3aac7470ea91d5e3a38756906f0f5496148198e6648ba3e7c8190f9d1ede40c87b6901721a443348039016200a3d8c80b0f6120d642e8856905f217441747c390ba1f0a419c889106d202644488328fcb22243f247b591121ed23cbc8a90f2d201e45488348d4322cc35047f3912a20fa13dc8a304f51e3e450878e8d43223435044f390b613ca17fc80905fd1e5e40382fe84f71fcc13d40078f2e001a3c7c78f000d483e3ac8593241d4b5e2b88654a457015c915518b8e9a462a011c583004546a602b91a89aa3009c6a840c582e203123b6c74b0ed9) (q (ReplayFast.packedGroup 6 0x4cde983828f00e54cce2c69332a66b00ac98390fd2415431e03090c6a52b1ba4371827d2529044e08982889057018c415407180e201ea999c5b70d161ce430152a7a4fa482a37bc01b251a1bdc9534d6788fe359a6eac00b014637540e147b380c61eca998c5a90e4e45d2997c03908360e528ffc01b07ae47fa996c03703814cae406835e83430a340d053138b3a4c4a994c20903854c9e18f93258d4e0a22991c59d007e486a990c03b0b360a840e1531f80720e4a98ec59d007e0e6298dc01923254c66114831e8c3318641145317822a11c298ac5710ad21ba2949c019008a4a4a038c07100f94c4e01f83969e773cec0d353118b120ddc0d28405045602fa413c8270fa128c601e8a30a45f0824917530f8b1e4bba93dc42d24f54c3608191d2a60f0a3c983530b8b1a1ce430053098b120dda8cfc5af003203cc8cf53078b0e069a974c58925d14c162d6801901f2464a981c12d054d4c061fd861ca5ff16ec30252fd84fa0b52039c07305e13cee79d8120a5f716bc02480f7233f095c03c919f03994be6033922ea5df0f941ca52eb8b9207a2972c5ad0096006407c83a1232201da910c405074248841bb52e386ee43cc2ec52e180520a340d3524b80a6492a96ac59b0385452601583bf034e45248ec52c784fa0d3c16a52c589ea12f2961c33521b94ac609690c4a54b052408d5297841a00c402e922ea51316440e0528188ca2202934c02b0b1247fc14688250f3a069a933c28d22ee494e03982f4a4a312941e183a28a8b16dc2a2522f8b7a164490dc1eb03d2070c86781c0a42b16740e151f3861a093a8f7c59d0381215642a882c8043043404c80212562034a8f3c031037946ce29d9244a2cf017c1f480949e77444c3eb4f3380660fac04a4429809207ec9464423884613e42144edd80523b72499c5c901be07a2497c92f126613144944f2f8c921a4a41ec57b250235aa41dd13307f213d421c482b84d2170c0f647b384d24752386c46f0d56046a129ce6d0739034e02a928881371b0c2b9407f9b8601fc069820b00ba16f40f582af01360ee40b5816904a601448f344f3804a102422e883d1076441c8bf926881a71c340288ef50736026c1dc83ed0066034c9728ef91dee117c2d383a1105a45fc89c88711ba23bec2ca841d073211cc0b484df094a39aa069c0d31e5a1c3404d805100fe13cc2e1805d0772024c0b5816903d6385473a82af094a352c1cf44f39e5e1c32069c70d0736026c1f68f2f0e1a01fc2e1805101360ee42d383a110561ecc019839b00ba024c0b5816903d209540698097244613ca797c39b08793c9e33f8efc9e3f09f41514f1d8b8e07a26e5c28523151c367798ef700fe372c88285c9055e026c1f3870d1df1371611285728e1b1c340b5809b07723bd40b48dc49e2313fc283843e9b8b3bc47778e6b1c1615ec0268837258a208488384a71a9e444c4398f0324ea0a4477f8dc5123e175c2d18efc9dd74734578470d8e4e1c843864ee58db21b5c1cc4e178a0a143c21d4d6389220e6259dc56d0ca52bc629f81869203186404f82288e1b1c4c917926f1e1d117e3938eee819f43cc2eb407f80fe370a064c7371e0501fe76d809b077205a43868ef51cd6372c0b5807f07d60fa404885b523523bc4414882b105a20c488387f323c244e43f180cf094a382c064845f1dd51c3604d8ef502d205ac03f825387d23bca03fc3b9056601fc7358d631db501fe76d82b30772013c129807f1e3a3be2129c04f07723bdc77983e704a61c3477c48a98b6e162c3438602819f013c0b4816b1e1239cc70982b5021a00a40e880cf0f25117e3898ef511523b9422f84070cf2240426d843d08f646142c58e16920312944808dfb0b722bc430148a9899a134c49388b324461252064c5b5009e04340148793019222a203fcb3b1e123cb4739807f1e213c7691787130e4e1c847838f0f0b8a49ba78cc40722f501fe15a807e9e233c8c1f38f169dd711ec26f4ee5a352465422d4edd88f60dd273dc58d0b721cd43014e7187f2107a736d139105936fe91484a31b7d386629287669c1b22cc9384dd18aee1a042eb4dcf8b2a0e626dfc82d227213826abc053252d207640e883684a7094c78c8f3b1cea355c70a82bd24cd094e2d48dbf0af648941298dfb057a38626dfce6f1e3e383c15e84a7258d1c362d48dbf10e2205c0b585a90e1a4a5c73792251bf5372e049809a9b93148424a4dc58cfe3bf47808eff123e3c0a09ac1350f2536fe2ed85dd0af215ec33f8f1d1e363c8448fc6a30e664ae2386cf0b0b523c247828e0d123e20dc91285c510361c4c39088171e1e073c35182af0e1936e6291841e80ff15ec03f8f330b52094c0e787130e46205c79888710d464b7495c867f1e5d35c62bd872704a535be093811a9adb15e439185da9ad700949614d678b0a0de26b1cbeb1ddd355e79684a71e75353e77b84a71e012fb629f8351030d2de601988898b1e0e522a1c6710879026e5bc8543013600b40b4888917da36fc6e58dc9094a01540b581071b72228c6e28dc1056a16d492091f307452fb64448b790a86026c016816902d6041c4518ef31cd63bdc02884a5073e20b48f08eef1db6382c15a924095e3163c2c68e6f1cf200a4905488996f2150c04d802d02d23bd4444805d15e236fc6e68dcb1b92169c25280550746) (ReplayFast.packedGroup 6 0x252a1fc17302ea01ac00a543d849650ee28784fd02ea030405d8039083d50de0319436a873080c03e543780d610eaa1ac3b900ed50ce860835ca5d701ac97547eb8fd6204aa18c171032d50be02f843aa85b0d5c0cb542b81b6042264fc3c72609324e2c58604911b0f2c4464c8f8b6a0e92575c5ab06321414187850b17b6323c5f880f3177a016c02e805f182a09ac6268c5509761294512cc35182a0c3c18a817118860b4415a8a25019a2baa647c5050a160164032806300c22ef46268c35182a323c62a84bb079612944e34c8f98aa0ee44468c429913322464f83bf07aa326a644cc8919260f246474c9f993e0ef465d542982aa509e38082d4a84b05cc0ba80330029508e18c830f02ea05c4077843504d9508606f8108a833478c0b6541582aa05b29fec50f0a0a110a974c03b27f94ad62878505087101c600c8070a323012c1d15175854204c23c8c611234116aea0a8bdb0b56316462a8c4323222ef400c820307c201c43d491ed220e1f4c43c87270f2231242bd920b22ea3b7463285a10b4631a42c986a3256a31823c8c17302ea1e4400a51918b56316462a8c4323224bcc0198031005e31246128bfd03fe49a28c8c3db18a13b762d2871b0bb523d62bd857d189200fc612479b836a09223c8c03f007a30948bb8bfc8b5705cc0ba85ab0029183602581fd00f516ae8c88c491dba2ef462a83d711ea07bc00b94150b1645f497485ab0d0e184445485730ca61c4c34d87510d8631942c2879a8b573154624858b062a142c63094190c0631b439c873718ca1abc634858524161a742b985ab103618343c852e98a1e14142db85bb08713b768c88edd18a949b62b6865a9dbb31240178bfd17b613f4285847b092a31448be840913a123d68c88c49002e50542c58319060e315447a86870c223b745de8031005e09246128bfd0cae162423d840506f620943ce92e118853b7647a94150b161844343919100de31546248bdb09fa142c628917d08124ba432b8bfd008212540d6847b152523d662a91911892005c5ed88f5177a0f5c628840925d22ff49368edca5d30f5c00b803b184a4ba4936c8250f6201c247ad191189231540178bfd08f6142c27e849500622f6c628917d08122a4c6128bfd06320c1c187831502ea05c4044820b04da310c15180ef051a2fc407a88f4a32350545ed8319060e00fc0198249184a2ef4a0e8033177a005c62a926d284216f42dd85b9186a313463484a3232149b60198bbd0b160ee41c083e518a23134972926d18c150860198bbd007e309462a801718a203e41ee807d0f521f4c636868d261631949838c42a8331a346365415a5e631745ed9419189200cc5de8c55282a507e1ee8c50a82b00cc5de803f184a005ca0a941d83fa310aa0ad415004550665ed8c5d25e6143c27e850b06d610342139419045e309401d8bfd18aa1254a0dc47b13a1506627e850f06d6109c5ed8c5d081a0c1c18c824f12e9505e1dc807ca82b1f648f68070a82714cc9f554118b7a07a2a07c34306b948a60ec821690b714a419b885a90ab128c42a9228a81b17240359322a817074c10b5409825a05b248ec4d109a62472a03c6350c8215caa02c5950b26124a1adc51906b5500e29e870102be12f22a1c3a701da150a3fbc7f7102150063a786170a214ffe1c083f6a7fb0a849ec53fb844609c29fcc63f0c6615ca9fbc6cb0dba15ca9fac56f0ace1ba29f9c54f01f61ede3db886aa7e301d407f53ef875a0fb29f6c5070a0212f29f5c17f04731eec2a5423584720bec11a53e9869a1e2a9f3c3f9084d4f961e983d11a8d41568218d2907be41529f1c0db076610f29f0c5670ada196c34953a1811e4e829bcc305060207549bc53df8b961d029eec5930caa4f6e2b886eaa7b3166c0e253d783aa083a139c1d9041d09be139830d04dd4f5629d93d3829212f29e8c0df0ce209c29e7c1d305ad4f360e993cba5a609b29e4c5cb0e514f1e2e381e6a78b146441f53c38436221a9e0c46d02354efe0cd82eb0ba23c2a9dec33322154eee03181e4a773441421e53b7a3c643bc16953b582464ece0948014a7633e7c3ac8fa2a75f100405353ad865a27329d5c5970381485e2b79216a753147c3ab53a7822a4e963548470837f165c0df429584f20b7c14a53a3837e166c2cb876e90bb147c42e53a18bf608629cfc773273b1b4c3b5539b8802035c053539983ba47229cbc6430c6e15ca9cac6110b26194a44ac2d105a6055444a539386561ae43aa538f81664e3a9c8c1ab05454e3e0568014a71b06ac107538b84fa0a9a9c4c50108494e1e2ca839686b70d6c865d0cb0ead4e160968496a7071fdc3e553818b320e529bfc5c303cd4df6234811aa6f707cc7a5537981b209aa44fc7a3113d4dde4538754a6eb093c9b9c24926e3165c0e1536f8ba21a129b6c75904954dae0d582a4a6d3119425d5367876215ca9b2c30b054d4d8e0318014a6c30ecc0a984bea6bf191c885535d915e202c2a3535b8c9202dc1275359899a153a9abc31304954d562328492a6a70c3412553518a3a1acc3aa534f8b3606fa9a6c249269708843295349892e4d1e2499345807a49329a1c5930dca15c4329534183a609aa6dbc62b1b6d4cfe2c881bea67b1ed43e6519180920f2c2da807b23220e8a99dc591267300c40e052d987d24b6244bc58f112d)))) (q (q (ReplayFast.packedGroup 6 0x43be03590eea3af00fc8eb53638a2e112c2a65357a28e48fc1245341866e04b436f82a6a67b074c8e4532386a603b40c3531b8db2125a97bd2f708414c4613f91f897cb075c33790e8895714cc266813909561544273823897c72f945f1851097db057c5f653058a46155a8afd15f02f94bee17082f6a5df05fc99e80fca1b343641b452e187f214ac3288424a1a3131486852b5869e4d02949c4f509fe48c636c9384a44305341a882d0a41f1b4c3b4520986260c0c0d5824aa3f309b4138809d26c547de19a9357054945ee19a81ab26ae4daa8a6c44f01f535c603191b89913322421f4d638ca21db264dc7a502fd32268de8065087131e601b8245038931d620a84190a2131862c9879098bb007c2bd85a700f622843d487a7220e45fc1bc84c92321314608191f8989300f46b14441a5b214ec1f4858f09822de42938465088130d62c783e525de01ac1cb90bf1803149c1fc928097e307e46b84bef80ba171c99146f782e605d437b4bdf8b2648c248cc293034d234e2e4843891330df41fb48258da21daa0e6c06102c504d620489608087010c5de8c01289a317409a83b9039a16ac8d788d3083a20920e6c085026b141428581350b562bac02f805b0976073462c8c4d182a315444c84a51231226662883c507b6326a0e6c1350b56017c62e889900be073209ad44d18ba48fc09a92f300be01645ef8c890b6e4ff25efcbef18b904d662e944d247e234c09a942f012a2f7ca1f821097bf31744698c89104904d6a2691af18ba05d405d863d026a2f7c5f8889925692fc6a2692f297df234c4124bdfa89a228c28783190a0a0c3c02f942304d619dc21f4bdb82d212f2469c175048a02ea412cc25189200ac46941a5805616240d241cd8a1e141402c8442826b05d405d8649017901e603294228087010c62e813517b6318403c88990b5501e662e8079104a2f7c09a8c4d039a143c282923f1892234c081843a91a7306462e8175017a02ec202822b048a30942c488d297b73174412807918a22f7c09a8c4d039a012c60c81750b5a4c148c983a117b603c407b8829247e02ec5f891070fa6312412293111849209600c882517b5234e1bb90fd034901e66288c5d026a31340e6804300de30641f780790b562f6c9828c61113316dc636850f0a0a31f4075843a80f331745ef8135189a07340258c1902ea209420e80c3235e08ac12280f1184a01e43d487d3113206920e6c3c718a104d609a941f18a904d65f7806517e22f7ca1f8069182a30d4024806f183205c40e68aeb17b601f400c80990f5204241d983ab123204d446941cd97de0c3c5ef943f063201941358c350092010c2dd8c5d1832209403d87a7102e0734630861117fb1a1c33b4befa5e62f7e00485ab007231245ef83d718a92f7e00485ab006a2ff401b8c250072312460c8c4324d23152413c653017219523cec58925c1010e62e8bdf00860ee491f8c788087010c62c46f7806e0052021cc5117be1e748bd8043007200d460c8c4917fa209c5f880450dee3152413c1031832317421a8c610b4619fc96e8873220e1f4c63a88270181010e5ef917b17de47dc60c914d008547de62e817501e202ec41390fd18e9010e0218078a29b31743d4910718e9010e0b98175008600525f7c79d287e45ec5ef8c1902ea030c8d7822b01e247dc8a687d923da01e4024804502062fba8fbcc5d02ea030c1228c24a2f72f7c4128c5c8f3b2f7c62e92b50c221e7247ad2131ad91e7660c8c5d02ea313402585a70f3a209403c87a923da441c3e98879104e31d40618039006a23d46248bfd0bb247641bc8d670cf21c4c2398c65241e511a63ac405083a31448bd8c48904f306462e822b048a4534612482582ea31d23cec04b18ba05d4078879d002e007c05e841d18911e760788c1918ba05d441380bd0176101420e8c5104560914624917b184a20943ce914c904f03c42d38c19006e30944138039189223d42d39220904f03041158827229931d600b801f003a3124612841d048a030a5efcc75189a16ac0218aeb183231641e685a72636169c1e6920928722f7a890c57b06ed31f630886890ced31e662c83d9189107362d781cd04ae2fc263ac30f0b56019418c806b04d601a460c8c5d186a2fc462c8bdb182a31442d4801907be4bec9498c610f521e9c8f686110b82441c40b88791ad647dc6248c69240231942bc85d90cf219da61cd1210ead30660108c5c97eb31641018c42804300840f7850f0a0a2fd448285ab177a50dc61a81f71885241601b890497eb00845de941d184928962878505087d24162cb8245038100860b4816b289651345fa81ef289a008460088a3012a016402f8c35182a141428584bb062a0c3c1688319056a09ac62a8c4d17e21294512890480432fd401088a300ba041c2d5402198720084600c107010216aa5fac17302ea2e0e0428014804330640298c7d18021414285809500b2017c5fa84bb18ea12942da8b83247e31e45ef83c300412e0e63e8c0109fa142c24a8c7108f60ef45c1544ba8965136004802d0b55512e62c944b186a07e4621544b82e605d402e8014a8930fb404a5447860e13f432c86570b261daaa17c50f0a0a0164a17544589a6253a42ac71f10a945d624891749e77161c1498f3a90db21b40d2544386320c1c0ba80bd018200dc1255441805a) (q (ReplayFast.packedGroup 6 0x57b6293841eabd7173c34255e98dae1b1ca2555e78b8a1c22af2c5c70e11578e2fd8698abc3059415155df83fe3d2a98cc50d014a0ffc98c55dd8b26163434755db887e19b42b994072bb3166420f55d789ea1252aeac50909f61252ae9c77f06d1457e29a915eaba346f400491b0ab874414221537bab863be49bd8d10ab87570c0fd82011db5573e1d895b0ab9b016402e826aa73305449cc55cb86260a6412555c981e6341aae3c2710f2209aa9a9d35306d1571668c8f5103e63c0aae1ccf103ea33eaae0c399263a00e412455bf866a06d4ab855bd8b8619daaddc3350dba19343b455b98b7a180aabbc5b92aee1c22896c4bf00ba44b2adbc3a9087956d63248694ab6711ac37c86c7295156c69cb95afa94615caad6c3f92b1556ae39c8782ab531d343a78572ab4f1e0c1b455a582da0a843a055a384fa0b42ad0c36d2075567e68c80591bc956768b9831eab3752dc5784d4d8c7a15ca672cce51a9a03e46ee55858d1610f25fac3352b092ef65fa8bbcab332efcacbcc470406316a66acce519aa03d4686559587f2110aac9c5e50ae556466238c3703ee2efaac7d173237a093aac6cc7d097d562e1d395898a7610e2aa8d5511a09561e29d952cab0b06dc2c682a4ab07171c03181e8ab0316e4384557f80b2025400580eeaafb30040b1557b8b9e1a0aabcc4710a2155de2b58602aaeb0a5c18f41878a7e52dc0c3843f029647d2ab9cf611a0a07f47765571805a0922ab7c06122e555b6a4b85bd04d955ae02e8f1caad309c413585c32acf01740f555659b06343c0798ddeaac70ee42ed556184320844aafc05d2371557623c8ffe855709dc155555b843a44aaaacc353219950be321942ea2570d4c89555578e02057c16a555586260a8aaa9d22309754f1e9e3911d03ca019c25f555199f207d46a3545384fa53dc867874d28a5553e8d286beaa9b0c4c155554b864e1d52aa4c80d05ed44ae338912aaa8f191c3b8920eaa8b0594991545384fa433c1a7874f28a5550e29d90eeaa831b64a9fc12d0551514619a9451054554f60d5824caa7717e41fa55398dae06cc15455378c920932a9ac6c70e8154ce1d483eeaa631dbc9fb952f844a528aa96d499097554ae314936eaa530e9c1f755278a6a430aa92c1b10551548e30f8759046606641525521a476108a904d1b52412547e09482a2aa3b19143b6551b855654668a38498aa2f0f9421e551580721252a89c16302d95446a7e8196aa1f17fc3a2550d82d2502aa85c153075e12fa988c30b06264c42a84c6710d2d541e29f867129fd541627b8507084d540e2fd8690aa0304b413f94e2a9ff03b492254fd829e4c8aa7dc40d1fe54e2627a9388a9f31d3c110831ea9ef0cd40db86d7054953d619394c6a9e717e43a052cf82964b3aa78c3a707e953be02c8094a9db189c10d8232a9d705ac15454e98dae17b43a254e7836e1b5c15454e58d624b92a71c14526f952de07494b6a9c30d64a6fd0c102f953760d58210a9b701d42ea8204a9b30d1c0bf54d7914e1d5a945c0eb251553560b9827f219952c607394b0a9a706d409482a8a9a33df476382b5202951be066834728dd519e2809466a99f123c15354cd8dc60a9aa65c19729930534991547b8a4e51eaa63d0c106bd51de2fe9476a98b0df421154c3855253068f78498a97f04cc0b654bd829e065aa5dc611049552e619a8313052e0922a5bc0e3002952d64468fc2a9670c4c18282a4a963038400a54af836652b60498218a957048c00a54a985021abaa53c2a5054e00ec0e054a58eae51b6a3688b0a9470ffc30e54a184fe0052a4fc52706fa5276a2f8492a9370fe464454998a0e10e2a4bc26d291e09c2a1dc4fd0a1e50ec212549580720fdaa49cdc5063d524601b91d2a91f018c0f5548d85020c7aa45c28105555226a2882aaa90f21f43ea548587560fbaa41c31f044215caa40c039073151fe3548572a8fb03d46c5547b86fa107a114c0a3045151e60da824ca8cb149ca32547783a6024c10b547588ce124aa26c62b289951ce1109300a1ab0cfc86a54718bfa1a4aa37c53502fd221e193885d110e22c417e946d8f460d7aa35c351063d51a60d592090545519e110861ca88f17f4a23546586fa39c2a31c13928c314d40be545f8a0e107a9d4c625275151760968498a8b706cc10c54598cd61a42a2bc27d029a0b52a2ac37d0931514e2b9944f03be0b4aa28c31304a1513e37d86ff0ae551360558236a89719a43368572a88f024ca1cc1ab043150de29d843ea85f0cd40db9423843a092a9eac3a7097d19ae335866f0ae537560ba8dd489e70eec27950d98696436262ec3bf18b92fbe1038bee86b70c9c1ad460d879618328a4c589229120f61e2883ca5f3082497c519f809e467a40ec3d510392fc61ea8bf0a5ef0fe497b50d18a62434261ad43f186924662c38918a6d711b49ea4273810609ca998c1f926614b9619a936a88530f8421441a1804e0682928c3c725c92ba601a8ae892670154928474980d624ca350c7490d41507e29c9244a83b14e4982520f866e483a9fec52325754c26015930898fb16fc63e53938a3a4e4a44bc5bb112d48b61eb922c9acf00a46b353298b224ca28f8c05523e140ae81587150e3a1c6c80c53238a7e4c8a63cc59718f131262cc8c48a3df00fc8f7533b841a4cea5bcc3eb16f1) (ReplayFast.packedGroup 6 0x5d5e0db858d23ed5d5634685f1072e108a7a5d7551e863d2c1018cfaaeab5d5468881f91a0d5d560fd81f71f395d4e091812925155d4698e933b07dd55368da824d049600d4aa6574f895a49eaba6c42d2dc95d2e0a784baae930fbc0b68129073149467dc8fd71f8a360c9288d0eae8f018403195a2ae8b17f4b9ad73504315d0e28c954a96ff114c5bf5741a9420c7a497c927074e245e48e892909ae245a493c541125e13342698926ae7f1af4b0a91e90b261634349573d8ade159c371573b89f210e2a36c32728da552ab9cc06100b205b2573cae728255ca67e78d0d1e8e3f1c7cc871d0fb92b9eb948347068a2b9ab9bcfc51a1e0f4c7d65735a63a0fdab99cfd51b0608bc77b57318a660d0c64d572f9fa6343c1e68fb8969b2d345b184d116a55cb67ac901703ea07ec78480311a3d289e17682e1144d28bea19817e94470d1ca094a05940a28bc1728a22969b135c2698b4cae571134542554990d61e8c17b4b9b8a32145c28a8b9aa7d70d0c0bf8a7d86c65522535ca6b14fa281429a834527d55ca6299834327d55c9e15386a3299b580ca6657259016153ab91c011001204c2b2bc6c52cad30f61fc80b7187957ae22395eaad1714a4b45572183363c0a9edc59327b6194ab8fc15103ba0b5ab8ec58b21d55c6e88487aea187165c0e24af980ce07b253fd1d7038a165c20f4a738646430a0e6d7150399298e57c8a7314c60b6c53f57198d023f4208bc2c7022d5c5e01691b0add301d4b74571580260044077547fa8fe1442b89c43507d95c46144831eae1f19343678768ae1b0a3c1468e36822f045cb84570b8362022c10757098d560a22160c34505815c1e2c986eaae0b051c30c57038db24c0ab80c1f51a6d4bbe06692eea53f4a7c4414ae19556066c57041bfa69e06fc3b456ff86660d24b20482586662092b7ec11726495bee406960cadf300ec12456f7add61baab7ac3b300d95bce191835eade30c9c3ab56ef880e2deab76c46b0a215bae37c846b09715ba66878d110792342ab73c6f90dfa4e5ab72c5c5230d1206231836d09015b8e10d83290f2d5b862b385972bf55b7e37e83b1097d358e8bc86ea8fef0ce46b142bf84f20cfc1ac87f7057d5b160d696c4adbb0ce4361876aadb743041ac56d986720c7ab6bc1190a215b560d7824cada7166437456d1835e0842ac9c5f12b255b3e2fd8216ad9b165c32956cb8b324a52396c6f109921cb2b64c33106d15b1e35386e4ad8b02e412456c38d5a11b414456c186721944b2a90d6ad7f59543b456bd850a0b4a966c4f525995aee0e9834f21d15ae623786aead6f11bc08d56b585121aac3a056b38e9a0a1c18f41438026003405e413f8286001409f56b18e9614a4232927b09755abe36890d6ad5b053457856ab835a022c10c48258a522092b54c1ad01720932b53c02d01795a962b38676ad470a0c16a56a185d20d72b4fc09302d95a762338710ad2714acb49569b806a00b40b6567f842259fc10b56998666591ab4bc6a30e115a5687788b2ad27192c3678766813714ac3b6876b0c72192c04d569186920da2b47c5bb0ae55a362958645257557d6295864507f257d2b45c6d10ecd5a262dc82d6ad0f17fc10b5685a56a0c4c99e550daa1a4cf2b41c21b068209643cb81c704ee488230cc2832679098e1318618ad03031c95a567f80624f62b36c5972cd959f60ee826aacf70b0c135567985060c7ab3bc0372ceb16440e156738d8a462ab38c16b07ed59be0b5811aacdb00c40e1566b8e02055424e92eb097d59a601b81c2accf1644126566582aa598e29d9202acc3163c24c565f8b1a1baab2ec53f2405596e36a8744acb3187c9b75463868a518ab0cc5670dc94e0e1a99618a42b16e43884b2f807e4852160c1390a6a0b049c1817c95ff16343724af995fe2be41738b2e95ff0b741708afeacaf1b542b95655849e092c01b92d48d83140421046bd806e00d4151455d8d82157435e4233864a08caae4cd7d2b92376a221c6130885594e19b95fd0edd594601e82a2ac9f37bc6d180f31a69593619b93f72c970a9c01d82a4ac931f3c153551f8362547ab23c34b06d1591619b86df0a521dbab21c16b2c7d59063ba8368884f149c2138507093558feb108031054558f61dc9308ab87570c13a563b8ce24912b1cc1f91a0958dea468572ac6b0eb41fa4359867e0d62b19c5910b1a0aa2b18c3a72aa714ecaa9562f81da19c413753b9a77209bab16c4652c570df489156298b261952b13c223275d585e9459616ac4b3e7c777822f1af9588e1008d06ac430a8cb0181c0ac3f165c32a51998e9e4662b0ec6730cea15cab0dc4650a4e0df4249415782ba055c00a561981da4c8c7bc806704d5585e13793fb03ba0052a46c74d2919585601a803705513de6138826b0b8607aa672c5271ef11866051861899ab335467280f301ee3602b09c5fd0d2d5846351860b0dc5583e2368510ac1b0c941af560b8dde1ca2b04c2a72c06581e8bc86e2ac0b10fc21e936787fe4d9aaabc3512aad4cb6b01932d0545580e151859b054d060e0c192a2ac034ebc00a55db87f210fc33495daa8d709f4a3555ff87f25762afec2a50b2e529aafdc211043201740f655f98a5619143b7552582525492afbc5fd042d08c610d8230abeb4aec20f95f38072474aaf8c5f90e8957be8de800923a5))) (q (ReplayFast.packedGroup 6 0xcbc1b2818b2fa25f7430f868d0c825f7c02197cb2b323d2c031972f2212523418f86e304fa441441d975326260aa2befc541251257d43c3832f2fa25f7430f868d03160d94bef57e18b92501abefc04312d656647a59109063e09f48829250afbb0fe421295212e755f667a588b697374eec78e92fc923b031c48e8b9b1e965f2e4af84d712cd2e6e5cd8f4b14ad2476031972e91c324744705289a5125f263bc97c0af5f0554ad15289869a15043c397d7065e02fc1b2818b25121a4c936920d2bfa0c4c13e8281291e525c38497832e6e4eac9bd88e716ee55b608f8966a933526426152898a821e1c1a6818b06ca0cbc05f868d2f920c4c13e97cb2ada5f2413e97d72f064eec94497af05365f64bedd72b11a15f6677a97cf2fb15ebeb1997ae96ef114c2268b7709a62df2beccfab1f3234347e683d726695cae229844d1385237e46f972b11b95cbe0f4856f2e5d5f5e8a383910f2a1664154572f80c607a49dd856704fa1b8ca534beb9f363a447a58f492e5e2fac7dc57d584fa568c16a8209221e0a92be9d7690d255f46b9f91d2af9f3e6468681f71e8d5f362f281eca41b164c906865aaf971a4c8aa9736817f5cfc05f57c9af8e181ca53856f0dc55f1e2c6859105495cde7e28fad2e6e343c6c1840901f22452be1c68d083e4a762c78396869b0d342fe943925395cd601e82a8968b2d1419f8a3f15be05fc860d0c12c19581e192897aa9133a9480d82bd1eb14a761a685fd07ea0d342fe929d043206cc0d886930c3e010c216843307520fdc8a9931d0c6a501cb729534a53b0d342fe83f5069a17f4349861f00860ea494e832f042e5cd431a94072906523412f8228a9070d241a5911ca53b15041a685fd0d2610b421983a70c3e010c3c383370ebe1d64bd982a71a02065a5dcc5170a2a27421a6d6072a760d32520c03f29110d36b03834d2f8629041f886931e5e373a520d29d0ef25f0c1a696070d1a17bcbbc836503162ee41fc84392b16140c282852f29065f1a51cca41099a134c51c4a419476131452057c793ba152c42f836312a627b4ae5d4631361520e19a90cf2e8e563a52bca571446283a94ed7c3066a0d34b03973b0a821e1c323876f0dba520c1f8839907f24a7421c54838a821e1c19a86472e761dbc36586dd0e1e178cae597c72906027473880bca9070cd4127830d0632520abe3c39907f210e42829483061a56c2ae5c3352b955f16031958eaf87581c1fa834d23a6581cb9d868d0bde4aec5dcc39907dd2ed613f816293bb27745dc84c517690d36b0383f5069a06d419a868d049a555612580352aa90d36b0383f50a82581cb9d868d0bc617bc1a6952f0ae65edc1408787065e5f0c01e803f05455f0eb0383ee869b5cecbc181710a7e10e485e857305025edc3c3832f069a4c62bdbc33727ee1dbab9dc4f52e755826bd99608af630034bd856078a82581cbdac77f2f69581e1d383a9086610b42a096072f820cbcbe297c30d1a5edc1fb57af83825ebabdbc59522a60e64bd997b6af875f143bc83a700ca10cc21686930bde48ecbe157c5a87e01e2be1c32f06ca062cbe184fb0a5a108c04e91d3237a528486657c3af6658240919753002a563c05194a7291a1b8abe0c5412f6b065c6808ee2ac0f0e9c1d48065086610b42a081292f820cbc3bc973f0b56581c34997b5054600fc1fb56078d1a17bcb0357c1825215047718196af7f14ac20f57b384fe5ecabdec3a7144d5eee27b94a8af6b003414097b3280e14b2513c00d0bf21dc41fb93ff0b2a14b4bda8309066a289c28857b58ee217e4bda57b98c7e19141cc57b79e5e501c8bc95fcaf6b00349ff803d007e14b4bd982a2ac0f0034b9f95210a5a5eccb04803b2c0d5ece18b82812af15ec601f8f1f02c55ebeb1091e905515eb6bb0940eaf574a4425c57a987f2149caf684250716474abd3d77b032d5e9634685e50be254bc2b957a383620862bd0c5330f4a05eabcfc1b100815e7634685f12b5d2da635e80c2969f2d3c26b8b68af3721ac3d182f712855e6605a80149adf09fc6b757978a3225a299cc59726714a9613f92a4a4db159c9365795890e49eabc9c34306bd5e46126824b236a0c4c35e5787a28e5e1abc7c2e306b55e3628c851713b15e2e366918aaf1347bcbc3c4950542124abc2c3f706fa0e0c32d578380160024077578192c202ac4aa4b4b889a2d2abbfc12d09295df615482a7066a0702a41c33529055dee0968ee2940f2b9c7e98f491f8a343c1ef8a06aa4354843495607ac0e0a92bbcc5190a2a278aa7dd4fb201d5dde26689fa93bb133426989dcaeeb518c4d65773ae164e340615771a0b641ec1e68d34aedf31241525249a49210e2bb6c5970b26198c00a812305515dae5738a031f355da62ca8390aecf045408c816c940f07ec50354818b2a5202513c65b0ae211c2502c5bb217e49ec303846d0b22198c00a4a03940a289c50582e31405198e094804080ef3f5c7ea8f491f5a343c30785af003e01243318076aa7b0cd4a9e81ab28465742bb2d6a72ec7220c0b65761864a0c9c4be575f80be00c404a42398a6608e40be575d8156251abadc03129dd3b8e0c0816c9a0304a4bad48df88a6111446f4cf5aeba33d40fa82011a0133d667a81fb1dc55d767968d3f03e63dfabadc123296d5d662cc86e2a9130cd401c803d2911) (q (ReplayFast.packedGroup 6 0x1cdc34597a5087e10f4180850715e201a48ee90beaf4f100421d45b39f3234347a38fcf0b663f3246ecfc51fa6343c6ef83df01ee2372bd2c5ed0e721a2ca53828123d15deeabe80bf0bf21a4c2fc83f723de57a4b94c2a92dd2059457856e986160c04152415da6fe07a41a8815d15e158de140944aabeb44745f690ee922f5f5c05f891706a603144ee95f4922f0304afa8b4d122e5724be58f4b05da4bacb7489caabeb3f4c7cd8d0f1f5a080c1ec8a90aafb02fc2a0957d2bea1a2c338866d0cd2085ca2d818b0f0e4fdcbdb84f7116601ac8d08eeb252252a2abec18b2af91f767cd8d0f1e923f943ee8fdaaafb57d4334866d0ce21a2c05f85410f0e55f429588b301824bac66a97d8abeb14fc05f843f087a1a4c27c83ff031616ecabec5412f6e1e1aaa6c6690cda54f629597b6aa5b335448b532daf962fae1378fd71a1e3eb47e98ddf1e920f6412b81fb149d0a66aa4854e817f02fc344868b0ce20a64be0877f28721ecc7a58335086a062cac7806107ea5f2c5f5513da63a47da6eac3352a990a6614c80bf0cd219b434586890a8237543bf97a69bab59141318435085e15043c3832f06ca24741fa957d287657b41c49636923b1b84bf748d38df61d0214cc5412f6a02fc13184370cd219b421a86710d161a240638299065e1de41b28dd52ef257bc48e943b2576523427b84fb0ae6234ca2d882b21be3d2c52b84b913b92476af7826307ea234448e8aeb28b658da6eac18b053315040cb85410f0e0cdc38780bf04c610d43458171030a33d4a46882b21be57d410b828b07ea5ca20e6d615236102fe99680bf039a2fd419a85410f0e375410e942f069609b414c83f90c923cbcaf6824b0b7a0df4a964299817e5dec2a081cd17ea1e1c6ea80eb069604b410e826d285e0cd4bf3868d0c6e50e414c8249054646c413e827f00724414b9d816d227a125214cc61f008604b40da83352a7a0e5424c95d5053243326eac1cd0a8202fc5fa87872f4a1a3430f80430c8618dc324977b06ca57446ea4b9b80c62e6a6eac12d28725e0c19a816d2e7254f4ab780ef072a092424c95d51ba95e960e680bf2ef60cd4ac7812d2e715e76281850d08715e263bf8196aafb04b4a8c82a8a8e30c04a5341cd839a4cb63bf977b22354a2610b80632511234e13e974701de05d4051831e839b5dec05f854128e207340cb832f0ef20d9409680e501d61a4c30f804302da234c1fc85270c8218d4996978904fe55f2bc4c2a705461b34bce84ff0a065e2418f9109042d5e7621c85730b920ec410b950dafaa058a996c27d2a1a0a8c99691ef0841234e30f804324da234cbf6821903625282469d1992c06196a0e6c541017e51c4bbd8197065e1de41b2812d2f065c54349861f008605b4b9c80ef01460294a4681cd280e55f4b10831f042e140c469557d862e09f4abe41cd825a5ce407780a302da04cc349861f00860734bc180c724da5e3492697df2baa12648f183b7063e055414c928927764dec46f811f2f42282a0e6c12d07ea05b4bc283a70e9e18548d181cca8e302fc34697a90a8202fc34696450f0e0d94197977b2f3a03aca979471018216acbf8812d2fe64424a4697a4afe709b418982a70d9a5e92bf8c12d2c665f5430385bb0b7a16e4b9d826d0ffe0c4c1519787227a05b2a38c5e30bde51c4bf694a72fdf1b342b957ed862609f4a4b579d817e5decbc1812d2c665fb42fe83950bca04b424c97390d9a03bc051979cafdb02fcbbd8541025a58cc34696452f061e1c197962106260a04a5185730bc616ec1ca97dfae765ce424a84ff23b55f7688e8216afab003413f81272c415deebbd80beaf172fd4ae7c18b0f0d555605e81b52aa954f61fa8065075245ccb1b4d6f88d235baa90c2812f1553361ec903aa8d70fdcbc283850e9e1854ba04cf582e251aa5fac6472c8902febef80be869b33d446f8fc4817f02fc1a697c1299a19247978779066a0d945fa97572a420874874824b0b7a54b60d58606aa433cbc32483f92f06563cbe180652e752fd679783f9066a14fc07680e301d2060421c8bf5035617c410797d522392fd679785bb0c920cd4a9086072e7e52845fa54cdaf8202fc19a877906ca54b407580e5043a5fac12485ab036a5234ba994a1299954b6be097ed017e0d941a697dd2a7a1a4c30f86430086277429d95cf00c20194a96553d866a1a34bab953d2b1e181c03080650b7212fc4ee57ddafda57441a697dcab9f14ec19a917323b65234ae757ed83165f02bf5d73f01795fa601c8396afcf0cd4072821d2586092c01b80bcafcb1c2426157e39f36343c0fe8ef6ae535ca47a588deafc3165c32d40bf817e5f7e3bf97c0afa34c4c21157c98b9243bcad98572aeab4c4c8995289842e1a4c93681eca3d317842f687390d1a529c18995ae817f0d342a09289017e57d43c3832f031657d41b297d123d25d54be486930c3e010a8f4c1b12a3e5494331859923d15f26baa8693042e4e1c884883b291a5f82952c46d254958461a0960c817f5f2494485410f0e0cbc05f835703de0d3446897d705165f745bb8d0d1f3236047d5801907ae01c43d487ad220e455c90582f505de3f3438f82af2c223f3abeed7d72e6d369eb978da712e6135c4bd4da78156336c6d38d950c560f5c4e6572f9386135c4eb52898a820d3494495f50f0e) (ReplayFast.packedGroup 6 0x211603b82ef1baa50e41b2877f017e10f43498f2f236e4bac30f8f4b0086237419a95b707ee4e5c140948d047a0a8c62494b2822357a40ae407785de0cd408880bf0a821a2c346843d259a16ec0cb877f00ee5d5cad8957d0c0e1d34a8f81ab271a4d1c61a8e7080ef150408882ef017e1a2c966843d0b76065c1b291b70efe1de419a868d1e220ee41d385ef07ca17f451295b125d65234738977f043e0cd433c97eb124e559403b42ef82221504bc482ef0a8202fc08888450d125914334866d0ce21a2c096816d0f0e0cbc497891d02a605540f68f4b042e237248ec8411166488c48e8496925f04b40b683f507ee0e9c1d58383070a24bc10b944b0d9a2ed2497d7d52c4209f40b14845825a05b421e92cd1e2201a424b84950db21b7c37086cd0f0e0cbc1b28845125e28b49b39436a8d70ffc2b94a2da3c601a487782170ffe5432497c43d217e238629d9604908b10f41be83e5070a030434996010b56004ca3542ef82221504bc482ee908301a41db42ef945a19b43388689125e044405f8541032e0d5c197877906ca0bbc420943b108a14ec37683b311c22404a46944b28b607a4520cf4b11bb5f2c7a588dc91c3108c989821903d23d2c4738cd511c12116344943b0cda19c405f8845120252346d3944b28b607a47a58a409b4f003c00480ba908b4aecb4a8da690835f5c2a0852d018254b4b1b42ef8ce21a2405f86790a820ee41fa83f7074e0eac218842b2c121014a1d837f289652344808927051657d4ab29737042e447415782ef08ba3f12177c841108a455c3d882ef00fa347ab04d31d018214b42d596092f665dba5dac16d054e019c13e8bb4ae6f57d44734da79e96085c54e88e7aaca239a516ca2d125e044405f8541087a369c0cb832f0ef25cdc060948107f250dc8778f4b042e2faab9bd2cd2e6e0fe48999437270e002401e97b102d95cde21e97d72e6e50dc1d983ff08025db432d5737a1de3d2c10b8a9d2e6d5cd62e485729b4f24bc3494a2d925e044405f854107ea0fdc1d381970ef21dfc349861f290228b4922852f124e5de4ab2854b10c224ec4538753119a1acc4624a2d8b2a4c741cc920d2e6928ae51684c514552dde1a1960c925f044405f85410d161a349669785032e0cbc3bc877f125e0fe495d973f2f8524be966843d2fae0304b1b892f16ee369abc2c68b017e10f4966868d0bf20e9c1f28e7101825e14493ccd5124d5e160608fc52aca3f547d6840711855806bc286152c015f062fd87370e7252a48f457a580720e52b94d437076d520620e9480ac6f4aecb9b55cf880250daabec313050256baa67d2b3097144f610081f31ee93756088911a922f1914adb97a4869b089c30e415d866a47dc15381b72c6d04461a689170d121a2c29f80bf227a04440ae86d9187647dcbe086ed1166488cbc3415d869a1a2c05f86710cda245ca1c815d1e9644f408886892bd247dc0db944b2b66290654e88dc82230cd434486690d1614fc0b8953b07ee0eac21595e914821d048fb81b728965b943a68281054e123c6ea841b049e0c348d6811115e1375698e8dd4a27b0d3434580bf0ce219b448b943902ba3d2c89e818b0cd219b434586890a821e1caa693f711be471c559513d869a245c19a868b0a7e05c41fb83f5085644f41c1944b0e9a0a0436694cea27b0d343458541122e1a24336866907ee062c3c397b727ee14ac89e532d9f5e0f047dd434d817e4cb4ae78917017e14fc99697d9287255f492297d7069957d67e98d0f04063e6a8cfcf4b17d72fac54eca9d150e13145444a9d89a2132c54e4aa5952213445524a4f8dae5ca21a6d55b0a7e491421e86932bea3d2c46f834d1bba3f1c6868f471f960f8412b8a4e869b237c8cf824506995f662f085ed0e6e1ce421f85072f2352a4ad8578b94820e4ab94c1b70b3d56c62b982212b6155f629f92452b6e17e421f83f707fe5ca436c957ca65b245c2a0978b26594d1e19a9790a65b062c05f843d017e14fc48b85410f0e4e1492293472fae50e4b5691051e964cb29c2c6470b7610fc27c83ff2f6d4d1e05f853f122e1504adb843f09f20ffc0c587870c8e5eda775cd111a120efc68549179dd6245c05f93470db25f643458c3b2f8222cc9119384afb3245c9a380bf2b9d5f068f19408af73159c1db55cf8a7e1b6421f957d825a522a9a3c0bf0a7e245c77593470a82573a9a3d6450dbe14a43228689087e141c9a3948a9dd7245c29f80bf0a823bac36c85f907ee0e0c096948b087e1a2415491ef11a6085aa45c50709f2125a775c18b0a7e1e1cb2286df0a521a2421f85072709245e05f957d29161a2429f843f07fe491421e868d122e1dc432d86d70b2e1d04b7491e315e1245e0c58541017e55f4a4586890a7e10fc283843d0f0e1d6448b85c900d63bac9fc91e32951245e05f957d291614fc34492450d1a085c48b548b8d1214fc21f83ff248a1a34adb83f70b2a196c3ac948aaf4b0fdca45c3372f724c7401e948b27f12eb64e784d109962eb28cfd07f20f640ec6d18def1a6a3dcc1ec919eae534c74b9486c70dae15cabbdc3370edd55f6abe977b0bf6085ca2d88d30a7e02fc96595f50dda030466a88d091a70fd434992cb2bd219a48d088d322395ab61a896acaef755f405f977b2f4a1a4c965866d02ba5ed67a5896aaf53335447357a58a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x237646e8b8f098a2e1a46ec4cb09a22eaa1dac0770d260bbc1fc8229087a4b347888109286e373c91894811e960fdc5f542ef8452239c17785fb28710bbe114807711ce1dfc2a083b50d1a0bbc39c94d301ae036c19a8103049e0c4ca5582a6876b01dc114877f11ce1a4c31b8643076a035c06d80df01ba1dc4bc6810311ba09f45208015066a04a4573c1b505452906091814702d92376063861f00864eec7a588dd14820d5430f8a4314d63754aa0839915cd375619a823d291a375498e8ae787ee2a72535c54b15ce29ac4308a0d064e535a6eac6d9169a30ec2e2871091bb534c0da8b690cc61b64a789768876b187c0218335087a21140848189120a02cc056823f11ba4bac1da830b06aa5ba41518733140b059416b43b5ae8252341da857291bb211421e88dd2771239e114877100ee239c2fd96cf28b64e84349865b03620ffc502806b1b9e037c06b9289002a467c51c974521dd373e9668f11021250dc918948107ee43ba502c69328b6196c21e90bd01be036c06b84ff25120054a508123028e046a473ca050c3e010c114877124da1a3403b854111ce036c06b81031b9e14ec51c94f1002a04a40b68dd50a5a5da433185970cb61d3c85e9249895e49ea6eac6d9169a12dc61d4dcf84521dfc3b8807703122814346926d11ce031c06f80db03d23d2c08180d72f1a187c02185411baa467c8f48433085a0edcbde8dcea3d30fd454e9250a33f04b436c94092a8212640a3914a9bab3d2c5b493ab2a82281c6e7cdcf07ed281e54e8a0691cf10f49668f11021248c4a4088e707ee0edc5dac00f0012030a473c43d0a7656cc51c960511ce1b5cb0a4bad84fa51c43ff4a05845201dc34985e1140a036c08187390bda17e45d68917ab66245c8f44bada17e2d345d6925096d300340949512969b04b49498a25a91610e2502c6930e721cdc2f685e11e225f04a548917860a56ba14dd445129108a62a08dd50f0e01dc9c2829b045209f448b80db01ae28140aa8a39276605b2502c0770a8237543c39385053608a413e891701b6040c2d583370e1e2814323824d049e1a4c0da830d245e0b4496981652c91281603b85411baa1e1c9c2829b045209f448b80db020616ac06b8337144a1a4c502951f168b52ac0b68147002928162a08787066e09f4be3870f294e1b2c3ad8a05085a2d12512c5410f0e0cdc3ac95fd054e5494a554917866e042435e8a250186573c48b4a2585de191c3494917866e1af421e92cd0186027c48b868d0b76528cbdb4917887a0cdc34987592bfa245c877821691bb09f4137834f287e43349fd80c285370fe432297bf0a564aec05a86930b1e040ca8b8396845301dc2a08dd50f0e4e14a3382290d1a0a6c2f2974511ba036c06b810303da5c2c5128a41802a28e609192a4944b42fc502c9dd24a1237621e92cd02124474bdb8a412ee50a6e114868d270a01dc5dc85411baa1e1ca338189066e0a6c1779757018e036c081824d049e4c740da831304425dac46e85e307de0e9c8d6857327ee1c2cb5c48dd8a821c3c3c388dd13b90a6e114868d1baa01dc0c485410f0e4e14a338355066e1c3c14d88dd074e562c2f185ef03ce143cabe931891bb4f8c19b97d711ba035c08185ab140a5decb9d85bb0c0e58ccbe381292941281629d858d0eb6181c50285b924910a6e114868d270a01dc5dc8dd5031215043c3946706aa0cdc3878a390bc617bc51280db020616ac14d957d294d0a6e19b86cb0eb62d3413f829b2a252d3698c8b452ea25784ba44b45886649ec9518471022b04540b64a25821255f45128b69013e0c7a51cca432fae237406393bb2ed62d3454e8a392e622ed45a283cf09a613145c648dd887a4b342dd92592ef508a66ea8077031215043c3938528ce0d5419b870f0d26187c31987590c8e010c46e82172a4a447421e80db01ae08a4ba048dd8a821e1c19b86930eb218fc323863317721c3ca53828111ba14ec9e396051e9615cc06383b107ea5f2c50348dd866e1a4c31f87590c8e529c140827f0c3e010c3af847111ba0fd493d891691bb5f5c8cf80c727762374503519f887a44748cf5467866e037c137843d259a04249dc85c92a621a3432287590c8e245ca9290ef0186004c473538580ee15046ea8787025a1b7c2948499092e11a478880db01ae452c15453679a1a07cc7a353478b7252628fac58f2fd137560c78076976b34247a281f71f29290e2998531148529061ff809f0c3928b6281843a944716641cc492f819a288a493d0ef0879247606694d891cf50dc1d991f491bb3d2c54e42efab0a3c442dd88dd05de1e1a46ec5ed0e6e1ce4bc848458a06143421f42ef8d164b342dd868d270a519cbdb41e7ab0a0fd205fc53b097501de03b82ef017e37543bf8365108a1a24338866d0cd2237447388b303ce0fe4376841f0a7624740968a31262647da48ec3f90d12107c21280390cd219b40b6815d123a57fc1cb41e7a44622cc9a39787268e06dc19a94390ae60a0449381e903ce019c00782d50e0655544ee9736924f50e452048e785de19c4a1c80bf25d6290246ec2ef066a211434486690cda19c403b8dd528720d943bf80bf07ea0fdc1d383ab086210ac9758f4b11ba0df49ff837f0ae61d3414092f3063e46b423785110836277447348dd8cd219b49a381b7263a15cc09686cd02b9) (q (ReplayFast.packedGroup 6 0x40b278ac8e9149217d42c785ed0b2217cc39a87372606063c78a5445abda0f3cb775353a6a634a278acaab176627240c989f31e2a01d44654f159e2a510467c870108ca124c27a85270976246c88294449e2b478c9598f15288233e423284930a4e246ca22ccff03e2347278ac3d707963fc40fe8f14a883510467c81f11a415106ab98d2921de0ef469953b7832627ca9d9c50709f2124a9bfcad90c562e5a981c8e90bda4c0c4ef50b98a6e4da2490c4ff0aad246e85c891b088a248285cc453089a2dea855d0ab21714c0e2c7873502d6126295fcda7288123a639b858b1fda1cdc2f987350aea16442c5858f0bea292479f9303031e292c47448eb82d63522474c627032625cc31389f3080a132c26888e926fe2b7c293849902564f9c6d3809491d323a495f88eaa757149ca4e53858a4e124a9bfc62700ea34a467c8d211a9200ac23c828f23054d4e79081fd1ffd4c0e79f858f0b2217cc2ba87350e6e4c0c31386250326063c4f989151dea410c84c932d005611e48c1d18306f52456228845712294cb677a9099051e4052981c7370be6162c0c7819313e6424c22b845111814b2602e81e8a4a743bc87ec7012209415e23c92c8955740745558f349e7f1cdc7ee4aab83fa350a524c5f50b1e162c2f685910e6a1cdc9819057283a1cdc39a85f30b2217b42c5858f0bea4c0c82b85750e262aac87e89f3149211cc5524a498e260d5c79f862713e62924525c33126a529265238a490996149c9aa8a4aa1fb101482790af21fa413c35c901d1e6a0d5c0159253034d2aae39b87350be616442f6858b0b1e17d4981905706ae15d43898a8b15564dfc8279385153e0dc479a90af203a1ae4996538595162aac9bf904f080a11cc87ecf35215e4074015930721fa0dea9bfc4d109962a7c95f8aa6a0af2abc54d862506ae1c4c79fd0b920523cfc82b828f00564cb69299306a6331144988c4d1210942ae855847920ad4696268904e8abb46942ae53038bea1cd42c58737254a25a290ec523243a155a95fc52726a93cae79583bd1e414a961998768a527148486252898efe57c2941d4050ca61d3c941525184fa4c0a44dc89b2a9547a6140961d2621432e1938627219658328dfc7752779467e369977a9bab19145d64dcf85d22da2692c3330ef2547262ec465074e02fc1be816907dd20963ba88249873066c77a4beb8bca1a4a5d6c7712d152eae2f383ec970f18e49804b69aa924d625a6c64b0db61dba5a2c3232d412bb629884cd0a952a76031941094d75ca421e4a57a65a0f641e68fa89487012c62e460d803a1832520c3392e1d28ae39991be944f0494a714919804e2462503c0e52c4d245e14396b8920319cca9748dd8632010c30f8307049d12ae37884aa91a7146461c483b80d24eda3a9c9d30e1f13144e8435582e65aca177c341067e2bb2131cd2507a234fa0aec2a5022328c415140dd865a1d5205ac0b50d1201dc17780db01ae03740ae93b50221057605a82ef01ba1a2403b80d701b615040c78787276a057206ec077016a1a2c17780d701b6037410b8219105606c45a241bb82aa498a06ec077016a1a2c177843507ea035c06d80dd018e19c43d982631e961dc4297979714ae2a74ad9966b147206ecbcc8077016a1a2c17787b31e96098c3b8979701ba1dfc297843507ea035c06d80c70cd219b43388689140e56cc51c81bb084615cc1c6801483771a2c34497d70cd219b4af48573002a06ec2cf426380ee0bbc08180b50d160bbc3d98f4b04c601dc21a843701ae036c06e80c70cd219b433886890a8216ac0c787872c8a55345dc835504fa2904b26801486ab15043c39645066e0fd41aa8a07291a437c95f97b685df02d4334866d0ce21a2c34480770a8204240c782ef042e50e4a2d821903621c3c46997c91166488c91883971ce22ed441d81ec8e1f1a2c10c81b10ce250e4480945b042e19a433686890f0e1c3c3a981d914822374061914b11cf0fe4bdf48dd866e05d4bdb857327ee1ebcbdd47538d1219b433881ed2a9a2ed2177c0b50d160bbc3a997b50cd219c49bf827d29ee20eeaf4944f0e811f761d980148ea702d434597b505de02d429786710d164dfcb35896b2bea1bfe4f284c513d914be09686d9298255020aec6690cda0572177c077016a19c434586890cda19a42a0818f0f0e0bbcbda43b58a66283a177d2eb11665eda114c30105a905769fb815c816b08a403b82ef07f20ed405a85fb2d9e4e8434981b10a5e036c06b80151482037c88e8d7107ea5cec61d81032ea914be6e7843c876b02dc7978649084609342fc8c3d262502d6177822900ee0ed434685f90bc217b439b8739016a037406f80db03d21bfc5d6852e8dff17842f6868d122d14be39c85f907f242fc5b4973b169a5f0a05ad2cd1e2204247389231016a0e5a1dac07704521dfc3b882ef0d260ed406b80db01be037430f804307f20a2c2a081030a5e3d2cbcb87532cd6467c52091e908661bfc51380148dff3d2c54e83b70dfe1f723a9c3f904521d4c29d95b308720ec4a03475380ee036c06f80dd018e190431a861f0ee21dfc5218a6b16d24eacaa08a9d07ea0fdc1d4843322a65d34a9a94068a5f031c30f83f92b064bac9dd874118760fd441d84392cd61ac4518852f02da04cc92888dd0ea6229445883630f4605ec51587991431) (ReplayFast.packedGroup 6 0x219c65b8cc718660f741068bd690cf1cdc7ee873710ce0f747e8486795a2110452446bb856a0bc43fc86bb102e219a56cd0af2132334c1ee84411a91161e49a873715a20ee48f18af5056a12cc0f786310e260a3c2c38ad9072e11cc17886bb8ff61fe444788170d752bd67638ed318460f742208cee95c3132c8424ad9802e4cda568c631155716e4ad44aa7807a23a6019816c89671cdc25988e9007a00cc1dc941913472a9c55589a320dd2aae1e583dd20cd2a9e6a18d3d078634ca474c4b3126a1cd439b8a75005e00c448592d90e020aa424c88e91fa23ed41dc83cf215e399479a8ae1051e11fc57a490b92163f7253aca751a52350c1e78d3c94eb29d4540c3dd07ae410a53ad04f07a64212259c7371fba12cc52483dd0e6e3f42524c7371a31268e1e3908489671cdc4d184b311d323a4524904e91d30e6c1e188e88967268c39b84b3207241bc1e788e8896718c42dc83b90c0a4b648b386f909660414a259604934718c41dc8735072e0e5429389a314ea4b640b590c494eb1cdc7e14a479f8631b4637844093471cdc7ee873707863f4249ac7371f4d24c62da91a6921723a41e783c3207123a682183bd20cd22467ff90591e423ad47b582b5051e0bc235dc6bf0ac2492a2aec02b08f20a3c2ae930689070db42414631833a163c39b8fb51fba0f3c7e845639dea40441b8c2931c7d067647485f31366242c1b885f50b1e162c2f987350e6e0674547968b14825a4c5438a47126a2a120cec7370e6a17cc2c8858b0b1e0dc4485893105ce3c4c38987370e6a15d42f985910b16163c1b8890b1262158c173901d033a163c39a87370e2640b482b8ffe8ac70b9c80e902d1ffe40a47898a810056066c1bc881f104221f444886bb0ac618c4225932c926324c4587968b14825a4c5848ab7160e24d631490aa9263483c4e6490b86e21cdc39a85f30b22162c2c785f511d2242c4d98b1115220b9c80e9029150218945c493ab1701242e4d995411216257c4e282e115024072485c90b0c4e25cc4d1827d29ed24ae59e87011721242e85589c486e317b42f989c90e6e1cd42c885ed0b1e17d42f9890b12620dc4a75904f26a624ac55384c715a124ae3808a751a520f2c81c91e3220a23ae75a82b51ed50dc649885910e6a242c15487370be6163c2fa893506e223ac1de83d708f205ac6988cf7288207c438091051a0523ae1b8893112161cdc39a85f30b2217d42dc88eb0e0209f4152892b20de29261dd908491d73cd455581f12ace3e1a1b8c93506e224c439a859112160aa439b85f30bda17d44758ad91a860f045248a7515c341bc8f191051da60ad47c34a498e260abc52493371e692b6639a859129d6242a475c3d708f223aa568d541153d24d62c885ed121655044ef4931926a1cdc39a858f0be617b480e8931170a2a06aae902c926b1cdc2c7901d15b23ffa498c5912a82242e2f689990be617b44e487370e6a17cc2c885ed0b1e23a4485893115022b4439b85910b1e2b8458087370bda23a416e828f16621c0449a4ae19ffe0a3c7904ad189322b4416e8b310e022c34570816b26a52c3624c816b15552b8624c83d702d65102540c7370e6a162c2f985910bda163c49882e7203a4ecc7ff9029288a4cb249ac58f0b223cd47908f2b07ae4b6467c49318bea17b44b2490b8e6e1cd42f985910bda162c2c785f511d224c4485893515022a7c35c8a4914ea0b6c5704a498e022c545534935926a1cdc39a85f30b2217b42c5858f0bea23a4498890b14922d8435c8b0d05ba2cc43808b67162b131c8574b0da03a1344a0e8b6c94931cdc39a85ed0b16163c47485f30b2217d4498890b14920b9c580cad920392b8639b8735205929265248b6105ce3ffa49ac7370e6a17cc2c885ed0b16163c2fa88e91262242c49a8b61153e0b9c80e8fff0e6e2b661e7901495a340647fd83cf202124d635c8b0d1269292635c904f1ff6131c17382dd16ce1c0459849358d722a0454a836d209e3fec26382db154e1c0453a4931a41e5a2c52096930ece14944988b6d16b62c045638b5115022d841b6819b09a23c5a498c9c912ca24c41738b25163a29248d2493195a22b64498893509a22c7256ccf0f1e0a11e44ef4ad19fea3c24524819b15b20db45684a49963a0db458a493595c22c92498c19b15c2134456c492b86020c0c8f190ef05a1242e2f689f691d323a42f687350b161cdc48592a513ed242e4858b8b0e6e1cd42f9858b11d22ce40c792a5032624d4228901492172e2c39b87350be616442c58a4911d22ce40c792a5173e242c0c9893492171344265892b1262550438088fb05ba242a5cfcb8b0e6e1cd42c8858b149223a40c792a51e6a07f46a194eb215e0a3c47d4b8b8e6e1cd42f9858b11d22ce422a90150e6e1cd42f985910b1623a459c84551dea1cdc39a85f30b22163c2fa858b11d2292459c807508aa07c45cf932d17152e7e19782a529d609f49a98d432ae60ef48828d3297171cdc39a858b254a23a44ce4b39a54a2732474c8e91e2a3cfc26893b6961b42bc7a0902d20b2131c0f8836d077a2e7c7c990fd20f123a639b87350be616442f6858f149223a478a9303167253ac35c8b0c96731cdc39a85f30b2217b42c78a4911d23c5498194eb161a064c4f98f3f098a2e2c816870105ba2ce2981caab26a611e46a48f4103fa))) (q (ReplayFast.packedGroup 6 0x1d343a58cbf197a194c2f08572907b0f34286850309f614242d39225107a2f6665f890517c504d6012811d2baa0e6c58983cd026a172c1f68a8708f611fc6614135804a0474aea8b5716260f3409a8bc708fe2a1c62f83cd0e9e1d343a589050b2e2f9c2b985e30ca504d61e68134979f4684bce43a199921f3c7f54025879a13ec28483a12642124c0124bcb8b4e1a0496e4bc7879a333c4828be895332a6454985730d66179c54b4aab950e11e4655402595560e845ab802519620f349908cb307362c4c3a58c7b195611e43928a8715462a4c55083ed0c4a17e454f4025879a4c84659858516261d3c3a589050b2e194c5f08679004a2eac65785a70bb221cc883920b19552eae3468cb895572aac2038409079a2e465ee890518bd2e261cd979c95570f345ab8a9a95130f34203840914bb30344828bd887433024601839b16260f34184874b062e57541d0859b0b22580c60783ed14b90e861cd874f0e9a140c28483a109723044251871f15122aa4498cbab0ae50e8649884a507422fdc2da92b317f524c61cd874f0e9a140c2848b8909764acc5fd8aab1262302c417887926612e2654485730b720fb21d0c74d093e12945fb92b317f6015c1d0921f105e0abc43c8711266216e46054a8f8b362e2242ac4a321ea215252eca8f150e1ae452e4b8b83ee46aa5c4c3cd0e9a1d2c99095d50dc52d5e1e6850d09f61084482841e96272d5c5898c4f198e2f1c1e18bca96af2d5c02c85031626143421d4b5787720f34018809516260c6c18484fb0a122ce48f78b2f228e4c4c9ad92310c122cf659e8b5719320f246574b5787b60f0c6504b3d993a32f41e28caa96732ce459e8c9d077632aa59ec3cf077a326259ccc8b191a0f0c6484b13970a23d62af8c5a8f530f7c629462fadca33122edc60f0cf618ba2afc59118d90f362ed8b3d04120f3459c85c9163a157c3d48b89179d1ea61ec8b908abf2f0461a8c94879b314c1e68b3d0abe166c3d4455f996e2cf410481ef0abe23d459c85c90c5a2c742ba8c5b0d02176443991071626312a59cc3cd189d2c4e00f8f1891eb23d42cb8c5e91eb0f3459e87a9989e18b63a7874d2e69157e65b8b3d0412176c3a7874d0b422c742af862d1992165c2b9462d967a082465b85a1163a176c2af85a5079a1d3c286831d0a0613ec6278c6b18be165cb72455f8abe1a0462d455f8b4207bc3a7874d1896157ca2d85728abf143427d861f083e15642af801f080e0ddc40f910710fa21cc3168c5b0bba1ea4642872719851ea635986b509f614242498b12879b176c5df8b3d0412316c59e81ef0e9e1d341e687a90b3a2c748d085c7188e310447a87270e3a331247acb390bb9228633f8c628f5323d46258c670af6007c02581ef0e9a1d2c2cd8b8b11421ea438991070dc611cc5ab4cf98e9a171c167871091eb0f342d3804b03de33e447a8c7299f307bc1e685a70096290c9098cf899a71d346694cf98b4e35b463f4cd38b8e1c1a5c9c74d2bcd2e065e383db17952d5e2bd83d924652cf62ed8217196e311c1888317170217a42f285b90bd60b4c6698309062233e41b48b93167a0b8c5ab4cf98e961e0c677c1930f09334e2c88c6d189e331e1e583c7195532de2ed8bbe98db1d3c3a6968e98830f340259284986b0f7c6464c33a4fa48ca611c7270e46330a5ebc03f22e92e7e2dd821697230f445e34b8b87b247ea5c4c3d719792e062c895a896a32e0462b45db96a2176c5c2cc5307b6315a5c0c3d507b632325b6c71b0e4e321a5a8c20d18b5176e1068c5b16a2081c0f785da96c31c7438d8c7e8bb7205c1888317186e311c2d48d57182e176c1698c6b056e48ac6278c4718d61c7462b8b6118960f9c59e4b61a44a059c5ff45db988e176c439910722fe1d3c286831d0a0613ec62b91a9189e1714b728b1d0b2e166c6258c5318be15fc6334b51840e08340f7887118b630dc62385db8bb631ac62b85a91ada319c3a793310e4e312c2ee92010b7e2ce6631867f18a5176e2d4871d0bba176c2bd8c4b163a315c62992470cfe313c592c5c118c52c763a7874d0b3a15ca2bfc57f08f2101c1b94b1580ba00c41038094961f16649494b0d8efe591a580c44b0c4a234a57ac5b70b86084a56cc5b70d161812568c73523a129d633e860f045e18ba524c3132cf509761a0835f05f60972447c457019a223a523c3430a66458a448c32d0c4e234a447c5330a32326a0cec609033a16e43024867866e14949cf435985c60d623fcc3f922a11afe2c491828b0f1afc4478852896724d439a87370e2612cc2c387f910ce22441058f7c91231cdc2c38a7490cf1c4c39b8735126a12cc2c387f920861cdc2c383b910ce478c48548678e261cdc39a89350966161c3fc908507ae2244433820d1a31224639b87351fdd219e38987370e6a24d425985870ff2421423c81ef01920a3c35d8e9c8ff307bc1dc8a751216083410592d923c6127c4338fdd079e416479088911d6a1fe415a80530f7a48dc99b48679ed60f3c7c3458789661cdc56885871fba3f441dc83c3148e478c4334a479346082c7b8486790ce082c620844090cf0f7468292271869161e25981ef077224d431887350e6e161c4d18033041a0e5c433932d213211cc38986bb02d23b1a433c7371fba1cdc2c389a30786291a2c3cad109661cd439b8ad90b0e) (q (ReplayFast.packedGroup 6 0x2fa613c82df0de20b025f3c4a91d9d2f8e29e974a97c306ac1544bd9818e05ea5e7c861114e4e4a5e5c2e705ed2f1e226854c975704cc2a84ba3841a070a5cbc18d01dd2e463758744950b2a147dc4b898a6e12ea5bdcfbd1de608bc6bf4b6d8696463a5b0c34b21d12d5e2928b258a6e155a58ecdb1162712a46af4aabae4a22ba35fc02b0d7d2aa60b28498953309f419a93909527063c3c4488f868e223a547c32f16192a362ff809307e50dee23f837a951300b4a4a4a859fb612a474840cf9ad60f440674a5d8c2218541384a578ace15b432b4a2d88ca575c9b4493194ae3baa47ac6df24a1228619686270a321d5a42ac4952702125a422c72314c91c6e39193368c5f3f1c0ff8f988abf1844b528652879b00ac1bc43a18b8a48020e0c03f004a50fca064025804a314a028c6fd097100960128b1d00a217142df979c80a30e8402885cb004a2c741e68b2f1626140c2848c3b0abe07042d08aa9151a0eb425c45a196c22db466241c1804a014458e81c1150e1724bce41c180a2009458e8b130b82170c0e08c568abf009458e85a10abe318a2d0c5c10afd157e2d0865f0abe0f3401283e72ebe041442245a18cbe5e721d0c55f004a16743a7874d09822f3c1d0457f989e31ac2518c56874300942ce855f09825e7462b80250b3a157c2608b1d0b7e014458981c1989e311c61b81c118d501462af802500a20fac62d405191ea01440128b1d079a2cbc8f78b13228e4c4c627812d08e60a2c1848503062e142415386d918b616e430484b90c920e846418c0d197e1c7c42a455f977e157c0128b1d0afe1724627457f8abe15fc47a8c4e8aff157c6278025163a1674589874f0a1a0c7428184fb2dca17044508c47186e01249768c6a8abf0e6c3a780250e9a16745e78bbf0abe01440128b1d0b420f345898c5f120a2f7400c857f2b2e464a2bfc5b718c6564464f455f80a20f3407c8b9080a301445df83cd004a47bc30f831b0612093c2bf855f004a2c741e68b2f007e143428183170a1210ec33a805902020274077914b1a024b3c08d457f879a00948f7861f06360c24127979d0abf0f3401291ef07ce5d7c05b914689e711345d1437389761c2a0e0c1f9248d014630f8051004a2c740e0855f0b821a4a0e0c025163a0704012859d0e9a512c349405180de009458e837311ea13cc0e083f500a113ce33e8c5b0b6e318a1b9c06f004a2c742e5868100a20ea41fa405196260f34acc8a8a804b0dcc1e680510abe00940378c5316ae2c4c62584071525014662f805118a60f344828c4b08122f72028c02500de0dcc2af83f716ae2c4c1e68a8506e6157c0128c5b18be07ec2cb862d186d009601280510abe313a028c05106e70094627405189e6316c5df805118be1d3c3a68597164a15ca028cc4b0b46314c33f8b13079a15ec02885d710e6441c6b5857f106e0dcc5e3932114b915fe1e6850d0a0613ec2848bd886e72c4c2d18c530cfe15ec02885d710e6441c6b3847906e605ac544405196ae1d343898a8f0afe1c8438d8ccf19a228b402885c5272d15fe3a7850d063a140c27d8cbf1986165c38a862e89e7314c589874f0e9a24c45df84f3192a332c2e085730b36333465e857f1042444c0b4816b183e302c640829124e913ce6258a990c5a166c6338a990c5a166c28484fb0926314c20386810c3e2d5c555869309e63302555caab08fe11e40b58c0895570f349758671172d2a666298b130e9e1d3463185c10ae6166c61b85a918ce315c2bf8721220e21cc6e8445d88ba31fa549d59907ee2a12498cc5316ae2a4c2cd867d0cbe187c27d850918961a4c63384071262315a549cc530cfa197c30f8b5716261d3c3a6857318961a4c20383a916f524c624984f388f22e5a22ec7210e4e3212028c74f0e965f82012cc530e9e1d345c480250b2216dc2b9402598960f34012840708120144664890517cd01465c48c4b004a1024549402598b62d5c0288a2d1712312c1cd8b13079a24c43d980251ad6206c40f917f0fe62a6403784f3235211743408c3e9533317c1f8868116f5014662d8b8900a22a4e1cd850d0a0610ec012c3cd0f662f7461b8037004a0e6c1e681fb177e0164080944880a32e2462580250cf201441e68c5b17e61ecc543cc3703f2311a279c39b079a03c45df83ed2eb5014602880f509e528b63a7874b2d9924c62868a2c907b1ecc21d41c18b6e5e72012c025189504d6345979c804b2d5c1e68135107a07042c88135004a04745ab8b13079a24c4aea874d0e961b8c37587130e6a0a2c6558cb518f611ec42a4931823a1d3c3a684fb0e96142424d8cb3155611fc54c8aa30c4a15cc2f18a9e838304d40128029023a2d5c58983cd09f61d2c28481c10b36126c49885a7150e32cc23f8aa31526189489f4a879e3243cc5e54931995e3334203847f1525070609a8b57079a0704657883d880e2a6a0e0c1c1026a2d5c1e68c53080e1a0454a41c1826a16040128029162619e40e085a70bb244fc439847b220e3c6465541c18cf204d42c0802500522d5c1cd8b13079a1d346578407150a0ddc1f8881f006221f40e0822b2486512c6654135804a2d5c589874f0e9604d465885970ca619e45d58caf0b4e44fc23d8caa826b009408e8b5707362c4c1e6874f0e9a575409a859b151e1c4c41e8be108f624c45434be18e9e) (ReplayFast.packedGroup 6 0x136461585a70c1a044414582530b8e15cc900857517f24764438917f01a6464460981671775094e284850d004a140c27d8c2b0c1a1d343a584b9171a1d042cc86eb08e6094c26f411186e6315c26c85090a1a009428184fb1856183409a83cd0056177c2e58309062e1f6437784b9171a2c2c08887408fb30dcc62b84d90a121434012850309f630ac3068135079a177c3a7874d1862171c2b9857524211836012849f094612946188cf91825136601585df004a0c2418b84d914620a8c58881350afa0dcc1e685df0e9a1d3c01584d90b3215cc51885c718ae18343ec84a324211f6663b828d180d18366088c8689b304d42be8373079a315c2ef84d914c22fe42d391d910e221e48bf91ed01a618340b28c1a8c1b0a3c3068c2102ce2f4a26cc025062e0c2415285df162100ae62b85df06e604d463784d90f5215f41e6802b18e6322c0ff85a723b221cc43888790fa645fc8f6917701a618346028c1d02ce2f02015c02b188d0f363a685030a121c4c45685a0805715f43a685030a121c9c0ff93350fb2298c5218ca5104200ac2be874d0e96441c3e983cd034e11cc14586eb0b26328c78c8c9894c715f43a685030e9614245e18bd3229247641458873220e1f4c1e69309034a11cc375865d0b261ccc5e884b917aa18ac2518b8e904321cc76e8ca70e6622b23ecc1ff24d205ac5ff47a9804a309a26cc025184e311c2ef81350b9600940ff84d904322a4226cc13503fe1c9c1b9862d0aea43bc2ef8c6f004a0c6c184874b0f52312c0158821034e1f643e9914510e60ddc2ee84050cf2319c2c984d904961b5c56687850f06317c0ca80c0904304d40ff85df06e618b43d48c4b24d243bc637828b09b205ac60744d9805607fc393849f0aea1d2c531865d08e60de44109107227221cc26c85dd0a8219e43c14a638e6614242818bda8f53009418484fb062e1424358828f266a0a942498b0908fa05ac60245df970a04d21b9c13506e61ea42ef445d984611722efc1350b9600941b98215150e257a2bfc02d23a50dce0b48025026a172c1088a87152215fc63781350bbe0dcc3be8311062e0b4401285cb04222a1c184816b0546311c62b8c3717fe305c53184cb110b16a444245df826a15fc637877f02d20dce01285cb04222a1c188831705a20dcc2d08ab286e7140c28483728aff04d42e58c6f004a2a1c1088b51152200cc188831702d20b4401285cb04222a1c281874b0a12177c59c857f0976017c04a8191152515fe18b803306220b443a684fb0a121c442b3857e8bbf172c0128309062e16842ef82a50e822bdc53245df8a1200cc77585cb0e9e13ec3a58317146258a408d85df167a017c04a8b939a924aea5a8c135004a172c1088a8716a22a4259cc5030a121ccc1b9cb9306e52bfe3a684fb0e961424372865d0b32125255bc7330cba473c24a4a61994a0a3c63b457fa5ea0e5a09acc5b156e1d2c3a68c6f16722bfc27d8509026a300c3a6874f1e121cdc3a58b3915fe140c2848c6d0ae612e42de8af70afe5644530413598de14243a5874d16722bfc27d81351807163c2498c5718ce314c57b8c4b177e11e41ee8b08826b00943a7874d02692ce6012874f0e9a0c2418b82a52f8e1ce409acc6d0ae616f409a820f0c1104d62f2813495ef00946238c27051e319a55bcc5b18de00943a6830906221d2c18b816902d60a8c55b802d020e228c1688f0515ee2fe457fc73915fd2bde2848503097a009418b83090546311c62b8311062e0b4460b8c6b0572129c57b4ab7804a0c5c18482a318de1d3c18d850d09f61d2c28482490caa317c2128f2116f2125459c858d17f22adc55c836d1922325c23e8c0497f300945fc4b398a1213ec24a874b004a0c5c18482a30e9a1bac59c8bf9980630a4617829117f12ce655b8c6d1671300e8c6828f0526300a32ac58b0ca93c8627d850d06360c24012824918be10944ba4c5f804a309c5ee822f18bd3c562de820b2acd195634686549e1317a493b4c11804a30c41468c109e0b1cdc52d4dbf80960f2c6df4b81adc6203a3d4c7a91701177e27d85090bbd3bae012831b0612092491f8c9e826b04d43044eb58b721c1a52dc74d2b01296652c8a5b05c629926e8c5670e0d36be22b91629adb093c125809d225135ae10e92b5069e0c7c99e804300c2187c698824a9acf0d3c10e827d219e53540ba88dd0d7a0054ba3967c9abf0c4c18282a29a9302bcbcc4d338b2e1e42698c6f70b55341635196bc99a333446828da3080e365a682c40b081a40ea668d07d1b5e10248234ccf85da0bda666c32322dd0a6622b829899971bbc8684cc98ee25472067c57b019d331e3ba87f6998b0cc4b234cc38eea483a660d55103e608047c84cb19df234440fe8f9c85670acc65881f12bbd32fe3bf85f90e8532e606f826e996f08bc7e44cb58ef2591a64fc31b193d32ce9b38ef499633d0c0fa8f9c995f040c2d54cab86820d7a64fc025049532769f29054992b0cdc9ce4c8d864e4ea2642c2db06465b6ca314c83865e0da2640c519064e291a48dc519064e361a48ac91b08962452419c83310c931fe209835c98f70d8ca3147bb8f761522631c34725dd313e012921a98830d44a2b4c3f8db2517261ac3390c8e1da2606c33926bd302e29487790c8e4ef2604c64728452fee3bc885a97ef1b4c5f9c337054d)))) (q (q (ReplayFast.packedGroup 6 0x2cf619c874b069e087446e90f116793fae1748c7e9f4b1c04b324cb7996e360215fc323057d3e4e1a79616992f140464b44df8e9a137a11ec02504793e1e0b8955886f700a41bd45db8aee176a524c30b14912fbe0128bee9ee3009497c4f6b804a48ba592c52116493d3e29092709e871a1cb8e41598a7a05623ffc3490ffd3d06290935491eb0cdc47a4ad18b1a2b4264fc025252d059e2c8816686130c2464f4f3f8c7a51ca795c53b2d610afe16d82be9e435da4bc54f1da89656c278cc3152f653c2618597ec9e0b162cb704eeb865a513276ec32d29d9385e6008e1702ea05cc1d98d49002a0e2c8be4e7d850a1aba545c45308ae2a2a716c465170537fe29d963a9a6720940cb4cf988d2125263fcc7f0a9532c614181472391329e05b9536994b1d2cb6c4ca3a5b61bb2604c339181132661918dae992f141c21584b8992302d44f94a63874e298a44fc5cf113d322e06693ea990f06443c54c77866a0a8a637c77d260931ae19390d50ea931a628c974318cf440c5764c658a66168626985a098c314642a54c5f84ae3d1a57bc51928d9227e1ae889f0e5d2ace62f8af715663a2257bc2bd15ee3d0a62fcfa515ee3a6a62dc0ef0879189e196862708a2234a626ceff1e9a07cc68b4c4787a24b8a621ceef03ee3b6a61bceef1a0e07cc7a14c31ae1a3e62617c3950929309e29c8c2698570b6c17b4c2980561fe2613c77d0aad308e3b98b0a893b055424e4073851a01cc8bb4c218f16442a60ac7370c0524c618082d08def022c0d6820e86e71b7c95842a583a61ffa14bc0ab12fd01de03b88dd054a0d2ca6a821d065e0c5435e91f906d20a5c15382a303564ccc37b95cd177a25aa0dbc5050a1612e203bc2a5069608748668373036e4edc1b9834b054a0874197948d052e53541b482450552164cae38103126247e4adf807706960cbc1b4829706e609141548759043a52342c982a5219a4edc2a095c7126253548fc80b92b7e1e0c2c9834b065e0da43ac8b0d0e72194ca1c856d2fd924c604e82450552164c3ac821d0c221a2441397392e8106de1b081b7006e47a234ec93112bd0dce15290cf0696433410e832f21a609240da8373294203947bc45b18ca21e0a27dd10516c103f607e87b70a990dce197821d04920d2c9618597291a58748db806316c10a5e10e82a5065e0d2c14b94b911ba0c7a14bc2a50696535410e832f06d200d48fc84fb06c206dc0d5829705420c7c37b8c2318422b6434583b9230a1c4c39b8165188631346348c65182a16c434e82b906e530861a5821d09f60d8419782a5052e0c7c37b8c2118470194035826a9843087427d8361065e0d2c1528297063e1bdc27e8c210a1e107cae681b7006a0fd4096839698430d2c10e84fb06c20cbc1528297063e06ac6b38c5104d6441470b44fb854a187c02190cf0696087427d85670c9e31441358c2103d6063c6084c2189f6162c0b59438983b32c460e81ff2c4530766788c1b84063bba27dc34b054a187c02190cd006a47a2152c34b065e0da418b874b0e9a0c6c012802b054a0a8c27d8c9f0492164c60d86e329021ce4b384c1b865e0c5c01282a306960c6c27d82490d7a0a9464f859300561d3c3a68491024e47e4609c5730c1a16dc1f644fb8326063c1978317004a0a8c152874f063614343a684fb0696304c09a80c104e209ac8d08c612bb1304e18b832f004a0a94151874f0e960d2c1b48c130f0656acb1486d718be306c012874f0e9a08440eb8572983725540b5959898270d2c19783690efe304a60bd4b104e1304e1978317004a0a8c152802b0e9a1d2c0b5812d0dc65f1c2c994af2b32317c4aa4c11801e002405e4c0f8a760e9c3764c07987e451caa04c05840e559a601c12d252524761a194c712392ffe7188dff094a38b25c3c225170d2fe626584530a9d2f5628b834317a718ac5c64bd18b1a443a5e1c7b701f92f0629885a0977711342a7415988da056425e4ba38a7212f427b8556971f14cc48e4b8d864e52925c2c12d17c12d362958b4d0e9605c429f87f908ce0fe421f86ed170a1834243876e970b0fe421f86ed0c1a57b25c1c3a7017d2d4626284630a924aa42424b39843a2ce259ec21d224a2ce613590dd1a660922585c52524e1226e35a82e9113521b600e81f3009221b40e7423d847a090c18f4b098b721aac2b94af785720ad47a74ab39d360adc73e4a93811a2e0a360c4f50d81298e91191de94c30f1422c9195251d290e04e8035218d22b68f79339084520f619c96dd1482442c411c63b0ae520862df910b0c2245723ecc5b725cd196e63086110d92196a306c6110b8215ca158d17922621baa13dc10f056209ec3df81408bbf0c9cbc945a18a2a152a281c77d0bf61a5a26fc3170e960c2401282a30dd5136629b92d088bb051c0a88d48879b00dc120829f27b10dce8f884a91045094e2cc876e83cb00cc02f83e7076e1304600839482cf00c45d14135806a4c32069c033072500ae09a874f06e600ac06985a108ba0e841e640d381a607bc0158373026a172c0b381e50e82494c0f7850d0a0620f4bce41e58e9e14343a685030b3218b48d0843882cf177c4e541119e3a0b540f240d380560dcc069862d0b32009418b8309054a177c588862d0b322bda069cc570056177c1b981350b9600943a7850d0e9a140c27d8509079a) (q (ReplayFast.packedGroup 6 0x4372a55c2831949293e9cb8f1d0bda293aa53c21d0491529623285272461287e35c86b3143d24de0a480149247248c2258936a93b1344ad05499a3b6054cac3534b849209342c5934a91b30b6c46c536d9abe4db415454958356434c1268759296552360e996bca90f19ac34a5243abe639c2585c777161548be0ef9492802300441db5221a2f25b4a7c3c7710672191c61a8a410d8648ba5f2c3f922f2576a419c833081d2e6ea62947b20aa369c9214839a1ae30242cd83390c8a437401b821d02e2305c1a992d5194a2f94353866b0fdb3cfc2b946238c8e1dc4276ca41186a1b0ca258f1d0bc21a3a208c27d1f0e5ab40a683511736488217eca07002908d69458270833f188c0cf8234800f47840034237864a115c28b80ab0c520bf49b184ed082220e43d187ed046d0bf6192886110d61fa43d18237846e0bf4b064237815618a411b52a18d524a82a39c51713a5208e32688228c4302e497045cd8b9a188434254718bf65aaa5e3cb8f06c6217c2998517178d4b5e2b592d6833b1cfc82c819d0e89519e1c58498a8bb0d0c8ca4a89951246c2a2dc1652b354ca6965932916c1515e28c854d220621726a3c33502e209f40a683512d5a53e46808d46a89b17441758730a893080cb1c54458356085439c82a8a8830cb49a847a58a661e945c7542f8efa578aa0cc5fb0e790f8e1b583e2a81f0dfc73850f18e9a43c23c7c78f0fa150369fe938722694ea619893a8a5874ff4a0691349dd7086c7754c1786a605c43248335043a50bc961948d061202e433594d5182d5036bc19386a80b3c44234928aa7cb41f4bb4903aa79b0cac580527da4fa1d528c8c32723214ede228957a90af1b7c19b8857296e2d329a8d351220616829d5c34122c54ab6323853f0e9605c486b852b2d1a0fe4bdf91790b3244c405c944b1e3a0e5c1d492aca4ef30d432395bb0d96512c78e85e30d1d0d76406885f114a0d7463087252e8506f63589276807706f49a7803aa7531dfcb48539f88ca4a129cec1ab27414e462cc8390a7031b64b0d53678bc24fe29afc5ef0d314d6ead9920f0da64fe437e873ea6ab1bf437c8572a6a7088c0ab533587f245b2998c46b29514cb6326876ea5c7149c971530981165c140418014a06f129c81b5307a7da50da981c3b3017d4be61d49406a5eb5bac1f6837f2895385e06f8e1698cf1464633883ea5df1fe423494b6a5db0fac83452e780be5ee4260514d819a4532971c3f9250211940ba817325ba054c1d99368a5bb449c00a838b09294b460158caf9802385c06d8cae8ecf0fe429186450eee5a34bdf8767256300e486452a9872a3d02953c39307220024bdc52a586862e3294bc27d2aad4a3e1d380bf2b0e554c235846d0d165c4ca258387296d4a161d38be2a4fb1ac43ab92778c3e527a93ac327281d49a6359946ca4970ad47b65247812205b2921c3fd224d457e37883450272457a91bc53d26d148ce19791a2a04b17140f24f91835e17c410c4d4784fa580ca2792fc974340946a381f71f212dfe5bf8ba097e709f45f9522f843a19aca819654a45706acab052258a4e1b449d984932bda119c90fc6390ae5486e2fc83f6a427019485f52118a4a1dba905d6e92b4547ee0f88f46a3e30d3c9e64205845e08128ecc54f0a9a14cc14d51d38c9243e2750c4a709463a828e8d0d70f1146563129194a39f14e49554ead9d423ab42518ea48887184422141a78526553c0d351ab8b721cdc30051a98b26184c2b951a78c2216fc21b947ea0ab51ec283962a9e7711f40138f3a993b415464e908f07b234f28d2c73714c546860f88f909e2740947b081f51e25465628f8b8c99833304aa88eed03f63cf28c9c53718dd4646299891ca31f1ad4a36489188ae22428c6c51926ba4e4a8bec519171918de1a98ca4871f06bca11403ba3de00ec24c431b891e0e3c97940798c6e19c48ba853b0636037c03c431b88ca09bc18d910522a24da218dc701069e480c1388a49060a0c6418d918ea2eb119429d90d98762014203cd1830c6e53f4338853b00f21c048be81970efe436203cd1830c6e53f433884650a76480c25c966522a201e48ba918d292e0c4c182918f844a59cca4996570bda1d028c6c3110636525a8c1c521184d45f6232910500a2523a8aec1d501d609ba31bc5fb259618dc33886f922ba1194966940511c145d61a58196a2bb17ec33886970efa1dfc06f95108c6f17ec338853b240643148ae874f120218dc1ff82250c3e010c3a1874118761dfcb3f833b087e074c13296fd063d4576232853b09720ec42fd96570e81454688294ce81371dd4199809a8c3314ac3b740e78d2e184434c40e181ce038400a81570c3145262fd9145842e00c4108513f80ba00c42cd8c4ea2530b24161831ea2270434026878ea1fb0a2c63c50f58eb22f7a879c283278143560b3933b0b224b642dd83e90c0a181cad98f1ca1a301ac7b550cf8ace0e52866cc0121dd431e01f83e5217e4c3c60093129e77043479d50c58a521b443b88bad0c7e18cc3b5873b060617848c58572a157119c3fc50798c62596a82cc73f09661d1282bc58d0b161d9a619c01f186540e600f83d7254d40b6120823b0f5d40a608682b9028129d620585830046521c53a4fef849a2cbc211462f8c5e3bd259ec34f043a09ac0ee874b06722cf49c781732cf1) (ReplayFast.packedGroup 6 0x10b622687a4857f262c4ff919112a503a609e80e908ca500c8ba80790a76053c25991dd26d21bbc37c911d1e3a5b444e081c99316267c4b589b103920afa1c6c32713fd03a62a080e9032d04fe29d83a70bf24bd4ad640e991a204f4216814f251e273c22980e913ca134409f40e98c9214ec37680bf01d2038c236838d002904fe80584b320f6053c76096df2ab60ecc09f84f71272500c37c91b91e3a3dccb68955d2a6d10b621688d08967053cb6f87370bda47742358f1c885b04f43b885410a5a053c947802b2dbe05c429d89cf2e562794268813f2dd612fcaa993971e3a1cdc07195172ee206e4b53824c827f053c760928f0056556c0bb81710e26127c805813f21061cdc216907a827f0ae437987c5027d10b680583b32dce1c0490291b920fa10ac2168f732aba41fc6f781f90ccd0e3605c96a91fdd04f62a0813d08ca12cc3ef838d074e2f8c0cb438d88ca14ec2a0802b032e50c40a7936907620ecc1c685290d3614421c6c5410a7600ac9718197029e4da41d983b108ca4774a7e9551122a273c26b89f5107a0e340718435224e425447b908f07aa0f8433d90431a7a424c540c033249923de91a90e1093120f62b58571242e18043299095211e19ec849469b8a520ffc2009169224e125a259c13d0a821a6c259939f032d12ce2a081970056119429d817118022454aa8814f23ba4da44e784b3211e0f541f090431a7a41e4812469b8a8204f488d814f0f120ce4a6c458386822d12246c8f71199069e27b883c827b04f4468415988a6557a09ec541032e3b8c29d8159097611ac285850909ee12fc5f8813d091a069ca8b448d8a7656545f690de834f3b8c29d8159097611ac25f813d27ce16fcac341598a82065c1d383b307622fc4771813d091a069ca4c81590b0615ac3868601072e273c0b58c9c8b0704f41d981a72932056429d83f9074e00ac8e8846d076212345f88ee30c9e1c244e7828308a6046c842816b0b0634f420d8a808b07108c989824c871b2fb438441a7a9fa05c41d3802b07622fc4771813d091a1fdc29d80b9244e12b41c6856b0d361c0c300911d034e31d44e78453210a54c482141a7802e19742119313006600f466089cf08a642148498e5b1dea426426b84d10b06069a1c6c0b90762193c1c691f297e33b8c09e854117e2065c29d84bb0a16142427b96eb2dbe4f9ca8b9552a7cf13dc32780b925752fc62a081970a8204f42468ee327ce0e9c01583b32dbe1fdc1fc853b29fa52640ac91d10e021be48dc94bd083655d421a8f3f0ae618c44e784531d8e42147be94d1202a410c847805317e155d60ac86f929fa4b348e586eb20b2273aaafc457139152f6b6f83b32932056437c864f074e108c86483970c621d12a4cd4b729c54f9eb6f80b9244e1be4327838d032e47ce8f980c4871b193c05c843508463cfc1c68572a3e70c048f95227817214ec49c84bd08d6193c95d448d827a1504771848d0f1547460b9960e891b474425f96df0a76474425e846b0c9e142c49c936b07f20e9c1d9802b091a538c9459517237a1092246c48d032d474639991d0a1f724e425e93e708d6193a246c0b907f214ec0b887890ca2435c87d848d244d1f0609f80550f814cb65c1846b074e12fc86f9586827b04f47e89263889a115c4ea51e5874e561a09ec5410f1604f42a08ee32ae61e22771c54129791b3e19c86cf265904f648a8fd1027a1f7e2a0878a84a3135c26889e0827b04f40c3c9151fa104f62a0819729fa053c3c48339027a2fb4380940324c60d44a14966b086a038c9b5846b0762061c1898823035a022cbb18250827b24542a08197027a053ca7e81772aea39440b587951a6a402c81d87df0e6e52644e747df9d82127c25f9083223a0ae47b9813f0fbe2e2a09ec14f29fa047409e8bed0e02498c1a8966b1dc610d49b5808b030d04f608e8541029e1e24a7e95751d82043409e87330e6e402c0b6908120f6557c4378f72827b053c760833929fa05dc24f9083097e24e48ee83b1223a11ac7b9882300a60af43b7813d0e721f0c83d900b0fc207e48f25575939e13444f2557386720e9c29d96eb170612fc27b87330dfa208c3b754e3a9c602c400a556786464eaaaaecf73056a402aaacc3f507de163c1cc55578442093aaaac343168923661718c6a91af555446c88d6aaab0b9c17088f08f1b15043c69551922a421264dc533193552661ec907a96cb488c2614a3b874e526250fca1f147513ce22b84f2960706ac1b04afd95fa2c0c5b986b916c52bf65b28b050d662bf2aa7c44b148d553616d8c7ea58b0a242b781ea92770c8c6c3493989ee4b1244dc913127624e444d88fc9a9b159c2dc839907e5193e3278d4ca9c7538c00a5449a8922e82a3ed47d1fa1552e36990d697872f0c2a75549a02a53447be908f2a6f07e453c553588d6437aa98c3d5211d54be1d685eb07d954b60129574aa2f52dc236927b017d544e2f385f30ae5543623584bcaa074c943a047b78a9e1edc07f54ed89a2153aa6cd65d29b24582a75cc01266a00aaa00d4011e7d538e8d68c2ca9b3193431d93549697114c5a554d78e025c22a6ac22104a11abe23586aea99f0e9ca9d4b9d973a134c5d354c782aa4b1aa62c3b3097d4f5e0d5808327ad2a361d38a8ca9831e8c2ef54b9970624de0a98936a963193437454af8c8e))) (q (ReplayFast.packedGroup 6 0xd94020923501060cc40b5816921c606aca6e82a304fa489a871c0410efe48d419881692d56020c0158775250a46bcb538013043e0c7ca6b8741246e164c8715285a50a159c0d790d92bf60c4ca135285a46e4d5411091dca46f1d049f686eb0ade485c5355235ad5600ac19894390432085c66a82452886304411d80bd06ca0c7c0098fa5a41205b40988fa5244f44748dc84bea4130554948950294a314ec2fc83a70d2e1a64b75866d272d282652887bb141228049c98a0c94a3294452a939314991eee29987bb171d2e469308b90a3e7436412784430ca5477686c824f2323157c329857111c1438639f87430b1a4382891d1bd00c25312885d3550e85438629d87430972477c1d88604a1b3093c2cb8248a12b5714b3b8f4aa1271cfc3a193ed22f2597a837d2170cee193caab50258a125b0c18f4fef8a1a562c0154f2188d65b0ca7c85729dc75bdc3a04af9a23a1cdc2de8af9097d2a5622b844d15293b4e2f896d09a470f841ea8d22808301044e04d01936613444db43738a520dca660c6970d2a17849cb4c9da3a24a2a632c4f728bd05860b0815b29c530fe19a81ab241130d629d8f1d28960ec49554c17825a58b25f1d4e92b662f8c37e8f1c97c71cfc3a186d70bc23c7241ec823241d010602088d0830b0cd4a34415f8b8a16e41fa40c5872216647904041818a1504020818502bd1e3623284b900d2480a0c2c52708ca20f40cb415f8a82065c06280410f1a2f8c0af8465066a0614096814f23ba48dc2e287092d2e0a04a8d478d80821e342a08197018a149c232883d82e214f4a008465025a053c8ee91230dea0e8491b478d8a8254442a08197008203145f185410f16216c0af8465029e1e345c189148f1b15043c58465029e477491b8b830b8a1e344e7870909ae20f44fa4be38a82065c02080c502e2119419a812d187e053cb8191dd29ce48dc0b68317204928a619f8a2882bf2fb4680833504fa0d440af93c115ce566a5a2c5bb097d150e4fd84d313c5069e4fd82e3135d01062a081970082069c43587a3018a150c60b92ad1689150e0208543034e21ac3d194fd0a821e2c3fb8b44808315040208196836b26245c7894e830b0e9ca7e814f288e2f8cb189587097e560c23581852f5e437a020c0410a8606d40624c0d85c626c20dac3a702e20cd40a78be3265a13dc284827d17da1044a8f9516808303140d3886b0f46150c17b82512e5627f417189b114722fb40638d01296e06d49f98bc3015201bcbeb80408a87069c2a08543032e0314aa5886b0f4653f45a245438a82065c0d38543018a53f443587a3181a1b4c94b8bad2a1e053cab94c0d90d61e8c5a245438a82150c0cb4bad93624bec4b54543834e21ac3d180c513ca150caa3955b168b262c3cc89fe8a875f5c48a82bf939e52744ed41a7818a15045a281a7057e5de45dc90d70fee56b436e86cb0f1619b478e42bf834e2d140628bad0a86476422b89e5181a1924ad686690cda19c4a9e82be981b253463289f48a872eb40d38b450a86115c4f289f9181e03b495689fd131627fc1a09268975b2eb45f8c44d13b52eb60d385439346153a0d3c541032e2d1406281a713b6150c22b813f13f1150e0628b45034e276caa58541252e26c409f95ad181e053c3c4882b29a1069e2a189ff074e053c5f196df2ae6069a2a1c44d252e2eb44fc85f90a86053ca23928f278e55225d6d195067e26c25a5c9fb09ae27325a2c9cf13ca289e22994ec934727f426989e4921714644df48f78a2a26da44dc0b929c51f7e05c84228f8b1dc43fb46379c6211fc7d6441f867213dc235876b2962442a0e4c5910c0104f610e863681d3268c019890a818b15040cb841f273e15040cb841f01d204f406287c5039200ac0b88c0108ca15043c3978d23ba1bbc44d8b4b21091f1606280e90f83273c26b89bc818b234420f813d018a0726323852906721dbc36d86c91e3a0ec40a79236818b107c23280e9027a14ec2a08787029e47749b483b1076603145f6870301c610d478e9397224e1a3caee9660818b14ec0a79369076211948ee86ef005605c4600955b223a0724b4b87090d56289c3e08695018a1bdca5b40c58a76031421f8301061a4d5c9d947c1a23a10d40628301061a1f043439357093205ac10b47c18d32092c379c20d0d873f446f280f71a31160e4cd84d71321107e88d813d0b0619241fc853b02e21b0c1d395ad0cd219b40a78be3097e13dc284947f06fe107a361c0e9027a160c95685410f0e1974128899f13fa42bc35b86b513c5160e2a08583032d199e01b91b08b072344333813d0d86303427b92850b051b0e09e8583029e4a3a2c1c9c1027a556c07482512e56153c43587a3133e262c2c189fc8ccf15040cb88d10d86199c07487c1074e0ee40bb849f20de053c5f186f31da51f063e0844d17391f061d383b902ee127c833814f17c63b1c379c4bf2b0e11ac3e082af21bd1b0e33380e92e564214128c251139d199e2a080e90f0d12ce3238bac81d312cc8ba813d08ca03a488d91dd0df241e478e44b38a8212cc0cb44ed8a7630345208c3509ee1b0c86c8f1c8967234409e80e909da12cc09f89e5139e114c98844ed8c8e13b2259c8d1027a267c4f2814f0966218433383a7170658c4a9d846d011a52da333c9cf2e5653b2259c8a7272627fa074c0e92235) (q (ReplayFast.packedGroup 6 0x5c540638369061a2a54b62853b2d220d5c94781310bea17a4b9c8397237a563c899864f09ee1be461784bc967301041988051152a14ecb4891b30dda472c90b860d149606ac94781670d852a56028804106620da4188830f061a0c2c2a0818b2d2224542968b39278e067454a4b398a762ce4ae897832e2a4364127824921a604c45c8855f02ce5ce48ed924902d92ce68ee90932b6606ac1b094f71671424e608853b251e17a40f686f7017a1004288843b095e4814849528f8e861d145c8859b2ac14a16ae8978326e918de31b8fd8a49f1d343278308a46f0fb478983f4a34b4d54b2b873ea343468423c847b02d6395a8d0d04102d611f472350e18dfa18c4302506f981e43848918f6189ee4aea0cec19d0b1a1cd430290e11e7b0ec42db85072b113c4e0198a229ddb193ca3d4d219e263cf40fc81ff1dd92e865d094491a4207ec7b04fa59dea3e940ff81f11ee93e9680681f51ead2a5680a8f7d152a07e48474f3da3423cf2552d2eb1e9513ee0318059042d044e0d6821080a3010427d8aa50226014259dc21d06624dcc87c41138a760e9cad696eb0ce65874a89837f07d901460898fa5069601dc10e8331074e03940dd80512362220c01b80390496187c02196a716760fca028c53b2dd6087457590d9204a5874028949682273e942ff81130126009410c4fa5981e1dd43bf928518222db48db85c30696087429d83a70ce65bac0dd85732a263de40d794ac95f30d542b94aa589f601043ba877f06622be4771853b074e5bac55280592b1e3e9432781692dbd3e962af91da954b13ec57c8ee3074e01043bf8331154a56b41fa87370bce448c8374aa589f62be47718aa500821dd43bf8331152a5744b3593c71e961cdc2f991df1f4a119498e95289dc7062c0204b3b8e721cdc2f985e705523c848ef4af989f62b641d391a507e92b6604683a72c6214ecbd38936955314cc4a94a95952a48da552c4fb008217fc049821704320094552806315f20e9c8ba81bb03d92a962ff80930c5d255e2b38b3a8c5f085c10c853b074e303c1f9931d08ca4da494891de89f701041988aa90c5e0d2c552895709f60874380815526d605b494580352df113ee0208aa90c5e1dfc198834b154a255c27d8ad90a760564b758ee304d2523cac4850700a13b8e5b08cb31e961644b0e44fb886a13ea56cc0410efe00ac554862f06620d2c552895715161dd40c5834b00ee0874198853b15b22d84a4b91050ace1bf48ba85bd1dc52b6629d80c7043a10d433a86732dd615cc86c8ad902da4da43ed924e95b35e5c09997a112792a9610e95cd012a00c4ab8495796da0d2c66a89570e0206ec0aa936b2a8605b401a914092af2db41a5821d1ef24414947462f955201043ba877f0c5e062cbc1957f12ae0564b3593c7154a3d2c659893715b2164420092ff2b11255e545979712ad2a967a58cb30e6e164497f84be8c5f01043bf87751552062c3178aa515b246ca552c0410efe1dd4554818b0c5e59ac9e3802b154a2a2c3ef8f4a954b01043bf87751552062c317966b278e00ac29d92e30fbe3f147a58aa48c5f18bc56c8737122a48dcb3593c7087a4c1c2dd81690c0a1644659462f922a48dcb3593c71e9618bc018975f012a4a3e0a995528fbf14ec97191b30dda472c90b805f098218343ef8094a46f5e344abca0f0f4a255a56cd1cb15b12ce62af88e0955300ac0208331155208741a58b390226439491b80b9016224dc945846d0a760d5425e961d1e7e4d5291bc33121ca43e4a53863d035a4d549b5928a82270d2c03b821d0eea1dfc1988113182246c400696ab0dee35b42fa81d30c3e194c021857105124662089c34b043a0cc487c8aeb294e4364329831f0ae21844b5d8b610512044c103814902d92ce61a5821d00560cc48db8b6d0b86075491b8b39017202c4a7189370fb60d540b6864f162a508a59cc21d294e2ce461681ad06aa005291bc21d256a2db41a5807700561dd43bf8331250a4a3c2fa914f246e508a947d6ab235e02f418f8013264a5ad2942c34b043a0cc487c90d9246f29743294aa9955201043ba877f06ae00ac29d92e3246b0564904d77922021e944c55191adbe193a617c13302b25de4bd0910095f3062cbc19715066250e410c82170262018c884816d1a620d94904831e8fb705cc3ed4aa980821dd43bf8331185e17d4554820d15f25c5c7d2d34d04992be66178aa9041a17d4020877f0eea0cc4045919123692aa661785f50e6e1ce42a0804100561dd4198818b1f4a5744bc1853b15d60e541b2923515f22aa49014af9af065c54296813115f205b291ac1ab2966434a57cc53b2f0605540b2956f126e2be4a22840121c740942884fa5985e1cdc39c8cd521c611947d2816d127212fc01a930f09253e968718cd5185e17d439c802b02ca3e949978498a1c71504020877f19aa30bc39b873900561dd42968fa502da4fb401a8883002614ec21f81310abe45ea7d2c04106ca3354608833102aa059457c9445041e1bdc698823b017a40940508880985f01043bf877500560cc40c58c2f2ba25c545758fa52336434c124824f21b2081c329849d0ae20a241b294f89f4b2bac0c597152d560cc4a1c82172212018c1b28fa5063d30be02096ab246a438c0b58169185e1c0439995192ac130be232874112721b5461750e38082) (ReplayFast.packedGroup 6 0x14ec089416180b6017c9b4411382d2480c90c81130cce50da089c365066206d402f83b1074e2bd4089406d82ce01041b28051066215040c3806d167219247c896a902c207643818705122e15cc1278f3f01621a2c0b69229224d2ce63c1874b152b14ec971406d8a8201440b3818700da2ce42328cd5016224dc0b69303224d18be28c8b4a80db01b457594ea80db02e4058893702da449c03683af047d01b625f806d0b8e5a5c54a418782ce01442a081870c5e3e440aa846514d714ec05f84bd07621c0c78e462f88ca18bc0aa8b828c5f33543c185290c5e46bc294802b14da4a02317c465007200d424a4187830e0a1c2fe862e850f0e9c0da4187850e010459c802b19aa061c60880bd0d1617940508a6a967300240d682192f9a083a143c04100a215041438cd4922f0c4c11082d5112b1c0c2b9450f88d6143a441c219041e17ac0f6470d8bee06ac79041d985ae0b5414181d929c5167e0d5936c847f447411f41879822085c0c3856f03d90a1e608802b06ca13b42b783b1030e16e42de81b70dee083c9c68783017a08ec65280130511061e1b283312d560864a1c91af017a08ec009971082cf01041b280510662059c3bc81870c925aa42cf80b1126e0a1c386808311291c362a080410c925aa42cf80b1126e1de40288f9102da324461a865d02621c0c48b42878c925aa405889370e1a020c0b594e3244e4f04769828718691c36b5480b1126e05b45f19723035650e49c691f7223a2f4425f459f99aa093421180932625061e02081670ef20d9402885410e1a2ce4441802d01265a9c8d7802b263e087c05092330cba50dc0c386890d1606bc2cf488391061a34122821896731c340208c1102ce1de42a08b39005a024c0b496a70056489c0508ed3030f14eca1b818708d6512a59cc0410e1a059c1b28f0516723412782cc11244e05b437b938d253d341601580410ef20cc42a08149182214ec6488d05235e46b481281869a0b5aac37b911d2b092ce62fe97dd16711c36020816706ca0cc466a816902d61c34aa983b111c2081c1268689272e1c0c98348e19da60b441428f1c8e1b3354045808315d6489c76995530762238478e86890d1a4c1ca6e82110e1a5c2411e4bed874e22ca5f1c0b929c6489c107802504761f6a5cfd02509712ce61f783f500722ade2fb839882b7056c8794a95a1ae1e0a470c24d049e06ac0d78313235a3c8408d44ed83da072211fcb9f0391059e020836500a20cc42a0853b036a0e9c1d883b302ce0fe4922823f09da0554045889582d643cca7144eda43213b401694e308da4f4a276d21900562bac54a8f0503ca05a487d423f8056335405c94e323a214ac3c141b58a7610f421d925d07fe13b20b3c23f0a7601041b28051066215041d88167259a3c4421f84012d4e044c3c19495036a43d4411850f8e0639f20dac24d0ede06bc58a8d050dd1044e78883b3076244740da853b087e10042878f050c0223841088113047a0a1c00a41b587660ec429d8a95049a093c25b81ad062659bc8d6416787660ec448a802b047e14ec020836503de0144198835715ea2fb444a802d235e05ac5dc80bd043e48cc87881671dea092c87a860d0b16471c128907b2016499c728416782ce06bc94a91c723b2217c1b181b4912b01040288331156e09341278b150626225257ac3650662486455b8a95005a510c0b480bd236a12f410f81ab20492a565758a94956f184433b4a95849a093c0d581ad035e46b479093d2847f08fc53196312a524a4498e820e847f335429d8051047e10f421f83b115d20724a0a911c8393085c0e4820e847f14ec0288a8d047e10ecaa9929124b908fe0288041151a00ac66a8365066244740aa888302da08fc63e80350fb64502441c33102aa05b401a8883236a004c0d58130951b085c10785910a8929068d68d6c907b084c57a81ec8ccf1004b5344ed8b7e19da221cab7092d061e29680bd235e4a1a028c04106620144b238186833b43e4333824a830f014422184ed00a201041988369061a110c29d8a41030e06741d385e72dd620f441196be830f290402884430fee17fc0c34a418082110c41280510fee29041988369061a57043a1874524c21bf436988232caa2a340c3455f9dee3d240fa8fd28887014402083312d22110c2af85fb278e17842f685f906d20c34185818b0a762f8c78e86f908d61abc25e965502d219249428cd51fa2425446f455f80a2010422187430e8a4984b7386fd1496166c78e444380a20104198836906220c34185818b0a762a541d3855f08ca45d4971970326d2477c948816920f24694b43928523e6110cb348a4a926b343c7cd81f71e91157e028804106625a4454a8b39278e14ec1d396eb06d20c340c5855f181e031c8c885e70c9e41bcac78061126a3f74acf8e9d296a3d428c8c74307ea1bf4042864f2b1d157e29d83a72dd6424c2f995132b820ffc85e95290876157c042958ea12748dc3a24b398bfe2ce2617cf9b1fa607e47a44b398e8648ac9474a9580a201041988369062214ec54a92e3030d2a56028804106620da41868a95167206743a1874524c21bf43278a4b049e59549898037264202c451c8e71126e005427b816d00be02fa59cca9500a201041988369061a0c2c59c8c2f2b6606ac86983610546290c8c84c2f80820144198818b1672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104198806d043a01dc03180e523a6192405c824b265201b433880e58a820104028806d00c6039403b834b066206745b08f3f043a06b4b608782835b087487296c503ae2be4945419d8a820104028806d00c6039403b821d06621e0c3a5852b2d825b14075c53b085e3272072d1b716da170c9278077043a14ec33883f90f06188429596c123a20754a714063808201b41a5821d00a20cc42a084fb00c60554878816701ca067441193970f050396036804100c6087495a8b6d236e05540b384fb06620d2c878807700a2150433887830e96208c3d7965512721dba031c04100da13ec02885410b6206740d687790d12190c5b08063033a01dc1a5821d066203947f7831f2d8e03ac27c852d2b16449c9ab8498835b010403685b1033a13ec1a5821d00a215043c1874b194a1d7c075c33100ee08741a590250a7649ec288842f16c203ac8d8800d2e1212e2075c0eb01ca14ec03b834b043a0cc412481ad25162cec49b835503ae5f922d8c04100da46dc338804100da0d2c10e84fb0a8201443c18ca5236e2db42e1833100ee40942d8853b0e961d7c41185110d56325a2d8c06d00820d2c10e84fb0662150402887830b6230447bc91b70ce632945b685c304960e3c01b8f6b0ae61a9c355876f17da24547cc8fc713fa1c7439190968b6346dc5b685c3043a0cc41248c0519a9059e0ef8166835b00340d692c4833b0874198819c89f7010c575861f288513b635b8a3c8987119422191de87e31d2c2949280876b0d1464d423f8b16599a0e4c3ad0b7212fa089c3f507de163c8c2406d8226010403681c9076a016411f43b580da2b6408941c98082044c03683a70a760cc414380590316072211fc53b0662062c51d86892b1d07260b491db2b1a563a036c04102260e9c0368541076a0724648823f0d1614ec0c58a3a847f0fc45978c1c83930ed40e48113074e01b402885410f0608fc93197cf153a0fd224dc4f709850ed6036896a847f0e9cad690d726660fd20f3d18523c9072608983a703ce0a1a089c53b008200ac08987790392245432892e121ae14ac73880b925c643220e4c06d039214ec771823f0082045cbe7896a8227044c2298541008201b40e4811700a21e0c648853b0662062cbc1895f076a30747a593712f890ed6346868b2cea0934a4d91b482271504020806d0392045c0288783192214ec0c581132f9e08fe97587b300c6476a0ecc56b0c15072603681c902d601040b4818b00a20cc4aa992eb00be5d7c04a802d049a09246af81d90ef2192434682b311be044a0ecc60905662a2cbe58fc482270ed4bcb81130a9a218445381d9278a29543d28a0c83b329343d28a008393150411f8c9100821de4015806d00a233540e4844d08a62a440ec868b2b0a16ecb3b91b325d6181c5bf8b0716fa163435a8c4c83b314ec5de8f4b183a4bac9e3922302aa40b426141c9847e01b47cc81c92f9e076497595851f8d072666a8541047e3244020877900da0144bcb81c90d1656142dd92cd286e3c4491d860715d2163424d818b04a247648818a088393010411f877900da5e5c7cc805103923f1a11fc06d00a2182429d823f00a201b43048fc71f3207644b5423f922a2a2c55286ec83b3080c68641c99dc6044c3938fc4822f062cabf411394a61e94505406d80820144198854106ca01b408b80590316024c0b497152336563c8de802b15d6434c1248207022643c416b870511c2208c3c14113a04a044a0b3c70505ad045e036804106ca0144198854102ce11940c581171f2232440ec81c902aa29aa0ecc5fd29e1072629d97152f06119401592e32ba20e54575811302ca55bc0ec8498822f062c2328331022e0554b3293030f061c0c38288232b1d045e0c5978308ca0d94198823f1706477c03089372ade563c8de888302ea434c08b823c82cf01b4020836500a20cc42a08167031614ec0e486492b1e019427d868b25550726b8a9783039256b41d385b102aa13b40b69747026116c629d97152f06125441592192ade4e340db8b9e839308fc0aa81c909db16c4ac7449582da12fc0988d71271906d6235870882cf01b402080510a82059c0c597832e2a57441d38aeb036a13b42fe83f4836b062c29d95d12f060d9419881b500c255bc441958f21a60094516875f0a5906d61d38b83097e35c46a682170e1a083a0b3c06d00820d9402883310a82062cae88aeb0db63e440b38155036a13ec10b91732b1e076c24a416780821504198805106ca01b40c595d115d61b6c3bc8c910a5a14ecbc1802b02ce28b649b956f014a438a36dd5d12e2a5e0c276823e8393018c27d9689039113b60aa816d026252543c1423f8a7608fc276806300c213ec5469347039113b611f84ed23b6170c5464495a1e24e5a0dac68d0bca245c12741679f225c5464881131e4240942f284fb22e5044e29d84bd26065c24ace406d80da024c015811300da059c045808329c605cc600411380da059c0208113036a024c198816908ca0d94045816b092a13d442a44958116480c3818705272e238410391b4836b01b4049806d02ce01442a08465011605ac3c185290369044e036816700a2044c23280930116020c0b4816b244e3b4c1ca8495093228b449c86678b8a5a5a0eccaff264d06d624a84970db60e52089c04100a2059c089806c830f00cc01784948227) (q (ReplayFast.packedGroup 6 0x37963ac95fc8373076c0dc4ddfa29e5ba20f3c1e70c1135c651c8d7083730ce40d5827d25ca0a8c3658123037135c610e8d709ae7036cb7a4d71a7ae170a10fc21f273521a62b983ff10d1359e909843e9a9b148424b4d05833635ca5c0d76922aa1a62198c3311969182e1a082db04f22e043054bd38a3e2f4a672c3390ede5914b2a4cc1867219342c6876e993b40f483d83d71a6d326e19c864d071d325e10e834f295532467ca8f99081235f2641c0d700292f4e1a08bd298bf17b40d99560989b088c00a4c478ce23e4a61ac3370da6483c13e863f0c6657f4a27941897b32f64b454c1383ae58ba59dc3330a524ef43b5863f0c661b2459d9168980b0c94aa74bb1a6fe2ec21a8c22315d5055e13e835102e2329410f833529f2055a5fec313060a0a9a5f6c8a7064e5d0c3ab86b10c3e45ec4ad40e183a6452407092b526a65a120abc6d329ee592ca27815725f92f8e34b86930c8e1e1a5ecd0c50c7e18cca274bd1a8a60c744154bc188a2153a5dec343146d2e7e5d490cb15ad2dfe192897496fb1dd464a482181da208239dc4b70e752db619f916296cb1134a2b4a498ce2584a169c1d3279e0b4c0998bd914912bae1a791a28cdf19bc5754b6196ee25b25a8c44b2a55294606f88218ce24ee20dac0df0ce206d235fc3a7068e05fc0be80c7026610f45f688210d7d293e52895b3018a33043368a4e9677512c5754aab88ae2aac4504b398e0232fa583d4e928950ac6158874095f331e43494af59f96317c6ee42218ef20ccc369920f2a8e320c18595fc83734e3c411824f049a08848d681b90ae52bae2f1869695d34fdca544ad9852e2342552c9d508a2270a491c3f91dd913ce2798922953b00948164a91805249aa454c5311151126e90b849a951b43843044a8b853a54b2535c34f29192956095946694a70f9c9764a4d8ee24d6a525c4c5178129063be95f086930d249194207840e44fa51ec74d215528ee01290c680e71c9c0394a29868628a2516c339295d2866aa38f86941b01044f64a0b87ce4b9a504c21d2569280639a8bd08b0b50fc86842a5869e0a921bdc58506f513ee07884fa93b3083486a48e1864a5a0a158c5990561237e2bd8c46915314545a848858c22304a441c34329c101ce0ff80728cb7164c32d471b83fe1c6a415c3351acd1f7e0ff92668abb1c942ae47918672191c3b7475f86820d0c50c470d864a361a379c519064e31fa36dc32713b11afe29d8b648d4f462c9fc46218682188234ec62522f91886315917c8c170c948c045c3a71e434a1a6c4030699126e8e5860c892b0594716441f840e05b21b8c0932bed018e88e8063017d0cf62dd84b8805f00c40174311a0564282017c02f1abe56fa0cec9151f8905660198398822f39740fc8e2280c74474bd5405180ba05a4913404191a2018c0288cc5008102f66ef80f71a1d01460ac8063017a1fdc028804106620c440c5833d022e01648cd83f92b5a0674ac791bd21b245b4b368649242e0da4371816b26c90cf605e8c0f0622056405e806300820cf4324853b0dda5d7c525433d817a0564188802b0fbd0c460ac80bd00c6014402083311dc60c4432483710d32563cada866d2d220194030833d186a181c2358b82867b14ec2b5858f21be126c738431182b202f402883112b5a0e9c089431186e201440ac860900820cc4031969127763f445d08a8a83db07e4442415980820cc40319691017a14ec1fc81ed03165e0cb8a8369061e0c4467281592b5a024c1d3882b042e12540d780611481056605e80630082107cada83f906620da4187853b0622339419e81ed018e1fdc1ab81592ef2326c880441f817a0104031833103da062cb8a97832d2220ac20f86491da630d4520846b0b63054c981442f88a6273a20fc0bd0082018c3fb83f906620da4187853b062233941ab923483db02f4020806306620da4185830d2d8a14ec37686c3076605a40b593c129c502f6020818b00c614ec05e8a3b2e563f420dac6970d2a10f42c583a70762181a0d6c1b5097d039620686be817b02f4031805100820cc421a818b2f0606b4072811700b2466c8de958f21b222a41f6839902d238b2072c04100a2018c05e81ad03165e0c21a833101ca044c1fa9529115217bc1cc958f02a638b2072c04100a2018c05e81ad031603942db86072ba208fa072c04100a2018c05e81ad06625a44415818b2f0610d40728699249a3d2c34e40e58082014403180bd035a0cc4b48882b122a03920d6c3312d2220ac0c59783086a0da418691b1049e06bc10b8169035906be30885b717f906768b991bd049102f60ce85b709f6018c0288041066214ec1b4830d062206bc3438a4b049e164401b944b017a11ac200851117da1bcc30341af8082018c198819d0b6e5a4402891cb242e180486f8a62833b010419880632d2206720d6c4bf2a6a02fa0cec1ad06e2018c0ce802d02d23044b188094835b14ec031804106620da4b55830b061a06b433695fb035e512c23581ed02d605a404193c10976005421580a7048a1a620f6c66d042e07b46088cd4835b0104031853b00a20d5c8e5921721be06b4a6e8217012605a448a9203097a107c90441ad8b861e440f68c1103590dc603186c286ab0884a5d41ad8662093c18696c8833b51f46f240e59efa423c80a81f912d501b6147837080c7) (ReplayFast.packedGroup 6 0x1a744fd50e593a21a744f14caf8a66438c0158caf04a1438e1a38c0f2b5a031c32f817f04bb1f341b187f1101a0972870c91b13fd4356232853b074e02441f783852972100406b843aa0df0e9c0488c0f07de036c06b906e81d3431465380e9138143464fa84d306e6277a610c51513bd03a60748c2121a2134c4fe50d186e62792610c373177214cc6c3854b064a21ac3d182f713fa0bb4171897f12d626c40dcc1ab011e4e3413981b881d30cdc3a5898b068e14cc2a0852b0a762e4c1fc8411018e036c06b878b184247440bf8d49002a1dac31c836322664fdc4068381076258440748ace972714ec3a5852b1725431e57b831d863a2a52862c15712a53dae2688f6a97eb0cbc5fa97028a9313442a44b07ab662c1c8d95095864e146484a50aba522502284ac4c51b0d41be1c0801489d30d0c274501f8e020554b35808f0bf656949d04f6b8a322284228935c8e5f174437882e50e5d32ae0969246994f055c88d4c9588262dda61fc155181b1c1416b85c9097d30061928a4697eb0c2cae94be5864a14546c34be1866e54725e0c52b16f92eee2b79618970b26744b6889113312da610891452185167e42d812d066a167a491ca3d12452d3e5a784cd09962d4a0abc15721fd2c8eaae8ec09637131426689e096230e24955454988a6152257bcc0118ba00aa56dcc0107123fba0abc18902ad2b361718af2915302dc32497d1194d1c766b7812702321bd21c4c66d07f228f4a259407071257b2279d0b1203a1c74852442f89a22f02208c52b0ca23082118c325046108ce170896a82af262c4cf88d1085e08cc0ab80410a82104456d84f3177228344fe8aed10d6498c3d18b69199e0b8c4f2896b136209f445444f3941a23d436f84f324c62da417682e32a7e06ac4ad44f3941a14c42798acd0a9a21ac4d687a325f62e144b34adb8a7e0cdc3a581710a56194486b87f707f24b84b2286cb27d2144478c8471063e048c11d936c882328343a5864717ea4ab45dc841113fa2bb443587a3181a0bda208cc3f082110be1198157085e27f456d89e509a625fcb08881510162eec4ed4adb93fa23d41b986df10b659144f684cd15b6498c2a78b6910d60b8c3d1961112dd2b6e346870b17e2456a566c51713ad10be0ab823313fa05c429f842f159a0d5c2a0878b15b6115c7e84adb93be134c7ee4acd86ae2aee2a089818f16216a496cadb09a22b32217c52b066e5474b4695f9016a15fc5f242ef8a2a2782119c8d102ae08cc50689ff06821464298832722de13342629165089a114c8be861f05dd08ce1a0976106be2054405815713fe14648be861f046627b4525916515da114c22682ef93ae2784a3289ca84670d044ff8af70d62146411989fd24d22792119c14f025a119471684990dea451ca9f415784660bbc5068531085e267c369954b02ae534c4d889db26c621ac3d192fb12d606ac5f096e90246516a217c42f0c462662217d54713f108ce468842f05de262c4cf86d3066e0d0422b897f064a08dc10d960d0a7e276c40788130a560fe430c87e90f42325430f864b0c723dac1198685050206642e585732a821d0437e8f18885f23444c582ef085e267a42bc80b149510be21789ed125a144c28b8515192a1dc44ea89df2a02215a496c9f90a621b4c1a08f890ee257c4b95916311fb0c944bf442f949a27e2177c42f05de23f450688bb1302115c1a09165133923f621782ef13020d044ce851921962aea177c8fd141a010419a8d470a6219e41ab85410f120bbc80f977913fe0c9c6d7892c91fb262c1a089ff0a32432c4bf442f931632ac506842f11fa14c41a0899d0a320c9c8b2946d22fa45bc229844d0d62187c2628b231636527c588501f8db25c0c92887450e7e0a0490a442f91a232ac5068531068227fc28c832722ca45bc22684c5085e276a655ccab11a124b6298916f098a24b2655ccab133d3baebb0977922dd32ae4fc901f19551c3e8b7844d0e1d32aebb08cab101e1fa44ff897f1dd6276a80fc3412ec232ac40a880b203e27b4525842f93fe27948b2812d0db25154217501faec232ac40a880b294a289e4f2813f144e273a454c1ab066a0a8c972811d0d6222a27c4c7710a5632525cac13f17293cde29392dc88bb11740928d489b8307ec6e04f0da5ae11c2681c1472d4533de6818cf71e7207ec77442639a46098a773c00d0012058a681cee703ea08046814ee79f1a07cc6a24d279a4e3b9c0ff81f11f113b9e79b81f91dcd349e80f8f0d03ea3d72691cd271a463272693c3cf07b60f746934d379a6e5dc41e48d2a84c7098c69a502d807a0e52812c21f00293f2e0599478822304441684f878b7e15ca48bd1ad11670204a15430d8c8e28e49c780db07664f8c45986690cda5eda0f1c30d02aa28e4bd7891703c646b23c8c5290d921e425f5cf1d28962faa6b9ca391ae602049c74d73815a28e449b93c71ae64e3a672c52919c93df605b92e0997319c465c4f6b866e548a7a8cbb50186449ca8a493181aa4fea141c30312610496141812526f93cfe6a48f3e8fff09f4be386032b7216e43ff4c21866e467c6104b9387f22e4a44fc4cf113d3cfe211842507160ff400a4b93a3a214ec8d986ed09360ecc5c94f21a18205f2782c21b2c221fac1194eed86160c4c14095c6986b1dc461a4ee38ee22f62769c08f2d9d))) (q (ReplayFast.packedGroup 6 0x541c0a2814b12562b3c7bc800b06260c146af86bd23de541479b89dd1fb9077e3a583370a5609f40a6939919ea472411181df276a274a295c52b0da62084a9293232a8a4b3c5fb953923d2281a410c52b0da60cdc1a980ed264605140a58ad28a5714ac41083372a8a44ac609831313a52c1e5f888d090432084295476390d61e8c4fe8ccf138114ae19b874b03160d4c2a0878b10b653f4583852b018203b49918a07259e5494a8f86dd0d960c4cb0e827503ae55f48d48763030514ae42d83370e9614aa5aacec72136129c8424b07866e0d4c07693232a8a4e0c0a2814b06262b4cb0186cb2c3a4ee2574c13319950e2e10b896a825f088c06a83fd015e029a044cd49002a0e2c09780892f3d2b964f59463135d2b8e882912c95bf171c25f4ad5842e08640ea8d3115aa085c00a94a12e82075c8cc8dc508de2ba256ec0df181d2b6e8428ec7094a419a56bc3c720d102f605e8fc495ab0224bd14ad39ef22b3c189964a8cdf19bca03935f290d2b3e6268f78950727144304a5d9d8212a482d452b8a561dac99183f9030517ae2f585f70ae5293e37086cd2c39060e0b88182946741342548eb093a70d4c0b8919927ee0a9a4e2c8a713fe03744bf4127824e00520d6c1ad097524b6197964692572974b14479b843a0cd43cd4925844630b248bc56b0ace1c42489cb5508a22dba13dd473129610b44e940d193da262c86280d104f6063c28b842d11a11eee4fc89e51ed627fa13dc0d1031e1eec86280d102ae276c18e804104f6349402085330c8e27fa35fc8cf0d7e23123ddc0d1031e1eea459c9ff12fe189c4e747bba18a262c3dd88b32f1a0dcc5dc48b3924a498c3d247bb931643144598c172ef21eec4fc48b381a243144c58bc106e60aec3dd90d1125e232a3ddccaf11a11afe45c944111991a7e4678caf13ed191e4f289fd288225fa2e1c34728260aee28a89e484f71dfca7494a52b6614ec09f8b0728965e0caf792ab072e0ec4a03842283c717ec3a240d181a227b206dc9e913d65e3c4d440d181a2036c4c581e31382276c13d8a4d12fe2f4c4ff427b80824e74127901f1472293c05a8087010235cc812424f8db2301c09685f90122491ca7984b707e9078e86289c11316036c0ab827b049e0aec50689fd0a2e078c26b84d3139e43544f2430d969643544f141e38a66152c43587a3199e0c340f1896a861b14cc2a5886b0f46333c4ff854b10d61e8c430832706b22fb20f1c27d066a28e40d5808f1f22547c13981e30b850aee88d82bb0d3e191c1a3853315ba05fc2a880c7026658c4186892c8d3f135c34f90d5061a2b3a34fc3470a66094456e90e08c8f43544bd830d97a62d2a127ca39066e0c341278a0c861b0dcc28b842d11a20aec1868251066e14cc04880b50d7e0d8c406961115c90c361b982bb066e14cc2698251012202d435f8363101a584456f42bb8a2e0d1c29994130472152c063813310d658c43d182bb199e581c6c342bb8a66145c2a5886b0f4658444b98955088a023c05a8fd084f743144e0898b068e034406d827b0db60c343238a0d26560d8c2a8813319565cbc15d4647861a5e3436d898b068e14cc34f83630aa204cc71686468d3f2034b088ad506ba2b4a186cb9d05775e3436d8d8684f728e415d827b06e60aec5dc8b7f061a191eb978d86861b0cdc2998091016a1afc1b1880d2c222b5a15dc53300822dfc48e88c284f7191c7e5830d043e22cc00a424f8c8e0c347e58917049d034606889ec84b7114c3dd40d181b627147c4898b218a244c09f8adb14665de4bb08a8315b604fc51980d1159e134456f40d19f122b6c09f8ae30e8e0d1c299816f04365844406916328da0d8c3f788050d6205fc2a8869f018e03448d98b0704f6197c3458f9d04b61d041ed82bb12552b8e5ca84d1176d2a0e7c48adb15c5244e06d89c51f12262c862890b027e2b6c5198d01147214ecad98347282624bc06391b3160e1bb4af4944b016a1a2c1d9874112261c0462f91b91a9222b42af8a8295b714ecad990e515b645d40208b9e938b431406d898b13822f8451c831d138a0d1c2998ae315ba05fc0638c0f04a12b8e1a385331dd52b76bb083470a660d8c406961115ba0d744bd4add95ba134c5714be187f214ec3a5833717c21914295968d2f7e57e405a91d100721b2caed80591903027400a4b9fa80e50ea519c8a914190c7629d831d15b52716506906f115110be28a894881b7036c4f642bf8a3227aa074c9df09a2272206dc9f901d2262c0ab89c1085e254c88d80db21aa301a06dcc81138a036cbeb8a33057e112c36d49c5af1a0d044e2844b173d28cebc68a33148d32063698373177232bc46890fb2fae0afc519c44b15490afe15f89e4938b23f4523442f8a8210bc29990e321e652943c489c52632273a4e2c9c508a232044f1442f94725294879911b20de2524217879912a110be40a880b085e28ca879c54121e6065a06dc53b147256cc1d38287012243ec1fa80db2a523124a89938f263a4adca2850fb874e0a1c04883ef01b6035c98e93b5055143ce51c86d30a562e4c06d80d7276a352400a82a9007e44ca872d38125a132be22b87a481d327b44c590c5194e03a44e08caf13f1305e60b802b152943860bf8551018e04ccb184cafa1c20d1c65790f309a6135c87290d516961a744e150f393ae) (q (ReplayFast.packedGroup 6 0x3a4bbc88d1031e27041a190cb13f10ed62998543065a27f49a889e483bf04bc9ff801481d325fc36e85332ef203a42a5886b0f46077c5bb83b5151e27021dac0e913fe2aac4fc40e981e203a43b1854104a20ed41f1878714910f8e1288093016a24b21dac0f101d20a9607685410f0624b40cb40e992fe1b7429982a5151e03a44f684c513be22444f140e98dba0a9454795b3147227fc29980f111222d9407489d5074e1b5cad683ef07ea163cb0e42a5854a27fc299889113f10a9615286fe85df13144f242a593fe14cc5b282a516ee20544058a2713b50a964db89b509a204fc4d9427594520d7a102c701298d077e4fe86dd0a665de42a5886113fe271435989e48307074cbd740fda8c626c44f2827d054a2ba499e406780ce03f40c1812d2c8a1b7c99c82a883072344033875b13fa1b74299897f04ea03f419b8cb5085e21943d087e50f6a060c51c80670e96077c03782ef0dae27e44b589cf08ae17449b782e5040a4fc2177c9ab12b6115c2e8936f17861a0c30f8629018e197c48089a50a7656541d8953c84eb1b74299806701fa1d2c19b81df04ea0bbc4d68967137a0d1417083f284eb1b740c1806701fa1d2c19b81df076a12ac4e0418380ce03f43a5833703be03b413a8533030632d421783e313d910be2a7854b08ae30821f1c85f06c6572a0c1c9ed03060ed44d6896705c226f21dac14505da0b944d0427581fa0cdc076842f04ea32d4323894b129e2bb4431893d129a25043cf872e84eb27b42988275127a253c176894281fb03f44684351952a1b5cbed40fd8ec604b41f1806701fa0ed42998351065e191cbea94c32c7e1ac418b882113da213c36b8b4a909f14645b280dd115e202c2a68453152a1b5c4e14821899a24ac4fd80dd114a1b2e63d89ac876b1d8c1f1806701da446c19797d5129e133426b89ed0dae251207ec763025a0f8c033806f0d960d44197834b0c8e5f54a61963f06260c543ff8a4f101227b42328af70dae14ec0608161140e00540c384f92b86031c07e84d708a60ed455f40fd8ffe14cc565844d01f92026266897a8fff14644be46cb8ec60f8c365806701da284450a832f099a135cbea89ed0dae284a3b1c06707c61d6e4ee8a3904a21b5e29d808d15260e9c9458a070dda0302323c32f0dae019a1f1c3e311a1109e29986be87c7191c365806701da0f8c36e89ff0a6604b428c854b10c2229c213870989ce0372213c519025a0cbcb1f827d06260d2c4b783452826031cab443e3825a01bc48589430a6626fc2a5886110ca229c4048971065a2d9406e8757136a25744de86b10c3e515495f89b3084e175422983e28c8f191c4ff41df84fa077cb1f46478dba14cc32346dd81da254a36bc27d2c851b2e1ab83508d7b38b44e1452d8996133458d892b13f6272c295d27d13ad139e35894c289572344299834306e60a641f98bb917c230821f9c54b18fe21ac19287a312aa4bec4b743698a62518c09c87cb1106213c2559606830714c413a818311ee152c42f836328c626820c1c18305ee205442b89a684eb10bcbcd854a83c30d1409c915f09ce08e20c1ca7d28c504a688281eb0b7a0fd2033c54101da019c0c1874b1126077c0b2852d12d604a40f08f4b0c120724301856b0dba162c38489392ef50786882852b03c212fc0d695e52d2e13d41409652825315040768067032e0d2c0c1874b1126077c0b28129025a048c296896b0e1627b4ba98acf13ba57d454283ab0c11019e2a080ed1126065c1a583690a8203b4449818312d614b40cb86bd069605b4099806714720dcc0a986cb07e63d2c3049633230a56b413782751772031cbd0829a87e744140f585bd183a47bc1f982508d9725ac29695f52c6656e449a46bd86961d2c13e939927163c7c3ff96030d963d2c698922e8a5b060c2a080ed112614b213ac26f04da4a2c18983191abe2ff401b8de504ea47bc3ad92bb2a662452296ccb5032d060e2a080ed11260d441a581832b4d14ae8828adf03d5019e7739621061609fc033418386a21504076889303050d462a080ed032d077e13e939903be4ed2033cee702c65884b9c806724b509d619b8f092c424664b264225af8e181a0efc17506a1060e05a964681db0624076414592b60b8c4ae40eda99205140608183264655145038169259e54940d8979f01da1b6410c85ff2fad03b60c19323028a030450392cf2a4a55140b4979f0362357c35894fd01da077c1a989d315a60e144938274830755140c18bfd2705060e0c581df264605a4182814b2a8a53f40768541028a0894297852d0dae1b1c26f961d03060ffc2b9852b0bce42fc21e452b8e86171421e43058a8202d43c4422583be0514bc6818b29fa27b42988b0712d61d8c2a6414583be062c1a981710a8214ac07693232a8a541c3c481452a722a0cb0e86c724c20aa45fe95251ee209aa0a2d32302960514a83954501da0d4c9c18acf06260c1411182251abe2ff435e914b2c52108a1bdc37b222a2a4238cc9170e8114ae0ef818b0a821e1c29594fd2a8a27b4385853115062b4c15481b32c3a54844ee88212162407438c89fc95a753f40ef86b1149e274a541c53f29fd274e4f6853113ba2082495c51913f52086bbc8a830a9514ae1a9852b01da4c8c0a2814b27060c14569452b83be062c2a0878706a603b499194fd2a8a) (ReplayFast.packedGroup 6 0x59c04481b3014e27a44d6896705c20da2053c0e9014e06cc07e816712fe0d0c096891b09ae13344d489c701b6187c82a81a683670224053897f02ce03a4096846513fe14640d989ad12ce0b846358bd50d621bd44eb41b381d2059c05389ff025a246c26b81b32c5a273a0d9c167068625fc05389ff034e2f544d241a785c60d6c31589da8113029c0b3897f064a0d0c0748067011203f428c81a713d226b409c946304721f2426588a71396217429541a781d2019c053816712fe022407e8325068614cc1ae83630aa204cc0bd40fd93f626bc0f089ea81130c941a18533147205ec09981530aa2220c3e48363114e069c1ae885d13ae04bc04440a780ce029c074812d0dbe0dcc07e94c2810f077c043417b811e50220b3c0e900ce063c0b3817b04fa23d49cc8087121626f44b889bf13720cb45768861114e21743aa8757136a1ac430f85270e3a3cfa0bdc16700ce2944053416781d2019c0c78533025a023c06a89711342041c1a2837302da242c4df813302fa08e43e487c1114e58b442e89b481fb0354047874b066e216cb2293410d121a3431f870b061624c456a40a781d2019c096817b014e03f41a1816711ea5d840d9960d101a0d8c2a88133258e491c37782090a320afc4959797225e27dc176889e841303a40b38067025a03f40bd8343014e23d40d9960d101a0d8c2a88133248e203c453870d0e122d2a0d9c7ff12f625dc4aa8ccf08262bb20b3c0fd0686029c0d981672c1a20344078363114e2b941da85192196518c4f3416781fa029c0b341b381d2019c0c78aba82cf25ec4b7897705c60da207ec0a701d2019c0c7816711ea242c07e89bd15da26e207ec0e900ce063c0b388f512e2218445380fc82cf029c033818f020f26f44d081e11371029e0bd80e900ce14cc096837303660d0c05381070a32432c0b38c6113ea135c4e48bd52c5a27520b3c86b0f465eb44fa82ed12c9041e1a184652c1a204440a879f1016041c289892b2f1a5e5c24b89f705da58b42e886b10c5e1cc2083c4730a660c342a540a7aec20d0c3ff82090aa225f405389790a6615340998465160211442ef880f114e5d0c35886f50d79029ea60886a810f28e4096827d069e4e640aa94c702ce530c0b687030dc2041c04381051b8a15cc00a82710c2e029a0d9c0e900ce063c1b9890b08ca04b44b889bf065a06cc457880b1376063c48585330a962c043e08add136906ce06e885d11421ac437a8b5a82f703a4033818f025a1504047817b046a03540d9834304fe05b409990c10aa109fe1a18209297e154206ac27d03a65c149cc970b002a035411192b48367242c299827f0366152c5a7816d02660a9416888a506c605f41a28b2d15da2cca168c32d10ba228493e8b5a854b2dac5768b728367217c43081b306c6229c15288a11662518c5b342a596d604e459a427f95922af40f08ac4846b063c4c0417b80ce023c074812d06e6077c0b6813302f60d0c2a883632df60826a7a897c82f7019c0c780e906e606cc2328533025a242c2a6854b041208d4196817b2a7e126437a90d5228d05ee3588755114a0d8c0bd4235a1aa244a104cac9158e135c9b18ac12c5a2b0a0d9c53310be0d8c2a8817b82fa0d144d040678a8203b407480670a5e065caa081b3025a1b645fe82ad065e0d2cb81828104fe08d2033c0ed0a8250b40768541032e0ebc1f182a506960cbc1d7835113da0b444bf80670a6603a40968aed02f622944fd80dd065a1ac43ab953f054e2ff430f81b3050219ac349820904d905ee1b1817b2ee90d460768541032e0ebc1f182d10a661534152832f2c8e28e40748671016a3fbc1a842d192fe019c299885f10c20d8c45382d113da518c0bd89a1075e0f8c1d780e9065e27fc06e86b124a226c2168c97f075e0b441f1c51913fd0b46074846510c2229c1d7812d13fe217406e86b10dea276a0bdc27d069e074cb82939905a25c2c00a813304465a040bd41e1899a078207ec5410f0624b407e43b5935e22844d542a5854a0ebe07480ed0a8234cc07486df025a019c15693412a7e2ff4185828104fe06cc11ad61d046903f65b888a116e903a64bf86dd01d20cdc07e83af0da6293461a8771076a1da448b863307c50ebe4d189e501fa2f9407483af13810f8e3a285fb161257f21dac3370ee21b4c3b584f70ed21cf4a549366875f0cdc65a40fd81fa279428a8343064a14ccb068d87101a131426883630aa205fc137c133018e060e4f69631139d03f64f280e9066e03f41378183137509be28a826f031e2702137c53301da150413784570a9a21943d081970da6330c3ba861f0d0a172c3a2426f866e22fc0c1c7752c8d03f64e0818f069627e4468851513fa134c076845723b221943d0885f109a0d8c03380e913fa03f44f6818313620d14a0980c704de276c06080ab1b0509be29d8c0f139e173c34286830c3e197c480959504de1724a9e429baa261d020efc34f030503a64bf80ed12a6077c074977905360cb41d7818f1b0e27021d7c1df2ef214cc07483e305360cb435f8a8f1b0e22fa14dc8cf031e1c344df41df81d25de407681df12a20a6c4a488b5098a13440c7894b128a250c10280911452432ca67894c83bf27941f183b501d2131426888d1139e27b42fc809107ee0fd451c8205075e077c98e8219220a0acc4b543e393fe)))) (q (q (ReplayFast.packedGroup 6 0x202c9b189db16ee203c45388a103be27b45c989fe83bf2ddc40788a71142077c4ff42d193f208e4186853300ce0cbc4ba896d05a24d8a197c53316ee2054405936313b50c3611c830d12fe2ddc40788a7114227fa186c74b04ee08dc70b89ed03bf133426581de854b27f426b89ce83bf27f40ef89ce84ef0a9413b82ef8a2e276a13bc27704710a9611b823913f20a944bf42d1864613a2152c27f0686583464a880d0a9e0d8c228855102660a92156d62b0756449a152c183139e3214048837d266a26c41f783ab08b909de299854b10d61e8c49d8276846f270411c82a5046d0aae06d840b1e090a964bf82bb13ca14cc64a854b04fe019c2d084d1054a20345e582aa854b14cc64a854b09a2292c15242ab93fa273c4b593a10122475c90d427f80ce267a11bc239046e2ee413f8323055625d4aa7897885572ee413f893b192a27e45dc85330a9a2ddc9b1880d0ea62a941b18bab2c6109fe0338999132630144b6423793ca08e411b827f06460d0c26284d106be2034152c3630aa204cc0c1427f80ce265426284d1132e303c4c8423781c208dc15d893a84ef0d0c033960d12d9093e9d085fb15f108e60708952846f019c4ca896d17ca24fa11ac08f0211088609881732535069eb8f834f1a0600520bec4a71d1d053e8ac88cc8297149c28883fd1e6d03864bf814b02e205f407089ed08ca14f40a784bb2406171498181a729fa08d44ff898b2786276a0d3c4650d360fc20a5c0e102fa05c457b89ec81c306240708b0712fe062c0a58067133e08844e0414b831603840a5853102fa019c4cf8235034e27fc118cb6513b5069e19485310ee22f644ed89c11362145c5b640e18316052c11a80e108a606240be8171139e14fc1fc8a3d071210e497c8b9a81c3052c0be8067133e270411085311baa27fc28c91650a9a0cfc0d3886b136203843d18bcb12d5052e11a814b02ee08c211ac18911a108c6880897f13f208dc4ed414b893e06240be817700ce08d40a588d113f2115c11842358a620624468823392fe27e444889fe846344044cf82219b9e27f210dce8f1f8a12947db42099d8a420c2529064829705c429f874b0da22954977814b15e20c045a6414b8e9614fc0b886d114aa4bbc0a5816528aa328c92241df8da20244a4f837d2a66192c91240e98d6e03a20d9c33f1b5d05f64f290ff02fa055c19181a703be5ab4063835f101a203c3f781b309de13c44bf88e11315077e0be8157036613bc278897f1362182c4c541b382fa055c0d38323031223441af8815101606cc4f685151b5e458c2d08549089a06f64e789f913fa04fc4ed41b38a2a14c42628ccc834f0d044c5417d82fa53f44f6417d8316019c525886b0f4653244cf89c1185626c2083c2db05d226b207ec9f708ae233a074c2df0e59030e11989b0814f3b9c5da87c70185022601c938880cf0a2c03390c5014e0f8c4bf80a70516019c4c5834701a203a407e8107099613140d380890c422e34a3689e5139e06f44ed4089814e02244db817d1365069e04489e3139a05f636c852f01220c14a8740fd8516019c65380e98516022403380d1065e03a413e970305de262c497818f11a103a6044828b00ce034407484c501fa2fd44f240fd8516019c06880e9098a0cbc4bf80a70112262c4f295412e06066413b818f04360d1c0b7869f0e8e0cb43cb88050f921f9ca31946f1dba241a074c28b00ce262c1a380d1125e08e409c818f1179029e05380fd02fa1454074897e82fb0a2c03380d11316029c4bf8107098a03f4074c28b00ce262c1a3808901a214c44f2852f02f604cc0be8363101a03a2083c5310a9621ac3d180e881fb0a2c0338ca7014f0a2c044806701a2127c5be84fd17821dd466186d30e961cfc3a28631014e17ec11040a794ae195c2b8861506921c42044c28b00ce055c4a9828b00ce034405384cd011203f44c581072eee0cb44de96110c42203c453852c820f0a2c03380d11012029e053851901fa27fa053c28b00ce0344298854b10d61e8c4c5808901fa03a44be879912e10226145806701a2059c07e83e3031e0a2c03380d10a62152c43088a7131624bc19780a701fa022492886b11172037446740fd8516019c4c580a701a223d407e8107034e13340d981df2c221b2c40641df899a26f20d9c28b00ce03440838809034d041e14580a701fa591430f88f50dbe0cdc033898b068e05bc09680d1093e13ac08381b3043658441928f05101a20140cc82aa836725bc0f0897a834f0a2c05380fd11ea019c4c5834701a214c42a5823910d604e43d181a72c2226820d3c0a711ea25ba07ec18f0516029c5fd80671316034407e8167899a27f207ec8d128de0d8c42f854f01db115c4fc40a78516019c0ab895305760a2c03380d1093e2774053898b0a62152c43587a312fe03a6b0889c081b758443f58230814f063c05340d98472035609c89b0814f0a2c03380d1093e27744c588d1019a170a044c347047224bc09c88bc80cf019c36e408792a2253444888b480cf03a4076854100ce021c36c852f055a05ec0b480d50112029c0b180130e3a030ca1040a78db2063c1b994a5049e301c3c4950e811304b436c8bfd01b207549bc826b06165c0a043c0e900ce04b40b383430112035404380a70a32139ca3640a781aa23d44fd89eb12d213341768f9a8113) (q (ReplayFast.packedGroup 6 0x8cc46540fd80f2018c03380fd1322257c4e489cd104a0ccc294860913964e8c9df40fd80c6019c13f80fd0c1200ec09f896b033617541758f0a827f27d409f896681fb09fc07f807900c6019c412896901fa00ec61c413f8ba643b2070c31d13d9021e22b84cd1f89018e4bf89e5010e018c0708329027e08e4299935113f904fe03189fe81c30384033813f065a24fc2999351133504fe033899c810f067404380792512018c3bf80670bf22e442cd85930d621c4c33c83b90a2a03fc1ab80e1045a0cb43aa88ab109608d44f6813f01822344128853316ca06f2128d75d1b6e251a11ac515098a118c80e90a51e6a1f7c242422d833a021c03c928900c61dfc03385f91722164c07f80e1119e08b44f68951027e08d43388690846b1454128422d80c608d2043c063010e09ac04dc5330465021e03180ff01c22aa4043406380f2026c28a806304d608b426982791a4a1de419989d7085a591c4c442798a2a01e41998b0d1a4a09464c5842d13b508b603c816f8ef23f72031c0ff033a026c03c8d2501821de407082512eba018c2698db280c7038403c8d252eba03043bc822d00c605bc51a4063898a01e43bc8d2501820384bae8333197e4a242fc8b0d1b261a8c6da827916721bf49fc91bf09ee13d403183711af607e449e427981c209ec50b422daeba36ca0b7c44d1b55026e4fc8067033a09ac4cf851508ae08e42998caf0a9a217c430886310160d8c3fa879f0136134c35b944d131601e41a5853302de0ca4199896b0126591c12d89b1068a0b7c13c8295188a4ec411682fe84b7502c15582d28137026c4fe425181fe038445a409b833a145407f807911a208e412d825105121134168809b13b50b4628a89e7130e131449742898f4a261a12dc25b00f1026e3ba833301365a4c3b686390bce442a12dc7750666145465796471315094603c87752d31067e45b81bf033d06760ce8251033a038412d828913964eb44a2853326a22732144c289033a096c22982390a660b448c689fe85a3019c4ce944113350a2612d819d01fe038421388b484b7273c03c80ff04b61de469288d101fe03046d980ab13b5096e1358515033a038403389530a66096c4cf84530a2a151c431879f10ca1e844fe89f913161adc2e787310d061ca417582df0cbe1bbc4b591f1136109ae07f88d0833b067426889ce833f066c79a419d833e067211ac067133e05fc4ff419f80f21dfc7ee419d8a2a03840ce819f1552152c43088a727261eec4e6419d9fba067c07080ff046a0b440f7807906ae1c4c0338f9b05ea1fec3e9802b0a820d9c1b2826b033a05ac7188ef70fbe3f4cad589191fb106762a08219041e17d4ad58737051206741cb80392e65067631b8165127212fc9f69543097a088401a950503390a2630f92d70caa010c30a831f065e0a240b687db02610a260a4815505110cbe006828902aa074c0b69783006a0cba135c06705a2475c135816b01164f6431b43479eca41146ab8eb086173fd480c847f1c8109ae03c806701fe067c070823505a20d941b3802b0a820c2c2fa85e92b561cdc8a781c5093a003400480371a6209acbc1832faaca22ea135c32f0d5e0c4c136826b086e10d4b75432f8512524a185c07900ce03fc0cf82d106ca0d9c0f7802b042e0cbc30f93dd2186587c0218741001215b430a87af061646e2197c06723ae01e438983571f360bd4197840501823342197c06723ae1fec8838fad1a1e3f4c00f83d922410c2e96b93dd2186165c3a0800d2e12524a168c06701fe25641688f9b2fc63bdc95f81f103fe360c7a48fd3045e16f46498fd485a3479c99f95f4846b019c4f68531170a22ea0cfc0790eea3f7207fc18f00f1032e226854f10ca1e844308807015618a45a8840f27e61edc2e695eb019503ee22680ab0c522d4411a80ff01f6067c0228c328197032c61942ad96c60db45a942ab8dde4f2211bc6b7090108d6225883326c507a6040948483bf14c42668fea836b0baca6d418380521e3c3ce417f979e292a097c389280a3222092c34715dd01e603c89c0815f051c0924079847214cc03c80c7068605fc1b1880d00ce5bcc5b0407981c215040cb89c100f202bc0ef812f0472276c1dc898b036a25fc28b9611101a20541b1880b0aa204cc0c18aed13f906d64c5809100ce17e41fb953b23ae0ea41d593a103d206d49bd8954836b145c1928a4705560d444cf412f83be01e4057823913b6145c4c5812f064608d40da82a51b0d08d609783230a2e036c4b941b58646145c5238445055606640cd93a112bd04be28b8067132225b42228c0081b71114523407983be02bc11b80670a8201e404881090ce24354adb8f11259a3d44005801312623e4c1858a510bfa584c12792cb0f0e1c2c3ac86a680f3077c05782370a8232e4338843d1e224b342e490ef00d601e4a1b84010d363d443c38235036902be0ef823701b602441be933528ca0fdc1f780af0d0e3c4415640db83be08dc0978239065e0c74033897f1316267c4fe89ed05a22fa4322968d1362239c054845d23ae036c1398351833625aa197c1df046e08e418e8dd505a3273c4f689ff0996246a097c1df046e04bcb1d8cb90ce237fc27f843d055a43ba13bcf110936488a0efc9c113f20b4411c827703be08da0a5c17502950c36294849683bf25fc2998b77102a) (ReplayFast.packedGroup 6 0x27041a0816f2ace2e34229861f012201e401d8a0d027b05fc4f2411d8136055c031851900f203fc4f68531027a27045839566810f01e407f89ed0a62276c9e689f880c7021c04d8157007601e408e806313fe0d5c04d854102e1018e1918341141a14c402082bb11a232648b7806313ba1f144ff41718fee435c9569196829725aca2689f8810f026c0ab807905de00ec5068531023a0d041918087029605bcab38c99089a2ea45d384b3174905be03c88d082970c8c1a0853105de01e4468870f2acd04f60c5809a823b43fc04dc07912a6262c468803b141a047409e8b8f06c6217c5fc803b01361924048413f8c92519208ec98b11a20474bbc892f13ca131407d411d827a150408e8d25032d04f64a9898b027a27e2031cbb300c61314506413d91a22e3c1b1885f023a32bc44784570a2a03ec9ac89e5024b00ec4ff96af13f9047604d88d081ff010401d40fb941a00ea070c5bd05ad02d605a89ec81b7041403f40d9860608a205ac9fd0de226c2048d465139d021e1a081de81030b6c53b4079807602040438079031e150405a809101b227f407d921b0bf254ec4ff83a7075627b406d94471da651c44cf911d002a05fc05789e481b725ac9758ba126f60c1459740d9812219c406f912502120d3c52894470bfa093c5f140b58102021c0c78189007603fc4fe80fb01b5021e0c789c10076036407083430a66021c04883b9010200ec08e899f288e02d44b5927705da27fc19386f3145e220c266826e823b03841a18533010e0ee419182e903be28bc1378882810f00ec04380d98a2e146406c40ff8c9230f445440d993b63df44ff4087807602040c4895301fe021c10e86711972037c9e8843d069e43bc5288d71133d021e01d818912a603fc1a185330e260a944cf854b010e21ac0f080d90f4604f413e8ccf13fe25aca728c6881ff0d0c299871306460ba41528c7e81b75e344e089ff139e254c4ed832701b5030e4b580c305ce2f444cf40fb8102188c01d4081831e020205bc46d2971020604089c08167372c14d408193f200ec04080e1016603ecbc680b711ba5de428c85410f124cd457b89cd023a2b8415f40fb81020384059803b0a2e03ea059c0b3068614cc19180ff13164eac1af89ff023a203ca3688a70d72279434e927d13b503fe01d80ff0896037c08e8091021202dc4ed411d88a2273a07fc323148d02ce01d83231efa553c4ed408193f2038407f80810a664d8c43088a7191a27fa040c99f01fe0384040808700760d0c05989db187a187c8be89fe816727fc84a89e4810300ec059821d066a276c05b90dd21b22374124802515d6037c08e8eed02125874040816b02d25adca71411d81be087405b90d3277103fe4cf80e10a6603fc9b1886b0f46049442f836310c2212401d8f7d010e518c08e813d936227f466781b912d5047628b86d31362534c5f9807904fa23d408e93b529ee0e644f281e9098a118c24189ce824b038407f899f0076145c2259731018e2cf419c80b300f204949eb81ab276a528415141258a664d8c43587a3175903fe01d80fb9efa276a070c18912a503760a58f3681a30d3c9e540cb86860492059c0b30f3502b60b98c96815705c409e40878516034203cc0ad043d01d601983e72192121c02f94250b321fe41ca403b92fe08e407f8079007614cc11888d08077018c01d808700f20cb428c927d115e202c03a8aed01c101d603a89fc80f327fc01d808700f2018c3bc8b3a8137276c5e3898a810f01d401d83b90472018c239806701fe021c29988d113fa267c4fc89db26c6218443287e90f6a1e8407d408781fe01d4031803b18ba23444fe89f9010e27b203ac07900c6209401d823904d601d494486b10d8a1dfc29989ff0a322d9406e88a506c62e3c4c5866f13b501d611c826b00f2018c412809a807703fc11c853300c6019c0658075015623044c88b65138600ec4e58c6701c100ee055807900c601d411c853301fe23045b289c30a32032c033877f007617ec3a192610e8a59fc83c86b10b8e0374a0388a528b20d8c5c7898280771dfc4c8895f00765c82055c0750a32032c07f82390a66018c033813f01562184453899f107e27f209fc0750a32032c07f82390a6601e4031877f20b21ac406e88af101602ae2a6854b08a6111426580e1118501d606580ff00f201d446089cd0ef2349406089c30156362a03ac0cb00ea27fc03c806300ce0ccc3bc8d250a521dac9de86c927f21794b3f865b0d2d01d609f806701fe01d44ce88cf13f62d2c4b484530a9e066c43287e5036901d606580ff00f2019c692819d08a605bc4ac8583132601d405587b682df01e419987791a4a019c0df819f09ae05ba0cfc0c112ce053c682419d80f21de403383331176233426b819e827f019c03c8063019620943bf9059027e17ec3a1967f0b8e039cb2b413f933a25a49a79720819703fc11c8533019606f409f80ca81fb32dc77a40cb939e01e407e80ff0472018c0ce827f13fa032c4fb85331165032e4fc84d708a2153c431879f10ca1e8442f83630b9e14a4199847311a2032c5c793b70d0a276c4c5865f0c3e0d2c5c3876f22d21ac40eb87290e6209b437782df25a626c20cec07900c608e407f8533104a08cc46740fd81fe08e429980fd033a06f64e488911181067607e813f8ea203fc11c85330c4e))) (q (ReplayFast.packedGroup 6 0x44c4136408987220e5c0449304868313dc490433f91760a5c4c94333852e2742198c40d0816391a0aed31302b90cbe1ca8b0f07250cb634981a683eb07d4011822f0faa21f42ed4319a1921664900913107f60e5215fc77716ad0aae4cd89e10d7227ea0c5c1550e060a14901818a832f0b4c0cb42a59c661a0471a42a385460aac15282bf1a5902ae055831915610cae2b58dd086533c9c77c42eb8ba20bac395431d9fbe19f47f0431b8a4a01da18cc75101562a8435c8a6480f3148c1fc8078862316ec9f04307a2aa5f4a181c30325510c162d7929886073d0401e929284a70e44bb4825285ff148494042f5962e0b6c5a042ef8c96487a173c79511d20e4a169c18d00ed0b4630195330c1107ce1688ce91bb207cc6e642d185a2338c0fa8ce085a308046e042bf85560f1469f42bb9dea44f4b808cfe85570a8c15283db078634ba152c3df07ba2b5a151cd372ee20f841e5905c85373db47c284a91d050a667509008852b128c2528ed685133d7c0fa819c84ff1494660427b8816101c6bb8d6903e2363213ccff7201e10246c84271a6265944136426f867218eca6a426da70e0e4c864861884d70644465422d8d6a0c9c93a8883045a203a131c6d92525096e7f697191fcd094601c8888849f148c92193fc8493369c96d91708473148c73840ff8e4e06f204dc0ff013508de56c89da846b16ac698823386320c1c021861f287908c60b985050a1605d400a893700ca12ea116c4e526ed01f603e87ab0fe60772114c155093a081420f966a843f0fac8c441e98e4e077a072c22f01c900de01b8a6083c300dc6df41df806e20720eec03708b5075e01b84da839b00dc26e41bf806e13820dec03709c506e601b89f0836b00dc46441b3806e11620d3c03713dd067e0ff81f91dd106767c68f3903e240820cdcc1f197a1294650418f8e821e120c5c65d0d5d05fe32196d482e3027408096a682df003c200831a82cf1e5401e940c82af19ac6e28270829b162c960414b8a4a1dcc2ab413fa28e4334989413d806e06444f9412586fa51ec3ac849281ff03fc50e86b3144103fe35a84ec81f703ec188902b20421c7c85940fb8d621c5c81590a30e4a408a076c2631a4603b464e83d3208903b61ef94cc81d3341c7cc80f91af9030e07b8dda81673e6c7ce8f9507aa00dc7cd8f9d1f2a38a441b847b221902ae0558aa30d6a297a055c6b30d6e299a04dca1f148902460488f9d0e4a3f4a048c7230e423e6a043c6fb1cf901e629c851080ef00dc4f94067877201ea031c341286651ba020c535123900ee2648a9e806f018c01b80670076556c0488077064e146401b806700c6087403c804100760d4c043809b0a6223444d881b313f101de01b806700c601dc4e04091806e019c031821d00f2010401d8353010e026c2988077066a15044ff89c1136203b4055841105de153443587a325f60bdc4b582e30356326c4fe836104921b4c0e68eec810f0cd46a38cf5029a310466995a2807700dc03c806700c601dc88d4037933e01e401b80b3010e026c26584c50a6200ec4e789e513fe0cac09f80ed11a6187c0484087806e026c26580e901665e3404d85310076018c4e789ff160e0cac043854d10c221ac45387a30eaa1ac494489c11856030ca3b89b0816702cc199806306965904074c03702ce026a059c079006e02cc4d888d113820cfc031803b013614c426684c513fa279450c96af13f20bbc64c40b3806e00ec04d8339099a131426589fd13ca273c36891610c9a18eca2780b2806f01e40748037013614c44d889ff0a32152c42f886b06c61e8c07f4037829603a401b80630076331404d8531043a02bc1a789ff0a320cac633854b13fa21849d488a7010e1d5c3aa861f0d6243e452a80b1034e005439b81dd2b9a57d41c540c380c6030c17b40e9806e234404d80fb10be21ac07483630f4626c407fcc2b28c6440207dc09b0a6200ec2a58bf905de194404840e981d200ec19c88d10a521d44432886b0f421e8c07d89fd024a3b8c36891610d9e2c1c4fc861f0c761a14a2793de81f7018c1748ccf053225ac4fc8c9b2d761e4433540e980c60d3c04d85310076087419c80410e9627044128c0b13fa27e407691010a9e217c43283630f4203ec1698d6b0d5603a207dcce52cb225aa074c34f05a64ae4b5d4037806e27944ff817f013500de074803701360c8c15d853113620cfcaa6403781f6234407480370076435c3fb8339057614c42a5886b0f46018c07f88391992254caaa89fc81ff14c41ab82bb00c615040ab878b13f2254c3998299029a0b9c9e7896a81d300dc07f809b057614c44d8854b10be218c1b1879f28c6270401d8cc713fa03a40c58a3e81ff00dc07f809a81db03b446840ff80c6127c4e083330076087466390d70ca24fd4b2a838f24de29ac374403781fe00dc4f6813d13fd052e0318541299500de5dc80630076026c298854b10d61e8c0a589c1185626c40b78a2d143230244fe8037199e46c4504896a82df026c4688bb90a6227040ab89532992018a0abc343193227e20a5d11f0076018c198834b1772026c298854b10c61e7c430884910be0d8ca3189e513b626c4b7f89fd046e273c04d853100c6279435b814b0126096a08ec3f91101026e03c80fa80c7262c04d818b00f200ec5068531023a026c0ab80630a32) (q (ReplayFast.packedGroup 6 0x50fc2e481e500d610740848925036a005429c8c7508de1834a0f40d7804a167401f8585287e01c406b85c903ca048403b889d0a72090c0b6826108560882130d43f0b9207940b685390856123a121c0250b3a00fc2c2943f027e070403881d301ae01dc44e818d00d6090a090c0250b3a00fca1f85c903ca070409f80710b0a01ec0e980d704ce09840359439151605b4135818902120e9c053841b024109aea1f806b036a22740c68243874e0486218842b2dae058a08ac46f2c39035e34980df014709ac0d3407d81be0eba03dc07d0b3a00fc012943f00e209a4051825f00f64c7498085c901ae15ca06fd1bb07e60c7206bd28b01be11bc03c81b4814701f403d931d004a00fca1f859d0b92079420c927b2ece4a2a03ec025007e50fc09f83a700f600942ce803f0b0a50fc0e0813f00e24c74051807d0b920794035927b0242035c08a80148243009401f943f0b3a16140e0813f00e201ec98e807d24f601ac1218013274a11c4352812084872e5c0da40e39ec24e2421284bd07f6225203ec405077207bc2e481e50a46106421a807c814701ec98e840500e2009401f943f027e0ee40e081ef0b3a17240f285850146046421a838b00f2106403ec693034e46ec03e832c814700fca1f807b223a030c1619291263a01c4012806b0b0a066400a809d014644a407191d706920a7c3a080fb04864af430f939b11da23bc782891084cb12bc25a8c748487148c0dc40e3813a08f495e852301ae06d203dc025007e50fc071838f004a00fca1f859d0b9207940b68025007e50fc071807100d616140c0807b24f61194243846902c60b3c090c74101f6233203dc03f00d601ec06f911c81c701c429081b501be00fc0388521036a01ac88e807b815e320a038c025007e50fc2ce85c903ca01ec66a807107320484071806b007e01c42ce8399004a50fc2e481e500f63354132911d015e46b423384890ae610d40b694a3048644a2132d43f04d25014090d27b01d3148403b40e380e2167401f8399004a50fc2e481e5027e070403d80e919aa03c41dc81ef0b0a475ca048077113a14e42ab819301c609a4bca812d280a125a071c18122120a2c2398025223a4a44157912911ea30ec14f878501f619e40a782f11002455c41a8877037a17746d640c384ca0b2488e4071804a00fca1f807700f2009401f943f0b3a17240f29767004a167401f943f0b92079403d8cd500d6005407180250b3a00fca1f85c903ca04fc03d8cd500d600540518f610186475c03b889d0a720a2c1be8405038203a407883b903de1614090816517ae0a745458265223a0abcb8d94f1086a03ec4f682f10ffa20048ab87f323da21dc15086e700e20cb66868d110cfe3452150c1b30bba3f1476184a721190486283828b01d200940b684af274a11c40b192a301f615c41578bf305e2587c3fe91570cf21fcc43b81b30bba3f1a061c025007e50fc2ce85c903ca01ec66a85850242028c05280c309ee13fc7b086490c7a193c12186512dca1a94356831f290601dc0c78340824350fc2e481e519aa01ac00a81210187335421a8f2f086601e463a81a707e646ec37380f91a2101ee078803f287e1724035859d004a01ec04e80150186106ca48927b024311bc21a87ec818703c48d8407b81e2009401f943f027e0ee40e081ef0b3a17240f28585017a030c03d83f10e4e0cb41508121076a0e62150c32d00f603c4012803f287e04fc2ce85c903ca0a841be83b582da5d94050848e8543009401f943f027e377403d8e8f009a16742e481e51a1a0cb40e080c3017a16141f88727077207bc98e923d0542177443b8879227247b40df928d093e129c71793a71f9d0a86012803f287e4c7420d81c10b3a17240f2807b07b216141f8867907e61b0c1da943900ee1614078943f004a02ec04f816d03260a741508a8b2ef6099c0c787af22390ed601f943f004a16742e481e500f60f8a196c03f287e00942ce85c903ca16141f8807b07b214e4196843107e5048609080f707690fce8dd867f0d023fa21f8cde11a2203dc7e343e3a63a105c20d80f100d60714a71824104761724035816d0fb60884a4191cd240d0f6663c940929010ebe349941f034d0cb6218832c80f7070401f943f004a16742e481e5027e030c05e83b903de161403d8d0d1a221c9c090839908e606f441a88790bba19e433f86811a2a344c30882450cad0486202841d075e344a03dc1c1007e50fc012859d0b92079409f80c3017a0ee40f7858500f63f1c6ee8727008a0594717928d0f5a47b489c887901fe06fc2ee847308fa127c98e94811f9a106c20b91bb08624a8a03dc1c1007e50fc012859d0b92079409f80c3017a0ee40f7858501ee37840b287271b76006c1da839908e606f44298859106a1ee43d8887900f617740028681024243f46f143b5880a10746f183af8d02177443a87f30365030e7cc80c31a0d0e3e244927a8717046493d41c983924fba1c4c6c928e90b4616880ec86e3083c92f82d681db03b41fb89ce86db273c30480ec86d3111c4e7435b9f3a0d6c7cc436784ee58747884365881653ea1aec40713a90d6e33f8fa0840b0814b3543578c82501cad496ec86a71b1404342a387ea0a8c4e7435184f236342038d8e86970db44e74249849e4aec124941e868b0fe43a590d70ca20ce495d8e710172) (ReplayFast.packedGroup 6 0xa5406d8ef50b32172c777821904064acc78085a5059e558c1e385770cf20ca477d845da4fe3c0a167c07f19e2080c77b82951dea21dc43c913923da02dca0b847301f20e6401c8d6481b701fc6788ef7052a172c77f857901b63bcc0348eef0432080c2238edb02520b3c229c74112cd111e03f8cf11dee0a542d4845d2ac5036e03f806f19e101fe22b807f07ce3bcc1f58ef90b4e033c77b8eef0e4e036a1cec681006d01fe77b807f08ae0e741f48452873b01fc779845707da0e7477b85ad0b6a3bf476d820b1dde1c9477f93331e0510f623d845a873b3bcc1ce882d22723bc406784571dee111c23d81d680ff3bc406784571dee117c779807f01b70e7406d882c873b033c1ce845680ff115c778845f07da3bcc2da8edb041605a421e963100fd117e22b83e91df23bdc0b58e0b03d23bba06dd139037d033e24f80db019d112e0de90f706e90636389818c819f3bbc24f807f1dea115c77b844b1de60fa41f384351df23bc477e83290e4e15ec2d180cf0772359443a809d0fe606cc20296a68897112c77b44579dee115c77983051de9115e77a8ef70f5230940dc826b1de2110477c418d9dee0634229c45f1df1114677a83290365063677b838b031a0fa4779844b894a05a4735418d9dee0634224c4511e01063677b8449093e3bbc392818c88933bdc77c845f1df233c477782190406259a223c16b1c15111622f8ef680df3bdc0378352831b1f3c77f406f9dee114c0c681ef088e0e6c03782a3031a07bc229844500ee06340f784530736112477f8e7b13da14dc15f9369140111260258ef71dde1c9422a439f8b4e1c8422b418d9dde063477f84491dee11e473584a50e4a06fc428917f08e906362258ef108923bdc23c8e6b00ee114c025839b00de1ea461285990d460a8c24885b90e6a3bbc0c88a010dd2063477a888d073e0cdc76d94172d2e5c6c07b8dc288f30594224c04b1dee382c00d80670f5a44e423c8eff08fa112223cc45300de0e6c151804b073f1e9c8bf8479073d12060df8479893e1f3a23ac04b1dee059473584a5073d118e1a08b8888bb21e48f6842908b7059470544598e4e169c22bc1bf1cda0e8a22ac1bf10a245fc1cf44539dee3c040f084518e3e3bba226c479245a43dc0de444b873601bc1b583ee889306f43928eee888f12947358445a566310a21ec5ad0b6a3bf43d98eda87a742dc84d867f21750a667568299200612a480d4299894a0a62090c3d3024110e62038cd6886f57bc9614433851e266a217c7450e86107c34b442d8372347a213c62906d204fc342441f8d463e1a1e9c3d317ce42b220dc6b1252602aa209c3c3119510460ba81731525103e411824c87870f0c09f88e2881b00cc19743fda32a25a21f9cd9b1b4612946ae43e39b420f862538d5a87bf00cc1ed839287bb0f741ef9041053e42021efc305053a412a1eed06d206a06e483143db8a4221521ecd053037242821ebc0fd2e660c145bd43d59b0635642528d7e87a712942518ed887a33ebc7dd829f1fa50f3e7d683491f510f3651990308797157c7d2826b03723eba1dcc3b90bad0f261dc85d883bb0ee40ee41d78772075a0dfc3b9037d0de61dc837886eb0ee41ba437787720dda0dec3b903790e8e1dc83a2873b0ee41ce439f87720e7a1e3c3b90bb906ce1dc81b2878b0f5c4e743c38ba6273a1e0c3d5139d0efe22489ce877b13544e743bb88aa273a1dac3d3139d0ebe1e889ce86df0dbc4e7438f87ba273a1c5c4cf139d0e2626389ce86a70f2c4e743498792273a198c3c7139d0c761e289ce860b0f0c4e742c98782273a150c3bf139d0a7e1de89ce853b0eec4e7429587c2273a138c3df139d09ae1ed89ce84cf17544e7413f8b9e273a03dc13f00f508b6174822c81ff0cdc13840b787c203fa009c013016d0796ad481e484c314a41c44101820215fa027c04f06090536343814c848b12c4950421f8b1e087a121c31b2ef509064338076847b00f41ca8397091230a211dc0852909071672a83311aa507062c7902c83730f3c4e740dd88ca1e34901814901b9065629d90bd076624041a680ee83131be4a86417b950a12942518e9a827f0a5476484a92145048683b906d1d7e12fc25389ec81af16e460a407d9d1a2a142538fc080f73aec83484a720e901c601f859d004a01ac2e4943f03ca01ec038911d0486042403e839901ae02bc9c740d780e244748eb827d0b3a00fc03e839901ae01ec012943f0b9207941218109038201ac2c280af02f6064400a82c92522089c18f8c3b079a03ec0dc407d804a00fca1f807b0b3a17240f28243021201ac2c28d49083a01f4bb384312479035e012803f287e04fc03d859d0b920794121810900e2447403585850ae6035c0908d49083611bc2888431083a01f2090c03f0b3a0e6409091d721565482090c59d007e0e64233802504762a741208e7d2252312492340d78b9216742b98025007e50fc03d81e504860424038911d00d6161428384f90a02105c0508399002a0d4c21580d70d26037c0d38557032a321a06bc59d007e0e6463c80d7252235ba06bc2850b3a00fc1cc8e7d2a4231240e28475059208f2053c69301be232a038c59d007e0094a1f813f00e201ec06b8121038217240f28243021231e412283a7287e17240f2810903120e640e980a72811090e03888d08243))))) (q (q (q (ReplayFast.packedGroup 6 0x8e42c880a31dea10c42c681ef0ea209fc0c880c1087a08bc6d1443d818208bc6d4855d1b2910c60518f98845f08bc4bf44299fe6402c1e28d1c8573015c64741a785723ee2051c4290be217dc0d389d5077e028a0d3c58b0b1e17c42148239034d10a603b85f706d20eec0c888c30b1e162c11c441d89721cdc1514419995209c465d43d18ee65a2a1e7c3ef156e0a8a1e3c537220a45445c44275a9be09d21bad07d210e0d2482f4365ac660aa4b9e860686a3144c88889d7231e264a13cc27906ca0d420cbc19722aa0cea1b8c70102aa24e20cbc521032d0cee19d904f210a0ed46a1433b8676410c1c78d28867706e41e28d3c86530c0478f42cf80ee0644167430d9d263a3c1358e9085e71a2c30442cf80ee14840aa852305ce0b3c023c0471f5a3f141da8d0e859f01dc2aa831b0a42055427b84f5097a1c0429182e704fa05acb9383012f5e2c541548a01093e02cc71c8fb51fba07a47f342c98e0224e200fc01f1fb90b0e08080da815b282410e8651067202b46b642b99a1e0b247d6425f86a60a7c684425787a20f3c15083c11f71091e180925684133a742528fc284071654329830d02b107de307856480cf21ec03341dda2625d620dac20914ba129c2518eb6831b0a3472b4013811a004c549418180b20a8a08ad28b00f204548e740db883a036a0abc6712afd04eeac28e0c821733741358cde8207368c66d82951b4903c66cd83491b49036e34680ec819300b4a7740c38a7202ec96d8b36817714e43768a6d233902de111821d0175013e355870680971f8c42c4047808e0e3c0dc8d08808f34341e28faa808b011468683531f6d0116182838f1a15007e68c838f1fa1006e307804f0b5e095c93c40199dee01fc678841900323bbc03f8cf100923b6c0258ef30b92011c73580050e263bdc392871f1dfe445c7804019800a3bdc224807f19e2036c00c801b1df216e4002818d0e2601fc6788ef70f5230941f28ef1003e40e40338eff0f5a163435191390ae6075c2398a0100ee1ba429283370f9e5a5c25b82bf240a0dc430d87ae8033006c77c85b9000a01fc6788ef703de3bbc39281f71dfe3c0c76d858d0d4639ec346857300322404975401b888a001200cc07f01b633c2002c07f19e200147358eef0036086400c82af056a3b6c88280da803301fc6788eef00363be41018ef7052a001473580470032019c0028e6b00363be477787a7102e355c76d807f19e23bdc14a87ad227206fc2528ef304324bac88280b708e6080c8f68879078e011477a80ed0d020ca477d84350ce61654a408109289e3354471401980fe33c4777801b1df2080c77b8295000a39ac02380030032007c6b28ef100de3bd406180b708e6520477d8681078e21c443b88790f7a455c8f6813b05e60bc4a0b832301ee549a061c047052a01bc250820310a221643de87b1100604eca0b82f305e203dc539406fa4ca06fa022c07f19e23bbc00d8ef904063bdc14a80051cd6011c7808d4f057206fc42888590f7a1ec40a0800300cd006e777807f19e2001473580471dee006c7808d4f03c20ae47798429037e0f9442888591de23bd440b87bd0f62007c5c59029028250d476d8e0b021603e407b806b1aca370c01a8c8080373bbc03f8cf11dee01140f781f71db6006c1a983c51de63bc4929923a803701fc6788eef008a07dc76d81ef0b723bdc00287a9184a032400d83e5220a4bac7788ef50596007c2268eff0b1a1a8c73d8dc502ae4a54239844b080a10246b28c5102d90116214807f19e2001473580471dee01bc77983e51de2007c22680671dfe1eb489c848080373bdc03f8cf1000a39ac0238ef3094a1152002c07f19e2036c77b807f19e20b3c77883c51dea007c0028d65081203e400d81dd2869006e3d4843103de01fc67880451b86006c77c85bb00923b6ca478c2500d2504412f912906420b3c7788ef5000a359407c84090e9206040da9135036a23540aa8193118e549c4864005886207bc77b807f19e20b3c77883c500363be477a8069003e111c21e81bd10a6214488387b910fe48b41bc83751dfe156c2ac85811df6001407880f7089e370c0c091bd086a09543328efc800b16ec034807f19e2007c77b83c50f523094a1a8005008a01246e18edb0186290ca4794111c16040c161825f24e606d418f828b03261d94123833a887b10f477b44479dee01fc67882cf1de2111c1e244319dee01fc67882cf1de20f1421884478f5a44e421e81bc88633bdc03f8cf1059e3bc41e280691dea10c46b2801f282e03c407b8dc3030210d452191bd1dfa382c12a847b037a214c428910710fe47fc1ba855b0ab2113c3324431878a102407c941703bb1eac3f981dc859f006c77c807f19e20b3c214c07f19e23bdc20cc38f1de90b3e1f280db80de3bca00dc07f19e2306c06d8879003610a206dc2cf088e01fc6788ef7052a036c1be85cb0f523094ab183c70af215dc77f8efb07ea099420a84191dea4a8c2188328888f01fc2e585a90b4a3b6c78082192565006e03f8cf10036116a214c84323da036c202807f19e23bdc14a85cb00ce01146e1842900963bca214c43508a1036e03f85cb01b603b2167c5cb00fe03b206dc07f19e23bdc14a85cb01b631247058ef5059e3b6c9bd8429088e47b42bb88791df60f1c33c845d06510b3e03f8cf11dee) (q (ReplayFast.packedGroup 6 0x4dcc86e40a38c12028c30041a7834e09b412f8fa883fb00640fe8c3684db069c12f83c51a1507f60f881fd19f501160228d0f06623ee2117d0bf00122222114c01905662de4114822f03723e6c0f88f48845f47ec7cc42299f2a08960f88f44840b05a49648282833f3e641478fcc832f113c63140a5814a027488c41958a4a1ddc2ab40ff8b2a0562070c595258102ce2368b88815f00c40aa868b23c9026e2f7868d0d160d348c3403182aa026cb4d80ff00ee14ec0aa80b30e0212f428580d901362a9c1648c271846062424e8c0d015e44d401880e1229e4d2a070c74101da081c07040ff82aa02cc38080d900ee2e8c04d800900164ed411440e18e825c1c126403182aa026c553804702aa01dc05982c9184e308c04d8aa7226a19643808ba3015e04f4045816b00620814070845f0e7203fc13c81111dea03f48d081c5051a2ae2088c3690862232a07fc659118625d421880fc81c35ccc66889748167026c00b800902aa01dc60680af032603fc045816b006600c40169135032a03840598785032e09f4154822906020cd4088920d259506766d6822f213902ce24f82af0eee02cc126840f21ea143a059c45f01661d64255419781fe026c0708031006605ac00b80af0cba127c15780b38166117c262807f0e363f4a070c195013603fc0198077005a00c40b5808b015e0554070868d0eee09341b284a8832b026c07f803300ee00b489a803102d6022c057813d0a7605542ab8ba30a4a0b3c38281950c0e162c12684a8832b065496495090969065632e84b31a4202aa0aec289033e067207fc09b00ee064c09e853b02aa03fca0e8557154e065a07fc09b02aa057407f40a799aa029a0c8c1810322593c14a908a83230e3c07b8df8830335046a2826b1a71057603b815502ba00ac2aa809b001202bc09e82f301c208d408e8307008d057609e82d302aa141c235815d05e603843469587286e06541d8857302cf163c023415d8136055407fcaa701d9026e03b815501360d0407f936107661c04ac3955305e6060207fc07701360d04057815504da09f407f8167093a1c04a1480d9045205740b580ed0e72377a0b3c0770682064c0aa80e10f0a059c19b816b045103fe136815501fe01dc04d846d002a0d0423584f7015e309c241816702d6064411490c901b212b412b416784fa02bc0aa82a301da12b406c815c81ff01dc1368c3f04fa026c2368015068202bc0c9813d0a76055404a820502da03fc0b380ed05e60894ac384ad01b1059e0b38a3126260b9c04e920b283e58ec8ea40ff8f0a03fc1b6426d80ee026c1a080af027a055419987730eee038413b809506da09b49c383930672093c17f8413017b02f4263c29504d6343217fcd111f8e0e3c7e9427782aa01dc04d834106661dcc3bb80e1015e11b400a8277013a503417f427780ee0d043bb87730a0e02bc29d81552aa610fc25693cf05ae036413b95bd262a4842199c09b09ee02bc28485070a76088409e8155066606ec24e870102da228c3a0807508b90cce04d846d002a01dc1a0846b0a0e02bc09e82d302aa0ccc17980e1253a50dc7c984832afe011a199c0af0cba026c27b85090a0e14ec110846d002a01dc0aa8333281a02c404e8a7f22e212b426380fb0555131e32e82af02da131603f8fe31fb238dc0398fa2866702bc17fc39308b9026e0aa930301364bcc17f409b80ee14ec0aa84bd0e0202bc0c9813d05a6155c167833301350d4684590410782420204dd41d0a76155c292865d0966026c57e848d06860aac8e383bf06a112d632e84b3091a10c480a8e5b210a410c0f4908e896742d4857826b21310cce03b813d0326507429d8557015e0e4c0cb816b02b605549818095059e149427c84bd0e061c045c483b105a61064ac980a3188e19a478e8c8906663f440dc8fb48667197482790af1b663994246847f0665065e0cb80ec85ff01dc29d8155097a2e2498180af0aaa00ac08e92050726100400a815b02d6011a057c07702aa02bc2329303005612cc00a817508020bfa259c0770a420554232812b030e05b222ec45f08b912aeb99897e895301fc25484ab045e360a255c4ab037208bc6c044ab8cba3ecc7ca84338e4a10ca254cfd51f6206e47e440e18c12028c20c80e10c011286055848f8eee01da245c47d226d122679d8ef489070bcc346834d2b251206802821f1fe1106630480a321cd0c66076831907ff0ffc20c8cad052a2f1220cc38f04d62f321ffc41917910c3e1778242832306440b5938b05520c0458a97ae845309f4015848102ba30fc0aa941527163c7cb01819104522c54ad182d7061e1c0cb938573057e4c2c16783ff240a095a240c2cf0a6e05540968465092e4da4a0a80751b91098e29082632d3a4c6a23cc3431e4110be126897e81cf039c21743a1884a3d8421193ed07f60e845c441a38afa068a23ad61d2b15117e22f81b907823f1a22fcfab04d63eba22ecfad1fa60ebc7e2445b8d262752158c2b101d90a261448f0e85e70bcc051854488ab122c98b417b977e314c07c8bdc80fb05ec03e4451a2760ee2224c523257910c61dd83bf13a9028e21880a31fa1111e4eb8445877a274221ed45d13c510c603b81930862028c2c8858f0b1616342f885f50f0a1d440f78ef5201e40fc848855d20f910c62fa85f100ee33bc2c5858f00ee) (ReplayFast.packedGroup 6 0xb6c4ae822d010105be24880e909e2029c15f846509860f6a089d0c709ca059427284e708ca134c2d88b83224e00ac0b78302814f119426990c7014e05ac0b2812b240614b42e2811300560cf418c80ed060616c40b7912682271254053d0c708ca139429580a7070a044c987825389b214b42dc81552d2d044e23280a7074e1302053c4650a56139486384d3027a03a4055802b067a10341ed84c107fe00e4898927b0856029a055c4d301560f2c07f831502261194b0d938509ca00ac19e8c7502d60ffa089c0ff06b2192c328874b091202ac169813d07f2044c285846b05de0d9c1d88503234e58740d784bf066610da088c48902ea436a07fc111079602ac0c9813d0c3e0c5407f842d2ed2072416480ed238e2d74156837316c504461e580ab027a187c18a842d0222232c46180ff2ed20da40e491c701da13ac49441c9867a3cf405140ff862a10b41e580ab05a604f426983a701fe0a0495b85b1097612e42c582530cae05a418d83392a5212d498e9481294e31f48ed4111862a02ac30f851313b604440e489f882230b7c16889db0a26222c3d18b772aaa25fc088899e8a270f2c4fe44eb86960dce8d093e485a30c5416f8343079602ac12982810862471c4eb91c713f646544fa4281874e03fc260425392ae162c0a680a30ca6184cac541c9889e470434241118c9a18ec269831b096a1d843ac83cb015604f41b994d30732094c168816b02d20a9c0f38281238e15cc0e4811084a719341b984d3063612d43ac94d3073218ec3b083cb01564b940d58281055215cc0b581652a5e094a260c0bf02d20a8a19ec4d30146106419e411387f2122409e84d30b62044c01582350a21044e2d883f909120f2c09e84d3074e56b48ef8b83256e08d42df815503b2461a07fc46b0a0e0c5421683cb0156134c1d3958b256e044c0b480ff012615141674113874e53c42f58112885b03a423284e5092a4d2218ac3cb0156134c21684c101d2119427885b10eb219649a19283066a04b4979831515cd130687a8bdf08bb0c6c25a442d8b260f2c05584d30912136c1fc8759218e5cf488786e308d645e48ef8bdb01460ffa1e5c4d302960d664ff82df0326187c4e08343171a147c28e89db218e279216fc2d312a5099609e88d0833f147c45a92a5117d02ae132816b01560f640b482bf032604f430f84d307961a3434384b509ba14642318513140227641f482a9006210b42758359033e01fa16dc2db16920ba459a42db85be0b6c5b9435988ba0d6458c8afb160a2c9c59083bf05c60ef48054359931e2634b78832711621e8c1ac899a88bb123447c88f111f62364479442d9e2a0afc1ec868d0a32280423189d907d2134c26e8229055201fc534819fae1a067c7ca81b91f350f2e05582cf07950f66232852a879702ac22e435186a20f6413583af20950d5ebaf83cb12cd02ae132816902d60afc30f84d30066165426a84b5099e1a3402181e529020e649c384c10c92105404984bf115a0d5c40c85c705520acc0558f4d1f463a6415a84c483cb14b4b3185c503c9099609e84d30a8e10b4018923f0a920a8c1ff826501d21194015842918ea0f1c8a3937b24f65ea2132d769270e2a9c01582648a93134c34684f109ba2e02216c54709a653c4346868707ca5cec25a4429842e01c410c43b5885215241da842c8a93346c1c78ff48a8f03b43469529067515162c581e68a8737c414a8ce687fb0ff44b045419f8a38bc79d8e8e8a7f36247e680f91a2d094e18d825301da14ce051841916890d86060809f06c1103e299853f060a103a29fcff3053e400229ec53d060a06e47d4453d9f6e0a7c7d5453b8a7614f483f834920c114f6135831d20d514ee84f9071060a422229bc5c50a6d14e622f8fd28a6f5cf407d4533a006402c14e8ff48a633ee47e2829d1f590a86150903b20620c7482242a18a62416c150907a8a630a741d79068814b2d8c53d8b5f05ca00c45954077814a01da0cac19500ed02ce059807684c7098c03b43a1874201da224c44900ed08e611c807684ff09fc03b43c7878e01da297ce1900ed0f461e88076881b103403b452da17201da231c46300ed0f6e1ed807687bf0f7c03b452b9b9201da061c0c300ed02ee05d8076886f10dc03b4115822a01da09dc13b00ed14a658580768837106c03b4249849201da293d19300ed14966dc80768a47353403b4341868201da044c08900ed0cbe1978076857f0afc03b4303860601da290d19d00ed14665d1807680f301e403b424f849e01da0a5c14b00ed145ea1780768a2b290403b450f8ece01da282d21100ed140e8e7807689fb45c403b44f9a30601da27acc6f00ed13c6592807689df3d3c03b44ed984e01da275c50300ed13a6601807689b3136403b44e79e8201da272d29300ed138e90e807689c3507c03b44dda60a01da26dd41d00ed135e9fe807689ab227403b44d38a6e01da268c53900ed133e3be8076899b1e0403b4193832601da265c77b00ed12f63b98076896b155c03b44b38aaa01da254c55300ed1226291807688272d741de8b58881f06e47f8436d85fe0d943408fc5052a34321b2cd131f920e3c7ea434d9d8a39642449096866f01dc291864b281d0cce0b49634860f44ecab142cf874e0fb2164c4310222230a144c58b18d909de938807684db44d403b425f843a))) (q (ReplayFast.packedGroup 6 0xad40a087bf0f861e4c3f080991b8e55fc21a82551e3603962d781d0814304f40c982d302d605a402883d9011e00c4041975f220a026c052849f01ca02841de847d12ce07fc0f88f671ed216ec92c40e587b25d7c88280a5044a258c53c847d08ee257488280e5097a23aa072ca2928da2ad2052ce031c1e38740f882b512b5028605280a105da0b845a140a194e20b8c550409b8136023c0dc813d0106017c0288095005a00c4882975f02d60f640b4826d01563bd40508e051c42071415a80dd83e229ba050c1b908f60a340508d7901ca3dda050c1f112c5026e04781b9027a020c02f8051012a00b40b583d904da02ac13c941b1c7d023e1d38082811703d4461408381060b3c0b480b301062a4c05f850b0a0e13dc25f8051032604f426985b9015612d439b809b03ce39ec04587850a0a09fc36b82048117020c0b484bf017e13dc26984b50e6e141c23590df2b15020e0b480bf09ee00c40418277097e16e426987370359020e041826b01b9020e0418305037240ca041c1072079003e005800f01290146047808300a2022c0b480ab014202fc0598f61002a027427e40a18126014424484d30056020ca1284410116047403a84ad0e8203ec4fe408f815608e4028408985e21fec3e981a5034238aa028c16b0126022c19783d90062020c0f7816905a6064c09e808f0256028402881491472022400a8097026e104c4eb83bd167e0b8c0898ff2826f40ec8058e511d820a84086816f146a2d045918137162a060c77a416fa38e199c08f414982de402c0a489b482df0f6420981491fe638fc23d8445173105260b782f480a305ac049808b065e0f6409580a1011e111c049812b08620afc0b5808b065e0f64050808f015600c40418169032604f42698149147202240c28015054203040ba818b2596100402881b11abe4ebc21a819d075e365c7b28f17208e07d4824419d833a3cb20d8c59b0d321b8c259917883172ff43498435275d052632e814905562bf40b7830b13a105be1748acc82930d4480c8e631d9e08341058f311f060a3415a8af28257023c055816b0126022c19783d9032604f4461812b05920afc0a48cd10182061432e848d2096101c854414985920afc46183d9006206e40b7865d091a05247fd416f815602240c280c102dd04ae0b583d9012600c40c9813d02563fcc81d8149919a0ef448182e3121d023e055813d011e052428b88ca82df06e41359051081636620a4c08f015605ac049808b065e0f64050851713a9023e049808b02d60cbc1ec89db0292023a08ec4d302224bc408e416789a603a423284f1032605ac5ed80812636110a0a4c093015610141b4862501a604ac81f408f89a6052c050808f119d04ae04780a101260d2c4624113a01a0f0480540a181261014069808f011607bc05583bf0226083427d8ef51f560dbc1a5812b04560c2412681a502865a9c0b8809f01420d843e887d7012e092c0989139067205246f48e3f02d2444c75141499f8a127c0e687130e3e1c9432e9099212e0f7425992048257024c0478405077e030414b8d808227024c20280d3077e044c7d58093077e0f047e241138126101406983bf08be41ea083c29f20b903761508349078240ba044c0dd010202ac083808922aa4a7425980392575041e08380af0b76037430380310156044c581938d043a4472089c0ab015e16ec06e8607147200c4083813d022606c463680a3076608d400a8401029205b49748167025648120b3c5192662120a0a4c3b3046a134c2578511025712cc19d4113841e44740ea82390182198c17e4107815e16ec06e860701460afc51c808109a627640458083011e08d400a840102d605a41548a010dc624e48bc40dd82ce05acb1940af81ba58cc06e80af1472020405584d3022604ac2dc8a5b2d2e1064abb81ad0486041a095c11305a604f404080ab09a612fc25c925d02d20d04235878504860724ac58a6302564cccbc1912309ae0f3a095c4750391041e0498153020e0fba089c2bf01ba02bc51c808109a6044c09585b914b606b40b48153020e069a095c4d3097249741a0868b2b11044e15f8a390156134c2f181ad2b5205a40a983ef020e12e492e850b068211ac0ee868b0ae62ff430e410789a612c450082a9263a04448a540dd815e134c0b284bf0b7206b2057ca390156134c0188155187e02fc23184bf09ee141c284850b01ba05ac1f7858f230e02bc0f3878504861d745eb8273041e4ed411387ae81bb30fc0aa8a3909a658cca0a969f1526026c3014081815613c405382bf01021a2c089812b09ca037436682530b1e119407484d30b7621a206ec12b09ca020405382bf0226163c27880e908ca134c09e80ab08862bfc37284d90f1a2f6c06e818b046a28ec987927b00723354126897f1176589408388be8257020405382bf02260594095852d218e4c3a089c4d307b2139c0b2812d15a2480a040c08107b205ac07640818226134c2cc808102d20584a1281e48103044c2cc849108ca130407484d302da054c0a484b7010200948a5803f01ba05d41ed8511075a100c2b986cd0852070a040c4650982044c2488599014e02ac04086cd1abe0ec4a2595ae81031194089849102da134c0aa80a7098208648a8937b096e04cc15f80e905a604f457f88b701ba05bc1c2803907fe49ecae48a0314b2) (q (ReplayFast.packedGroup 6 0xa3c42240578b4e012c7398ecf004e1c6a025c055013500de00d801302d204f402880e50a5a087c0b5849f009600dc7ac8e411d4a400c80b8ae3021a01542d382af011d00de0b4813d00a2004c07280b300962a4c04b801b017e142c296821f097e0dac0b5849f006e12047ad8e431d4e2fbc571810d00aa3c2c1578007a482009c003403782d204f4028801301ca02cc0258a93003602fc235850b0a1212fc296816b006e3d5471e8bef15c655ac1658f070376088cb6582a9200e1c8423e8293163d00de0b4813d00a2004c072804b015602cc549801b017e11ac2858509097e14b40b5849f0b4e00dc57182af0376015c78981590aea022c8088eab1c8a24cc02a8d4a8117169c1cf80551d463aa470086810141015eab582230596127c1bf92951d123e8c02a839e806f127c73f8f571eba0154340839f1ebe3c4c20280368097006c0098169027a0144072852d043e00c45718f591eaa0d247ad401b82d204f4028801301ca14b410f808b0096044c00d83050692403200dc113009616d402b808b02d204f4028801301ca02fc23584f70a5a087c05984bf02d6127c54983a30156118c414882d2272075c00d81071d4d006e24f85b500ae0e8c4169139037e20bc43c81c7043e0e7c00d8f1302b24c7481391c702ba15d406e401b8e26015c202837f0892027405891ef0036409c1ce91c68037071c88786e90eba3c7c515835b1bb63e7c159801b1f41041e04b821f1c86043423e87932042009c78983a1020e3c2a089c04b0b6a015c0458169027a014400980e50a5a087c0b5849f021e0e8c41691e1227206fc3938113056a4904719411381ca14b410f8e92821f004c09e805101ca00cc0b580ea8097004c09e805101ca00cc0b5804b01d71034029d4ef09f9012e075808b002605a409e805101ca14b410f80b302d6127c54980ab00963aec75e87270b5207e42bb8307037d012e04b80bf09ee14b410f849f00a60ad40258e4d021a490403787bf0e4a1e4c83980271e260e847928107816247ba025c7271aae012c0df40eb827a014400980e51f2d028623e872108a2075a045c13d00a2004c072816902d6022c050900281cb00cc02f83e70129028601984d3093e028404a816100be087c8648eb91c9641a4437906c81430f9c5298eb903da392a045c01302d2127c1cd80570b6a14b410f808b1d4a3b240fc80a1074602ac760882f1d9621e42bb80dd8d020f22050cec9063a3b02045c01302d20e6c296821f0b6a015c0b5849f1f360e9415a81c7105a20c48f087e30282073c08681168107522415a82b71da1004e00980ab0006020c0288169027a479411c95870062003cbaf96a719a2022c7b9900b1646037477a408b82d2014404180030156004c8f28239027a561cbaf800f2d4e3f5c6c184571faa08a453a40138156000c041805102d204f4009823901420b3c018800f05925a9c8058cd10115028600980ab0006020c028816902d604f4050849d01ca118c28c83a71519039611c87370e7212fc9ea916713b20b2401680e505522c8c6688af2814316dc02881690392079c0468b832c6215a427b850901d619da045cf7320f62c8c0fc8a6e802702ac001808b010601440b4816b05a604f426980130312133c23184d309ea19e41d38671289610d400785ed2d4e041c6688947118603344c240138156020c0288169027a134c0508013047219b401896a7035a5d7c02641079bae37ac6de8def1bea37cc01484070b5207e446f40a182d204f4028800f0156028434582ce8143118c1f48698800701440b48ae30062000c3d99630809b0934255400382d605a40288ae302b600c454982af0116020c0018e611d9a00a4086849f015641fc8538581080e0ddc40d87bd0282013402a8df720d601dc1f480a0800705a40288ae300620e9c00140e59dea3944146900a814b471433f867d2139028604e8cd101be116a001c16900a22b8c0b5815b00622a4c20882af0116020c1ec813d093e12fc05f81bb0dde55ac165870308c2142474880032006390402a85ad01370434047d1fd0745000e1118097000601547dc4003855e023c72585ad074620a441691070fa647840a08003021e026c70985892c7a0de4202851b0142398c2429295108e164c35081f71cbd028670986b1051e0aa40d4822b01820cfc6aa409b993e0fb2047c029021a001c0a0408b810601440b4816b093e3fd47588e49021a023c04d8ae300620284818808b00aa41240a085ad23c220b41d1408b813601443d9808a814305a4028809b15c60e9c018409b82d201440418ff5011e05ac7248eb1021a0b4c09e849f1eca014c0a087c323c21f8441683470136022c4ec83e92afe3c5c12a81f10395026e24f82b92061023e75882af056a2b8c7b2408b810637b4028813d011600b4047805f074e0252047c1692aa5022e041813d1b2e40ec07a80ab08463344461408380a204f4041805f011e0254016809b0142363413680a51bce02ac13c808b1fe5029609e808300a2023c04d80a102d23a7c01891051ea6127c169816b1c76029415e8ffd18e631c4ba784b31ffd0296029810d00be02540168d8d002e49043df87c30f261f8404c8de72afe10d412a80e51ff1028604d813d0106017c028808f012a00b400b8031220a5d7c0b5816905a6127c05280a11dbe39bc6b48053021a) (ReplayFast.packedGroup 6 0x451c00b8031027a040c0a780c502fe07ac1558cf712cd040e094810b002e4c7c8aa80d302060efc5d34137800203b2085c1290002011a04cc0170047064c040401789f204a42938017272245542678744802f04a409e8017099e00c40c980ab000203b42fd85e10bda0ed401195b30ae619a434a402391ae23fc46d82dd11e5005e29384cf025213e4000801703c617ec9c880ec802f0004094852701fe0d9427684f709f2133c01883c7026e0a8c076868f228e4e443ca931f072610d439d801700460efc04c81f312c1026607a80f70215008e77a964f0576040c011854301e602643e88ceb222633b209bc1290002149c27c9155008d04a626981370252137434595ac8253000409495288283050417682e11211050648882e511fd04a609b85ef032617e404085fd000204f415f83e507324c740578009007200f4553865d02aa04a40fe841b0a7e22da09bc00129e104aebc088b6824f102c21c40a58036049c24484ed0149049e02f8001217e509450591eb0e8213441fc802b2261029605289f9023b04f41dd88d0814b05a400089ed003606d405285bf0a0502964f681b5014a006a08bc4670d46148a052c489027a00cc26884fd0a060fe40a58059046a53bc01582d30a221aa438880a50c9e470a052c05907f21224212824901624c248de401b827a00cc0698a811112451c1ca8c0701d20f442b386d502ce0b644f6816b02d2125ca45874508d2133c1648ef50036266405291cb25161482052c3750a7619ec052905d094a3b0a089c3f909a2359c281401b8036158a087c27d21de20ecad141098636123c82b4107a53a00e426b410589a606241fd93ed0c6215ca008c4d700f200e41cb856b0ace0044238408f811e368a077c4d1047903ae259927a81c7038c7b183c519fd038e0dc838f19f903766d18d97053a367205fc539075e3eb2059c0b31e59026e852904f075e421204bc0030d2d022e2db80a2805f0f3401784a3094a3aca017d0371d5d000e05580030952025c04582f3005e069c9a297690d1a028c4ab87591449022e00180970b161a3425484bd256e194a017c003012e162c045868d027a0b244f681690369000e055802f015643bc001809b096600ac1ff80ed228e5da491f848724f6042466a821326f622da059c3af1e2d00be87780030eb2026c25484b30c3e00ac02f8a81076e4b6c4ab926d099e5cf45dd804301663c44017810529ba53ba059c511030e14ac20081268007026c00185670b2a03b402f8013076d02766cb83af1b59000e09e809d0d12123c267809b096602fc02f8a8106a2000c059975f002605ac1db8499062214dc0d582aa800702fc540800321dd02ce259809b013a123c34480bf1502000402f848f099e12cc1db831101663c44249853704220d5a059c0dd2e2e02ca06ec2d3042255fa05fc0ed228e5da4926923f26920c0c00580091e2243bc1db831101660b4c07740b3a94e0c04874409d813612a404e80ed228e5da49a2924d247e0c0ca458009076e4b6c09e895714ae10fc3b082d3294e5e0a050c34d2105027609e82c9013a00048f5409d9502026c3a091c706a2004c0b589ed093227841c48e5108fe40ea04dc4a90b76162c34680a3097a194c0a686130156359a04bc25715020a8a022c04504ae451c026408f9b3a0c746d64045808a2de402b4045808a3f12045c68d235501be346868700db5cec13b40578a7a14c202ac02b034e0b4c028c02d091213f47388059237a162c11a81148097122421184210d1a140425a40378b6e140a00dc06d0319001e9258eb8800304f40b5816900a2004c072852d097e02fc05985090a1611ac00d80370002043c54980ab000e012c7918f6d14a6392c571956b0596009c15781bb04461c6cb65906c809701440098169027a0394296810f01662a4c0558007000200dc00d80bf08d6142c284821f097e05ac24f804b15c655ac16582af0376088cb6582a900aa3c947088f290e4e122a02ac0551c9a41cc146808a80ab1c9c03981ff1c9e0a3c532404b9ede387c770872722ee450c0df4007a3de4c7405884488003004c09e805101ca00cc0b580eb093e05ac0b48013027a0144072852d043e006c01b800100ae001c05f846b097e064c055846300de3e047418f7f1ee615dc02a85a70d02012c1d1882f10f20ee417283c880df01bc7ba8e85011e15642b085ad1f16437c51587131f1a06fc148847d0b0d023e0258933105a44e40df82e5028901be39385a7037e214441a917f10f20e8c02a8e811d0e1a042bb83b880af388c6fe8e2500aa11641a44007800200dc00d8169027a014400980e5017e11ac27b852d043e02cc25f816b0326127c1578031093a0a0c3828a930156118c04b806f1e3e5b4c02b876f000e1e147128e091c4e07fc250406f8b3a47bc98e80b101c5001e14182af1e3e5b4c00385a700e6012c7344001806e05a409e80510026039405f846b0a16142425f852d043e02cc019816b093e2fbc02e8ae32ad60b2c04a8015055e06ec11180ab012e5b2c154805700de1c9c2d381bf10a245fc1d1800100aa023c0398ef51cf239dc34085790141023e6fd871b1c0d01be24f80071cce10cc70a4007800e39d479c8055021a1c940374007851a001c76a808b8e4a11f458f405780ae3b2472e8f2d000f0154086800680af015c7098e6303fe)))) (q (q (ReplayFast.packedGroup 6 0x18e00389f880bb2ef41af405b92ba014e49e834307f9012e0038964806f1bac09193b508e20442017c5bb0145005e9d3807880231344288400b98ea0e62004c00900162c4c6ce400b89460f82004cd611b6212946d04007800e002426785150016164c8b5400b8012133c00385f901cd00260c989c10a520e344fe82df00160d0c0048265000e0d7c020880d13160d8ca3b95ca80170024132853512d627fc176806327d6220c4c580c702721344b1d86711362276c1a78887224a25fa004c01713d9001e00b8007099e0024052800b04ae47ac3a1400b8012001c26782d3027a005c2fd92d90276055c0364009800e004400b800b0012069c27c803722a900262678009008d002e00384cf002e0a8c076800989b609dc07492a6800f064c00b80070012002c877802f228e08bc10a8033219e0b62017c0070012002c268801721de07bc008848925764bdc1fc84db0c3e18d4324868d008600ac10b8b69047a5b945058075051611cc01780b501f605a47ed804b1f1e408c85986bb1dad012e135909720263b147bd886f1cb1002e008800b006f122495d85030d12136a017c27d025a0a9c0b482828017002401782a30066002c0038017027a00441ca859902fe014c0a7402f80220024017914709ae1a3426d402f802201bc1eb842e801700240038011001e00bc1069255001500be04780f1060a09ac6cf400f801e00bc6cd835319b500be1c7830519b1003e6d18d9d06623372005c009000e005c4f68011041e084410f816902d60fcc062800b163a3672005c30507c5002600380170022002412b81a7041a004412b853d00de0132004c4d104da065400480ed05b215bc2b385c10622025c5f5400984da43bc4f692d9217e484c004833b04da04f400182f319aa457457a88c311de0e2c6684009827a0cec001836519aa230c668838f024d001e00880170016002400390ef001e00dc96c85bb005e0ed430380e3071e06e42c881f119e500de09e826d21de27b4076975f00be348404a80031a4e09ec5d3838b04ce5cb405981f11efd003e09e80090022005c003826d001613440ca89ed01860e2c01780ed013a026c007975f23d60b6402f812b000603ec29b912728a22eea017c26d25b216ec19d86070006164402640078012002c00b813d13da004412b81a7009605a400380c307160374095805b006e0b5c017829b0812020c537405b8b7a08fc30340078012069c0b5840f04ae001c2de86070b1a0424b19849901a60f72003c009034e05a400882570096103c0058017027a27b401b82d7005e05040dc829d077e001c59482ed168100de0048257002e03aa004c00b002e04f44f680ef006e002406882a300660e5404a805b00ba0cac08140d1a28e2de491c85bd03f9002609e80170216222491c800d00122a9c2dc85bd0b6e0b4c0b180d12f0604ea085c13d01860a8c01983950b32014e19580fa806f03bc09e8053006d040e14c807b063a09ac0fc8f6c806f03bc01b82a281df002c09e8011002e43bc91d80e507fe040cb468f4b027a0394077923b13da00ac4b3838b01f613cc51884a902da21042b783f903b9040e09e80e52476005c8779147254e4dec26882d3032a042c06180fb1462121c0b683db10823b9c5dd8329021d030e47183bf152d002e06181030015042e8f1832b154e0e52081d23b027a03941ff8017020603be8f1832b01de05b2081d23b027a039400b90ef023e5f3c4b3400b8186005c4f6800b020600de01b92388207005c09e89ed0186002c15180538066014a005c2d3002e002c151803302d20e5419581b4801704f400b88892472002c0048aa70b7216f42db8ee701a2316a061c01713da00440618257034e05a40da80eb8b720cac30340d385560bb457e40c3827a43bc06192d9242616ec303859119665ea2061d0ef027a03b4baf91eb1f4a55b205ec069217d02ee3528078803746c405d4011817a00b409e8011003602ec02c80d302e1006e00b80110186095c4f680bd005a006c8648397263e4c4c2b585670e0e05a40b58121055203ec28782aa818702f40168011027a03ac94e8055017a00b409e8017182205c406140eb817a006c00b80eb02d60312075c0bd02d2004400b807d13d9034e11a84d11621031608b8eb4817b005c00880990546006c05e82f3022502f600884db0131006e00884cf09b604f46088099003600b404a85fb04ad02660d382510545004600b8031091202642768010813300c4244813d1b4e4b6c12484db05861382008c017002200c609e8c11076e42fc2b397a501da05c401680c280230b4c09e80170912192405880b909a209dc015801102e6005402f806507fe0bcc922401184720fe42688011025e1fe200bc4d30252005c08580990912137426680010056020401880bd0072105c058929d23a21f7415140bd813202ac26b4031821604a404c801709a613742668081000212240558031027a50ec95d931309a600ac09e95f3007248f46d3929d054612bcb1d9245244e20f49bd82ff017a22da04cc129021602641c8939122aa031400b803103b203ea062c017027a23340858129018a040c17381290216040c0699155263e0a8c00b9391091e12bc07581912fae0aaa075c3ff054600ac0754103899a005c04040c589de042c09493912ed214bc1c885670726002498f915501a6) (q (ReplayFast.packedGroup 6 0xe6400c937b0b2a2ab4689862b0d72068a01dc007000a00942e580ed00e2006468381ff12c900ce0028026801700140058027898e343c1388fc48017172c0028025004e0e041bf800b1132122409e84d109b60fe41d383ab07523c6411a95a900f2005c3a092a30d8e11540b640178e66005cbbe400b800a009c1bf83810b962264244802509b612f4005910509a250fc316803307f20ac2005c89909b612f400580330e820b5c37580690e9a4bcc05d4033827a12242e2944f2b520fec26883ab044208d40b6824500f100a62d4804900ce558a013c5cb01d9009600285cb054500160148093004a009c002803300c500a60148027027a001c00089ed007602940258305071609ac7dd91eb21de05a4021404b8052009c01d80a5000e04f40008fd3063a3ee48f590ef02d23f94021cab305ae01ba01dc45f017d00961698029027a001c01d8025011a00b413682c88077001c4b28033827a03940198029004e010c01d841118b202941dd83c2808703a4259915304b500ee013802902d200044f6807d02d6001c0218fd31fba1a0433f84a91faa00ec7eb4043804e00a40b4800113da01f40b582090952015c340867f0086129474b8e950b7e16543088573230e045c20a8158808705ac0038fbd1f7e00ee2ca86110b7e247c8c38507082a080a012c02700760014012403b804e04f404a805f04ad0096000802702d600947cd8f951f3a38a4021857b106e1c847f291071f463e9c439891f06b60f242d18fa0804b009c1f683a909a20214208800102d6019401d804d0932012c012910500fe1c2c0c9805a804b013401380251fca114a012c4d10002064c0128c4f0ad61c1c02dc14b00b50096012800102d205ac0038283271659b40e180df0ad615a4215825b0966144433b8cb108e10136000819325aa081c03f86a30e0e090402d804a8077019401383ed07520004041803b009a1a8c388404d803205ac040403b80760194041801909a205a409e802702d60abc141804d2d4e05c40608401013e10fc11583550496025cb8684c50122022204bc593083d01360b5816900760a0c78f82af00ca020c00c802707da0ea42688001000e354404e84c524de1ccc0a584ef00964f6c12d403b80ca020c00c802707da104400089ed02d205ac003910525d60b2c15782c5012e35445038a9326fa046c1a0809d098a1ccc48f881912ce037c01d804c813b009c0489336812f006409e8029004e05ac0038143018202dc8fc8c77194a29a4025828d2e1a4e5415240838032009c1f683a9010a05a409e816b000e3f9403f910525d60abc06c834f05aa340c1898285002a3e4c50380c10456092c4118089272a5c3203fc169012d0196032807f00ef08e4482826c80cb05ac0428065091258ac24c8cf908ce13fc63280150b2601dc442924480cb05a40328083012f0b5c559895a810706640b584db010608e2032c1990912009c1f68411000205a409e816b220a134497584b5047209b41fc834f016e0194041c81901035c34154895880cb036416a8d0321e20c5cabc4029804e05ac014806480af3eec2528e92805300a41f381690002086c4f64029800227b40138fc51f8e0d247db91eb02d23f3c253830c804f0274013808100ad009e24f92d9004e05a410d402782d20fac0418097011a024c24f92d900fa009c2f9832a804f028c014847b043601f42dc813d000e035c3018713004e112c00d840907a9009e23d84050912138c26e85010842241400c80270895028e7d484a51d1502060c9800707d6087c2c780a50102439c01789ed02d201f204bc193000e315462b809707d6087c2c78441014a020487389ed02d22a1204bc097013b00044f6409780ae0fa404680931f5a3e6c09e8007013a006c6c18409012d027602b83e901263eb47cd8007080a025e0b48e9100fa043473d837b1fb1015e02b808f80024b62041c16b1c6205ac71581b907d205ac00089ed02d22ffa002c00703de03b41f68411010a02340b58065011e020c7148e2b1c661c9c0fc81ff000a386c2e48c4f0b2e08e471a82a506b9023e00089ed000e07bc7cd8fad1fa630bc0ff85c9019e313c2cb82391faa101c34089d4810703b40b58065000204f40418f951f3a010c41b85d10e423f9440f8fa31f4e1fcc268891f0366101464896a702e24b7a041c1ef01da02140b5806507da0004046841101063ebc014847b011e1c4c7f280910b8a49bc7f1408f889606f4203840910a63f7c6c29107120a0de42c48018810707bc0b580070e4e07a40fc81ff18963d14778910525d6172462782070b2e12647d982391f6211f4148868113322ebc120882b176101967e28fab1f8e3e640f48e2e80873e547ce81df1c51002e00580ed008653c41cb4043801602ac0768043165e0a8c882800706fe0acc1b68964808703b4a788392801712cc25482d3097a03b4151800b0086166438c4043800e441421a80430b82064c09e8b2f07324aec20b82331ac60194b72818e80cb064c00385710e22063a021c5952902126c875824704bd002e0768b2f05464414041800b027a0acc45b400b8c3e010c0768595073210546b19481165e0a8c882800702f6335429f82b30032002c110806512ca1b9c19680f90a8204640b14083800e037c1598aae80eb01a4169816280df24241dd8b4680db43bc27e82690a05) (ReplayFast.packedGroup 6 0x1d7c18f93af0642031ca93802d146d00461fa8069028e00540ba840101ba004201bc059008a00da006d4f107ea0fdc0998059001a3b9c1c28381070e014c1d489ed017e0132029c24508e21a94030404dab520134a358010809b016404386c7006f254c1a1946106c620341af8323064e2672014c38101ce24da00bc0130966016403f8063000a0fdc1fa804d002e0fd421483f6802f02440b68aa729e227b44ed8899002e1d3401480610d8e0fe406240298df628a40148021141d00a629a838d01aa01c200bc89906fe0eac1d483f900520314058803725e6005a026c00507ee0fd4214804c802f005c3a0401faa4e251a009c01f0026014c075800507ed03ae031801f00a6004c13b80eb208603b44f680012a5103b6842800516aa34f439a8067213103ae24480b98122276a029c01304ee014c2f98aa709a9014e13b848909de2a9c5118744803f09dc244834109de016403f806302d2007c076931d01d60dc407785ff0172571402940ef84ee12242779093096e1d0a075c13313da09dc02c80eb1fa103b603f8169003e0594099827709de0164031952913da03ac8428e5b208611ec4f240eb891202445de86db06be20341b1805fa8c228da003c265000e017a074c4d1244100fe01f8264806f134401b402f800e00ba073c4d10221039600381c881c704f4544408b800e022a070c0070a65037e003843104c903760bd826481b7134420e40d989a20d1206bc13d046d034e1f8826481a304f411940cf827a093a020c04104c9033664582648193453413240c589a20882061d5c904c9030626891d0817f13ec13240bb800e4b5a05cc4d122a102de2689130816704f4bc140b189a23c62057c4d12dc9029e26896ea814b51bc13240a3827a1344644409f827a08d204ec007104d026e0039216812f0334132409581ea0992048c44f04c9023e0038bb2811b04f4060408981e60992042c0f704c9020e00389988103001c3c2407f83262702016c00713f246544ff401b827a00b400d407b89a21172039c61f0d62141200cc007027a0a1c1d380a700020062036c1ab04de09f454c92e527ee076c50240438162193c0218014804b0014012405b800e136c1fc9335066e51941be805b00da1d641308499026a0d9a038c17704e901860c9806080df045427e406d81d20492035c193015d019e22683c480cb0f94117404382e6010a030c007031d017e4fc81971315016e328947a80b313440a540578a060fe4268848909b60a8c00e85b70d16163c179860523ea4a740a58425035e43ac03686f680ab11b423580498a060fe4268843b09120a8c00e85b70b1e01242b992b70849014609e805104d901360058fc68097420414a8d38809300e4640403f897a123c11589fd13f2012c024896b0ba204f44b5822b074e00847e380c101fe00fc07e404b827a113c4ed8c0f0156093a024c2d3091e27e426589c112a62ddc40987a1012653c42e586850d0618a432f95ad13b50116074931a80871d342378078807f4cec8f7801c802700fc00f8e9d0086095c02f8007002605ac1a0809b0a5627b48f592db0e860e241c584a707a62eba021c03f003e010c00992d8808704f401f801f000e004c4f68adb0592122402a86c1096900fe00f816b0682136c1ef403d954e4a7201dc003008900ce69d8d35094634aa013cfc502fa3f3a012c02705fd008601981ef004a001c44b803b00423d2a019c02103de01dc15981ef00ee08e401284db004216ec3468c9307d207f2012c0330a0613f426d848903de00f495d92f704da009415187d90b6e0e04ad48115035d009626d813d091207bc019803d257602ac4f6826d25ee140c27e802107f201647998169007e469c012807a807f2a1c0cd403d85a604f428184fd007a007406481012e2601442db924e807b0b4c09e850309fa00e4af9803d054653bc02c837f237a19d49278114807b04f427e95f300720b4c003850309a2163c2db80d70c0a56a44918079022a485cb8a912308e100ce27e84db091207bc0ba81731832187c95d8239007200540308059000e08c415189ed0b1e035c03e4029ab520dfc015402183de00a424480330042225c276923a804307bc019803d00524414975834f00d6134424482392266162c144802100f212d406d80d72b7202ac681814b0e7200fc7c98a5501723c3201fcf43086a226a01ec08f005100ce0f78033000a307201dc13d01c900ce014807100ed00a627e87b30a0500761f781a680335e0caac400b8e26172c09e8005004a002c019803b01da010c01f801926f615f400e88b7005200f201fcb2f007e47bc2ce931d1dca0cd426a812d09d248c4234938b00ea05b2021c043000a172c076813d0076002c0128193220a134403882af05a6052c00c8201003a0124340804b1186067c472404b889e2a6a024c7131f8a3e6499b80731f9a31247174043800a172c076813d007600cc0058025000e232c021803d00e200641008aae8087001c01d81fb12c900f67a380f701f2374c5448d74807700142e58007001600ec07685cb1a1a0cb43408d191a2612f4070403b800a343c019800b004a001c38985cb01da13441d4814b007600f40218b2f007e47bc98e8ee5066a30ec9c582628087172c9bd8964807b33ec2d489d50b96312401e8d170af20ee443988770fa644e40de8473263a))) (q (ReplayFast.packedGroup 5 0xbdc66795550152035c4b5801705c6267c2cf850513622794358806d077a582a00dc00b1382020401684db13b5005e19c897e8023002c00484db00560fe4010848900220304072808100020ffc0558137054601e426b80cf26260ec4257920508d64ac401c830f0262006c08e80170106060435b808e8037002477a80a100361c54025401b9ca63b0c8458f3b20f5005e1c7808504e237ca00ac00901be27b41c58da30062006c04c401381be37c2008c00b0045003e00580b30726038409b400d801600041d3806b29e1002e389800985a627f4031801300161cdc39c8009001a003c24f8001079600440b2815502a6139400a85ff0bce07ac2d94015820e08e2008c3cb097e4abcb318c6507ca00f2007c0630026002c39b8739001200344f680270026002c39c800902d2059400780bd00ae004c0058739001205a40b2800f017a148c234846700925ce427e400f8be6179ca2a95a90021003608e85f30bce56a4006800f02d20594a2a801180220e041f2850309fa5ce404f807900de046404d8470802317cc2f395a90bfe01641f7806904da08e403b80d100f20464238857101760274021400f93da04742f985e72b520164007801125b205b41368239047600d40218f43261a1382008c0510039003e08e83e500f900362f383cb001a041425f83e50a490036a8583cb000208e42f985e72b520f9402a80288013004c005873700b201fc031800d0012003c099801101221b6c5de805d101a0d8c00a83e5002e27b406d80a708ca4974531958b2a26556433980b2802f024402f40158db601744068363177a54a402f89ec802301fc03180130016003439b8739001200441f28fab1f9a3f140338d0c802301fc03180130016003400781650e6e1ce400485e70bfe007400881bb02a6036c23281eb263a32cc77a82a9186229a2008c9ed0026002c39b807f00c6003400480331f8a3edc0f08fce801f1cdc05c93d5004e27b2004c059000205a41f489ed036a024436d801b0012025400f400d8026002c39b8063023a0034000816925b206d44f6400d80fe018c009800b0e6e1ce40018365008e047402c91470b1e45540e08ef52f4a13946038c3113da01944ce8033001e0c9c31280892a4e286a005c025002612cc02c807f002e05a40b283f707ea01a4a78800d001622641bf801125e601e4286874f09be02bc3a040118232014a005c16907ea0fdc00880e30852002c0694011896605a40b2800d29e227b41fa83f70266004403a8119006e0e645118718802312cc0b4800d29e227b41fa806907ee01640a3801502ea0044283850900a602dc1c18741059a0b1ca278a07044e) (q (ReplayFast.packedGroup 4 0x9dc395803f0dde005c92e81b701d21412002c00b0012008c09f811d01ca41ec1de89e48007018c002800b0326136c0108003000e27b429a896b01022704009800f0266054423c80ad12fd003e00581d301264f3c8e4815f009d0016004819300c6000c4f689db01223f14264800f138200244f684c90122279400988f50022023400288fd2a4e267c06382e90185004e0058009068614d405a89b105c604e416082f900e1004600483390992279429a88f5133e0ba4aaa832327d6220c4098811018e129c3d0879f141225ac175807326dd003e005808109de10f44db4007801600244f6813f023a0e2c83d802f0116140c00489ed0716005484280a90075000e005800903262704065898b00360c6c00184db000e02944f6800f01ca04fc08e8011195a0362007c00b0156016c19b803f2b5a003400b850501361ba2003c3f9012e05dc1b1825d101a197c5bb80a325c225fa001c00b001205dc0c980cb1316025c4e089db0122000c00c89ed0a6a010405280cd000e0bec47e8323064a1f3412e82ed05c625ac4cf87f10f4219840d582590b9a21b477a40038012002c0c980cb131605dc00d807b012e04fc001801d014a05e44f6813301c2004c00780b304623caa00ec009027e276c0c989c10f9a1f2c1b187b50f421e7c40680c9084e) (ReplayFast.packedGroup 1 0x169895300c6000c004800b0002064c01180ab000a0e9c00694f12a5227044f2899f0b960d0c17495550d6e006c408831b0f3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40785 : (runProg 6 (evenMask 217) (s40785,get4 s40785 0) p40785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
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
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h63 h64 h76 h78 h80 h88 h92 h103 h104 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4185 u14 14) u63 63) u78 78) u127 127)
  have u81 := (R (R (R (R Z4186 u14 14) u63 63) u78 78) u127 127)
  have u33 := (R (R (R (R Z4187 u14 14) u63 63) u78 78) u127 127)
  have u97 := (R (R (R (R Z4188 u14 14) u63 63) u78 78) u127 127)
  have good : Claims4 f s40785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3586,(R (R Z7697 u92 92) u104 104),(R u1 Z3 1)⟩,⟨Z1005,Z5195,Z1005,Z1005⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6190 u92 92),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2675,(R Z7177 u92 92),Z2675,Z2675⟩⟩,⟨⟨(R u76 Z172 76),Z3823,(R (R Z7800 u104 104) u108 108),(R u76 Z172 76)⟩,⟨(R u93 Z1287 93),Z5369,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,(R Z6512 u92 92),Z2157,Z2157⟩,⟨Z2852,(R Z7324 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z380,Z4839,Z380,Z380⟩,⟨(R u93 Z1484 93),Z5604,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R Z6811 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3035,(R (R Z7510 u24 24) u88 88),Z3035,Z3035⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5102 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1751,(R (R Z5760 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u49 Z2528 49),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3310,(R Z7613 u108 108),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R Z7720 u92 92),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),Z5245,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1972 u104 104),Z6284,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2746,(R Z7219 u104 104),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R Z7820 u108 108),(R u65 Z227 65)⟩,⟨Z1353,Z5400,Z1353,Z1353⟩,⟨Z2196,Z6580,Z2196,Z2196⟩,⟨Z2916,(R Z7344 u92 92),Z2916,Z2916⟩⟩,⟨⟨(R Z483 u12 12),Z4872,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1500,Z5636,Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R (R Z6838 u64 64) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3066,(R Z7530 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R Z904 u17 17),(R (R Z5127 u14 14) u78 78),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5809,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2575,Z7007,Z2575,Z2575⟩,⟨Z3335,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z87,Z3692,(R Z7745 u104 104),Z87⟩,⟨Z1138,Z5300,Z1138,Z1138⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6446 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2772,(R (R Z7241 u92 92) u108 108),Z2772,Z2772⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4758 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1383,Z5454,Z1383,Z1383⟩,⟨(R Z2240 u108 108),(R Z6640 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2972,(R (R Z7370 u104 104) u108 108),Z2972,Z2972⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5061 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),Z5677,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R Z6866 u108 108),Z2435,Z2435⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7565 u64 64),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R Z932 u81 81),(R (R (R (R Z5147 u14 14) u63 63) u78 78) u127 127),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1822,Z5992,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z7082,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3427,(R (R Z7658 u24 24) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R Z7772 u104 104),(R u65 Z125 65)⟩,⟨Z1187,Z5346,Z1187,Z1187⟩,⟨Z2083,(R (R Z6478 u24 24) u88 88),Z2083,Z2083⟩,⟨Z2794,(R Z7274 u108 108),Z2794,Z2794⟩⟩,⟨⟨Z340,Z4792,Z340,Z340⟩,⟨Z1418,Z5499,Z1418,Z1418⟩,⟨(R Z2267 u12 12),Z6734,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2992,Z7492,Z2992,Z2992⟩⟩,⟨⟨Z558,(R (R Z5079 u14 14) u78 78),Z558,Z558⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5734,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2496 49),Z6930,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3199,(R (R Z7587 u64 64) u92 92),Z3199,Z3199⟩⟩,⟨⟨Z981,(R (R Z5175 u14 14) u78 78),Z981,Z981⟩,⟨Z1838,(R Z6072 u104 104),Z1838,Z1838⟩,⟨Z2659,(R (R Z7112 u24 24) u88 88),Z2659,Z2659⟩,⟨Z3505,(R (R Z7674 u24 24) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z7703 u92 92),(R u65 Z19 65)⟩,⟨Z1019,Z5201,Z1019,Z1019⟩,⟨Z1937,(R Z6208 u108 108),Z1937,Z1937⟩,⟨Z2679,Z7202,Z2679,Z2679⟩⟩,⟨⟨Z179,Z3830,(R Z7804 u104 104),Z179⟩,⟨(R Z1304 u81 81),Z5376,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2171,Z6534,Z2171,Z2171⟩,⟨Z2868,(R (R (R Z7332 u24 24) u88 88) u92 92),Z2868,Z2868⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4846,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1488 93),Z5610,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),(R (R Z6819 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3047 u127 127),(R (R Z7515 u92 92) u108 108),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5112 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1755,(R (R Z5773 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R (R Z6979 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3314 u127 127),Z7618,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R (R Z7726 u64 64) u92 92),(R u1 Z44 1)⟩,⟨(R Z1091 u81 81),(R (R Z5257 u63 63) u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1976 u104 104),(R Z6360 u92 92),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2750,(R (R (R Z7227 u24 24) u88 88) u92 92),Z2750,Z2750⟩⟩,⟨⟨Z247,Z3875,(R Z7824 u108 108),Z247⟩,⟨(R Z1357 u92 92),Z5405,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2209,(R (R Z6602 u104 104) u108 108),Z2209,Z2209⟩,⟨(R u113 Z2933 113),(R Z7348 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4886,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1505 29),Z5654,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),(R Z6847 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3073 u64 64),Z7536,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z5132 u14 14) u78 78),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u103 Z1797 103),(R (R Z5816 u63 63) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2579 49),(R Z7013 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3352,(R (R Z7643 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7750 u108 108),(R u1 Z91 1)⟩,⟨(R Z1142 u88 88),Z5320,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2043,(R (R Z6454 u24 24) u88 88),Z2043,Z2043⟩,⟨Z2776,(R Z7250 u108 108),Z2776,Z2776⟩⟩,⟨⟨Z302,(R (R Z4763 u14 14) u78 78),Z302,Z302⟩,⟨Z1403,Z5461,Z1403,Z1403⟩,⟨Z2245,Z6656,Z2245,Z2245⟩,⟨Z2978,(R Z7377 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z5066 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1580 93),Z5705,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2457 u16 16),(R Z6882 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7571 u24 24) u88 88) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z941,(R (R Z5153 u14 14) u78 78),Z941,Z941⟩,⟨Z1826,(R Z6002 u108 108),Z1826,Z1826⟩,⟨(R u113 Z2617 113),Z7086,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3462,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R Z7776 u108 108),(R u65 Z129 65)⟩,⟨Z1193,(R (R Z5351 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u109 Z2116 109),(R (R Z6486 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2816 103),Z7307,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4806,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1426,Z5522,Z1426,Z1426⟩,⟨(R u45 Z2299 45),Z6742,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2996,Z7498,Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5086 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5740,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2507 113),Z6949,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3206,Z7594,Z3206,Z3206⟩⟩,⟨⟨(R Z985 u81 81),(R (R Z5180 u14 14) u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1854,Z6092,Z1854,Z1854⟩,⟨Z2663,(R (R Z7120 u92 92) u104 104),Z2663,Z2663⟩,⟨Z3528,(R (R Z7678 u24 24) u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R (R Z7709 u92 92) u104 104),(R u65 Z25 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5211,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1948,Z6228,Z1948,Z1948⟩,⟨(R u113 Z2708 113),Z7206,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3847,(R Z7809 u104 104),(R u76 Z185 76)⟩,⟨Z1323,(R (R Z5381 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2182,(R Z6544 u108 108),Z2182,Z2182⟩,⟨(R Z2888 u88 88),(R (R (R Z7336 u24 24) u88 88) u108 108),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4856,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1492 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),(R (R Z6823 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3051 u127 127),(R Z7520 u92 92),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5117 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1759 u97 97),(R (R Z5778 u63 63) u127 127),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2552 113),(R Z6987 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3318,(R Z7622 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R Z7734 u108 108),(R u65 Z64 65)⟩,⟨(R Z1116 u24 24),Z5274,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2020 103),Z6396,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2759,(R (R (R Z7231 u24 24) u88 88) u108 108),Z2759,Z2759⟩⟩,⟨⟨Z283,Z3879,(R (R Z7832 u64 64) u108 108),Z283⟩,⟨Z1363,Z5415,Z1363,Z1363⟩,⟨Z2231,(R Z6612 u104 104),Z2231,Z2231⟩,⟨Z2946,(R Z7355 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z510 u78 78),Z4892,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1528 93),Z5659,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z6853,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3078 u64 64),(R Z7549 u108 108),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z923,(R (R (R (R Z5137 u14 14) u63 63) u78 78) u127 127),Z923,Z923⟩,⟨(R u103 Z1808 103),Z5848,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2589 49),(R Z7020 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3359,(R (R Z7647 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3725,Z7754,(R u1 Z101 1)⟩,⟨Z1146,Z5333,Z1146,Z1146⟩,⟨Z2047,(R (R (R Z6462 u24 24) u88 88) u104 104),Z2047,Z2047⟩,⟨Z2780,(R (R Z7265 u104 104) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z317,(R (R (R (R Z4767 u14 14) u63 63) u78 78) u127 127),Z317,Z317⟩,⟨(R Z1407 u92 92),Z5477,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2253,Z6704,Z2253,Z2253⟩,⟨Z2984,(R Z7381 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z5071 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1591 93),Z5713,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6907,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3158,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z962 u17 17),(R (R Z5158 u14 14) u78 78),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1830,Z6012,Z1830,Z1830⟩,⟨Z2646,Z7093,Z2646,Z2646⟩,⟨Z3488,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z147,Z3793,Z7783,Z147⟩,⟨(R Z1198 u88 88),Z5356,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2133 u97 97),(R Z6494 u92 92),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u103 Z2823 103),Z7311,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z353,Z4826,Z353,Z353⟩,⟨(R Z1437 u12 12),Z5545,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2305 45),(R (R Z6794 u24 24) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3009,(R (R Z7502 u24 24) u88 88),Z3009,Z3009⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5091 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1727,(R (R Z5749 u63 63) u127 127),Z1727,Z1727⟩,⟨(R u113 Z2515 113),Z6957,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3301,(R Z7604 u64 64),Z3301,Z3301⟩⟩,⟨⟨Z991,(R (R Z5184 u14 14) u78 78),Z991,Z991⟩,⟨(R Z1867 u104 104),(R (R Z6122 u24 24) u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2667,(R Z7146 u104 104),Z2667,Z2667⟩,⟨Z3540,(R Z7688 u92 92),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3620,(R (R Z7715 u92 92) u108 108),(R u1 Z36 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5234 u63 63) u127 127),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1967,(R Z6250 u92 92),Z1967,Z1967⟩,⟨(R u113 Z2720 113),Z7213,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3857,(R (R Z7816 u64 64) u104 104),(R u1 Z195 1)⟩,⟨Z1342,Z5388,Z1342,Z1342⟩,⟨(R Z2186 u108 108),(R Z6572 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7340 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4862,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),Z5623,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3056,Z7525,Z3056,Z3056⟩⟩,⟨⟨Z883,(R (R Z5123 u14 14) u78 78),Z883,Z883⟩,⟨(R Z1763 u97 97),Z5799,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2556 113),Z6995,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3324,(R (R (R (R Z7635 u24 24) u88 88) u92 92) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3679,(R Z7740 u64 64),(R u65 Z68 65)⟩,⟨(R Z1121 u24 24),Z5292,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6406 u92 92),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2768,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z292,(R (R Z4753 u14 14) u78 78),(R Z7847 u64 64),Z292⟩,⟨Z1370,Z5436,Z1370,Z1370⟩,⟨(R Z2236 u108 108),(R (R Z6628 u64 64) u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2965,(R Z7363 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z531,(R (R Z4902 u63 63) u127 127),Z531,Z531⟩,⟨(R u93 Z1535 93),Z5668,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6860 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3089,Z7554,Z3089,Z3089⟩⟩,⟨⟨Z928,(R (R Z5142 u14 14) u78 78),Z928,Z928⟩,⟨Z1818,(R (R Z5861 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z7039,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3413,(R (R (R Z7653 u24 24) u88 88) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3732,(R Z7767 u64 64),(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),Z5340,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2051 u39 39),(R (R Z6470 u24 24) u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2784,(R Z7270 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z332,Z4787,Z332,Z332⟩,⟨(R Z1411 u92 92),Z5490,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2263,Z6722,Z2263,Z2263⟩,⟨Z2988,Z7395,Z2988,Z2988⟩⟩,⟨⟨Z551,(R (R Z5075 u14 14) u78 78),Z551,Z551⟩,⟨(R (R Z1627 u16 16) u24 24),Z5718,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2490 49),(R (R Z6920 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3195,(R (R Z7581 u92 92) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z970,(R (R Z5163 u14 14) u78 78),Z970,Z970⟩,⟨Z1834,Z6036,Z1834,Z1834⟩,⟨Z2651,Z7101,Z2651,Z2651⟩,⟨Z3495,(R (R (R Z7670 u24 24) u88 88) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3799,(R Z7795 u64 64),Z164⟩,⟨(R u29 Z1255 29),(R (R Z5362 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,(R (R Z6502 u92 92) u104 104),Z2150,Z2150⟩,⟨Z2840,Z7317,Z2840,Z2840⟩⟩,⟨⟨Z366,Z4835,Z366,Z366⟩,⟨(R u29 Z1469 29),Z5593,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),(R Z6805 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3028,(R (R Z7506 u24 24) u88 88),Z3028,Z3028⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5098 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1736 u33 33),Z5755,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2524 49),(R Z6963 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3305,(R Z7609 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z998,(R (R (R (R Z5189 u14 14) u63 63) u78 78) u127 127),Z998,Z998⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6180,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2671,(R Z7155 u108 108),Z2671,Z2671⟩,⟨Z3581,(R Z7693 u92 92),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3587,(R (R Z7698 u92 92) u108 108),(R u1 Z5 1)⟩,⟨Z1009,Z5196,Z1009,Z1009⟩,⟨(R u109 Z1917 109),(R Z6192 u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2676,Z7178,Z2676,Z2676⟩⟩,⟨⟨(R u76 Z175 76),Z3824,(R (R Z7801 u104 104) u108 108),(R u76 Z175 76)⟩,⟨(R u93 Z1292 93),(R (R Z5372 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,(R Z6516 u92 92),Z2158,Z2158⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7325 u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z381 80),Z4842,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1485 93),Z5605,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6815,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3041,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5105 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1752,Z5768,Z1752,Z1752⟩,⟨(R u49 Z2529 49),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3311 u127 127),(R Z7615 u108 108),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R Z7721 u92 92),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),Z5247,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1973 u104 104),(R Z6290 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2747,(R Z7220 u108 108),Z2747,Z2747⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R Z7821 u108 108),(R u65 Z232 65)⟩,⟨(R Z1354 u92 92),Z5401,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2197,Z6584,Z2197,Z2197⟩,⟨(R u113 Z2921 113),(R (R Z7345 u92 92) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4873,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1501 29),(R (R Z5637 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),(R Z6840 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3067,(R Z7532 u108 108),Z3067,Z3067⟩⟩,⟨⟨(R Z905 u17 17),(R (R Z5128 u14 14) u78 78),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R Z1789 u33 33),Z5811,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2576 49),(R (R Z7009 u104 104) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3339,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3694,(R (R Z7747 u64 64) u104 104),Z88⟩,⟨Z1139,(R (R Z5302 u63 63) u127 127),Z1139,Z1139⟩,⟨(R u103 Z2029 103),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2773,(R Z7242 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4759 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1400,Z5455,Z1400,Z1400⟩,⟨Z2241,(R Z6644 u108 108),Z2241,Z2241⟩,⟨Z2973,(R Z7371 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z5062 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1556 29),Z5690,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2440,(R (R Z6868 u64 64) u108 108),Z2440,Z2440⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R (R Z7567 u24 24) u88 88) u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5148 u14 14) u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1823,Z5996,Z1823,Z1823⟩,⟨(R u113 Z2614 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3428,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R Z7773 u104 104),(R u65 Z126 65)⟩,⟨Z1190,Z5347,Z1190,Z1190⟩,⟨(R u45 Z2084 45),(R (R Z6480 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z7275 u108 108),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R u103 Z341 103),Z4796,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1420,Z5506,Z1420,Z1420⟩,⟨(R Z2268 u12 12),Z6735,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2993,(R Z7494 u108 108),Z2993,Z2993⟩⟩,⟨⟨Z564,(R (R Z5081 u14 14) u78 78),Z564,Z564⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5735,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2499 49),Z6946,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3201,(R Z7589 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z982,(R (R Z5176 u14 14) u78 78),Z982,Z982⟩,⟨Z1844,(R Z6074 u108 108),Z1844,Z1844⟩,⟨Z2660,(R (R Z7113 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3506,(R (R Z7675 u24 24) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R (R Z7705 u92 92) u104 104) u108 108),(R u65 Z20 65)⟩,⟨Z1025,Z5205,Z1025,Z1025⟩,⟨Z1940,Z6212,Z1940,Z1940⟩,⟨Z2680,(R (R Z7203 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u76 Z181 76),Z3832,(R Z7805 u104 104),(R u76 Z181 76)⟩,⟨Z1307,Z5378,Z1307,Z1307⟩,⟨Z2172,Z6536,Z2172,Z2172⟩,⟨Z2871,(R (R Z7333 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z406,Z4847,Z406,Z406⟩,⟨(R u93 Z1489 93),Z5611,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R (R Z6820 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3048 u127 127),(R Z7516 u92 92),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R (R (R Z5114 u14 14) u63 63) u78 78) u127 127),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1756,Z5775,Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3315 u127 127),Z7619,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R Z7730 u92 92),(R u1 Z45 1)⟩,⟨Z1095,Z5261,Z1095,Z1095⟩,⟨(R u103 Z2015 103),Z6366,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2754,(R (R Z7228 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z263,Z3876,(R (R Z7826 u64 64) u108 108),Z263⟩,⟨Z1358,Z5408,Z1358,Z1358⟩,⟨Z2212,(R (R Z6604 u104 104) u108 108),Z2212,Z2212⟩,⟨(R u113 Z2934 113),(R Z7350 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4887,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1507 29),Z5656,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),(R Z6848 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3074 u64 64),(R Z7538 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z920,(R (R Z5134 u14 14) u78 78),Z920,Z920⟩,⟨(R u103 Z1798 103),Z5841,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2586 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3353,(R (R (R Z7644 u24 24) u88 88) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R Z7751 u108 108),(R u1 Z92 1)⟩,⟨(R Z1143 u88 88),Z5321,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2044,(R (R Z6456 u24 24) u88 88),Z2044,Z2044⟩,⟨Z2777,(R Z7258 u108 108),Z2777,Z2777⟩⟩,⟨⟨Z305,(R (R Z4764 u14 14) u78 78),Z305,Z305⟩,⟨Z1404,Z5464,Z1404,Z1404⟩,⟨Z2247,Z6660,Z2247,Z2247⟩,⟨Z2979,(R Z7378 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z5067 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1581 93),Z5708,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6887,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7572 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z957 u17 17),(R (R Z5154 u14 14) u78 78),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1827,(R Z6004 u108 108),Z1827,Z1827⟩,⟨Z2628,(R Z7088 u108 108),Z2628,Z2628⟩,⟨Z3463,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R Z7778 u108 108),(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),Z5352,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z6488 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,(R (R Z7308 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u103 Z345 103),Z4807,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1428,Z5526,Z1428,Z1428⟩,⟨(R u45 Z2300 45),(R Z6756 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2997,Z7499,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R (R Z5087 u14 14) u63 63) u78 78) u127 127),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1712,Z5741,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6950,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3207,(R Z7596 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z5181 u14 14) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1860,Z6113,Z1860,Z1860⟩,⟨Z2664,(R (R Z7121 u92 92) u108 108),Z2664,Z2664⟩,⟨Z3531,(R (R Z7680 u24 24) u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R (R Z7710 u92 92) u104 104),(R u65 Z28 65)⟩,⟨(R Z1038 u88 88),Z5212,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1950,Z6240,Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R Z7208 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3848,(R (R Z7811 u64 64) u104 104),(R u76 Z187 76)⟩,⟨Z1327,Z5383,Z1327,Z1327⟩,⟨(R Z2183 u108 108),Z6546,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7337 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4858 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),Z5618,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,(R (R Z6824 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3052,(R (R Z7521 u64 64) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5118 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1760 u97 97),(R (R Z5787 u63 63) u127 127),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2553 113),(R (R Z6991 u64 64) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3319,(R Z7631 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,Z7735,(R u65 Z65 65)⟩,⟨(R Z1117 u24 24),(R (R Z5276 u63 63) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2021 103),(R Z6398 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2762,(R (R Z7232 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z285,Z3881,Z7840,Z285⟩,⟨Z1366,(R (R Z5416 u63 63) u127 127),Z1366,Z1366⟩,⟨Z2232,(R Z6620 u104 104),Z2232,Z2232⟩,⟨Z2958,Z7360,Z2958,Z2958⟩⟩,⟨⟨Z512,Z4895,Z512,Z512⟩,⟨(R u93 Z1530 93),Z5660,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),(R Z6855 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3079,(R Z7550 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z924,(R (R Z5138 u14 14) u78 78),Z924,Z924⟩,⟨(R u103 Z1809 103),(R (R Z5849 u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2590 49),(R (R Z7021 u64 64) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3385,(R (R Z7649 u24 24) u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,Z7756,(R u1 Z102 1)⟩,⟨(R Z1147 u88 88),Z5337,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2048,(R (R (R Z6464 u24 24) u88 88) u104 104),Z2048,Z2048⟩,⟨Z2781,(R Z7266 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z323 u39 39),Z4774,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1408 u92 92),Z5478,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2254,(R Z6706 u64 64),Z2254,Z2254⟩,⟨Z2985,(R (R Z7382 u64 64) u108 108),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z547 76),(R (R (R (R Z5072 u14 14) u63 63) u78 78) u127 127),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1593 93),Z5714,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2471 80),(R Z6909 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3179 u64 64),(R Z7578 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z967,(R (R Z5159 u14 14) u78 78),Z967,Z967⟩,⟨Z1831,Z6020,Z1831,Z1831⟩,⟨Z2647,(R (R Z7095 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3489,(R (R (R Z7667 u24 24) u88 88) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z148,Z3794,Z7784,Z148⟩,⟨(R Z1199 u88 88),Z5358,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,(R Z6496 u92 92),Z2136,Z2136⟩,⟨(R u103 Z2829 103),(R Z7313 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z354,Z4827,Z354,Z354⟩,⟨(R Z1438 u12 12),Z5589,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2312 45),Z6796,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3022 u63 63),(R (R Z7503 u24 24) u88 88),(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5092 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1733 u33 33),Z5750,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6958 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3302,(R (R Z7605 u104 104) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z992,(R (R (R (R Z5186 u14 14) u63 63) u78 78) u127 127),Z992,Z992⟩,⟨(R Z1868 u108 108),(R (R Z6124 u24 24) u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2668,(R Z7152 u108 108),Z2668,Z2668⟩,⟨Z3555,(R (R Z7689 u92 92) u104 104),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3632,(R (R Z7716 u92 92) u108 108),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z5238,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1968,(R Z6252 u92 92),Z1968,Z1968⟩,⟨(R u113 Z2726 113),(R (R Z7215 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3860,(R (R Z7817 u64 64) u104 104),(R u1 Z201 1)⟩,⟨Z1343,(R (R Z5389 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2187,(R Z6574 u108 108),Z2187,Z2187⟩,⟨Z2893,(R (R Z7341 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z455,Z4864,Z455,Z455⟩,⟨(R u93 Z1497 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R Z6829 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3060,Z7527,Z3060,Z3060⟩⟩,⟨⟨Z894,(R (R Z5124 u14 14) u78 78),Z894,Z894⟩,⟨Z1765,Z5800,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R Z7001 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3326,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R (R Z7741 u104 104) u108 108),(R u65 Z69 65)⟩,⟨Z1127,Z5295,Z1127,Z1127⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6418 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2769,(R Z7238 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4755 u14 14) u78 78),(R Z7851 u64 64),(R Z294 u78 78)⟩,⟨Z1374,(R (R Z5442 u63 63) u127 127),Z1374,Z1374⟩,⟨(R Z2237 u108 108),(R Z6630 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2967,Z7364,Z2967,Z2967⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4903 u63 63) u127 127),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1552 u78 78),Z5669,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6861 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3099 u108 108),Z7555,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z929,(R (R Z5144 u14 14) u78 78),Z929,Z929⟩,⟨Z1819,Z5976,Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R (R Z7041 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3417,(R (R Z7654 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R (R Z7769 u104 104) u108 108),(R u65 Z116 65)⟩,⟨(R Z1170 u24 24),Z5341,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2052 u39 39),(R (R Z6472 u24 24) u88 88),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2785,(R (R Z7271 u64 64) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u103 Z333 103),Z4788,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1414,Z5491,Z1414,Z1414⟩,⟨(R Z2264 u12 12),(R Z6723 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2989,(R (R Z7489 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z554,(R (R Z5076 u14 14) u78 78),Z554,Z554⟩,⟨(R (R Z1628 u24 24) u64 64),Z5721,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2491 49),Z6923,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3196,(R Z7582 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z971,(R (R (R (R Z5164 u14 14) u63 63) u78 78) u127 127),Z971,Z971⟩,⟨Z1835,(R (R Z6054 u24 24) u88 88),Z1835,Z1835⟩,⟨Z2652,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2652,Z2652⟩,⟨Z3496,(R (R (R Z7671 u24 24) u88 88) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3800,(R (R Z7797 u104 104) u108 108),(R Z165 u12 12)⟩,⟨(R Z1278 u17 17),Z5366,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2151,(R (R Z6504 u92 92) u104 104),Z2151,Z2151⟩,⟨Z2841,Z7318,Z2841,Z2841⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4836,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),Z5596,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),(R (R Z6806 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3029,(R (R Z7507 u24 24) u88 88),Z3029,Z3029⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5099 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1737 u33 33),Z5757,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2525 49),(R Z6970 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3306,(R Z7610 u104 104),Z3306,Z3306⟩⟩,⟨⟨Z999,(R (R Z5190 u14 14) u78 78),Z999,Z999⟩,⟨(R u109 Z1905 109),Z6184,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2672,Z7174,Z2672,Z2672⟩,⟨Z3582,(R Z7694 u92 92),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R Z7699 u92 92),(R u1 Z9 1)⟩,⟨(R Z1015 u24 24),Z5197,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1924,Z6196,Z1924,Z1924⟩,⟨Z2677,(R Z7180 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u76 Z176 76),Z3825,(R (R (R Z7802 u64 64) u104 104) u108 108),(R u76 Z176 76)⟩,⟨(R u93 Z1293 93),Z5373,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,(R Z6524 u92 92),Z2159,Z2159⟩,⟨(R (R Z2866 u24 24) u64 64),Z7326,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z384 80),Z4843,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1486 93),Z5606,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),(R Z6817 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3045,(R Z7512 u92 92),Z3045,Z3045⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5106 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1753,Z5770,Z1753,Z1753⟩,⟨(R u49 Z2530 49),(R (R Z6976 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3312 u127 127),(R Z7616 u108 108),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R (R Z7722 u64 64) u92 92),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),Z5252,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1974 u104 104),(R (R Z6354 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2748,Z7221,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R (R Z7822 u64 64) u108 108),(R u65 Z233 65)⟩,⟨(R Z1355 u92 92),(R (R Z5402 u63 63) u127 127),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2198,Z6592,Z2198,Z2198⟩,⟨(R u113 Z2927 113),(R (R Z7346 u92 92) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4875 u63 63) u127 127),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1502 29),Z5643,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),(R Z6841 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3068,Z7533,Z3068,Z3068⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z5129 u14 14) u78 78),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z5813 u63 63) u127 127),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2577 49),(R Z7010 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3341,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3696,(R Z7748 u108 108),(R u1 Z89 1)⟩,⟨Z1140,Z5310,Z1140,Z1140⟩,⟨Z2041,(R (R (R Z6451 u24 24) u88 88) u92 92),Z2041,Z2041⟩,⟨Z2774,(R Z7245 u92 92),Z2774,Z2774⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4761 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1401,Z5458,Z1401,Z1401⟩,⟨Z2243,(R Z6648 u108 108),Z2243,Z2243⟩,⟨Z2975,(R Z7375 u104 104),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z5063 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1565 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2446,Z6871,Z2446,Z2446⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R Z7568 u24 24) u88 88),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z5150 u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1824,(R Z5998 u104 104),Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R Z7084 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3430,(R (R (R (R Z7660 u24 24) u88 88) u104 104) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R Z7774 u104 104),(R u65 Z127 65)⟩,⟨Z1191,Z5349,Z1191,Z1191⟩,⟨(R u109 Z2110 109),(R (R Z6482 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2810 u39 39),(R (R Z7277 u64 64) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z342 103),Z4797,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1422,(R (R Z5507 u63 63) u127 127),Z1422,Z1422⟩,⟨(R u45 Z2297 45),(R (R Z6736 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2994,Z7495,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5084 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u80 Z1642 80),Z5736,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z6947 u24 24) u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3202,(R Z7590 u108 108),Z3202,Z3202⟩⟩,⟨⟨(R Z983 u81 81),(R (R (R (R Z5177 u14 14) u63 63) u78 78) u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1847,(R Z6076 u108 108),Z1847,Z1847⟩,⟨Z2661,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2661,Z2661⟩,⟨Z3512,(R (R Z7676 u24 24) u88 88),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R (R Z7706 u92 92) u104 104),(R u65 Z21 65)⟩,⟨Z1031,Z5206,Z1031,Z1031⟩,⟨Z1943,Z6216,Z1943,Z1943⟩,⟨Z2681,(R Z7204 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u76 Z182 76),Z3833,(R Z7806 u104 104),(R u76 Z182 76)⟩,⟨Z1321,Z5379,Z1321,Z1321⟩,⟨Z2179,(R Z6540 u104 104),Z2179,Z2179⟩,⟨Z2877,(R (R Z7334 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z408 1),Z4850,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),Z5613,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3049,(R Z7517 u92 92),Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5115 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1757,Z5776,Z1757,Z1757⟩,⟨(R u113 Z2550 113),(R Z6982 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3316,Z7620,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R (R Z7731 u64 64) u92 92),(R u65 Z62 65)⟩,⟨Z1102,Z5262,Z1102,Z1102⟩,⟨(R u103 Z2016 103),Z6368,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2755,(R (R Z7229 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z276,Z3877,(R Z7830 u108 108),Z276⟩,⟨(R Z1359 u92 92),Z5413,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2229,(R Z6606 u104 104),Z2229,Z2229⟩,⟨(R u113 Z2939 113),(R Z7351 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4888 u63 63) u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1509 29),Z5657,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2381 u78 78),(R Z6849 u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3075 u64 64),(R Z7546 u108 108),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z921,(R (R Z5135 u14 14) u78 78),Z921,Z921⟩,⟨Z1799,(R (R Z5842 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u49 Z2587 49),(R Z7016 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3355,(R (R (R Z7645 u24 24) u88 88) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,(R Z7752 u108 108),(R u1 Z99 1)⟩,⟨(R Z1144 u88 88),Z5327,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2045,(R (R Z6458 u24 24) u88 88),Z2045,Z2045⟩,⟨Z2778,Z7259,Z2778,Z2778⟩⟩,⟨⟨Z308,(R (R Z4765 u14 14) u78 78),Z308,Z308⟩,⟨Z1405,Z5470,Z1405,Z1405⟩,⟨Z2248,Z6664,Z2248,Z2248⟩,⟨Z2982,(R Z7379 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z5069 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1582 93),Z5710,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6889 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7575 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z959 u17 17),(R (R Z5155 u14 14) u78 78),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1828,Z6006,Z1828,Z1828⟩,⟨Z2639,Z7089,Z2639,Z2639⟩,⟨Z3464,(R (R (R Z7664 u24 24) u88 88) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3765,(R Z7779 u108 108),Z139⟩,⟨(R Z1196 u88 88),Z5353,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2819 103),(R Z7309 u92 92),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z346 103),Z4810,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1431,(R (R Z5531 u63 63) u127 127),Z1431,Z1431⟩,⟨(R u45 Z2303 45),(R Z6771 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2998,(R Z7500 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5089 u14 14) u78 78),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1723,Z5743,Z1723,Z1723⟩,⟨(R u113 Z2511 113),(R Z6952 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3208,(R Z7598 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z988 u81 81),(R (R (R (R Z5182 u14 14) u63 63) u78 78) u127 127),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6115,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2665,(R Z7130 u108 108),Z2665,Z2665⟩,⟨Z3534,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3618,(R (R (R Z7711 u64 64) u92 92) u104 104),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1039 u92 92),Z5219,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1956,(R (R Z6246 u24 24) u88 88),Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z7209,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z190,Z3854,(R (R Z7814 u64 64) u104 104),Z190⟩,⟨Z1329,Z5386,Z1329,Z1329⟩,⟨(R Z2184 u108 108),Z6548,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7338 u24 24) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4859,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1494 93),Z5621,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R (R Z6825 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3054,Z7522,Z3054,Z3054⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z5120 u14 14) u78 78),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1761 u97 97),(R (R Z5788 u63 63) u127 127),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2554 113),(R Z6993 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3320,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,Z7738,(R u65 Z66 65)⟩,⟨(R Z1118 u24 24),Z5282,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2022 103),(R (R Z6402 u24 24) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2763,(R (R Z7233 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z286,(R (R Z4751 u14 14) u78 78),(R Z7841 u64 64),Z286⟩,⟨Z1368,(R (R Z5417 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2233,(R Z6624 u104 104),Z2233,Z2233⟩,⟨Z2959,(R Z7361 u64 64),Z2959,Z2959⟩⟩,⟨⟨Z525,Z4896,Z525,Z525⟩,⟨(R u93 Z1531 93),Z5661,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),(R (R Z6856 u104 104) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3080,(R (R Z7551 u64 64) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z926,(R (R Z5139 u14 14) u78 78),Z926,Z926⟩,⟨(R u103 Z1810 103),(R (R Z5851 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2591 49),(R Z7026 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3395,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R Z7758 u64 64),(R u1 Z103 1)⟩,⟨Z1148,Z5338,Z1148,Z1148⟩,⟨Z2049,(R (R (R Z6466 u24 24) u88 88) u108 108),Z2049,Z2049⟩,⟨Z2782,(R Z7267 u104 104),Z2782,Z2782⟩⟩,⟨⟨Z329,Z4775,Z329,Z329⟩,⟨(R Z1409 u92 92),Z5479,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2256,(R (R Z6719 u24 24) u88 88),Z2256,Z2256⟩,⟨Z2986,Z7385,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z5073 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1604 u127 127),Z5715,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u80 Z2477 80),(R Z6910 u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3181 u64 64),(R Z7579 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z968,(R (R Z5161 u14 14) u78 78),Z968,Z968⟩,⟨Z1832,Z6024,Z1832,Z1832⟩,⟨Z2648,(R Z7099 u104 104),Z2648,Z2648⟩,⟨Z3491,(R (R (R Z7668 u24 24) u88 88) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z160,Z3795,Z7785,Z160⟩,⟨Z1200,Z5359,Z1200,Z1200⟩,⟨Z2140,(R Z6498 u92 92),Z2140,Z2140⟩,⟨(R u103 Z2832 103),Z7314,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z357,Z4829,Z357,Z357⟩,⟨(R Z1439 u12 12),Z5591,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2313 109),(R Z6799 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3023,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3023,Z3023⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5093 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1734 u33 33),(R (R Z5752 u63 63) u127 127),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2522,(R (R Z6959 u24 24) u88 88),Z2522,Z2522⟩,⟨Z3303,(R Z7606 u104 104),Z3303,Z3303⟩⟩,⟨⟨Z993,(R (R Z5187 u14 14) u78 78),Z993,Z993⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6126 u92 92),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2669,(R Z7153 u108 108),Z2669,Z2669⟩,⟨Z3564,(R (R Z7690 u92 92) u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3633,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z5240,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,Z6256,Z1969,Z1969⟩,⟨Z2731,Z7217,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R Z7818 u108 108),(R u65 Z221 65)⟩,⟨Z1350,Z5397,Z1350,Z1350⟩,⟨(R Z2188 u108 108),(R Z6576 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u49 Z2895 49),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4865,Z459,Z459⟩,⟨(R u93 Z1498 93),Z5634,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),(R (R Z6831 u92 92) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3061,Z7528,Z3061,Z3061⟩⟩,⟨⟨Z897,(R (R Z5125 u14 14) u78 78),Z897,Z897⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z5801 u63 63) u127 127),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2558 113),(R Z7002 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3328,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R Z7742 u104 104),(R u65 Z70 65)⟩,⟨Z1128,Z5296,Z1128,Z1128⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6420 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2770,(R Z7239 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4756 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1380,Z5443,Z1380,Z1380⟩,⟨(R Z2238 u108 108),(R Z6632 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2969,Z7365,Z2969,Z2969⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z5057 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1553,(R (R Z5671 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3100 u92 92),(R Z7556 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z5145 u14 14) u78 78),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1820,(R (R Z5982 u24 24) u88 88),Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R Z7046 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3422,(R (R Z7655 u24 24) u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R Z7770 u104 104),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),Z5342,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2053 u39 39),(R (R Z6474 u24 24) u88 88),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2786,(R Z7272 u108 108),Z2786,Z2786⟩⟩,⟨⟨(R u103 Z335 103),Z4789,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1415,Z5492,Z1415,Z1415⟩,⟨(R Z2265 u12 12),(R Z6724 u108 108),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2990,(R Z7490 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z555,(R (R Z5077 u14 14) u78 78),Z555,Z555⟩,⟨(R (R Z1629 u16 16) u64 64),Z5722,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),(R Z6924 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3197,(R Z7583 u92 92),Z3197,Z3197⟩⟩,⟨⟨Z979,(R (R Z5172 u14 14) u78 78),Z979,Z979⟩,⟨Z1836,(R (R Z6056 u24 24) u88 88),Z1836,Z1836⟩,⟨Z2653,(R (R (R Z7110 u24 24) u88 88) u104 104),Z2653,Z2653⟩,⟨Z3498,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3813,(R (R Z7798 u104 104) u108 108),(R Z166 u12 12)⟩,⟨(R u93 Z1281 93),Z5367,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,(R (R Z6506 u92 92) u108 108),Z2152,Z2152⟩,⟨Z2843,(R (R Z7320 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4837 u63 63) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),Z5601,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z6808,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3033,(R (R Z7508 u24 24) u88 88),Z3033,Z3033⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5100 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1749,Z5758,Z1749,Z1749⟩,⟨(R u49 Z2526 49),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3307,(R (R Z7611 u64 64) u104 104),Z3307,Z3307⟩⟩,⟨⟨Z1003,(R (R (R (R Z5191 u14 14) u63 63) u78 78) u127 127),Z1003,Z1003⟩,⟨(R u109 Z1906 109),(R (R Z6186 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2673,Z7175,Z2673,Z2673⟩,⟨Z3583,(R Z7695 u92 92),Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3591,(R Z7702 u92 92),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1018,Z5198,Z1018,Z1018⟩,⟨Z1936,Z6200,Z1936,Z1936⟩,⟨Z2678,Z7185,Z2678,Z2678⟩⟩,⟨⟨(R u76 Z178 76),Z3829,(R Z7803 u104 104),(R u76 Z178 76)⟩,⟨(R u93 Z1299 93),Z5375,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,(R Z6528 u92 92),Z2170,Z2170⟩,⟨Z2867,Z7327,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z390 80),Z4845,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1487 93),Z5608,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3046 u127 127),(R Z7513 u92 92),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z776,(R (R Z5111 u14 14) u78 78),Z776,Z776⟩,⟨Z1754,Z5772,Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R (R Z6978 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3313 u127 127),(R (R Z7617 u64 64) u108 108),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R Z7724 u92 92),(R u1 Z43 1)⟩,⟨(R u93 Z1088 93),Z5255,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1975,(R (R Z6356 u24 24) u88 88),Z1975,Z1975⟩,⟨Z2749,Z7224,Z2749,Z2749⟩⟩,⟨⟨Z244,Z3874,(R Z7823 u108 108),Z244⟩,⟨(R Z1356 u92 92),Z5404,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2199,Z6596,Z2199,Z2199⟩,⟨(R u113 Z2928 113),(R Z7347 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,Z4883,Z495,Z495⟩,⟨(R u29 Z1504 29),Z5650,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z6842,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3072,Z7534,Z3072,Z3072⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z5131 u14 14) u78 78),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u103 Z1796 103),(R (R Z5815 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2578 49),(R Z7011 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3351,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R Z7749 u108 108),(R u1 Z90 1)⟩,⟨Z1141,Z5317,Z1141,Z1141⟩,⟨Z2042,(R (R (R Z6452 u24 24) u88 88) u92 92),Z2042,Z2042⟩,⟨Z2775,(R Z7249 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z300,(R (R Z4762 u14 14) u78 78),Z300,Z300⟩,⟨Z1402,Z5460,Z1402,Z1402⟩,⟨Z2244,(R (R Z6650 u64 64) u108 108),Z2244,Z2244⟩,⟨Z2976,(R (R Z7376 u64 64) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z5064 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1567 29),Z5702,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2456 u64 64),(R Z6873 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7570 u24 24) u88 88) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z936,(R (R Z5151 u14 14) u78 78),Z936,Z936⟩,⟨Z1825,(R Z6000 u104 104),Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z7085,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3460,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R (R Z7775 u64 64) u104 104),(R u65 Z128 65)⟩,⟨Z1192,Z5350,Z1192,Z1192⟩,⟨(R u109 Z2115 109),(R (R Z6484 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2813 u39 39) u63 63),Z7280,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z343,(R (R Z4798 u63 63) u127 127),Z343,Z343⟩,⟨Z1424,Z5521,Z1424,Z1424⟩,⟨(R u45 Z2298 45),(R Z6740 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2995,Z7496,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5085 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u80 Z1648 80),Z5739,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2506 113),(R Z6948 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3205,Z7591,Z3205,Z3205⟩⟩,⟨⟨(R Z984 u81 81),(R (R Z5179 u14 14) u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1848,Z6080,Z1848,Z1848⟩,⟨Z2662,(R Z7118 u92 92),Z2662,Z2662⟩,⟨Z3527,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R (R Z7707 u92 92) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5207 u63 63) u127 127),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1947,Z6224,Z1947,Z1947⟩,⟨(R u49 Z2682 49),Z7205,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3843,(R (R Z7807 u64 64) u104 104),(R u76 Z184 76)⟩,⟨Z1322,Z5380,Z1322,Z1322⟩,⟨Z2180,(R Z6542 u108 108),Z2180,Z2180⟩,⟨(R Z2887 u104 104),(R (R (R Z7335 u24 24) u88 88) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u1 Z420 1),Z4852,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1491 93),Z5615,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3050 u127 127),(R Z7519 u92 92),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5116 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨(R u113 Z2551 113),(R (R Z6984 u92 92) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3317,Z7621,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R Z7733 u104 104),(R u65 Z63 65)⟩,⟨Z1114,Z5265,Z1114,Z1114⟩,⟨(R u103 Z2019 103),Z6392,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2757,(R (R (R Z7230 u24 24) u88 88) u104 104),Z2757,Z2757⟩⟩,⟨⟨Z277,Z3878,(R (R Z7831 u64 64) u108 108),Z277⟩,⟨Z1360,(R (R Z5414 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2230,(R Z6608 u104 104),Z2230,Z2230⟩,⟨Z2942,Z7353,Z2942,Z2942⟩⟩,⟨⟨Z505,Z4891,Z505,Z505⟩,⟨(R u93 Z1527 93),Z5658,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,Z6850,Z2382,Z2382⟩,⟨(R Z3077 u64 64),(R Z7548 u108 108),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z922,(R (R Z5136 u14 14) u78 78),Z922,Z922⟩,⟨Z1800,Z5847,Z1800,Z1800⟩,⟨(R u49 Z2588 49),(R Z7017 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3357,(R (R Z7646 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R (R Z7753 u64 64) u108 108),(R u1 Z100 1)⟩,⟨(R Z1145 u88 88),Z5330,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2046,(R (R Z6460 u24 24) u88 88),Z2046,Z2046⟩,⟨Z2779,Z7262,Z2779,Z2779⟩⟩,⟨⟨Z314,(R (R Z4766 u14 14) u78 78),Z314,Z314⟩,⟨Z1406,(R (R Z5472 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2250,Z6680,Z2250,Z2250⟩,⟨Z2983,(R Z7380 u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z5070 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1590 93),Z5711,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6903,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7576 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z960 u17 17),(R (R (R (R Z5156 u14 14) u63 63) u78 78) u127 127),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1829,Z6008,Z1829,Z1829⟩,⟨Z2645,Z7092,Z2645,Z2645⟩,⟨Z3467,(R (R (R Z7665 u24 24) u88 88) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3767,(R (R Z7781 u64 64) u108 108),Z141⟩,⟨(R Z1197 u88 88),Z5354,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2820,Z7310,Z2820,Z2820⟩⟩,⟨⟨Z347,Z4823,Z347,Z347⟩,⟨(R Z1434 u12 12),(R (R Z5541 u63 63) u127 127),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2304 45),(R Z6778 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2999,(R (R (R Z7501 u24 24) u88 88) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5090 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1725,Z5748,Z1725,Z1725⟩,⟨(R u113 Z2512 113),Z6953,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3209,Z7599,Z3209,Z3209⟩⟩,⟨⟨Z989,(R (R Z5183 u14 14) u78 78),Z989,Z989⟩,⟨(R (R Z1866 u104 104) u108 108),Z6118,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2666,(R (R Z7145 u104 104) u108 108),Z2666,Z2666⟩,⟨Z3536,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3619,(R (R Z7712 u92 92) u108 108),Z35⟩,⟨(R (R Z1040 u88 88) u92 92),Z5229,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1957,(R (R Z6248 u24 24) u88 88),Z1957,Z1957⟩,⟨(R u113 Z2719 113),Z7210,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,Z3856,(R Z7815 u104 104),Z194⟩,⟨Z1341,Z5387,Z1341,Z1341⟩,⟨(R Z2185 u108 108),Z6560,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7339 u24 24) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),Z5622,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),(R (R Z6826 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3055,(R Z7524 u108 108),Z3055,Z3055⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5121 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R Z1762 u97 97),Z5798,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2555 113),(R Z6994 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3323,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,Z7739,(R u65 Z67 65)⟩,⟨(R Z1119 u24 24),(R (R Z5284 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2023 103),(R (R Z6404 u24 24) u88 88),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2764,(R (R Z7235 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z289,(R (R Z4752 u14 14) u78 78),(R Z7842 u64 64),Z289⟩,⟨Z1369,Z5433,Z1369,Z1369⟩,⟨Z2235,(R (R Z6626 u64 64) u104 104),Z2235,Z2235⟩,⟨Z2962,(R Z7362 u104 104),Z2962,Z2962⟩⟩,⟨⟨Z529,Z4898,Z529,Z529⟩,⟨(R u93 Z1533 93),Z5666,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),(R Z6857 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3083,Z7552,Z3083,Z3083⟩⟩,⟨⟨Z927,(R (R Z5141 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1815 u97 97),(R (R Z5852 u63 63) u127 127),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2602 113),(R Z7030 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3399,(R (R (R Z7652 u24 24) u88 88) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3730,(R Z7762 u64 64),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z5339 u63 63) u127 127),Z1167,Z1167⟩,⟨Z2050,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2050,Z2050⟩,⟨Z2783,(R Z7269 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u103 Z330 103),Z4786,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1410 u92 92),(R (R Z5480 u63 63) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2259,Z6721,Z2259,Z2259⟩,⟨Z2987,Z7386,Z2987,Z2987⟩⟩,⟨⟨Z550,(R (R Z5074 u14 14) u78 78),Z550,Z550⟩,⟨Z1606,(R (R Z5716 u63 63) u127 127),Z1606,Z1606⟩,⟨(R (R Z2482 u104 104) u108 108),Z6918,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3182 u64 64),(R (R Z7580 u92 92) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z969,(R (R Z5162 u14 14) u78 78),Z969,Z969⟩,⟨Z1833,(R Z6026 u64 64),Z1833,Z1833⟩,⟨Z2649,(R Z7100 u108 108),Z2649,Z2649⟩,⟨Z3493,(R (R (R Z7669 u24 24) u88 88) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3797,Z7794,(R Z163 u12 12)⟩,⟨Z1254,Z5360,Z1254,Z1254⟩,⟨Z2149,(R Z6500 u92 92),Z2149,Z2149⟩,⟨(R Z2835 u127 127),Z7315,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z360,Z4831,Z360,Z360⟩,⟨(R u29 Z1468 29),Z5592,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z6803,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3024 u63 63),(R (R (R Z7505 u24 24) u88 88) u108 108),(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨Z724,(R (R Z5096 u14 14) u78 78),Z724,Z724⟩,⟨(R Z1735 u33 33),Z5754,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2523 49),Z6961,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3304,(R Z7607 u104 104),Z3304,Z3304⟩⟩,⟨⟨Z997,(R (R Z5188 u14 14) u78 78),Z997,Z997⟩,⟨(R (R Z1870 u104 104) u108 108),Z6172,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2670,(R Z7154 u108 108),Z2670,Z2670⟩,⟨Z3575,(R Z7692 u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7718 u92 92),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z5244,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1971 u104 104),Z6272,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2734,Z7218,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z3864,(R Z7819 u108 108),(R u65 Z226 65)⟩,⟨Z1351,Z5399,Z1351,Z1351⟩,⟨Z2189,Z6578,Z2189,Z2189⟩,⟨(R u49 Z2902 49),(R Z7343 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4867 u63 63) u127 127),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1499 93),Z5635,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),(R (R Z6832 u92 92) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3062,Z7529,Z3062,Z3062⟩⟩,⟨⟨Z901,(R (R (R (R Z5126 u14 14) u63 63) u78 78) u127 127),Z901,Z901⟩,⟨(R (R Z1787 u33 33) u39 39),Z5803,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2574,Z7003,Z2574,Z2574⟩,⟨Z3333,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R Z7743 u104 104),(R u65 Z71 65)⟩,⟨Z1131,(R (R Z5297 u63 63) u127 127),Z1131,Z1131⟩,⟨(R (R u103 Z2027 103) u104 104),Z6432,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2771,(R (R Z7240 u92 92) u104 104),Z2771,Z2771⟩⟩,⟨⟨Z296,(R (R Z4757 u14 14) u78 78),Z296,Z296⟩,⟨Z1382,Z5451,Z1382,Z1382⟩,⟨(R Z2239 u108 108),(R Z6636 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2970,Z7367,Z2970,Z2970⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z5060 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1554 29),Z5673,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6863 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7560 u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z5146 u14 14) u78 78),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1821,(R (R Z5984 u24 24) u88 88),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z7054,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3424,(R (R Z7656 u24 24) u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R Z7771 u104 104),(R u65 Z118 65)⟩,⟨Z1186,Z5345,Z1186,Z1186⟩,⟨(R Z2055 u39 39),(R (R Z6476 u24 24) u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2787,(R Z7273 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z336 103),Z4790,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1417,(R (R Z5493 u63 63) u127 127),Z1417,Z1417⟩,⟨(R Z2266 u12 12),Z6725,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2991,Z7491,Z2991,Z2991⟩⟩,⟨⟨Z557,(R (R Z5078 u14 14) u78 78),Z557,Z557⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5732,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2495 49),(R Z6925 u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3198,(R Z7585 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z980,(R (R Z5174 u14 14) u78 78),Z980,Z980⟩,⟨Z1837,(R Z6058 u92 92),Z1837,Z1837⟩,⟨Z2654,(R (R (R Z7111 u24 24) u88 88) u108 108),Z2654,Z2654⟩,⟨Z3503,(R (R Z7673 u24 24) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3818,(R (R Z7799 u104 104) u108 108),(R Z167 u12 12)⟩,⟨(R u93 Z1286 93),Z5368,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R (R Z6508 u92 92) u108 108),Z2156,Z2156⟩,⟨Z2846,(R Z7321 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4838,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1483 29),Z5603,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),(R Z6810 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3034,(R (R Z7509 u24 24) u88 88),Z3034,Z3034⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5101 u14 14) u63 63) u78 78) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1750,Z5759,Z1750,Z1750⟩,⟨(R u49 Z2527 49),(R (R Z6973 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3308,(R Z7612 u108 108),Z3308,Z3308⟩⟩,⟨⟨Z1004,(R (R (R (R Z5192 u14 14) u63 63) u78 78) u127 127),Z1004,Z1004⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6188 u24 24) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2674,(R (R Z7176 u24 24) u88 88),Z2674,Z2674⟩,⟨Z3585,(R (R Z7696 u64 64) u92 92),Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40785 ok40785)
