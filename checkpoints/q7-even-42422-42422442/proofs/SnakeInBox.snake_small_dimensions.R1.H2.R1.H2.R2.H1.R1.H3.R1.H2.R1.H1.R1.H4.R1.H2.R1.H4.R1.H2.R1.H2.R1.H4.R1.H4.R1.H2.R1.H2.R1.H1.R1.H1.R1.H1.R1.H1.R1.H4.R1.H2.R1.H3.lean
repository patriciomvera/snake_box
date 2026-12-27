import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s24110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 1302683) (lf 10469605404) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 1130511269750145062) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 9445804904922567524374) (lf 1892547) (lf 1892547))) (node (node (lf 79791760533807327459983364) (lf 89620667269148) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416491657) (lf 11677581358) (lf 12416491657) (lf 12416491657)) (node (lf 7047028805) (lf 1153059509154873452) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 134156257230956) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938927759) (lf 109956397858851) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170899) (lf 123158724870216) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 8781541966586139164680) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896983) (lf 7305793459875714990136) (lf 7986896983) (lf 7986896983))) (node (node (lf 7822230220957885309074) (lf 98965710602256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719541) (lf 1044920335231418382) (lf 106115288719541) (lf 106115288719541)) (node (lf 12765570287955020955674) (lf 9932505108) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3375389))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 10551816850382935736334) (lf 864777994974527518) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1153027620231151800) (lf 138004279394352) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 107763280150566) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 89620801486878) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633859947400709554314) (lf 954862082686812212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 8559955857719852957704) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040935654) (lf 1044925280483147812) (lf 16040935654) (lf 16040935654))) (node (node (lf 1140957193) (lf 639043) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 138553498501216) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 78074720927756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14020088509751603462204) (lf 9445795923012080205892) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 100615985504407) (lf 117657408552976) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548467) (lf 85222217875478) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 828743699055116308) (lf 6510321741) (lf 6510321741)) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 95669054717996) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 1153059505665212472) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 17180917808) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957921293) (lf 810743601377476654) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 7822320307239519846454) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 107761266884616) (lf 7449731143) (lf 7449731143)) (node (lf 893033) (lf 9445777891021384646692) (lf 893033) (lf 893033))) (node (node (lf 12013723795) (lf 6420151563962208682000) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1044920334828765192) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 9445795892225754628108) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1056833) (lf 9076870068527682142312) (lf 1056833) (lf 1056833))) (node (node (lf 13745439023113) (lf 105563317338136) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 13288824902) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 101165136543766) (lf 6510338127) (lf 6510338127)) (lf 3391803))) (node (node (node (lf 4764917767) (lf 819744752580083736) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 117659287601196) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 1130522267014070342) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 140750642741316) (lf 1908841) (lf 1908841))) (node (node (lf 774704907479523466) (lf 954870335466537012) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071961176664260750) (lf 963875879145537600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 598033) (lf 1071931485487235080) (lf 598033) (lf 598033)) (node (lf 68727329415253) (lf 972886377069330480) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117108257235091) (lf 6420241635954756255760) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 882790748511567884) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 7231862345302922264590) (lf 48934106603545) (lf 48934106603545)) (lf 3326211)) (node (node (lf 119307280507017) (lf 7084360458003596869660) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 747687708499165220) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 1044917583901753366) (lf 123709958095064) (lf 123709958095064)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 1138821) (lf 1138821)) (node (lf 10478020865789331144716) (lf 123155772080156) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864796144030826654) (lf 1130522264866586662) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925283) (lf 11006246948) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143287027277828) (lf 954852741669879836) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 101166211170440) (lf 138550143057966) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259970569) (lf 1108019656671526939) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554371817700) (lf 140753461313646) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 711647915559436422) (lf 13423370312) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308920467) (lf 14227767372) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771155) (lf 8560262102494514708488) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805995245751) (lf 9445831945212029468728) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1237015) (lf 105562780467216) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 738675560972320788) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 118757188632596) (lf 1810587) (lf 1810587)) (lf 3490077))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 86441664369572064459407374) (lf 7822320294045380313118) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441906360) (lf 138005084799024) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443580645) (lf 134151559610406) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 1134996726899245086) (lf 1138699) (lf 1138699)) (node (lf 59926672416781) (lf 12080234548) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044945627757707400) (lf 82472499068936) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040902830) (lf 1107975676205858852) (lf 16040902830) (lf 16040902830))) (node (node (lf 79724123619464) (lf 1008922877850550356) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702859493557) (lf 16845438984) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002017000365523092) (lf 90169349013516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513900345000124) (lf 9076770970644182138950) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782161559) (lf 7379400274593406222360) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564851) (lf 891797948437413910) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1044916484390125588) (lf 8389369941) (lf 8389369941)) (lf 3359023))) (node (node (node (lf 11074183301) (lf 864780748316999696) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1130522266879852612) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 129754720993336) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217805837) (lf 95668450983982) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060943) (lf 9298059833138968330294) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302231113) (lf 129751499767816) (lf 5302231113) (lf 5302231113)) (node (lf 1056873) (lf 9445561719338782097446) (lf 1056873) (lf 1056873))) (node (node (lf 1220629) (lf 7822104113566684741648) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 1130534357481406472) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 6051207674188580175886) (lf 135804250415255) (lf 135804250415255)) (node (lf 8657838145) (lf 9445831974898843418734) (lf 8657838145) (lf 8657838145))) (node (node (lf 48929945346057) (lf 109961363914776) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074909) (lf 16846225512) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 127553416003606) (lf 6376054815) (lf 6376054815)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 107212584894488) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120685952352403462) (lf 819750794927980590) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 1130538759688732742) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 130855172161606) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 25840603766799) (lf 1135006073083625524) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189365777) (lf 12885540928) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430150867) (lf 7969822176946659196936) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 1153030364848504880) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86321931657349) (lf 774698305845559312) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 1071941932861472780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 8781388847497343172622) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178761)) (node (node (lf 119309428007061) (lf 7379517370382741323804) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592311) (lf 891802896575283236) (lf 4362592311) (lf 4362592311)) (node (lf 140752589652184) (lf 7305739397988488773654) (lf 140752589652184) (lf 140752589652184)) (lf 3424597)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 85837127663780156267462668) (lf 783713201815928862) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241712) (lf 1130538757541249062) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 118758262374436) (lf 1876069) (lf 1876069))) (node (node (lf 10268778631) (lf 10940022812) (lf 10268778631) (lf 10268778631)) (node (lf 127555698213000) (lf 864790089736650804) (lf 127555698213000) (lf 127555698213000)) (node (lf 57730333745161) (lf 78074452492296) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135037413930598572) (lf 747687701318516772) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 783713206178758790) (lf 123158389325900) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 14227767374) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007239381) (lf 9445705818034183798792) (lf 134705007239381) (lf 134705007239381)) (node (lf 1112522164304265398) (lf 8781541999571487998020) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30238650327059) (lf 7896107262643771342864) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416622745) (lf 882790749048438804) (lf 12416622745) (lf 12416622745)) (node (lf 1826971) (lf 134150351650836) (lf 1826971) (lf 1826971)) (lf 3440927))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 999886538786652302) (lf 963857187447865374) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 1130511270958104632) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 13153894448) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 900814494413422636) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 138550545711156) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 7305586267904576503816) (lf 5302231115) (lf 5302231115)) (node (lf 7449976881) (lf 7969876235535350530084) (lf 7449976881) (lf 7449976881))) (node (node (lf 9731948680) (lf 14362632278) (lf 9731948680) (lf 9731948680)) (node (lf 134702859460757) (lf 85221278351368) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106587159) (lf 107761535320076) (lf 48934106587159) (lf 48934106587159)) (node (lf 1720445434319454302) (lf 9076870049835984470086) (lf 1720445434319454302) (lf 1720445434319454302))) (node (node (lf 100615985488007) (lf 783709903281045528) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466539) (lf 1130538756467507222) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 7305793440084505690132) (lf 8389369885) (lf 8389369885)) (lf 3211569))) (node (node (node (lf 1006706695) (lf 107212048023568) (lf 1006706695) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 105564659515436) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 1130534361507938372) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 140749837434936) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 11678277678) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 116560447045686) (lf 96218744414351) (lf 96218744414351)) (node (lf 647241) (lf 140746616209416) (lf 647241) (lf 647241)) (node (lf 7986913395) (lf 9445831935316424818726) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190542357) (lf 7379400270195359711248) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 698136016963354636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068439) (lf 108861181181966) (lf 135804653068439) (lf 135804653068439)) (lf 141304157438144)) (node (node (lf 48932092846101) (lf 117657945423896) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107741) (lf 16846274670) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 140747555733526) (lf 15101321431) (lf 15101321431)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 15503646887) (lf 864786791201767470) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 1071975468972752984) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 129756868477016) (lf 15906726059) (lf 15906726059))) (node (node (lf 43433863667727) (lf 12215148598) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719377) (lf 123158187999296) (lf 3288719377) (lf 3288719377)) (node (lf 14430134419) (lf 8560172030501967134728) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 1062977062656868400) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108257235077) (lf 7084333429808762830864) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 698140415144149006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 9445777878926756741134) (lf 123709622509769) (lf 123709622509769)) (lf 3326217)) (node (node (lf 972878684850667668) (lf 7822284264148849655836) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228309039) (lf 1071946881670430756) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 8560172038198548529174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 990895282651873428) (lf 9297969747952281223198) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806492703664571351088) (lf 108862053597232) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7047258149) (lf 134151425392676) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 810737553727979550) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234443) (lf 7822320306140008218676) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 6789068426640514777096) (lf 119310502125705) (lf 119310502125705)) (node (lf 909359) (lf 828752495148138532) (lf 909359) (lf 909359))) (node (node (lf 26939175854089) (lf 138551552344140) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593337364) (lf 117661971955796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 9076870015751124008968) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056427) (lf 8707836088069808390212) (lf 2056427) (lf 2056427))) (node (node (lf 87421443301523) (lf 9664299024) (lf 87421443301523) (lf 87421443301523)) (node (lf 516147) (lf 1153059503249293332) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 738671705970737172) (lf 1663131) (lf 1663131)) (lf 3260709))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 117658348077086) (lf 303139) (lf 303139)) (node (lf 55531042086981) (lf 1130531062167699512) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 15838576688) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 1008900885470511148) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674276) (lf 7822284278442500816950) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7315497029) (lf 90169080578056) (lf 7315497029) (lf 7315497029)) (node (lf 1056879) (lf 9076689887159191650340) (lf 1056879) (lf 1056879))) (node (node (lf 82814444134824463330082835) (lf 16912769148) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424759956) (lf 1130511267736879112) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 134149814779916) (lf 65426915254295) (lf 65426915254295)) (node (lf 2105473) (lf 9076843038133824847960) (lf 2105473) (lf 2105473))) (node (node (lf 7896026202252887867526) (lf 7379517368183718068248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056363) (lf 1269808) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 9003074038853966594068) (lf 16980353237) (lf 16980353237)) (lf 3506487))) (node (node (node (lf 1543626759) (lf 734172511369134104) (lf 1543626759) (lf 1543626759)) (node (lf 12148056197) (lf 954857684640301100) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 1130538759554515012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 129755526299716) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 864790095440904244) (lf 95118293049477) (lf 95118293049477)) (node (lf 131404458745999) (lf 900825483691229248) (lf 131404458745999) (lf 131404458745999)) (node (lf 630857) (lf 882780298319101960) (lf 630857) (lf 630857)) (node (lf 16577880243) (lf 891820483057057840) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980732527781374738436) (lf 7379409277394614468624) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730988573316399126) (lf 16845471756) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 134149948997646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195139)) (node (node (lf 84122774184073) (lf 774704902915325980) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980123837) (lf 16510050422) (lf 16980123837) (lf 16980123837)) (node (lf 12987084341976450695256) (lf 747680004737122326) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 783715955829489692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637733541) (lf 109962840309806) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745223) (lf 1099005862830047336) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 130857453863016) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 13087801408) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477585) (lf 963880277192065096) (lf 4362477585) (lf 4362477585)) (node (lf 64327135158341) (lf 9445615746041636225032) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513849524) (lf 1108016358136594480) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117110136348821) (lf 7895990169053459496976) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558553) (lf 85221681004558) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311307448473) (lf 7969669061156398088212) (lf 119311307448473) (lf 119311307448473)) (lf 3244303)) (node (node (lf 253979) (lf 7822320292945868685340) (lf 253979) (lf 253979)) (node (lf 516143) (lf 91269867372582) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 8781695096670051434518) (lf 1876163) (lf 1876163)) (lf 3539291))))) (node (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 1269907) (lf 10469621788) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 891803996086911014) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 9076897045045469675542) (lf 1892515) (lf 1892515))) (node (node (lf 9740205138888510980100) (lf 107212853313564) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880997) (lf 116559910174766) (lf 15637880997) (lf 15637880997)) (node (lf 4899512329) (lf 1130538762373087342) (lf 4899512329) (lf 4899512329)) (node (lf 68726792233005) (lf 135255768875116) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911371) (lf 109962102161480) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 138551887888456) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 9002902895471056437256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798679) (lf 7969885253729721565240) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230218758660702340) (lf 819734302119346192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 1071941932995690510) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 101165002326036) (lf 1827037) (lf 1827037)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 8265006123018195828766) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231151800) (lf 138004547862576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 108862791794726) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490069641) (lf 107212987547678) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 12080218164) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 8707529810309797806088) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407344877742) (lf 1062939679261065252) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288473613) (lf 1597518) (lf 3288473613) (lf 3288473613)) (node (lf 134702322573477) (lf 137998641618964) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 6051171644292049518604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304224719085) (lf 8560262136579375169606) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118208171548823) (lf 123154966773776) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 137998776008726) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 882786895388868628) (lf 8389402717) (lf 8389402717)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 1335363) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 810742496027377708) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 891820488761327684) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927751) (lf 107764488110136) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143965709) (lf 819750800632234030) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189349415) (lf 7896107283534492270646) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302181903) (lf 108860778528776) (lf 5302181903) (lf 5302181903)) (node (lf 7315726385) (lf 9076870031144286797860) (lf 7315726385) (lf 7315726385))) (node (node (lf 14161207443) (lf 6641512492847125954576) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 1130531058946473992) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 6051198666989325418510) (lf 119311441748167) (lf 119311441748167)) (node (lf 8657838145) (lf 9445831971600308535400) (lf 8657838145) (lf 8657838145))) (node (node (lf 31337759301653) (lf 900803493592891416) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 16845946950) (lf 4362575901) (lf 4362575901)) (node (lf 794719) (lf 107762206408726) (lf 794719) (lf 794719)) (lf 3522875))) (node (node (node (lf 4765048839) (lf 864780748853870616) (lf 4765048839) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 123156845821996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035937878814244998) (lf 1044943975603830854) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1621353597059760200) (lf 118760544075846) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 774704907278172292) (lf 1008913530995081268) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 1008911876090331200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794641) (lf 1107960283043069960) (lf 794641) (lf 794641)) (node (lf 68727329169461) (lf 1044943972181000240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626131) (lf 6641602564839673528336) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 891797947766325260) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 7305649321597894688782) (lf 53332287348761) (lf 53332287348761)) (lf 3449251)) (node (node (lf 119309428007063) (lf 7379508363183486566428) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091053) (lf 137999715532836) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942040) (lf 1062931982679670806) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 10478164980977407000588) (lf 138548935098396) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 1044926383417786406) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 101166076067876) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432583) (lf 954870333855924252) (lf 84122371432583) (lf 84122371432583)) (node (lf 127555698213028) (lf 100067638165556) (lf 127555698213028) (lf 127555698213028)) (node (lf 7047159881) (lf 1153059509691744372) (lf 7047159881) (lf 7047159881)) (node (lf 1135037413930598572) (lf 135256305746036) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 783705509597364358) (lf 10939383884) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 14362001484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530389) (lf 8707836055084459556872) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805928259798) (lf 7969885260326791331908) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 30238650343447) (lf 9298023783451228373008) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 747682760227078164) (lf 12416639129) (lf 12416639129)) (node (lf 1827027) (lf 127553281785876) (lf 1827027) (lf 1827027)) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 105014031999119) (lf 7896107270340352737310) (lf 105014031999119) (lf 105014031999119)) (node (lf 1597507) (lf 135247849455643) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 135251071254566) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 783720904101576748) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 117659824472116) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 6124994647185017716744) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131407344877742) (lf 1153011673150652452) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 79724123619464) (lf 14228414548) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 738675560167014408) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834291348) (lf 91268860657676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445872513899808129212) (lf 9445705852119044259910) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100615985488019) (lf 7379409281792660979736) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564843) (lf 972862741730230294) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 1098959680723877908) (lf 6241820701) (lf 6241820701)) (lf 3408175))) (node (node (node (lf 13221666949) (lf 79169937760272) (lf 13221666949) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 9297978762848117375020) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 1044942876092203076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 130854232637496) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 95668451000366) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 963870381587398710) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510207053) (lf 130851011411976) (lf 6510207053) (lf 6510207053)) (node (lf 8657903665) (lf 9445624769733565399078) (lf 8657903665) (lf 8657903665))) (node (node (lf 29139004465171) (lf 83572547584016) (lf 29139004465171) (lf 29139004465171)) (node (lf 65425170161703) (lf 1130537656016338952) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116164759) (lf 90169483231246) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224555201) (lf 9445840982098098176110) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 48932092846103) (lf 10201169944) (lf 48932092846103) (lf 48932092846103)) (node (lf 8389107765) (lf 15838961772) (lf 8389107765) (lf 8389107765)) (node (lf 778319) (lf 129752439291926) (lf 778319) (lf 778319)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 954852741401444376) (lf 13355786375) (lf 13355786375)) (node (lf 12282355879) (lf 7896026214343152943150) (lf 12282355879) (lf 12282355879)) (node (lf 4899528773) (lf 1153059506604736582) (lf 4899528773) (lf 4899528773)) (node (lf 7449976939) (lf 135253218738246) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789811215) (lf 864791194952532022) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719405) (lf 8265096213702441074752) (lf 3288719405) (lf 3288719405)) (node (lf 16309199059) (lf 9445561702846107680776) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 1044953867785797680) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339658901) (lf 7822194185559232315408) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 1098963530625744908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 9076536752677232869390) (lf 123709622509781) (lf 123709622509781)) (lf 3211529)) (node (node (lf 119309428007049) (lf 819740899323330588) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592303) (lf 1130512369127571492) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 7969822184643240591382) (lf 843877) (lf 843877)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 103914386137229) (lf 95668115193886) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806492703664705601592) (lf 1153059504457252902) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315726437) (lf 127554355527716) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004103) (lf 13087506460) (lf 13490004103) (lf 13490004103)) (node (lf 127555698196616) (lf 7822284277342989189172) (lf 127555698196616) (lf 127555698196616)) (node (lf 128106595147973) (lf 5534689829625983565832) (lf 128106595147973) (lf 128106595147973)) (node (lf 138554371768492) (lf 7305658340891777351716) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1187857) (lf 622659) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 14362001486) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 9076842994153359736840) (lf 121510599237781) (lf 121510599237781)) (node (lf 135805122822326) (lf 9002902928456405270596) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47830836371475) (lf 8265042144118633463824) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526425) (lf 891797948303196180) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 135249863294996) (lf 1728715) (lf 1728715)) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 999903581552459926) (lf 10603823134) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 891813891691561016) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 13288128560) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 94568939356204) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 7379562420672666271798) (lf 130303739076749) (lf 130303739076749)) (node (lf 128656485138570) (lf 7969669054559328321544) (lf 128656485138570) (lf 128656485138570)) (node (lf 8657952873) (lf 8560172045895129923620) (lf 8657952873) (lf 8657952873))) (node (node (lf 9731932296) (lf 14362894422) (lf 9731932296) (lf 9731932296)) (node (lf 134702322458773) (lf 137997836484616) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232775721031) (lf 108861046964236) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720445434319323198) (lf 9076897071433748742214) (lf 1720445434319323198) (lf 1720445434319323198))) (node (node (lf 6715326495144419672198) (lf 7084360455804573614104) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466523) (lf 1153059503383511062) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 8560172037099036901396) (lf 15101305045) (lf 15101305045)) (lf 3424565))) (node (node (node (lf 1543577607) (lf 1008913528579162128) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 9298023798844391161900) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 1098986071620747332) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257831) (lf 108864805060676) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720901) (lf 13087653934) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 117659958689846) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302198289) (lf 8707601867903835865096) (lf 5302198289) (lf 5302198289)) (node (lf 16577896691) (lf 9445840942515679576102) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 7822122127965194256400) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 698139315498287116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 118756785979406) (lf 135804116066455) (lf 135804116066455)) (lf 17248813248)) (node (node (lf 48932092846089) (lf 123155503644696) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559221) (lf 16375832692) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 738672805482364950) (lf 15101321375) (lf 15101321375)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 1134996726496591896) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 8265006131814288850990) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286983) (lf 1153059507812696152) (lf 5973286983) (lf 5973286983)) (node (lf 16040943819) (lf 130856380121176) (lf 16040943819) (lf 16040943819))) (node (node (lf 81604190059559036492267526) (lf 13087719478) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416605713) (lf 9298167925027583557696) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309182611) (lf 8707745983091911983112) (lf 16309182611) (lf 16309182611)) (node (lf 134705544077493) (lf 1071984262045827120) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136316053) (lf 7379481334988652527632) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 10403037198) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 9445840929321540042766) (lf 123709622509721) (lf 123709622509721)) (lf 3457291)) (node (node (lf 972878684850667656) (lf 8265006121918684200988) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309023) (lf 1098968479434702884) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 7969885235038023893014) (lf 1892581) (lf 1892581)) (lf 3440987)))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (node (lf 990895282651873420) (lf 7379517371482252951582) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197744825) (lf 138001997414448) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852630117) (lf 135250937036836) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268778629) (lf 819744752982736926) (lf 10268778629) (lf 10268778629)) (node (lf 15772000427) (lf 8265042163909842763828) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 7231790284410349322248) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449731119) (lf 882795691481890852) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973577) (lf 116561319460942) (lf 1140973577) (lf 1140973577)) (node (lf 101716973740197) (lf 138552693194836) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 9445804897225986129928) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072701) (lf 8781623064364780814404) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834835) (lf 1134986279256686608) (lf 100615582834835) (lf 100615582834835)) (node (lf 516139) (lf 10403102742) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 7305649324896429572116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 138549069316126) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 1071957876786708536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 15972810800) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 11544059948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 8265006136212335362102) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5167947789) (lf 91268592222216) (lf 5167947789) (lf 5167947789)) (node (lf 8657952817) (lf 9445624768634053771300) (lf 8657952817) (lf 8657952817))) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 891797947497889800) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 135249326424076) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056893) (lf 9445777919608686968920) (lf 1056893) (lf 1056893))) (node (node (lf 7896026205551489900678) (lf 100065759117336) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9224227824150015983770) (lf 2056240) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 90170020102166) (lf 14832803997) (lf 14832803997)) (lf 3178809))) (node (node (node (lf 2617368583) (lf 774708756306296856) (lf 2617368583) (lf 2617368583)) (node (lf 99517413499013) (lf 11543347244) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 1153029267149291588) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 130855037943876) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 98966985867316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855780147877691534) (lf 8265042170506912530496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 794701) (lf 891787497708060680) (lf 794701) (lf 794701)) (node (lf 16309182643) (lf 972885277557686320) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840614172431630340) (lf 711647911062257680) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 738675560435449868) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 135249460641806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3219847)) (node (node (lf 101715094462613) (lf 94568469331996) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 16846340214) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 7305658333195195957270) (lf 141302345490649) (lf 141302345490649)) (lf 3342661))) (node (node (node (lf 1122313) (lf 810737553593761820) (lf 1122313) (lf 1122313)) (node (lf 12416508041) (lf 11677564974) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964745) (lf 1153059508886437992) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792478765) (lf 135255500439656) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96216999387275) (lf 1135012670153392192) (lf 96216999387275) (lf 96216999387275)) (node (lf 11215908654132681342992) (lf 13422411848) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 64327403610181) (lf 7969885227341442498568) (lf 64327403610181) (lf 64327403610181)) (node (lf 1103514964915290292) (lf 1153052355081388080) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283269) (lf 95667175669776) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542169) (lf 828747553117241358) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622395033) (lf 9445408587055846572052) (lf 123709622395033) (lf 123709622395033)) (lf 3522835)) (node (node (lf 221203) (lf 109961632350236) (lf 221203) (lf 221203)) (node (lf 516127) (lf 137999849750566) (lf 516127) (lf 516127)) (node (lf 1876131) (lf 9076843001849941131286) (lf 1876131) (lf 1876131)) (lf 3318163))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 116558702215196) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 1130512369261789222) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 9445840933719586553878) (lf 1990891) (lf 1990891))) (node (node (lf 9740205143286557491204) (lf 89620667285532) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637717129) (lf 117659421818926) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745221) (lf 1153052356893474926) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127639725) (lf 140753327095916) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911367) (lf 109964249645128) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 123151745400908) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 9076689871766028861448) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 9445624779629170049080) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957683957892) (lf 100065222246416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107974297) (lf 1130534357884059662) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 107762072190996) (lf 1810643) (lf 1810643)) (lf 3440925))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 10551960982613777399830) (lf 105563719991326) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922748) (lf 130852286480432) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 129753513033766) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490135177) (lf 10940039198) (lf 13490135177) (lf 13490135177)) (node (lf 26941055082509) (lf 1135006070465986612) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258756) (lf 9076464691784659927048) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131407344877742) (lf 1071946878650023972) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288473609) (lf 138551552344142) (lf 3288473609) (lf 3288473609)) (node (lf 134702322573461) (lf 698134917183275016) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 81373255860236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304224653533) (lf 8707836089169320017990) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 100615582834823) (lf 138548129792016) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548443) (lf 1130504671606538262) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 891794094777827348) (lf 6510321693) (lf 6510321693)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 774708755769425936) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 98967589650476) (lf 1400995) (lf 1400995)) (node (lf 1026937276696404162) (lf 1130512371275055172) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449927719) (lf 108863999754296) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 864786796906020910) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189316623) (lf 8265042165009354391606) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449731087) (lf 118756383326216) (lf 7449731087) (lf 7449731087)) (node (lf 1056877) (lf 828753594659766310) (lf 1056877) (lf 1056877))) (node (node (lf 14161436819) (lf 7379382255796850196496) (lf 14161436819) (lf 14161436819)) (node (lf 31339772698647) (lf 1130533257969762312) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 9445399576558056931342) (lf 135804250415303) (lf 135804250415303)) (node (lf 8658067521) (lf 9445840978799563292776) (lf 8658067521) (lf 8658067521))) (node (node (lf 48929945346069) (lf 7822320290746845429784) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389140541) (lf 14496784472) (lf 8389140541) (lf 8389140541)) (node (lf 6376054863) (lf 108861718052886) (lf 6376054863) (lf 6376054863)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 89620398833688) (lf 9597689991) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 138550008840236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 1071965573368102982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 127556637229126) (lf 15638257865) (lf 15638257865))) (node (node (lf 774704907479523460) (lf 12080930868) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959233624260750) (lf 12885524544) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 7231952413996934955016) (lf 5839167571) (lf 5839167571)) (node (lf 13724936101522781798452) (lf 1071965570347876400) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 117108525670547) (lf 7084324422609508073488) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 972862741059141644) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106505241) (lf 7969732108252646506510) (lf 48934106505241) (lf 48934106505241)) (lf 3514795)) (node (node (lf 101715094446217) (lf 810733699934355484) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091037) (lf 828752501791981604) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668572) (lf 1071939182068629526) (lf 140752589668572) (lf 140752589668572)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1335429) (lf 1335429)) (node (lf 10478164998020038606868) (lf 6641602572536254922782) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 70922862534705) (lf 1071947981182058534) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990819) (lf 107763145932836) (lf 1990819) (lf 1990819))) (node (node (lf 9731907719) (lf 1008895937198424092) (lf 9731907719) (lf 9731907719)) (node (lf 127554490237064) (lf 9297978767246163886132) (lf 127554490237064) (lf 127554490237064)) (node (lf 5973286921) (lf 1153059509825962102) (lf 5973286921) (lf 5973286921)) (node (lf 130307833233580) (lf 140753863966836) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 783713206245908618) (lf 116561319460940) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 15033172044) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 8781623031379431981064) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928259766) (lf 8560181070686570725444) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 47830836387863) (lf 900799095412162576) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526453) (lf 85222083657748) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 129752305074196) (lf 1827019) (lf 1827019)) (lf 3359007))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 122606218043535) (lf 8265042151815214858270) (lf 122606218043535) (lf 122606218043535)) (node (lf 565315) (lf 138005219033136) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 140748629475366) (lf 15638241445) (lf 15638241445))) (node (node (lf 80396297311661228071944203) (lf 810742501865848876) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90673421238059478307651596) (lf 9298122882434240004148) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874296258696) (lf 675614714117668872) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976937) (lf 7305739405685070168100) (lf 7449976937) (lf 7449976937))) (node (node (lf 79724123619464) (lf 14228676692) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025301) (lf 747682759421771784) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 9395634188) (lf 1761367) (lf 1761367)) (node (lf 9335178535360133824700) (lf 9076843028238220197958) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118208171532435) (lf 774702703892070424) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564827) (lf 1130533258909286422) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 7969822183543728963604) (lf 8389369933) (lf 8389369933)) (lf 3457327))) (node (node (node (lf 13221798021) (lf 107212048007184) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927599370608674) (lf 7822284272944942678060) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026937276495052932) (lf 1130533261996294212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 134152767569976) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321394720907) (lf 107214061289518) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943850287122169894) (lf 12214435894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 647245) (lf 134149546344456) (lf 647245) (lf 647245)) (node (lf 860209) (lf 9445777892120896274470) (lf 860209) (lf 860209))) (node (node (lf 46731190509587) (lf 6346382602065745772560) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633159703) (lf 1130538755527983112) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 91268994875406) (lf 135804653068487) (lf 135804653068487)) (lf 17249042656)) (node (node (lf 31337759285257) (lf 10201186328) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 16846258284) (lf 4094009373) (lf 4094009373)) (node (lf 6375989279) (lf 130851950936086) (lf 6375989279) (lf 6375989279)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 1008913529116033048) (lf 10134610055) (lf 10134610055)) (node (lf 11745419399) (lf 100067235512366) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964805) (lf 1044953871208480856) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 140750776959046) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863553039) (lf 878307492667850806) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737416622097) (lf 116561118134336) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916691) (lf 7305793433487435923464) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461525) (lf 1071975465952673840) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108525703317) (lf 8264916043329066860560) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 1107970729880502284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764553) (lf 1071934784022118414) (lf 119311441764553) (lf 119311441764553)) (lf 3260681)) (node (node (lf 828746454143238280) (lf 100066027552796) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592287) (lf 972867689868099620) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 9445561710542689075222) (lf 827427) (lf 827427)) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 846763051944411276) (lf 810734799580200990) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705601584) (lf 138001057775664) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7852597349) (lf 129753378816036) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 774708756708950046) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154485291) (lf 105565196386356) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 81372987424776) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 8560036937906308562980) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 1597516) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864341) (lf 15033172046) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 9445777875628221857800) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072827) (lf 9445624786226239815748) (lf 2072827) (lf 2072827))) (node (node (lf 47830836371463) (lf 109960827043856) (lf 47830836371463) (lf 47830836371463)) (node (lf 864792845495992472) (lf 1044920335634071572) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056403) (lf 140747421515796) (lf 2056403) (lf 2056403)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 999903581552459918) (lf 10603839518) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 1130512370469748792) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 14496235568) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 107213927055404) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884109) (lf 864791189114060854) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551710789) (lf 9076473698983914684424) (lf 59928551710789) (lf 59928551710789)) (node (lf 909417) (lf 7969885242734605287460) (lf 909417) (lf 909417))) (node (node (lf 1204243) (lf 15033720928) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 1130504670667014152) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 118756651761676) (lf 65426915254343) (lf 65426915254343)) (node (lf 1720445433782452286) (lf 9445831952908610863174) (lf 1720445433782452286) (lf 1720445433782452286))) (node (node (lf 7895918115861830975622) (lf 7379508360984463310872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056371) (lf 11007123492) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 9445624759837960749076) (lf 16980386013) (lf 16980386013)) (lf 3408183))) (node (node (node (lf 2617319431) (lf 10939924496) (lf 2617319431) (lf 2617319431)) (node (lf 12148121765) (lf 900814488574951468) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 1130537660042870852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 118760409858116) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743109) (lf 1135002774548742190) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015105872015) (lf 123157516910646) (lf 105015105872015) (lf 105015105872015)) (node (lf 794703) (lf 7305658325498614562824) (lf 794703) (lf 794703)) (node (lf 16443662547) (lf 1071957873766367280) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465157) (lf 6420178585559972954128) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104703966975552176150) (lf 698140415009931276) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 129751902421006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304157438144)) (node (node (lf 10330573011789929414664) (lf 7379409283991684235292) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559213) (lf 16846323828) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 7305649325995941199894) (lf 14967038111) (lf 14967038111)) (lf 3195205))) (node (node (node (lf 13355901063) (lf 734173611149213724) (lf 13355901063) (lf 13355901063)) (node (lf 12416508069) (lf 105564793733166) (lf 12416508069) (lf 12416508069)) (node (lf 7047028807) (lf 1130533264412213352) (lf 7047028807) (lf 7047028807)) (node (lf 16040943787) (lf 135254426697816) (lf 16040943787) (lf 16040943787))) (node (node (lf 81605370723237347941498886) (lf 107215269249088) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362477613) (lf 138551351017536) (lf 4362477613) (lf 4362477613)) (node (lf 8929188018558074372242) (lf 8781532959386884407304) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 1153049056546455600) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 99516339626117) (lf 783705505100316688) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 738675560569667598) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493385) (lf 82473304375316) (lf 123709622493385) (lf 123709622493385)) (lf 3195149)) (node (node (lf 972878684850651272) (lf 105563585773596) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516151) (lf 1153011674963247140) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 8560181045397803286550) (lf 1925349) (lf 1925349)) (lf 3473755)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 8117414155484147122316) (lf 819741998700740638) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728441) (lf 118757658394672) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 140748495257636) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004101) (lf 864780749256523806) (lf 13490004101) (lf 13490004101)) (node (lf 11745452171) (lf 109963242962996) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 7305577260705321746440) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030076637231) (lf 891802890870849572) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3288473615) (lf 117660831105102) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740181) (lf 123159664394326) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 9445831918823750402056) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020102025498824769596) (lf 9445705851019532632132) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 118207768879251) (lf 9664315408) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584834534455200006170) (lf 747682760361295894) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810525) (lf 8707610881700160389140) (lf 1810525) (lf 1810525)) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 783720898397323308) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 1130534360702631992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 16375513136) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674252) (lf 105565330604086) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7315496973) (lf 9127198728) (lf 7315496973) (lf 7315496973)) (node (lf 909361) (lf 8560262117887677497380) (lf 909361) (lf 909361))) (node (node (lf 12013707411) (lf 5756068777307456864272) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 1130512367248523272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 738667307924226060) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8658067521) (lf 9076897081329353392216) (lf 8658067521) (lf 8658067521))) (node (node (lf 7896026205551422750854) (lf 7822284261949826400280) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 13154607172) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 91269531746326) (lf 16980353181) (lf 16980353181)) (lf 3277113))) (node (node (node (lf 4764852231) (lf 783715955561054232) (lf 4764852231) (lf 4764852231)) (node (lf 125905692565637) (lf 11543363628) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497927) (lf 1153059506470518852) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 134153572876356) (lf 16577781927) (lf 16577781927))) (node (node (lf 702640716170477700) (lf 107214463926324) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260774) (lf 109964048269376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 630801) (lf 972852292208689160) (lf 630801) (lf 630801)) (node (lf 9224480056519836713138) (lf 1044942872669356080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657363) (lf 7822131135164449013776) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091735) (lf 747682759690207244) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 6125057700878335901710) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 119307280507029) (lf 783712102304301084) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058205) (lf 17181139072) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 828744798566744086) (lf 141302345474265) (lf 141302345474265)) (lf 3162439))) (node (node (node (lf 40133852274697) (lf 864780749122306076) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637880999) (lf 963865983540903982) (lf 15637880999) (lf 15637880999)) (node (lf 57729259986953) (lf 1130534364192292972) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389501005) (lf 140753058660456) (lf 8389501005) (lf 8389501005))) (node (node (lf 87420906365063) (lf 109956263641123) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691421747) (lf 116561655005256) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 8560181037701221892104) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041811574325428) (lf 1108019656671526960) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6641530511650192507012) (lf 810727102998806544) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405154423445291032) (lf 882790748645785614) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 977398781112287384) (lf 90169885884436) (lf 977398781112287384) (lf 977398781112287384)) (lf 3195157)) (node (node (lf 221195) (lf 954848888547278876) (lf 221195) (lf 221195)) (node (lf 12953575607) (lf 1130504672680280102) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 9445777883324803252246) (lf 1925351) (lf 1925351)) (lf 3375457))))) (node (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 972868789379727398) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 91270471270436) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143287027277830) (lf 107212853329948) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637880969) (lf 123156980039726) (lf 15637880969) (lf 15637880969)) (node (lf 48933166948361) (lf 1153059509289091182) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127590573) (lf 135255903092846) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6420178585566483398790) (lf 963880284506996808) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308953267) (lf 639052) (lf 16308953267) (lf 16308953267)) (node (lf 119311307530437) (lf 9445624753240890982408) (lf 119311307530437) (lf 119311307530437)) (node (lf 13798700558169410289718) (lf 9076897063737167347768) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230220957885309060) (lf 864770298393133072) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526455) (lf 10403086356) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 108861583835156) (lf 2056413) (lf 2056413)) (lf 3473693))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 10551960982613777399822) (lf 900806792127774750) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441922744) (lf 138004682096688) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906709733) (lf 130853024677926) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379382255801213173892) (lf 13087522846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416805) (lf 1008905279020580916) (lf 59926672416805) (lf 59926672416805)) (node (lf 972888033719779464) (lf 9445399573259522048008) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040935598) (lf 1098968476816900132) (lf 16040935598) (lf 16040935598))) (node (node (lf 79724190736521) (lf 1008922875703066708) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447589) (lf 10402988040) (lf 103916265447589) (lf 103916265447589)) (node (lf 9002984002601856041108) (lf 7231790286609372577804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224653501) (lf 8781623065464292442182) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 118207768879239) (lf 7084252369413516525592) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056381) (lf 882790749182656534) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 972858889278455828) (lf 6241820749) (lf 6241820749)) (lf 3457325))) (node (node (node (lf 13221601413) (lf 783715955024183312) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 9297969755648862617644) (lf 1466531) (lf 1466531)) (node (lf 954873085387358340) (lf 972885282054144068) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986798663) (lf 118759604551736) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143932933) (lf 900815593925050414) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026184060967) (lf 109963377180726) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197523471) (lf 127552476479496) (lf 61028197523471) (lf 61028197523471)) (node (lf 892977) (lf 1107976775717486630) (lf 892977) (lf 892977))) (node (node (lf 7748434236364146507923) (lf 684626313432203280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 1071941932593037320) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 82472901722126) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889394241) (lf 9445831973799331790956) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 31337759301641) (lf 8265042148516679974936) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074925) (lf 15570526312) (lf 4094074925) (lf 4094074925)) (node (lf 778327) (lf 118757322850326) (lf 778327) (lf 778327)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 107212584878104) (lf 10134560903) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 98967723868206) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575395639430) (lf 1130534361642156102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241481) (lf 129755660517446) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 13087703092) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 954868679756595264) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 7305739390291907379208) (lf 5704933395) (lf 5704933395)) (node (lf 13724904574675183108148) (lf 1107994367903711280) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136283283) (lf 7379472327789397770256) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 1044920335097200652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332377) (lf 8560027918612425900046) (lf 53332287332377) (lf 53332287332377)) (lf 3547567)) (node (node (lf 119307280490633) (lf 98966515908636) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 882795697320525860) (lf 1564735) (lf 1564735)) (node (lf 140752589668568) (lf 1107967979624464406) (lf 140752589668568) (lf 140752589668568)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 10478164998020038606860) (lf 94568603549726) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806208975238779568176) (lf 1130534359494672422) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 108862657576996) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499207) (lf 1008913529384468508) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044936279761125512) (lf 864790089602433076) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7047028745) (lf 76974940848136) (lf 7047028745) (lf 7047028745)) (node (lf 138554371817644) (lf 140753998184566) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 783713206245908614) (lf 123156241842252) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64325255864371) (lf 16912449612) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 9076770936559321677832) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805928128694) (lf 8707755023276515573828) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 47832447000599) (lf 900799095546380304) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 137998641790996) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 130851816718356) (lf 2056415) (lf 2056415)) (lf 3408159))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 855771350710796430) (lf 9298059819944828796958) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 581699) (lf 882806692436803640) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 12348489776) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 864785697394393132) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 123157382692916) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296242312) (lf 6789077433839769534472) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 909421) (lf 7305793448880598712356) (lf 909421) (lf 909421))) (node (node (lf 9731948684) (lf 1135023667417153620) (lf 9731948684) (lf 9731948684)) (node (lf 103915996881045) (lf 1130494775062216712) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587207) (lf 101164465455116) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658018415) (lf 9445777909713082318918) (lf 8658018415) (lf 8658018415))) (node (node (lf 118209782145171) (lf 8264916047727113371672) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 1130534358420930582) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 9445561709443177447444) (lf 6241755165) (lf 6241755165)) (lf 3178801))) (node (node (node (lf 1105927) (lf 89619861979152) (lf 1105927) (lf 1105927)) (node (lf 10773348923200854310916) (lf 8265006130714777223212) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 1071964473856475204) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 135252279214136) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743115) (lf 1008901984982138926) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169870) (lf 12214452278) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302231057) (lf 135249057988616) (lf 5302231057) (lf 5302231057)) (node (lf 1056817) (lf 9076897053841562697766) (lf 1056817) (lf 1056817))) (node (node (lf 29139004497941) (lf 6641530507245635469328) (lf 29139004497941) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 1153059502443986952) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976533143) (lf 9529851918) (lf 122609976533143) (lf 122609976533143)) (lf 17249042624)) (node (node (lf 48929945329673) (lf 116558433779736) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107757) (lf 15973179502) (lf 8389107757) (lf 8389107757)) (node (lf 778271) (lf 135249997512726) (lf 778271) (lf 778271)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 10939990040) (lf 11208351879) (lf 11208351879)) (node (lf 12282290311) (lf 864786791067549742) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 1130533263338471512) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 127557845188696) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863536651) (lf 900827140072210486) (lf 43433863536651) (lf 43433863536651)) (node (lf 4362477615) (lf 117660629778496) (lf 4362477615) (lf 4362477615)) (node (lf 16309215443) (lf 7969876220142187741192) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 1108004263508508720) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516071190661) (lf 9297933711458680799248) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 698139315632504846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764505) (lf 9445624756539425865742) (lf 119311441764505) (lf 119311441764505)) (lf 3293449)) (node (node (lf 972861642219094152) (lf 7379562406379015110684) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532543) (lf 1044925283906158628) (lf 532543) (lf 532543)) (node (lf 843843) (lf 7305793441184017317910) (lf 843843) (lf 843843)) (lf 3277145)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 990878240020267148) (lf 98966650126366) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705568816) (lf 138001863180336) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047258181) (lf 130852890460196) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731907717) (lf 783715955963707422) (lf 9731907717) (lf 9731907717)) (node (lf 11745468587) (lf 900818886621462580) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 6124985639985762959368) (lf 128107668906183) (lf 128107668906183)) (node (lf 909391) (lf 9076545771971115532324) (lf 909391) (lf 909391))) (node (node (lf 1140973581) (lf 138549404860492) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 16912449614) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 9003074032256896827400) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056435) (lf 8560262135479863541828) (lf 2056435) (lf 2056435))) (node (node (lf 47832447049751) (lf 1008885487811264528) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 1071941933398343700) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 6125057704176870785044) (lf 1728667) (lf 1728667)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 116558836432926) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 972878684984377400) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 15570108464) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 954857689941966892) (lf 13624270987) (lf 13624270987)) (node (lf 846771849111306380) (lf 864791189248278582) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 42336231399437) (lf 9445408580458776805384) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944113) (lf 8560181053094384680996) (lf 7449944113) (lf 7449944113))) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 882790748243132424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 129751768203276) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720439936224313406) (lf 9445840960107865620550) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 7896026205551489900690) (lf 98966247473176) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1400987) (lf 11141341222) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 9445777882225291624468) (lf 15101304989) (lf 15101304989)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 13087408144) (lf 4764803079) (lf 4764803079)) (node (lf 11611185285) (lf 109962706092076) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 1107993270875504708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 127556503011396) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 819754099167117364) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384938639) (lf 138550679928886) (lf 131403384938639) (lf 131403384938639)) (node (lf 647185) (lf 9445480638052814864392) (lf 647185) (lf 647185)) (node (lf 16443662515) (lf 1107986671322202160) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 7084261372214724771856) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 10403020812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 130851414065166) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371)) (node (node (lf 10330573028832560988180) (lf 86871887822876) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559197) (lf 16509747227) (lf 12953559197) (lf 12953559197)) (node (lf 8657838169) (lf 8560027923010472411158) (lf 8657838169) (lf 8657838169)) (lf 3260741))) (node (node (node (lf 13356032135) (lf 774708756574732316) (lf 13356032135) (lf 13356032135)) (node (lf 11208532105) (lf 900815588220796974) (lf 11208532105) (lf 11208532105)) (node (lf 4899528713) (lf 1071984265065775208) (lf 4899528713) (lf 4899528713)) (node (lf 15772246187) (lf 129757942218856) (lf 15772246187) (lf 15772246187))) (node (node (lf 81605370723245044590043142) (lf 12886237248) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3288702993) (lf 13422395464) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 9002893888271801679880) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980596) (lf 1071986461069115440) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117108525670533) (lf 783705505234534416) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813337) (lf 747682759824424974) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622493337) (lf 6789077440436839301140) (lf 123709622493337) (lf 123709622493337)) (lf 3211535)) (node (node (lf 237595) (lf 900805692481929244) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 1153059504323035172) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 9076689879462610255894) (lf 1990885) (lf 1990885)) (lf 3490139)))) (node (node (node (node (lf 1335443) (lf 3342711) (lf 1335443) (lf 1335443)) (node (lf 1302559) (lf 100066161770526) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 127553751547952) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 11140464678) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268844169) (lf 900827138461597726) (lf 10268844169) (lf 10268844169)) (node (lf 15772016811) (lf 9298059832039456702516) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 7969660047360073564168) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449731119) (lf 972867685371478052) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175837705) (lf 1335374) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025331) (lf 138552827412566) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470204565) (lf 9445840926023005159432) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020102025498287898684) (lf 9445777908613570691140) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 87421443301511) (lf 116557896908816) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 1130494776001740822) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 9445480644649884631060) (lf 6510321749) (lf 6510321749)) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 8264925065921484406828) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 1130538758749208632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 16509747248) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888523) (lf 1135014320024813612) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062952877763625100) (lf 900819986267308086) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302214727) (lf 101164197019656) (lf 5302214727) (lf 5302214727)) (node (lf 8657936489) (lf 8781695104366632828964) (lf 8657936489) (lf 8657936489))) (node (node (lf 14161191059) (lf 6346364587667236257808) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 1130522262853320712) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 7305649320498383061004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056865) (lf 8781713156148537688168) (lf 1056865) (lf 1056865))) (node (node (lf 1253401) (lf 8265006119719660945432) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 16845930564) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 10066722838) (lf 1826911) (lf 1826911)) (lf 3359035))) (node (node (node (lf 2617434119) (lf 810737553325326360) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 116559775957036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 972886381565771846) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 135253084520516) (lf 15503777959) (lf 15503777959))) (node (node (lf 774698310208405636) (lf 954862087988478004) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071952929991475342) (lf 105558351380544) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510157841) (lf 1044909887320358920) (lf 6510157841) (lf 6510157841)) (node (lf 2007157) (lf 1071964470836232240) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 86871082516496) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505339063) (lf 828747552983023628) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106603593) (lf 738668407435853838) (lf 48934106603593) (lf 48934106603593)) (lf 3318163)) (node (node (lf 101715094462601) (lf 95667980976156) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091061) (lf 17181925504) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942040) (lf 972859988790083606) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 900827138327379996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 1008901980485697582) (lf 15637733513) (lf 15637733513)) (node (lf 5973286981) (lf 1130537662727225452) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 130857722298476) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387271) (lf 109964249628744) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282405043) (lf 117661166649416) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 8707754990291166740488) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1153055653616320560) (lf 2023543) (lf 2023543))) (node (node (lf 7822122132367603810436) (lf 7822230214356251344912) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405158271937314840) (lf 891797947900542990) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1008925627905540248) (lf 91269397528596) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3424537)) (node (node (lf 1286299) (lf 1008892084881031196) (lf 1286299) (lf 1286299)) (node (lf 12953575599) (lf 882796796832153638) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 8781713111068560949270) (lf 1990887) (lf 1990887)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p24110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x424a84fc7830f1d409614f83ba8fab40943ea509d805a41ea84dc23b0c920d3413350998ca2425e219849708c5424e0259092a12b08ec3258266a1271274225502b8476071c1a2902b010d42461628264a11f0b04088508d8fc6420c132508b885e191c29a8456a113001c00b86350a2a112a843cfb90fbd421600380130a320cb40c150838ff61e8a309c6130cc542063319015101d41fe1638264a0fb1a2c30286f4a0f710b431084fb087d3f4e03b8fd2a0f313a42ac507789fa10fa83ac6350a2a127a7b8c4311ee1419e1a69066a0e7191c29d8456a0e320a402b881320df02143b7c7fb0edd0dbe32d806b08c90db61b683a906dd419e11d9066903b1e843bcc81d0ef141b62a38464a0d7002c00381b2a0d3001c0da50678c82017c133445f8866117a19fc07108c50cee19f83a1067541962d990638ba21782830c1a30baa156282fc16d0b7614920ddc1bb1b06073c72341bb839a074c6c441b78376004c0db505d9d1a387418b8d949973325466683171971416e09d817c8dfb16cc37cc5750bc11a4e37e85f70df11a3e34985f50d1d20be2d680c5200e1a0c156882f0f4f205c3d350598e9e179a414c63f0cc51eae31c825e8a1f143c2cd42cf859e20a441587aaa0af19b435150558da61bda139c405080e09ca829c40306cd414609d81b489c7135c27184dd16091eb63d682ce93ff03144ff50458276060a389c0af01bd1c3e38785ff0e253e2e1008f8b0b3505960b29044a09f090c826c65d04e517a621885b30899179e2f485830bcd1f0e420839d0fa21f0a825c353209320ec3dbc8210f6d411e2188635089a16ec28f8416a08b16ec20b421b83fe086a821c5d30bc1410605780dca07f08140ff80dca07b02bc084503b863a05f281cc2450532008a810c057204140de7ad839302f940d61a38266a0670ffc20f50318c9611562178454903310bc03184568f331e6440ac815103140be1d283b7056d40b612186590c1d40ae13390299eda1da2813c0830f2f1e5c812c8250ed5408e7b6880ea04310bc22a901f81061f763ee88230ed1407600980190211406e14b82da8fd320843f4449f8862127c020844aa03315d43aa501787d6104221ec42d0879349e01880391a4d405641187dc849f08e4127501385b61a92808c64d0cd11eee38b87baa01f10b430b848108791eee36a859a8f3b185c242866286fb0df43ce88230f754036091811d1a410396378872881c3038400480e4834310140d05005a00a1762805c1f907e6062c112500983f20fdc07882269ff70fac7fd46ed8dda1ba43075007879e1a0c38f5005882a2bce40088030f9908ce1008232885314fc3b18790830f1d0439d8af2830306040058186884f10a41cf8426a007012c223475b8ed61d66002875b0eb1400633984b29fff02cc06f446780ea119a3bfc8210efd119e21985530cb6119a7efc62b0889146e286851b0b35000e00180011fbd3ff618383ba9ff70f1420a4ff9803206d27fbc3df07c6097a7fac13b03713d563a08f548f7b20543de4ff38862090402680229fe3124c7f34fef8c62113240dc297056d1df6412877c8ebf1d7c40d4b85970a2e0c2cd4fed8c7201342244feb8ff61f627f4c8250f2d3f9e3288fdc9fcb04f41dd4fe380920ccc0c14fe1804602ee10280ba9fbf185c3318fb1087d1fbe40a87ee88c310cc2304fdd8866118a7edc6570cbe0b727e9c4331fa53f6612b80229faf1a541704fd58cda1a827e9c65f08c53f4612182729f9f05040d94fcd827606ca3c4c5b70f113f2e1f0821882ef05dc0b280229f9305840b880229f8f181437b42198b7608627e2c43308cd3f0e1c98f9a9f8310cc32f84669f7f090c32f82729f7b0f5c2124fb783fe3eda7ddc5b507be1cae38a872a9f7320943ea47ed90061fb23b1c7630fd53eb60ff8fac9f6f0f5c10d4fb58fb21fec3cd4fb387aa3e4a7d6c5bd1f593ec63ea882510213ebe100820502113eb61f2821a905b19b434547b38f6620844164fab852e0b727d4c64f0cd13e9e31486f70bfe19a27d2c5f30e193e8e2ff86050d413e862f985f50d413e7e3b288309f0b0f347c24f9d906a209a398c5cb0d2e1cc27cdc3d5083d3e661c9841e9f2f0e3c7ac4f95848a091c1dd4f93852e0af27aac6971ea93e467be84129f1f1f243c1c82b0f053e3612a83db056d3e2e0a182329f1310d421b859a9f0f139429f4f858b6219fc38f4f8385fe3e0614b83db07753dfe0fb85b104193df67b287c89ef70f740b584169ef30e2c0f94f778b621c727bac17303e9068610081a104653dce31486689ee318d42254f6f8f2a3db6411879c907b03c441e46a99ea20e5a353c6a70bfa1aa241ec69b1aad043e0758f60821b0434008810e8f9f210420887678ece1f3a3d6c735107a205c3d64a9d958e0dd454e4f6b87fe1d3a3d4c8370f513da609d8022846b080411a4f6789d214927b2c82b10513d8e3e3878d906e1e327b0c5cd03f21a5c1fd8735044e3d7e41f879390061e4a41ac83710693d761d083689eb70e347acc3d3083d3d5e1ed82b89eab0fbc2e587351ea710547a8c835106e1f1a3c4c3e104351d963b28788883318142fa83e50b7a105c10c872d02d61bea10cc1ff02da086220bc1ff04310e5e20c8397082d3d3e0fb85a5078608327a6c0a503e9136e1bc83e9082d135626a84db160d) (q (ReplayFast.packedGroup 6 0x26527b8c51f1ee143ce0358460a1b701ac4064fe18afe3abe0208d3f8c5611225f5c4c313391636117823107520eac2c681471fc115fe879806b21b5087e5f48beb0b35078625d843c81e710f42f58454805f019c87c800b0afe06e41a081b5043e3abc406803b04fe00bc8818d631a7e3a74749811d01e500be757827f21f2025c033800b0afe06e41a081e1101a00f401d802f21fe441c6ae402f9ac634fc08b802e8aff07840338eaf101a43e401d910483c3019c757880d21f20104005881f03c206d40dc84050afe08d2079c0ab00b60b1407951099ac611ac6b05105812a34f44c78d4b21e3130c7074d3d9a7a352a757ceaf1ace357e3668d5e9d5f43c403390f9008200ec7578097220a130c883c98f1a7b047408b8d3ca20b34fc08b8994a1e3019c2304eaf88c243c475b84811d5d3ace245847f1d65440e2618d4aa00302cc80050d780b6435a880c64104c9119632b8464903b359c23a8d6281ef016c1628265103a03da87cc06708c243ac87c81e121ee029a87fd03121fb420c84a50f79a96383c704812f098643dc2358e0d20ee1b1c70a50fb8c4e19a2079c0f3103a098a87cd0eb00ce11846a590bd1c1e130c87bc27f21dd43d625d900e9b373ad40e88d9aa1e7118486d50f188ea11ac75950ef9a96383c7038e0900ba192c16287a58f4a40c2876c631089143ae70987a18d9a38223bbc4490a5117be2018368805f3a746b18e931b3634fc11d82c500b600bc05580f50eee1de43d0826304ca0d042f781b9026a1d6286dce1308ea383a85ece1108e6383a856c0cd0045365e8718d991a86365c839d0e90c960b143d250719f424042826cfa30ca940ee41c8f651f0920be2e98234905719347ea48258b6e085a411c4c3098235a23d2c7e50f4a099240fc81f1d6a11ac758481f88fe11cc75748178cbe1192406c65108c9202e7c490da8fb318bc3ec480988fa41c2401c6432099200603190bc879f0f3c41744198e3210623fdc055212117b602f85ec8ff3018c85647f7885e41ca3fac063103d1f4609e903a81cb1c54072420d83ee0832110c1f90441089e0fc8226849b08e412642538472094a125c2390495094611c8250841f07dc107421183ee0842104c1f70411082e0fb820a887710b421d422983f208a2112c1f90449088e0fc822284d308ec13442638476098a22bc42f08ad099611d826488b310bc22c41398fa204e23c5c7d10f151dce40187728f8b200c40047618f8a1d823b8c7c50ee11f8e3fd87e2815b205c056475d90561d721cec82b07391dd641287748eaf208c3ab45f1901a17c23f9c80b0be11fc640485f08b031fe42c047c18fe616023bdc7f50b011dce3fb85808ebb1fc42c0439d8f820e7209cc77b027102b63b980ac800b1d7400247578eae00123b0c761000941f6391862f20f943a632580630986115285cc1ff2171430602e90c0a10b07a484250e78b6e410a872c56b20c94256031909486df10cc1b750a988f642a219fc433067d09ce12182728f5709043d5503180c640c2693c0351a4d400621a9000a013173480450038862400a7cdc3ff1f353fde1208ff69fdf10c47f74fdf88623f7a3c4c1ff0f11051e10181468dbb1c5c36e42a1848a0a82259c435096508560ff8214842f07fc10b421d83fe087212fc24104bd111e2188446889b10c422647298e2a1ca2232c43308c90c2e123830a89eb10dc27a4231840208c2117c201045d1cb638a872c9eef0f447bb444988621122222c4310889154e32d85529f7f01dc7df4fed88623fb2871c05d00c63572870c4e90aa9408e0cc80229f6303e401142bf890a3ec2133c6410476408c13342bb85760e8c15f50df8cb63f7215ac2b50775437603590678cae3f7231ec63d2046419a85bc66d0d1141de31890b68aff174c2bf4f8388063e0a3d2c7c50f49195632a870a9f6300dc3ce8fb120ed408e81186628fcf20ac3f35077885a185c83b440f9f1e103a86dc7bb0b36050c27a4fc180ee3f0228ec13f0b35143e28e850e887f10b421f50d98476099a846c3df0775413611d90c1059642321b2c07304860d94826507f8052073c0424821847641fa3f5c5810fd620843f950d78c82424286ac0711f89434e30a8828a1a319bc2cd50cf8cda1c8c34450cda05201fa865c65108d23f72836c07520d9142e285859a8aa710cc03a855308c943263288463886601ac23150c78032044241bc62b106d424e14e82da906f145c84947bf906e1efc1ce50a58ca24292862c3db0679424611d9090a1871b4c38550bd8a6e42f2043c627010d430632184c708a942f6217864b217a207e1a290948e0f10cc328849b08c514ae383881f0f49149e29385850a5542fe18a89428113018c044444b8862112a85ed08308ad42ee22a87e181ea1de43f050b98b76085a2f6c5ed0bd60d1413350b78862011c22450b5865a146437d4089a116420c04450b3856a1a2a044c23b011141b63288433092e41b2858c6010c06008a857c2c1021542b6217834d20e64254841d0830fc542ae2198627008e124c22450a58c564292854c0572115429e36b83baa0331c8c3a7481f8f8a207a403c825100e17c23ecc72320321bd23afc75f0fb140d611d80550113192481a40878cda1a32000c08700020222852c4930cd1428e216802d087d3fd60ed8ff4a143193435250938862) (ReplayFast.packedGroup 6 0x1cd2843c5b7210d444e1c9809103e5444612a910d221f1c8c15c510d84aa0cda885c3d5218544262748556a20f035c7d651058ba215cc2f1435185860d42881c065022106862e981a08f871c1417e87c2a1ef0f6486150af880e42ba87ac3fb0e6643c67af8226a1df196c22f50eb8d3e1cd286dc3931f351ece0a7820c86331ecc18c50cf871a109a863c179082d1dce3b9883e8f871f0c39b50c387fe1092284c5090b3529a62db8a68a17f1c1439950bd8b161482848c5d1212108461e385a70192055c10850af820220ba849c393084d42462b585e28fdb1fb441f508d8966166a843c0d7043542061c3841ea0e70adc14d86889d57012475550678c5e1bdc3028688a0a30ff41c08f58a01f0e1c2134fb784d60b6a6edc5b71f6d33562db821a9957376c66a806300c232aa66acddb19aa017c6584ddb80a6015402b8dda8fbb015423d864b010a1f7422b40318c4a00c27fac1d920a13f8e24d90da9f63014408c807e9ee3073469187970001252e09d81dd0086252a7b4c06d1ed13afe09280009d7b192c1324eb98df61bd417f908c9d6f00c408f90269d6b1dbc0004eb380de1962758c5191fc53ab603690c703793aae09f817c9d5304840004ea780e2419a752c0450265207627f881c88cb14b41a084649d47181437d4ea187ae107a0c8c1910eb13a7e014848713853a76188824a9b3718e46cd4e9b8f4611a43b780829d33188c18b807f1d2b1e5c1284e938baa08d2748c6d706150dfe206837e9c27011c2234e118a9e3f126ebc6190061375631c804d0899374e01680849b7718142fa86fa9b3701342254d998a2e400a6cbc625138535ae312824f05461c4a6b4c04b1ee1359e3158d48904319144104d6580ee3fc26b1c3130c4609420f0c62503c135863218027024213048104d5f8ca20cfa6aec0831a9740a41324d49892611226a1c05121821f740404d3d88d6099a02dc05b1ede42423d0c065024e02bc3d0403180620a941274d23806e2fae188825095f3017c1a290d895871fa43e04abf8be63f72553c3ff1eb528ae29189cf8b1617824e1c4fd087d25664c88945031a25624bec3d5083e0eac15e494b8a32060a1a9c7b506a503ce7b687a1212a006407947e18c96018c16384c10f49022601b80888f43192c0318f6d215e099232cc2d70cb23f423cec13b1f624142289c63f1022203c7dc9015201e133c22a450b8a26142a3abc389083d1c4615886710161198e1fe842080bb017486082c90fc1190614f860e8c7b147c2264615859225da001c0030f4209fc709457f8bfa1a2215fc705159d02c605882a081eb1004212408989fa10ea017c6571f89000e0178469013a028c05280930006128c24d84a10cca0a1c0448d5d1d223a4c08e8bea8113352c044811d058a099c42b894b10aa25ec7568eb51b36072c6ea813b20a206e401184052125022674e8e9f1d363a6426180890afe43fc15f8dd3068206e4388813b0da6365c29384fd03a2273a001c02f000603d2308c5b30a4503d62348d671d2a3a8413380f51d6d099e02d907281eb024c0518d6701ea3a8408e899c800700bc001846904ce357c30886cd1d3a130c3fc90ff0c2a0afa133c469092a19046ae8d6100be185c31e82670c2a35aa320ce0700b21b3474d86170c7a099c754861586821c3a001c003005d0afe02d8eb920e63aa2001c28b08d2000c6af82bf0c231b3474842bf80b619043668e9d21d2200c80a8ea5101e198c30986c90c2218547518eab219e3a9a001c093014a02742348499092a1d5c6a48d5d1aca35843208617057e350c09d8ff506820e0c133818309ee000a3abce070d9a3a7c74d864100b6185c3ce82bf04ce203c1a08f6d21ae374c7fa8d988aff130c3ab41938c7e115430b908081eb13147e286571d7d03ce1a081b8805f352c0c9827f005e03cc07a819312fa01a440b857f1c1d24060b38146903f00cc87a457f898615fc4e1481d8c4210fa3bcc7791456062c5614779831e063450d457f95f2063c0c68abf103e289a0c9c1931a95119686c908308ad064e87980f521e243ba07ac19301ea436c757910881eb20746b3806b08ca1ad46b44005800a03d20c9c02f21e615fc0798193120243dc3bc4901823a38223bccdbb050e1de483a88370676382c6be8e19038642fa07bc11d01ed03ce6a5890121e603cc01790eb03d609fc70784c31b76382c3ab8e0694d30f5c20b4995880208ba4becdd70d9a374a480cd4b21e603cc708481f880a08ba3abc34521fd03ce69180f31a95137e53e819714d1079e32790c281e743cc07981e7217903ce87980f30076064c0f59075067615fc315844b0aee383c6be8e0b1c32130c18a8aa709be027c4be458d860a051a0c9d0f3217903ce6a58d29005e265440f81e71a4634f48798e0d1b7602ac01984bb21e210b402c8af91202240c4c78905012a022c2c68a270326383c3ab87610fa61f940794d23a1e61de6707846b1c1900163bc8004903f2654017881f1d62348c6b08d491aca440c6b180610a6e3acc6b3881f22093ace019863f21ea421c22b4eb1a1e6265440f8e11805e36ec7078e11098614dc57c481f903e01ac4068eb31d62120475e51059aca00bc6a490db1ac614dc69e812f1321440e6a4836f1ad614e457f458d8462162c2c650f985ea3d527f0c5d30461265669e8fe1025e))) (q (ReplayFast.packedGroup 6 0x80c10288fd010e095c48a802291fb16641db8591075a16242cb820504020b748cc443b88761da47b6876b17720a941518125233a46dc04480bf11fa27dc6b08a971683021c5f84a979ac23ee415180270b32080c2c885890b2e08147f98087189e10f42f5902109862e146ae8279181927de15282a317d2021c632882104f2300a47ecbb9236e022447e80be88772ee415291b7011202fc21d88fd80ae0154601827917d110ee5dc8027029b049404140bf840607fc1028b671682318c013812508ee10bc02b8b6b152e0a945f782411fe612a462589f711fa23fc05f802300922e540a6876b010505367dc8759029a10ea54bcb671682318c0928b6b00ae11dc013820303fe08146038bef04823fcc2548c4b13ee295447f80230092096c5ca8a97029e055c04087d50875301e5b5805708ee009c10282011ac2020c75b8c770ed617ac3ba80cb1702357408882d718152dae02b8477004e080c10284bb18963fcc5f78eb70bd613348104089a36e02245e341e18906472a044cc07233a0edc1d28627011219b413c91ce8113301c13e90cb011105ee2468483188d02265dc80890d7a1b3c6424089a38e3f9c24b85891fe208141018433180e090c0118025177246742cb808916be2d845b291890ed63ee483d8b6b0e4646b4833817b0a4502265dc91c71fce125c7f88205040610cc6038243004600948ce8089185e46e475f876b1fd209e41db83a5056e2f9c3478d630e46314a044cbb901121af46384089897600945dc86bd187646243b58fb903c202245f88049172d46e661781d3188d301e8dc8433239a301a8e7c2b70d19301e60391c79772425e35e8b46980f2ee409291b9233a189c21983b704060e941028c0716ba01548e791c7238a020c3b48f6d1042425c5b451cf980e120c8e38b60980f46e48658c06a19b01548668820a39b467431383b704060e941029096980f2ee409291b9233a189c21983b704060e9410291c7180e425e336868d056e09047ec4c07804e10cc1018205239209040118049180e0154041876b0ed23ee47b68821189e2e5c25d8089213231c2603d1c9040a080c219824100460124013865117fe2e2c25d91cd0ed63ee40449097180d4736000807f039e2e748368c06a393009c8e48bff17c2472e0188fb503c14726013805501061dac3b48fe91eda20845f88031189d471e7f891b9a36e2ee4101820516ce2d0460591b918963fcc14651b980aa047c01384bb0906020c3b587691f723db421e85eb0ff609948dc8b8080bb2d746068c0300ba2dda8cac2dd23294716013802d16c1470e1d283ad083d25c64b882ef05d625927e3cfc70d1525c64b082f512e147063219020a37f181c34651798056009c5ad50a9809245e280fc057203e42a28dec64d0d4146ee28a8444a3730b048ca51afa35e2e9a02ec0ab022a131c02e51b78d9a2ee28dac05708ad462601681d31d5246228d9c66d205946c62188433095546be10182010a8e06d28d6c723076e0e9483e86932357096c15b51a9897624528d3c057234b074c04250b184060814858519da33a2ee28d1c123097625a28ced19d179501fe02981c100fd26b61d281ff0766276452c8157135a290c1c88334935b26b44ec40cb81560454065519da33a2d5a8d0c057040a080408882d716ba192c6ae519f88ee123462f519d85520e941db82bd097a296a8cdc055104146660888b84935b05444d65197a32e0b241628c0ca32f16642c885890b2e2ddc1638b84a32b08141008110a3272ffc1628b7c9abb081410081111f5e0b040898d5ca323180430386a0a31f180c30486a0a31b0fb420948b38406081445988b50045462e24a849305194626102820100023ec4089810916a103962dc83df01c9461e064820ea30b18c43178520a3070fa41a784130f6e1f2a8c0c7190ce6166a8bfc24504860b6a8bec5a50f6545ee7d6804322a509c6138828ca2f30ccc8aa5177853a0b82377c6eb0dde183a3d6c29501da1eb28bac5ff0be61bea8b9c4af094e19447e251718baa068c118516f8baa068c11947ad85d20fe434f87aca2db0f34060820ea2d711ac2418ce684df09bc1b651698cde12ca8b3c08d026145961f28728a2c713942b08502a27b16f489e51538b7a454a8b0c3a3073e445e1369116a2bf027c09951558c6e097a171c5bd22a90b7e17183ab05bd45760b690b8a2b709ac1b651598c5a097a8abc5b71ef545560b5915387ca105a8a8c5d10ae617828a1c5b52285453e2788146a29b0ffc7cc514b86e6107a8a4c3d90e961092114c5cf07f61c1411451478d3245161fd85cf0e6904ae04f812a8d070ffc7cb4211879a0844371878b10661a0a751c62f1d461a328a1c74b0e5545062d6871e88470f4c2114229832e1cdc7af82289faf039c7eb50918b66424289fc6370c661cb2341c6830b5a1c8289ec3e50e55401e2d69006a2770f9410c43198dc60c6289cc5d10bc944de13086ff06d944d61f78732a26718bc34451158b9644523abc3fd0ead44c61e586e30e3944be12a83010669449e06a9126a25b095419a512b8ca619a2894c6990e69449e0678022a24b095414451238c62112a824d0490e6544862db8789082e010c068815d00450c661e583190e39447e3db8790a23b18d4224511b8b6e105a843c3e1210d44662768146a22f03fc16d51158d2e) (q (ReplayFast.packedGroup 6 0x13f60bd805517962e445f38c47190a049483f90cd1d321da46278c531eda19b430786d318ae19243fd8d5d16f90dfe0928c77000e02240228d61176e375c02380251d5e09f461b81cf00021dac3b68fb91fd21ef41bf8c2f1b2e2f921bfc0070112011c0218045074a0ecc19a85970b12148c0128bcb06fe2f9c27e881d17e6175c39190668baf0e942c883ad0b1210842ef8bf5081a175c575437f97960c444a78e9d1ac60a8c629907d06fe316a61bcc4717da30dc691c6251ee1253e3128d22927b24f44a18151129d24f60ab815312793abe003808900862e1a6ebc007213132160e78c85188d358600390cb18ed32160df81c1235d31e61208045004531de8db8bc698db130c8104c638232020a5c6cb8d02322dba625c055176d302e15180e2980f0acc0714bef81120edc1d6806f05ba01ec100813302192f8630b843c9757192c3fd4b958582415a5c5cb7521822fc25c0c4c720412dae322882104ca0b2c5bc4b678cda195c351405d80ba2fe25b0c8150dcd2d6e7d78b41824e0222595d03f0111137e16584c709be2842592c0070076022254bc203040a181c304802294b312847574a55858a071c1a28fb12052098a4fbcf6f049d27661018205048601dc011498d8c4a00e44bad027049d25c629d891c92cf42c47ee496389862f024a6c2c512e924fe2e782269167001c08848b180de0442427c5b107a21c7a411cf630825200640084c50986319240fc4c516d120062cc85910b12165c5c284c116fd19662b2818d175513ee23d8800823f072429b87dc822b02245dc8b57022a047c5b98065164d00c601c8625103e00c2125c41f12e1027627d892c81130224125824311662ee41db8203074a07fc1d9820516ae048c13f827b04ee0adc4118433004600f404b809d01360cd44b3884f090219645c8894d127e053c4b1484f98962fbc15291a290471b346258bef18c612ec01982a50c4a093c235881f9f6a10f23bac4750902310a32cc77516c1092e40f89ad103e208c044824b17821254753424b9772022432c83a5076e0adc41189d904962d5c5de8bc70902263210fc5990b2216242cb8b63054a087a40fc3a5076e196415b8089177246741d682db1162213c8cb88fd13ee0a9451e8dd70f363fac52a881f232529560918631008222cc42280a3089128f65c082c5181527de5f082c516e923f633690a0909f22c41d683b705b60e9432c82b703fe213c455887901922322427cbb91162048c1d683b705b6208c0448203040a092c42780229167080c10284310082008a458c3ad076e0b6c411808917722d8c5ae8b51023a0b142198203040a213c85880231fba028c423484f812e25d44bb84c9013a25ca411c08917720edc10183ad040a23f44fb82db10462d745a8811d09860b144658977012e008a411c3ad076e27dc16d88fd074a196415b80891772208c4278a3d097622c445982a514aa02648d148b382462f848718b750c96130c05582c5217522c61018205004622cc52c890a909f0eb41db82db1046048c10182050082008c42788b114b2240a427c0a3109e130c5b94a59854a130c5ba4823840608142358a3d008242c401186090d4a465c45588cb054a208a51ecbe716fa2ffc15284c3058a28f24fbc8fd074a0edc32c82b701122ee48ce8b57135a27644fb898d08ea11ac625498d824607fc52c809d012e259e4c689510192259a52cc1230406081452c802293ef048c10182050082008c4fb8a5994b22ed415280a31089296645882a5176927de1d283b308d211d4239912317de31b428a8517054a31e45ca833d062e22b24ecd19d074a0edc32c82b7010d26b61db83ad232923f61d283b70cb20adc8ce85f9237d1dd61528be68cb308141018241011200fc011824b17722d5c1028203048200fc0118ff3177a048c25d846b109a028c47f424b88662f02065c3b7074a021c13c82b6817f192c81040898196092c05f84cd011102fe101820522f23fcc8e240898496022405f8b6308ee2ee4092919d204218ec3218fd516d102fe5dc91b7011202fc06584bb0cb246745dc86bd1056313a32cc24b177246dc04480bf233a0edc10183a5040a3fcc15b820504063fcc2cc85910b12165c32c821f054a297232cc20504063fcc23b8a5d054a1dd2125c0cb0406081459284bb166e3fcc1258b2a819746745dc91b7011202fc065882b212d10ee1c8828884972ee484b83a5076e092415b8bb9233a46dc0448087017d07863139010819746745dc91b7011202fc31380cb08d211dc35e901118c9032e5dc8125236e022405f80cb16c6015c5dc8203040a07845ad8ff3238a2d84041876b1f7210f435e85eb16d2408426191a116a107868ce8bb9076e0e9412482b70d7a021c5b440cb977246dc04480bf233a0edc1d28027019609240f082b70496310c0438d61189d092e21d8bb901960e941db8249056e049404481ff13b225a44598a55025a012c2218a59135a2e4c01382050402015c6b08eb7010617ac3b58fe9049604446ae815717162e5c135865881972ee48db8089017e46742cc83b7074a16442c4859701960adc10f87759ac22d02065c43b004e2ee4092919d236e022405f89f704f2300c02a80830ed61da43ba8f6d0196208447e49f780ae10ec0138bb9024a46dc04480bf233a020c6b0876b0eea032c47ec2790482) (ReplayFast.packedGroup 6 0x24e0328b40809f2f2c027807f012602342348b25011242c483b8fdd177a2f142368bc0812701fc5928203040a02340518b730126008c21989630b11024e5dc8b73075a090c8bf88c7058a2eda03fcb251656024c02785910b2e01fc044811500d6019c2ab80cb043e307c60c8ba1183a131c29b8990843f013c03f8089022a0eb403483b700ca0b6c10f80cb00d616442cb80670aae080451e84c709fa02444ac44fd973a0b145b844c788ea122c62f421f80d616442cb80670aae08044b9897912aa024432c8940819701fc044806b0b22165c02780670aae2f2c0f080cb050a087a065c3ad00d20edc03282db00d630645fc85d70195087e044806b00ca0eb403483b705b604548cb84fd12e625e44bb8451043d01fe592903e809f131c027806b09322c944b3404f80ba2c9c027807f17962c942b4808920ee1dd45e0858909862d6c5b94589840608144818905004515a6027807f0d9a0eb403483b700ca0b6c1008c1916f211d42618a77144e0234074898e809f013c5e3437f80c61e92125c063100501fe02e8b2700fe024c044407f8076028c81f404f80ba013c2518b26809f2f2c313912b1796189c8088bcb0c4e01741db83ad05ba0dfc03f84c700ca465c027824b011a13f608a83b7074a258414282b6849704541d283ad05460234143824a809f01fc00384c703fe081402782a3011a036a027cbcb00fe001c02e862706fe013c263907700ca02342b48bcb03fe081406d82b309f915a62cc85910b12165c6068c4f18ca34f45c244fda32e0edc1d682dd09fa15a430a81910f2a3db4410811d16ed185608e8b7c8ad304745ba44c780ba2c9a0c8c0390c4a093a03fc05d1796189c1bf808920ee064401d807e83232f2c313819086ff0edc1d682dd166230645fc85d70196022401d8191a16219a2065cc1900c63094100806500ce2de45b58ba1098e0b2c3d18a110fc6024422c818d136101fe59d8b47166e2cb423587e080bb2f2c02e8c7700fe194c23490fa80ff2f2c63b805d08d2078402e80cb233e15a45dc8191058e2f2c02e80cb03220edc1d682dd08d22ee463b807b06fe41dc41b8089022a013c27e812d00da18543d1876f00fe009c0148b528c2b20842b4c477180501fe23b8b9300fe2ea227ec201021a20044bb419188ee31920bdc2c711a1032e02e8469179631dc32890fa80bb032c02e8bc08197032c0bd8c77179610cc4ec90ab09fa06447d7811318962ef421982050406008c12081ff01c60a8c3de4191886605ec4ec819100aa01445bb4191875a10cc0bd89d9076e0b6c5dc8205040613f40118241152e032c63b8bcb21561944352819089fb032c63b8bcb215610cc0bd89d917720edc0ff83ad040a013c03882db09fa301c0c844fd8ca2415a0c8c1250d7a07fc1028bf1189e302c4c640cb977205ec5e58c770c4e01ec1db83ad0112045400b80cb13b201c46a4819105b604b48178087232e47244bb881f16a1032e5dc805d011204540278bcb18ee01ec5b1802701061da47b680cb00de300c410882b18c9032e08a83b7075a2dfc09680cb18ca20041708614832305ec5dc8089022a013c00b8bcb18ee189c03d83b7075a276403a80711a920b6c09691c501061dac141819116ba2d545a88a5516bd06461d983ad06ce080427e8bff173a2ddc21684bb0156212c4ad8191130513f632184fd174e15a45b84643985e2dec2b4c4bb129913f61d683b306e60d1452a836716fa12ec4c1405d89fa190c8e291791baa31dc32184fd004e00a45a991c5106e2d9402b811522f20a0c5af81d300021da480a908b16da193c3b687ef1eda2f2c0448bb909ee15a429b8b5500da01cc7ea805c8c8713f40158bb5179605ec0ff8205180d13f63fd8643089e2ee40bd8c7709fa09e44d681251002015c04181ff040a302c5c149ad840201bc81e8113135913f602b83b7075a080416e8aeb021a044c04187691eda13f2575c5d7089e049440090208ff731dc4158bca8f7b26345da4643979631dc41586428197193433683b7075a032c809464380ae04540418769202a3db45dc8c7717de01743de85eb0c862da475b827917151ef62cc85910b12165c81084c109862e122ebc6430c96303202ec44f00ba465c75e44fd979e20845db417b9772001c04480450086011c0128c7702f6175c3fd84fd15d609f45c480570f7a2dbc0e68b81010a2e443b4901517152e066278b7d0232350a5b7c0070112010c0128b97171a2dbc3218b808f7b30ec5bd86430f792e464a781cd20de1e6a5c4cc4317262fa45bf8c330c4a04647b84b838ed61da47f4901508aa17ac321824f17e12bae0bd87fb09fa001c0128faf02262f044d6cbcf103b13048e047fb98ee175c3298fd51795175e2eb817b179631dc41580070112011c5ff8c0308e2009460689ad0c862ddc3dec1191701175e0bd8bcb18ee13f441585d68f4b192c3d245d784c2009400389ad0bae2dfc3f08b828baf015408c80830ed23db480a882121d2319227ec0070112011c1bfc48308ee310a0bdc007011231dc1bf909900aa19440228043008e00940068007001e2f2c313817b09fa175c5c48125010626343b482a31eda20840438b968baf011c0bd8055008a00945e5814d0ed61da47dc8f6d104204942eb8e9f17da31c44c682a3010d175e0228bcb0bd618941328b9517e1)))) (q (q (ReplayFast.packedGroup 6 0x2b543828b1c8c87190c7578ba1190a3eb461287551a5a26bc17c8a4f144627cc55d8ae3178a427c4ad4fb1949e03044f94c859d5e190c5d08a7313a7274c3a989ff190a39427d7c11b19790c7618e8f8787760a744634eaf871a3aba321c6431742061c1ef914c9f030fbc88a4f71a32240b27acc2e105ba01bc81e4f558022001c06f4c4b9896036c10283ba9d7b173c1fd822495e30f7c37885b90e5924fe1fd893e93a7274c5784eb78eaa34ba757c1871d3f0f4c819445b88b612b274ec285067526fe17c82f7149d26be4df82f3135d3a6634a80e705bd2e365c68734869f447c1a74e91a28a38461fd85cf21e1375e38287369b2f1c6481241b1836206ac0114b558e2e2d52625c3b1053a036c12cc04304b10ba63aa8d2c830f365c0c3875305d129ce612811301c10ba66128a7305d2044c06189ff9896205a3aac9ff14c5061e6128a7305d2365c0c387549b2f0e3453942e9871a0ba24ffc0c113fd35863698fa50de935761e0841483af1e443bf81d69a9317d437a4911921e24440114a73984a29cc39c8a8714c61eb458a4c4f866a18dc19c4a73984a109c1748c4f14e52cae202836894e7109c5784a3f85fe2caa174ca3f05d229ca214c5c90ac210a23c3c28b052601a47e842e985da0ba452742ad8f0e0ab26a1c06d036534f63298fd0990b1d045784c799efa1052638cf7d1eed31962008f5898bf196c3864c5b8cba1c3262bc765107d1d6e3ad8084985f10047cb4c25984a30bc17c8c538ea6313e3a08e4098970cb48a94c479f1e104a61bc5ab186d310e2de9153065a1cb261dc5ab078630de0a8820c9867019403482da985f309457846438c862bc2612c3db17420e3420f838d07b60ea41d59111084d307e1e88f7e97432e84578838d0e9a109a60ec705031e32d2214c4e508512e2e1fd85cf1716451260cc6971d112f9e1fd8be6981b0bfc1b34c0b846601b411a4c07904e20d440142cb9c3e353c1658e3a98070b1c7434bff8dea0cda5fcc3b1056d0fde1fb873b17d12fd6327870c97e713d42cd4bf18b920fec401819717152fbe27a918097cf0a5c16d8fab01ce1a545f3893e97db0a4c1458069209d2fa634c8b5117cf3d7c8a24ba197422c825f2c5c713612e8617c8ba0979f036415b4bc78ac23e1a5e2c5cf20152ede1f4837908252ea60a48ba88f330a6c15c46e78f321b9a5c2c3c50e39190e5c282f90c852ea605e82088c871d041f78a090786190c20a4b8582d62e148a98b20974f0f7c888425984b20cd2321c7c90f06190a061c0e114122c340618d2c97430f147aa8b14973b172c87546439412190c5864b97808e148a5c9c06500da07ba2e6c3ed0b992e36596884097173d7c1124b89848e2db25c2c73d05f21c6c3aa4b83a28a3f5c49f4b819f3e1db25bfc71905360eea5a8c5cf16a12df60cf902296f70bb40868d4e96f316c438f47a787ee089a082c5b107a21e9c1064103820a040a3d3cf9f1eed1e1e3d38786968f08d40578b4696ef1bd419c417582c605d401149d395aa0de44e94b759f1e10525b9cf6308292dc633682b88c830ec41d183b70c81040e081802296df08cc7c581b88eab1d547204b6d8602008a5b5c3db1f023e54181860e96d3011c2574b65882e2d9410d46419f2a19041dd4a3f85da0bcc51f4b658086037a389c21b082e010c38943cf85e60f3a5b1d11f06a92d7e12a828c96bb403469681171a9d2d6e0908d2c96ab0c0c1dd4b53886210cc2524b5181d2089a110c197044120561ed8814968f08cc11a806d02152d06023844c967700640dc45cd81d61734113481585720c6e18d83ba8fe31b9c40a87f0966f0bb47fd484b8b76212a598c4eb0a412cb63b38412879f0f1480383cf10660e6c3b38414965710141dd47f787ba1fda592c1970b920892575c67d22812b662d8916c952f0f7420b4a55806a3a62289c46b0a250d5e2378356947b015452a4a2780aa4692508c47b234d27be23d901e832711bc0c949d980aa40aa4e1c635088926c61fc9128822b188c08a49ad81fe459a3d6c5cb0f5926462e790f48f670f243d941fd87b644320fdc0351d3900de01b89c2827307ec09c40ad83fa02b24adc3cd12b51cce2e7873290070fd4401476d87a21db24c7c0631d79260e2d4913092f3121c84e49778cae38424b9c0671fe91fde2dd90c680c301843fb4967880220ba2ebc3d704310e663198398864b0c942eb45978c6a165a4b1c43313b125861ec9142902f16f48b247ab80ee205a026c04d0f55256e2d79186881f16bc207918692b3174c2bb85e2929b16bc2098f8f230d240e7f69077056d231e10d917b01bd212e20b821b015e05da399c3fb0e65207e2d4815107a20832404c26b20a5200e2e390be8c8716bc32147438e86170c2ec480187c24482214c42904491fee1d587ef873e0ae23dec5c9031a08923d2c4031f6d160625885a70b011dd612a82b88edb16c4107465993de030c56c46438186083a31ec255052518563828afe87330114159825e86af00b430b88090c7e185c414802d1022203c7dc9015087e15848da435586ae0e641aa45d7827a3a422ccc0552201165e025863c8b13128486445698072189421f44fd831a063c50f44c78406081463c421f808e038a08ac31704a1032e1a688f080bb01b4088404f80ba013c593407f87260a22027c07f009e) (q (ReplayFast.packedGroup 6 0x4612477c3af076a0d9c477890714d70ee41d782dd183630148c38c66920f0ee41d782dd120e2e7c60783490d3229b2483c347120e2ebc53682c71745241e1a3853b15a523be1dc83af05ba0ed41b38c1517fa2e9461a8c3d069a14ec53548ed98ba11c45a7440d84820ed41d7836723020a443168bf50e321c5c8be860f08660ed41d78367081a23bc4768907169a31a42388c58920f23cc1a3834d174923b65978c0508e23002206c433076a0ebc1b383a708d2241c62484212312304c5fd8b9f182210341a488eca31346248c9c34711e5462661686cf191931261d383af167f1c5420f874e920f2ff45d28c350ff230fa477c58f0b2a10cc2ad83b5075e0d9c47789070e0a30fc608834517612ce659c8b3f18c211c46244b39a3122ce423d8c44a31311b42438b3c97eb1c5c5fa51838aae1c3a535c2c714d546068c09182a30f0d1c8c2c2c714d9460e1428bc8a3031b345dd517f8d9a2f228bec7190e2e090421886390c1d448e1ec9122a2f30a9c127516d8c6a3d9a4cdc6810cfe266a414c61708de20a28b3c5d3080208ca8b2c02d0c3a10fa8a5c0350c46094a82bc2a720ad15362a690ee86fb0df484a514380ca029a8a0c02b010544de02a80829033192c40c4b7596ea3d3a898c5b30a41412e1eb904aa253174488451238e961ca27b3c5b30ad63d9a868d1850d121c648685121983e427c112511f8f66427c3de4c2585fa3092208c37508214446328845e942300ac5084a538786294a110c3f304412aee1c58aba973b0fe45ce49598b66256208ac03502290f261e4917c92ef01d44bb510d876e013c33c83a5057903ce03680f29ad700e46b547c387ea1f0a3cec06d0f39103e1e6840ea2030f740ba8b89067943ee2218901004532461e18c90a1eb43d40714cef99de120468450f5803205fa878c3e70775294e1e68a52a00f004400380e28c2b18545634c91988e083a4c5c6350899261e1f687bc92cb262c4c3900712c91e9e07487a68a23197c3074327864e14440928c90a17f3c2c67790bf1a1143ae1ef872ca1d304fc0bf50c184824302871c5bd0e5902d605a83ba94a70f4452950cb9f7e0a42480c4ed1201432627681bc947f080451f494d879a2532863c3c3041d3c2e7858f1708e23c8a860c245057142fe2378cfa9e1711f42448f0aa17719e402748c78b7a3eb405788c6a09318ac225435987ea0d625adc70515dd0d6682483588ddf0f7c377872c8247048c5ad4bf386020ed41818bf286730f745c48339066e09040ba46f38a4614943798448a03f0e440b9901ea133090484c50aba156211c1738844a1570bcc17688aa84b30964071490186022402288c11d064d14262888508a1431f54513509d814604c284cc2430511425e0718132968318c45a04faf87520e7c19e412186020cf208bc121022e046c64741219a42048464843279f5e353a18dc3270635048e0918125191d422e1d883a306792d6e5ad8cbca1030f740ff8b6d9f2a2db41dd4c7980d604c2164c2c9058a389a627c5ff0be61bd25ffc241048e2ffa5c2c3c518f22e1221dc25508752ffe30685fb17fd2dde6278b769677004459d49af906a1e3414b8403135d35764ad8f8f1ab93f5e30585f90df51ea604f8130859b173c3c688350f52089439b82cd031244da5bcc3d10f063d943b68b79017a3f5a83fc9b11f3a2baa83dc2fd204941be10c86faa0cf18dc37b4b91805a2e4282bc0850f2e093a825c5bb043540fe1c3838d061540f60838d42979f095c5e742158b76148a0b4c0d902d20852817c009000e0422083c0190026041a815c28b051202943344dab86260c446d546d98db20c2a814c5b90a41405e7da826b209a0db255dc19b15751f3e3e788029efb0f141ba89831efa405a813c389084d05560cb815488470e342114dd787ea375a5a8c3f916a13fee3a08ffa8e3f0f1438f5025852a0f1c1ce472187961c82811c0090032060a07ac3d701e9407e2bc8f4ca01b0f8c1dd4ffb85f239027bfc3150f1d27ce4f98f7e9feb0adc33686330d113fce00d8015020d3f5e33c82ba9fab1b5c37b4fc78db613c41854fb784d6100c5f34fb584d63ec62018faa971b0fbc5c64f9985fa0dd48c14f878032037275bc3fd2101375e2e38dd69d5f0f2c5754c8593a63e7c4c1484187a22102596c37b188e1eca420c83910820c545964c538482090c1454c4b88023e62612c18f02a92f16182836a974310041ea842497071b4c3864b2587fa0e1c2104b1d8ca2183a571c6d322ea1c3256ac7a50762202218ac3d106292aee18288088ec313b4275830a82ab0fd4382904b1005052e0a581550ec129ce3178fc6949f2c542678b0c9447427c49f43158f063d947bf83151eed27ce18b8f7693a70f242d5815704190c662d88157063126fe3e483e9082526be1fd8b828c870fcc59242e98be61bda171c01302f9061e31486f68187044c612818717421c541ef82e305fe100c06181ff0b7a3e1a061c11305c60ba46128381137e030a174cc25030e0b8c82889bf08060bfc0898ba10e2a0f7c1748d2d18a63ec218ec43708621482174c25918950b8e5d082e905c6274c5d082e922a616f40c38643080e08041ef8715184a044c18e89ae85d327cc5398c25137e0ba24f9c38d030e2e841ef8643080e452c5398c251d6d26be0c38ba107be190c203841e8eab) (ReplayFast.packedGroup 6 0x406a5a9c5d30b6e178a5a6c5d30b352d0e785847b0922121c7864aff88da11e46784ac3886210dc81448e189fe0c5c4704971890a33f2471c74111e9227e72a8e6308e2331243fc4a5112517662038234842f129410b85b7110613344434217894a1c6c561897110fe17e4010800f0c16085c3c285750af60ed41d3814d0dea1d3c449841703060e3419b42178e361294561887f0c0e18042f090430d4217442ec889f042e3a1c35e8e3e913f181c30086a1086639a421986bd1c65085e2198431094e181c2fc889f110e247429a853b1ce6371c35789731ce2085c8598416913f130c2608d57002e0074471810890ff2a7443f85b7113e181c30084330d42241434b8e68913f2a7421a8437113e2bfc2cd4971953a2b0c2198435086e2f7c73685e712e221fc2db859b113f174c44f4971886639b45ef8ac30c0e18040108017086a182c21b857b0ae2224c2db859b0e16174c74786a1036a3a246e884c112e1227e482889f167b130c2608e9096732d4c4844aff920a181c30086a10d2e2f42561c1ff11252a762198aff153a2b0c2358bc0953b10cc5e1846f153a2f22561cac3086a10dc5978b358bb617742cd4b2f88662a7431f4aff886610c45df8e611ca62ef423987851ca912962528aff164710cc2188b231ca611d472b4b2388d612047324aff953a1292561c433086239842358e6c953b11a430085f90cd129ae5358c1e847f0bfc1ed912c847b08f411f839c939303ac49f48e3802e10c405191728bb31804305870a894b24242ec84a48f0b17742ed8f88894b12945618785126e15d44964785894a2b0c471855d07a216c449b89330af613944388c3702a21e143f4850091c715c449b45d9953a24522e0c5c10bb123761f7841290a72b0c49b44a5958610c421984a5094e081c38d85f90042003c30580a5050e028c14288dd10a6030c47186f702fa3214293892891bb081c38d86070bf20084007860b003a27240bf86f506761a2406e8aff121a321446e4aff953a2bfa471c8530186238a57fc43115fe12f625e8e5895ff10c469845c18b82248a561c9150996248a54ec4bb097225d2535cf9f109d272621884370b66272429189d98dbe052408249c9886210dc89849759702213a483c03b16d123be30f9056905319b433882e0902317cc2fe868c80a7014c408481380ae00ac4ba48118056071c042480f87ae430a3eace35198a04646a94031897600c231fc63f1cde11d473145398faa371429c8e6a8fab14dc29a8dce8e5f148c88e85248d5b187c8bc463f891611cc73246398b661782319c64b08ee04944ec4613807210fa2f8c5b52245144e1e88f91109d144624e8fec8a0715d46ea4455887a1f5489b44218e3246f21abc0570052073404241938da22d820a5c14b0be105360c98241029a1084319865f04f20d5c6108c230e321ab43508c2686af09040a684210c66197c38c83570d861adc3508c7c8327064c5e144218e321c5c219851083274604594819306af053413c8bc88327053438c87170c7e11f40c984310c7240b41ab87190e2a184c21086b70d1231f2210c7190e2a1a246114357829a064c38c87170c7210c4816847d0c7e015c407901508aa13045e84193829a09d40c98c150d961cba0c9c513029a09d4409819318521b2c6248c8a8327015c38b87150c6e241c199819311de1dac7dc86f509ee10820c9c357005a11f431f8057039a2c8c41481931022203c7dc901508422f848da85a709ca140c25885c51585241e38b871520cd0e6619983989027144c62a8637029a305c38b86c3189a1adc62891912365144e5df847d00ae00b486988130ede144c041472f9892310230bc3990265119638b8c5e8843185c24490a2829b2eec366814c881b3a9c809414d829a0a0c5e4414d829a4604148414d88ca1cbc20683a70b1e0ebc1da8595048218b458e814d0c9e19943268369120e2a742aa8c49084229ac57f89c9158e0de456e4aff8e2e0e9c38a83b50ade07745bb4a9d98921c545638b0315fe1cec3828c8c94d72a7456e4907876a0ebc1b482410c5a2c7423b8a6b18d10536120862d163a1194397840d23021c6438b83af076a45f43078907188a3014016814d16722cbc1b4919318d12cbe38b8ba2829b306c38b814d0e161c342a481a9166a31820a6cc0500aa31a481a87a30ede0532483c90708e22cbc59e83b5075e0da48c9871512761cec6248c12967b30b460891910fc2320a597c90708e21c5c385870d0a5a15240d48341165e302459ac1d310e12cbe87e8818920f1c5c600864b120e3164385870d0a5a15241a08b39212a420c8da4907966a3002232c9070e5e10348c08241168618b4597917d08c92cbe5978b3307720ebc1da864f0c9a0da45a682dd230e2d22232cb1d167a2cbc38c87170c1e2e7c5a6846516722e8e2a4870a88cb192c03187170e1611943864b9f965e2cd61d783b50dfe0d1c1b488f2963b1c6438b843316391cbe59a8c3122fa241c61c864f0c9a30fc61e8c490e5e310259ad1810522460459a8b9f186a11c45fe82410c5a30545d2864d17452e9660a8bfd0e321c5c307919117471f8461e4b9f8e321c5c1208433120e30e43168b1c920f4604330829091df12246e9440d876a0ebc1b391810772163c2ca829117ea1034326865105ba156c4778c3f182230b45d88c83068a))) (q (q (ReplayFast.packedGroup 6 0x20862d2874315e610da3fbc8710fee054449647f790da07ac2d28f4f0f061ffc2e0460782f20ed2300c48308d6330a04ec09d1212180404e85f90cd22c8a21bc3c311b910ce2628922842f4644219821717862f4426089248857085c21b8924813b028c04e811308d210aa218c06110e223e41bd88e68857018449b8663232210cc21887531169027604e86010042005c007860b109a15d42b887f70e2a10d40da870b0856176c3c2820d07660eb40bf836b10ce21a2215c7f7013a181c2fc8821210e10aa410c5b50c02182c42685710e16008400b8435036a10cc21884a90aea11a4007817f10421ca47eb886910ce0db417f8279066921a68c884331cd63a1c6678e4f1b2613040e6886890431804305870b0bf210cc007843107420e7c7fb836b10ce39ac72f8ccf1c36393c6c9805717211fde42685710aea17e430586f5104221fc2f285b717021fda43fc5d3170216e2410c0610e9d16e60108017036a374421b85b9114502760308821013a220c21a874e813b018404e89370cc611a48c88e89022610cc218888a813b20848c8887f08d217e4219860b086215d42e98435095217945c086f504fa16dc04e8f491e6a3b443f08efe904321fc2198021002e10c444788bf126e15c425481b5104122fe234811300c2464421984310cc622d6744888b9cc239b44458cd0911f21fc0308021002e223c0da85710ea5223e21984310952208613e8cab08d2044c8c8843308620a0c09888211c4232ec7118e27111700b440e4821a32210cc44588211986332c3f08cbc9043464421991410ed23db44478e69104238ca447c017003a423c4c7488ba32210cc7048e170fc2383a43fc469236209f4141887e910701843a9487f909a044c030886d0ea6018442689370cc610cc2188e411cc239b47168cd11c3a018c17a898c90db018447c42c981ce0b22403cc7707750b2e1ff8faa85930b2416540d781ae0ada34ec3d51d6d160e1e68c368acf248c42b89c9114d156e1fd87bc89bf1cfc43f4437a32210cc73684c11d1107ae43885671259018642980610e961ce45a64061909a18042198021002e182c21b801d1106160c2da80610d3a0f548858ba1084a044421383fd02621c340f581b30ab62e0426f469d910616d42fc85b70c0e003c218801d0d22038c5c0869d1a8246a47904061910616dc00e800f01ba16d42d985f90c161bd42c1880710da0182403c017003a442c085880680c3181c2fc869117021a740308f46910f1b2435c8f40910717942e88b9f11060ff48a448838c02182c385919110ce3a3c35c8e86898b220c8c884331aa213147344883a322130c2608d5689bf1804305870b07aa442c21283fd10ce137a436c6010c1621342b9870b0c0e17e4345869d1d06409c43344df802e18047e8801d022246442198f4b1e6e38146b984df1da5219e47987051265201e5ae88568fd71fac5e347f7813a3a323f9c3d722991f7e1c48f9a87030f4c1c047d787aa312a2ecc1010bb11b8625d84b91a6d1a7645a88bf0d02246233dcb6104f63e6a2ddc14d07720e9c15c431d8b760c72331c74911f1191e0e68d788c27261c7b1918c8b7324740c68868894b221c25289248ac721c42b189328adb1bdc3fb86f489ff441c21544cb8d3238ea215c68d227908562188437042908761f2821c87030e0433143b5886210dc37885b90a5109a62388cc684a710c421b85b90a45083638a81ff0b7a3e220c9cf8f04190186030809d0326224a11cc3c5176d064e2dc84a51275027604e8021001e05fc0c98d9500c216d4134823904a509a6494815110d908e6265823884a724340a88866847321a40a8891a8327018404e85b5111e220c2658886813b10c47308021001e05fc0c9809d1115064e010800f02fe1294497809d89fe3652030c06117ba3e22030c3b5074e053404e8061032608e40a68bf70862317421b8b990a52238211cc14d17ee07a4620831311cd064e19e81e9066d01862188c5d029a0e9c1da8021001e018427b84ff1732060c19b81930c1618043858c8d12661c141c188f2832714b41d3814d076a018427b8021001e10c462e84ff1732060c19b88cd0c4210cc635871511ea11a449d86e10326323432382390fbe20648da8c1304f62d3a11cc43118ba05345fb803904721c5430385f908563fa440382530cf60a8c3488c808327180430583830e19018604e892d086231740a68bf70c420e9c1da86010c160184186833704d211a42b686130e161f5c0c98c8c84d324242198c6b0862317423788ed050e31ea030c8e7029a2fdc11c843118ba18842198c6b0c0e18042158021002e182c1898c4111ea11a42b686130e161f4c7f58c8d1eda405432386d100c21fcc5d981b906c20d04609806304d240c4160869d0d56321a47ac909086631ac218846b18b923360a68bf70042003c186831703062e6204ec43118ba10dc290809d18e521463c58580909b213459786010bf210cc2188ba30cd110d62da8715086a10dc59c484d8c0e18045cf86a10b6a2cbc2fc8433002e10c400e85e70e721d2c33484a704fe410c08482df109a23d44518851119a0fbc5f4484d89ae1334426487f90fe24ea5d1c0a3094d2e7e5a68b818e7624ea5a6c217124a133448c4b3984022d3245ac67d0cfe22d2597cb2f16712dde29c8dc696d310047494b6187fe) (ReplayFast.packedGroup 6 0x218a060c85f06f2236201cc1130c1217ec0068015048e090400d80c110ee00e436f80c5066e0ce41ef80db1a521a2c69b88bb04270a9c69640c591ca00e443b80c102260034120801b01be03120b5c1ff0e2a0f947ca40c59a520c4c697403990ee0304062803907fa101420181131fe60e7c0b582132132314c23481130c12180c121824a8427044c12182410512090c00680150036029c10c836682d7044c7f9839f042617ec121800d002a183400d86fb06624264053816b06cf036c6958d21116a34b2198c24304820a2423481131fe61824301824318a6092e24d86a30662092c6a78d570fc23542125c8b51c76092c71943319c3e04746a6421382263fcc2fd800d0c1a091c120801b066a1bdc8a980db1a5234bc6908d250622226201cc0c510ee030408985fb04860034122860d048e090400d834106d20d9c10980db16b234a46958b571a5e3ae427b80390a3214546928d311a4e18944a787950f363db47f59095087e34cc234855280730304089800d0036031410980db16ae091430685fb16b20d0443b824704860da41b383bb1d7234bc69582411a5234d401c8d250622074443781a91e9a07d41b7837d1a6500e627b83310a3e416c69881d90072189464784872142428a109c24310ee091c1b485fb0c1a084c38a856c842707fc2fd800d048a0054123801b0cc60eec1f29054818b21dc0608113001a091400a82470482006c69c8bd31c9a2f5470c80db018a0ce471e88cd0776084c6c88311115a0bcc46c48cd848638a420284031fe622d46ac4899913203a446048bd8622239245ad0ab058a231243bc113001a006c060838701be22ec47b82f31a59216e456885b029e21da062c1ff1169030645d80c101891a4634b891e818b22ec30485fb04821a4445f40c18182031405e88bc917f0aa470a82a51c710aa615582a91c1121ce43988e906f623ea45ecfad110122d61fe83d71f291d1e3a38938914f026c12b82889147194486a4893933625a433e896e911f030c4c9488b95fe33b206ec011000e0372441c4012291208e411822490d30044003886890ff05cc7b348718b521d723d3c3ed05da2dcc3d3482f880e20ba117c407020208ba436c407109921a62e9864101fa08c2433c3d70b6e335420b87e9a2ce20044b347bda2c61fa43de41938786064c21b485782921e0c60f42398e7a08e2429c3ef077e16c439e8b2c909b174c417800f0465212e1f681d783ae0892410c09f03e920261ef87288853063421447e98fd21e42402c02b00aa27dc86c434986920d1476343479bce0d1c6ec4455805a120c22a4801815e010c00747ff8b6a174c1f2841719aa45ec4178233015e003a3f7c2970fde3eaa028c05118c51ff603884608fef011c5a0844d0c6a1cb23e6c66f016612ca3e2c4771d7d003e0078f688f3b003c87d4339801e0ce23c2c00f22011bbe00786ee8e87003c5c446ed801e2db2331c00f210105d600781748363003c0d84641801e2df2081c00f0205184e0078b6a8c1f003c320460b801e212a303c00f100117e60078fc882ef003c0bb45c3801e449a2e0c00f0f3916e600790388b47003c37645a1801e183a011c00f0045167e7ee85678bfa12ca08dc11b18d9158e2b18cc308da33022b1c48708f6394a26fc041088d136e4138835173911962c7859508ca460a263c4c70cfe19f452144c7954a1a0452343c597be0ebc1e283a7167d1316313868a894b01548a04433829a2f8a1e2c3c51775108623b8812878b0f148bf440d85ae04c21e2c27d0e320ee41d78421078a194420643c58e321c541e284330d7a1b1c63e4435858e191402a8d4b228110ce61386af184510861438bc3084210cc23b8b330d7a2d22219c3b9075e0b742158bd088631a5c34c8a7c88571a6434b8a76878b189c34443b5827e3e2c1cf8416863b0dec309425389d215ac290420b82a2082a11ccb371ec62d4210bc00f057a0ae40578fd8842b0a5c3d2840307762024027806d0cf2018415c420d87620e8c19a41eb801e034c856409d9b8232fc0e08d8280c3003c26380888043002c834401d973a3d7c804400f801e214a00bc53b1cc5003e007886d12121d0454e400f801e15ec426400f80c2003c00b8663126d005e007809d00c2005c00e8021086a042426288e282f30e9485d872a80432e04007c00f126e2a744338021001e24dc0bc81ff109a15c40f58715086a1e142dc41eb909a085c3c2842a82f3219c0078937013a005c00e8179086a04242194179894a133c48a4021920a133c47f400f801e224c010855d02f20c740f541798042157410681eb02f20852106c86d004202742fc860b0ac61bdc218820d0baa159c47388a70f1a0efc3e3918c8043018447c800f013a224c42b887103fe08e449d8715004224b42cf87430ffa201441a876704a60efc1e088e7117a0be426d88f31f06234c5ce892284a7027442b8871047224ec010892d0b3e1d0c40287670e2a003c44981ff07de170c802841305da0bcc218837911a622f47c188f284730fbc2e191910b460f143a19005100a0bb4179876711a622f411c8fb511e50086007889307de181c21888e7077e104c3e687c50e86168448a400f80c2081c3fb800f0b821ffc3c188f909be20847a7843102920ed2007c55d09be0084007825315861bc40be45c18b4a1702433c09d10ad)) (q (ReplayFast.packedGroup 6 0x182430186a105be039c2fd86a902f61a942de910710c61a343a983850e5905ee1f3839f0486091412083c30662253420980bd0f8e0adc3c6883502f51aa64508f6112151a964428f6110e917be30486030d42090c00a801b02221a94164c2c90bdd1a9646584cd11911a4611488f68ac7180c2fd82430482027c2bd85628cc70dcc43144ff824e0ada0bdc7471129052e19888c8819705e472082431c5a19ac30486030196061c351817b1d11032e3358179045239044318373048638b41cf84ff07ce18243018245002a090400d80cb0d4a0d1c0888e89056e052c16388c9017a2314198c5af1921032e0bc82431c5a0cc43018015003e1834201870d03663a3c0658dd08663144c335817906610f6634b88ca866306fc3048603048609047168e1d1c82027c668802b219a3a2409882d90d4908a638a82c5045219ac20d8862858b198c03f422987b21094198817921ee0ff430486030d46090c7168e8904520b1c7204229802a007c44b88c3212606cc162885c82f31cfc3a0893502f223dc19888a482f305e439c87410bf61834114909111ee17c486786fa82f316d439c817884531d0439c871511ee247c49883d921ee1a447ca88d107fa03c411488f089ff19ac30485fb09fd1a6e17786a9228d19ae2898854870b310c1c283948c370ffc33145ef9a9a355c1638d4e8aa70be417888c48a27135c48f4397865a0e521c2c5fb0c1a455c83743498d322312198c2010e2a17ba11bc69910f1052e43c8875107a2212082c105072e2242082c34901b722442a98939020a036c3a0814a844b21bc1bc88f08297102c1208225073e0fbc19a823681b724e4289814b112217ec006801f0c1a036a082c9390a26052c44885fb001a007c306838501b71bdc0be8f6701b60cc43a08104870b24e42a988910e820e122a9c8910296144c3a08373081621bc43583ef0f3624aa289c14b055222441c885130e820e5e1cb89388a2715cc83243979256321447242378b620f0c20a823717090e161ed8224859f0a5434d82cf1f090ce685d90c0866b090c1228347231e0b7211bc6df0f92215c19d4225848e090419b89d9066906562e98232829722441e18603046e1834385833907de1d0442189391262171c112814b10de1e6c42984370a2621143e3861b106a1cd489a866b0e061c043f8414b8b8e24e42d888430e820fbc1e18237034222948c688230a2621140c98c910f8e06240ca861b0f1a20d41c282270e66451447280ab0e061c04335814a844b24e4121824706e60db41b481890aa60e7c2028397114a23947bf8224872f091c1208396867322443a08339086e1f1c41a887686731d041208939126223c440183790e0a20e443d83390f062b6445d487b86e621bc1b7885490ef24c440188f090d71d3c848484b8f8e1e3441a8746870b090c1238241070a30341cf8397866a05cc5ff42ab90960dcc123824102920cf41ef8e09072e1f243c18f65112224e43b6884f055622ea432c5710bcd212e1238241066e0f7c42548638c06314c2fd9099014619a2430c6390b6642f2425c07f0e9e3902154c2410c0617ec121902a842722fc69b82a904251be61f483eb0df2061c4614213842634a2422cc7108251e6e1e18c4718751d1e49f8e9922891be61f683e91135061e1218245080e061a1e4c85d079221e22b6c88110ca0f2446d45638cd20a321a4c74712690cc6198856d10d50cc6198856311bd08762de821c8183030446b88eb06f621821a3c34711560bd4462434785d60bbc457407f8df20e34306807f07fa180c38688630df210041cf8243048e090419a879b213221144258349068e37721a4c34d06923b12425ced70692379a422c015003e07640d9479b8df2212c03f839f048e090419b83ff0f36211445582f7108d211617582f11089218e03f83fd11e1217e39d89b08df301fc37c840111491be603f86f907fe234237cc85f00fe0ff4478807f07ce23940fc86f890bf01fc1f385cf0f1e089c1ff86090c06090c35582c890b31a7c07882288df30bf481288ba858b062c6e8407f80fe1c541d384250e9a01fc1d3842511763d6c2fd807f0e2a182439c83c50d160b142fd860d0e2a1bdc2c7858718fe1be406d484b871a314a03fc00d048a0054123801b00fe0f640b583bb01c602223cdc6031ee60e34051909887a72ed41538bb880ff22ec03f82c58cfe1a0448b40db9272036c472418782020b6a03fc04f00fe3e5206dc6e3125501fe03f83d707a6036c425889081b71824121800d048a1834120801b18a61e6c0c384c501b6049c71c8e491c2a389474082db1aaa0c4c16288c090970f5c1e9800d003e10741438393206e23942fd860d0dee090482e886f029e36043658d8a80ff0f5c1e98243001a007c120828900fe40dc448886f11ca18242fd814f0d16363203fc243048201fa3cdc609098a18341208d371c92385445f8187115a0c4c7404663848a091c1ea90c121760eea2f7c40107b23e522b6c85f02ae21622b1c14f1111154e1218015003e091c0da8b2b0371147e2b1889e862b1e0c7b2831513e6382a1b3c37506cd126e30485fb07c210fe34490c086fb090c12385ee86df027c84c436796f226fa19cc5c70e7a44d45bc8838866305440a9887a849717240c6884a818b031423b84831b61031664e846b19350306060837706ea) (ReplayFast.packedGroup 6 0x356c6e78801006234ea08dc0011cbe09fc667827d1c9e09e470d811b0906348a08ec47106ad046e66781251c7d00060008ccf023639ec08e827f1c55047608d8e7b0002333c013c2850215000608d8e7b023e373c0008e6b00ea3fc2000c001023639ec08e8e1b0506393c5ec804b023e373c13c8e2b027620dc73a81d304822f6c23d81fb1ab601b4400800f1a7602dc0138ea90fba1da42968f6d212a0d040de822d0a1e37520fdc11d1c36046c73d800104f238ac41b8e7508f60a0c72781d31c7e2eac08c8eb50f45047e000811b1cf620dc73a811d1c360a0c727811f1cd613ec13c8e2a823f000408d8e7b0096359a08ec0b50002046c73d88371cea012c6b38e6b0b2e3a2c0fd8623005628441898e9482371b3471f410b886a386a05fcfed051502d621a8e2a8003000471f4065821608ac05a400184ce364c0008d5b1c7e01947358589199e00a46b28e2b049a386c7f880751b9e28f405640659c7e019413f8e2b049a0a1470d40659b2638fc0008d5b023a130c667802908ee02fc715827d1c9e0d5c032876b0bd63fa413e82791c9e2fac70d406588ee046a000c00100da0194038806f1b9e333c7358e2b086a386c71f8633015b0a0c72740018002386c05685111ce902b67f88e6b1c7e000470d8a59199e09e47158d93039e00a402a855d17ae2f6c08f87dd08f6373c29685330a5e02143b48f6d23363a1c02a80850ed240548188f6d212a0d044c782c11d5a08b411582c3085e08ec07384bf050607d40dc80f3026a04cc3ad80bd200202b4183859d0ef507ee13e8e4e8003364c21a8e2b1c7e18ac00081fb1cea127413f8ccf024a09f4727843f2376364c7278311199e0924745833b14aa250c02b81ed20da39aa0fdcd93086a38ac0008e3f03f6108413f8cce8843157403d8125091a073c4a2827d03e907ee2ae8d93000238fc01a84690942124c6678e6b024a073c3e2881d0ed63a1c7f482d704fa3d34727894105d607ea000ce3f0ca6090c01a862b0226108473a800108d212842498ccf026639ac0e78057103a23bc52a8e871d063a2c3368b410b461a22000c4211cea38fc0008a59199d0006089803500f612340e78133000241dc3b58e831fd21ab2210c1131c7e127413f8ccf026641dc6b28e831cd6187c1538420887f074c0e68e75106e364a21ace3f049b10d4667824d1cd601ac36687071cf510d624d8e5f090610fc73d849b1cbe189402a8125086a11544c68e8709720a8c0438e82887f126c72f824d1cd61b0c21f86b71d060b045b38e868937099c12690a51cd510fe02a84890b323db421f424d849a126c23b8cce8937093424d846b1cbd126e52c8266849b126c1268cce893700ac133864b00c61f840928e87094a19343b587691fd23db43568265172a3a0a21fc02b0c321da43ca808305ee093a126c24d04cf1b3473d424d84ce356c21f8d3b00761e8409387951ad6397c25090771d060a1c30f86ad054e393c01a824d1b260c4c6b48e8a887f00c452c8e5e886b049421a43eb800e11821ecc3e521c50f4e005800703710d6e1b0835b028d0f2610185c322190ece14b87a4870b14c43ae437d9b5a0704674436f87a6013a1b3c0d709350c761df831c841716ac105434988f62bfa1a3c37718490ce60b587fe84a716cc129431b8e823e02187c3172295088e2e78222842b0eac10a42cd87f20b32183cc0b16dd091e2e387c2848b0ecc5f94225877e3e620a6c14d063508561dc860e82f70c1c36e40d787c60ce4122824701ad030645d8245048e03041ea90c10cf2013c0bd80d7819606d2060c0c11176091412080d721820aec7ab83bd07c60f8447b88e5017a224406d88d105da0fac42a836706e608541b78872842b07dc05e824304821db43c0878b10663ddc18783130f7e0b0c70340d7818222ec33c88f7042a032c06b42158cf2013c1228247036a035e06b82ef0aa6211a0dac7152019035e11b83db11ca0bbc120824501ae036c44888d5119e213c1a4883111861d941e4838b10c5030606088f71176186c38a817b87aa08da060c8bb02f60302082c8e506f621ba060c66b048a090406b889104860f0c0608347030e09141238241020a1c541f190c1056e228433c80bd0b5e013c8788c90820b0f0c120818711522de43e488dc81830dcc120824501ae061c20585fb0486003400a801f048e314c84c80a3078a0894060817d042a0df482983e3020a41540da854914b2149a112c373048e0f6c10a822482f722ec335817b0482091406b889082f719ac0c386090c06090c122817b08061a8416e417b82f60dcc1b7417b8c1217ec122824102f602f415d82b707c61a220bdc6f90786104c3e4878319220d9c2ce817a86cf003400a801f0036324419885a512210d261e1836681af0f8406b43479096463211bc6090bf610fa114c74111ed05e62bd904282970bf40aa40cb873e08a40bc866b0c12180c0658187080a1a8c11b86910cc6052c71d84cb07b1052e1f3839f048a09041a382b7017a0bbc0a542378c12180c33581870d4608a411b834910fa38ec8838346846f1824301866b030e1a8c331838510f208dc1778e3a870b19ac0c382290c1217ec30685bd220e0d1c3468e2f0e5a310c837839482f7005400f809f22a2158c09981bd175207ba065c66b02f208a41cf80cb0d2217bc20186630486))))) (q (q (q (ReplayFast.packedGroup 6 0x69c29844cb81a2132a2a4c6870df508a618281b481b30f842c284f10452105c06c8182846b12cc30285fd0e19035e2ea8407046a08cc0d680d68a6b069c8894533946e1b8c50b4531833a008a297c999099a267226dc4db1305149e2dc83ba8a2711742ab420d841a443c19d45118f9a166a013c5f7004d13ee0098007030513e60e08dae89cf0c6c5894339880e0ce2265c0d90045130e3438685007112fe02081f4897b15dc31c44bb873e2d1a0b4c3e102d1126e7ce89828927172c5c644458e2e3ff221fc2551ead099e0a3802282ef16dc0bb400584ce001221ccb0b1342133c589443594722a148048b1288670f54592442f8b521b8c390442d8b621eca210c4311d111056203882f0466066406b441387fa0e1c750440f87de0bbc7a989b087eb1e3c75e43eb86de08d21e4c3c3032e172441143b5808e411a1ccc5d516d210047d69153036208ca1b7c0fd01f2008a1b3c0b521710d5e1f285bd0fee08740258597089a18c41ec434b8b6a1d2c2f140858ba202121a1c45f08c217cc0038448866b1124129432f8aae196c19f417787c21e24068841701b205da190c447088a001c55f431f8bea12ca153c341054d0c4e38780008623010403580a6858b0fac22342c38ae201642f382ab8b6a1d3a154c69717190a9e387870500010a962e985b70bc9099e48984cd1241098e2db85e084b719f4427424d869a20120a6c2af0299092602280228413311c104424384860ddc1bc8a94848726dc1ba89c0848301c440640ef8b6a1cb2055c0ab01dd03c62e980f1046508ee0ff83b50b3508de1f288c6845b223c54d422987c2086a10bce690a6a39ca0fdc1fb042e26a40ab89c4842f053c0a989f883f7278c4da8151153107ae18b86e704a1003600683c8836300344004187801a21a20bbc00d10d905d6006884c82d700343f44139801a219a08fc00d042d047600681ea801f0034007411b801a2c72085c00d0f39041600687848207003437740f3801a05d2078c00d0361036e006864081af003408140cb801a182a060c00d0bf102d60068176815b00342e140a9801a181a03fc00d0b81017e00685a2807300342d04023801a008a00fc05f213500568538728801b003400a86090bf60d9c00f868b0e9e08a41208e851c82387415380c0803f032c0b5401b8b6e454200ac36700fd0036006807f07aa035c11b400d912223dc01c810b002a006c05a871501b62ee405480f304823824006801f02fa22f46c040a98786036c20a87c90f06035c006801f015a05f46c0885b1aba02a2056c0db078610543e487831c82035c0788723015a0aac5ba40f181ae003400f824115e205fc0788d81218e21bc0a888bf116d036e38a824101820dbc06d80f387be032c7ca40db820a03041e18413129a1f243c180a8816b006c085801501e5006e08580b5002b23dc006801b01b6035c07180db0e82005404480d70e2a003400f824101963e5419a83df1c8234b40be8727117e216c6c0410b821623dc08d915f0cd5046e06d80d7001a006c071410b91ee00e4154889106e624d42898855016a169464880bd22bd03ce12087511272390470e80c1054a0a9c4ba403981e600e41f7807f07ea23aa01cc07f00720fbc42483fb07f222740c388c481e703cc06b82a307ce180c2fd8243001a007c30682c51eb60f54212841f0e720e1c81b86f701821c345c78c2908662fec61683170696235a079c3ef11ed03c62d285ab124d02d605a88f681df1b8469840b58e9224d2056c88d1172103c48740ab8dc212f2054c56d121d0216274856b0ab10196078899c80b315c4831405384b61d0a01fc291007e0a2a028c0751f89001602c80ab000900de18f8fd480630c148a740019c7e000413340278c0a1a32000c001199e00c40138e2a800300c4715810b015a00c471580550002397c0168bd700a2386c02980370f3e1e8c7dc876f0fc6289c0428e75037e07340e38d931b9e04ec8368eb11cd63a2c40c90310c42171421e90a30962169c27c87ea80a700042418e5e806f00c471580550002397c01680370fa61f6c80a8771144e02140418e75037e071c08980b51b9e41b473588190a5a03ca01bc0511c3600c471580550002397c01680531cd601946e7906d1cea25e474580370bd6187413280a91d0500de0008e5f087a00dc25c84bb1b263a0c1cc8d3a80cb00c471580550002397c016834515f217b41318645087a0b0474388fd09723a0a029c0511c3600c471580550002397c0168bd917b61fd44c790951b9e0b041a080530fca1dc4513811d010a020c73a8d93037e044c024813b1d623a2c31090a309ee060c190832f00ca02d66ad81191c7d019603680652079014e0188e2b212a0d0c4c782c10fea014470d88192062014c74188fd1d0e466c71f40538b8a01540008e5f005a08ec5eb861d22ca10f427285a70962014c3e0876b0ec6289c29f40a9858200c471588fd180638fa029c4b10b8a373c12080011cbe10b45eb84e50872169c3e087630a7e00dc6c9805300921d6405480ef001e356a029c4e702721602028c0b50063000472f827f199e120c0008e5f04fe333c016827d1c9e38fc13c8e1b00621dac7dc8fe90ad21ab40c88d6309ee3a0c1518e8b20fa021c74786bb1d0d00c608d8d930002397c13f8ccf005a09f47278e3f04f2386c121805100a6) (q (ReplayFast.packedGroup 6 0x3b61c587a109960694137406581da01921b6c65306d91e8e3d18a068cc71a4440e86628463036c11848238be6435240ec14f02a627c2033c0fd132a019c098476783e207cc04580c08db3006436c457981b601720ccc57903311b661c8815f0db116b62668a0287d316b4419876705de13341f489ea903313344ee48159ea20fa2402c2ef0fc52006296871e87d30efc1f4407981fe01e23e4c0d50f9108a610182288c1b051418545638e2a1832106c3db041907ae1018562802b1c5c00a4035806a07aa087c10f16211ffe26e8a328feb457c3f8c7a90f8f1f1c0fa47038e0628e2208ca8d17e22ab20dec13b03790fa61f484108fdb043c574428f87160a3a21bc4831a05066e0cd843687db0dd41f6451d830a080c28e44db933a25ec26d89a48fd71b8c74647e3877e1f8a3f4c38b22b51f961ba89ec8fc70dd40aa4751892a280a1f6c19707d901e6046826d00f10d2685f875116860d244b847dd9fb643523dfc4771e4513e627c87be8fb736540e68cd08f9f1994333803885bf3f043e782de8fa716f440583d88f9f0b6c7d18fa10cae08523e4c29707b646aa323c64719651f1e0d881f286cb3efc1b2401d803a2ba23e2c12f220604ca3e1c10f15010ba62ff82e88f831c14545430b8db60c2a27cc4f9039a071c6bd47bf996e33ac0e18ca68f471c144f64609854e2b5a2b7c70513090fc65428359854e29b2173c2e712d50d4e2e781970e0a0d62133c56f0c11079617e83f1204a0d4a04ac09503ca099a3d0c19b17891e7e677879d88fe122c2468cf08f3739c466481cf1b191e560368ff900b91e2e6c48d75039232523b9c04b08911dc673b84811cb1026600488b2811f026404780228e4b1c943f68dd68eab06940cd80ac8e4b171c39240f381e6454a1e3c6731ee1089e1e38295044d1a7e80380e301822e5a21bc30502c244621d9c04d05250cbe04f8f78810311a404042478ee22c3210ec3e50b7a44fc10e423d865e45c2117c70f0eaa00020c9c4b10d3e064a113c69f048d066606081ee832713943b98dd682ab0fbc3e7400583f2001209bc2fd06ea0552063c7411c821d0417786a7183229fa002c5cf07861d041f78437171a1f2434b823d0b9e0f0c2d783ef086e32441f681930f8e031c09b878d000a089a080c22f020206640cf80ad025505be1358abb07660e2c07f80fb114e008a0afc15f02de008a3c2c5bd1ef644ec89e877b9d46205a3b8c4cd16291dbe2b790e08edb1c144dd433787060cda390c4e510a1190e16d827b0261186e2d9852487bb1c84321421b87460a745b241638c36117a08ec3dd152e058c08e821a8eb71d6c4e547658e9643da3adc4cd13990f261ba83c88eb31af473c462987c61a1c314872c867f3f7419f8c788ea7274415389ba8c371ff430d4229852e100c1144751a17e2d0c4454691934e26f40ab89b28c37195c7e982de8bdb17b41d8861a8b5b16b434841eb8c4607aa3a4c18f031a28723a3c74713ca054c4fe4747829e05445504745a13e160a39fc04321e91c9e55b845115651c960c78705178d1c863c9883f1bad12de25b85008e3f2d6c55e4709906a29d45ce8ae88e07200c50f43c194261a7c51a40c98d020bd4064439b8b321c0c25940c9878235741cd80c88e0f03ac574428f84d60a3a381c29f05b91be607d80ff004505961eb904b02ca0472156c12f026200ec07140c992b6032415646ef812e0a32373c3f920f50b1e1638e2c8dbf1b7c25946e1997a36040e08dbe857b19f43408a4a84bb02b426182bd05760a6c2dc825d00710d961b285548bd717ac81046df8cee0eea36ec6970d322a0234dc73b20fd103e3a0840e87e71d0434d43c987e60f22348c7450d21155e1f085568db30f6c89740f1880a03c224ac3c121f10a9e29682a68623125418846b7871a1a4a18ac3d106290b3e17582ce87db0fb441146ab8b762052354c47710391a9606a81328d47053c89046918cfa1c7a14cc299053612ca345c379086d19ae1bc8a488cc70544549421d84be0124022821c841f294c10746198c321aaa032c06512bd1916328855480cb01944bd45278db2149a2d3c0390986169a320cfed12060ae2126c649049913e627c8dec81db03b454080eb142518e62dc82b68c3718bc19e44598c96116230cc29b16e1183e1c982908c1b1c94342908c8c1701b47e74609818207d2303c5f71f49155e0b284ca80d71a5c540403d89d200f403580a6807b010401e852280d7019c035910882f713bc0bd436586ca155a106c2550419180e24b8499219506be25384ad008e199c2264031835e00c20bdc70902f5047e2dc811e8bf341ac06e85f88bf7043419345958776165436c85588bf33e1c0d941bb8376325465f81d1198915fe2f9857e8beb33740e58cac8bdf080c7f245eda0e60aea06cc4e901b116562ca8fc7077503b607680e914691716274855500ea41e2299c5331475170e0ab8192865f068c2ea832f20c109a62e185c508de09a22e2ce650912330a2e1ce531cae11f466045c1927a254c4a4814f12fd16c625684a70c5611322d3c29b057916962f9844c8b4701b47e645a18d0a36ec1ec45998ce6162605b84b2848716241218abc8b13090c4dd837b1515160654a8af50dc62bb22b6c99f134a1b8c4c0456985fe0dc22a9c2970aa5158e00c84f12119154e1f08bce8a63) (ReplayFast.packedGroup 6 0x7745078221104e20d40b7870284433abc51941dd8e820fbc42091450d7a39020c9c74107de210418d8a80829713543a089db141628240a581a1215e277c1f48a0082970efc3a089d70326052c0b789de8327171c34d8a0082bb28ec1e48ad682af06841df8157140a27b40ae8a0a82af07dc2e381a103ba410c2ce8193043a29b45668ad1159e2e740ab84e5093620e210ec1f7077e0fbc1ba82fd0e0a1f8c4018319107220ec541839d0f6e0d420c9c5c7161e2b5c5448b1703262c6a0eec57b03ba08745668ac709922b3a10ec37505fa0c6457e8b1109922c220eecb0f162e13245814005832e00140bccaa3099a2aa2002c17903ba00140b6cb13099a2c2a002c4d5048e15dc1df821d02da0014110414b93da1f940a5400585821d042e383bf02260f24002837304463edc56742238d2e2e2c0c4809f03e500163a08b8d000a1a5c583416d83f21d042e383ef0d4e08842078a8114f61a5c88a84b10b5e2e2c0b68e72843b28d42668a32843702b409941dd877e086c51c8a071632173c3a081dd081e0dd4542816f15a5086e2e383bf043607e410e8221081e2a0c53d89d30e422a02110c5ad1401087610d821d06ea0884111816f13d9088e3a089d30f0220d44d7831b159d08860b78ad0843b0b043a085c7077e044c10e82a9140508763a081dd000a2c2210dc74107de28dc4eb8a3504de44520eec5ab0b8505e626a83ef048e16d40c381a1020205e40ee8a8516262b4c3a082ef102a44520eec4610e1e1d0435381dd04362b3c4028a8084371a5c2288f310e0a132456641dd958e201453c419f813e34620cbca5b099a29720b6c385107105a60549151087105563cf879d091e120c78b413789aa2c02092cccd024a38f2076c3271061006e0548439003620ca054c0a922ae0552074c10f1d0902a605480e881d7174c20a40a9815203ac39c880f01d603b43a0852d062503b6054883301d61ce4076810f8e761d0457a40ed880616dc0ff83e52276205c89e862f0df6111414b821a81d702a43f9883301da03ac38d874f021e0a940cb83cb026d043e075871b0e9e03b44198abd1312200c41c883f1eca1e4c4c18aed12b2043c51240eb81da20cc075816d15ae05a44d2416d81520ce40b68197943e05a44af416d877e04de2e4816d026e2612075c0ed106602a4160880115ea2af44c4833922760bf42e38803144a2bb41a9883b107e065c27287630f26088c2a0853f01d6157c1bf416d87da12d2087c707044103b641980a9034205b4076871b0e9e1a4c0cf810f146e260c4138835063628d2087c7eb021e267a0cfc5d7131105b620181a10b6e44ec0b68577043245743a783a30bc6162c291905f0c6a1bdc7d18f5881db20cc07681dd033e3eb410e419f83ba067c10ec74f1ff626920cfc833043a067a076c0a90a5a03b43c441dd906626240d087ed1449067e054826b1576454c1f28715080606842db852d03fe1c4c10d8b6506ae1e1417284450166195427a859b0fd225dc2ed89731f42129c808828e81db100c7da904d01d9057637185a902b905a617c87e281d3067c4c040a981d202a40b49157033f2a8c2678aa882d3455c4c0415d980e1c72074c0a901d2055626a80c3134503a626a8aae815302a41e780e903420d62054c19f02d202a40748155079e068439e815d02da08e417682e6833f05a40748155079e068411b41698a5a03a40aa83cf034204e4054871b061a1c3c400816902ba05b43498581157229345738c89044d05a607483cf0272055405485b70ba605740b4873916a607747f08233073e1c4a0b4c9830e12209a0aec5b70ba6209425d8416815303a40aa83cf0b6e04e40d085d30e360c341f080a91f9605a420b8011033e08c4037807102ba08dc4cf873d05da08e63f18ad0846f08e41768236847308dc39e8f7d096908de38d873d09b50576296870f0d2616044008ecf1c063ccc29b8f3d0af607a439383451e0d05560748237027206840ae823914ea0efc17c8a6d06ea1d040aa423789aa2a1c0aec239079e0fdc42280e922a605747d6913b07ca1c542db85d30a5a07fc282823716ca3f84059859b0fa6009e01384f48a0b454c0ae8fad22761c5417685b70342174c186852d03fe168406884b30b3613d436a88170e721f8c25ac4d7159d0fde1e780e9034214b4387813909690f3e26a8a4f047325ec41880e904721ce41524239847220c407481a1100a261211cc0e9106204e44c440e987ee03a411c83cf14261cf42828a371f96283c3d68a348a0b08e42e380e907ee1cf41f78983104e20d41e08734879f257c11cc83307ee03a41e585c90f4208e42bb8fcb0a0a290439e83cf14f514163d387390bcd08e611c8a830e7a260c413878d0b9a2a0225ac8010001126e2d486e30fce3d944388505096a10ba1fbc3f7093629ec2678a8087ef0fdc07483cb0b8e1a6c51943f789360fdc07445d789ba2b9224dc0e90f42255c4aa85d712ba171c42f873b09351e864bd80e90b920f2c34d899881d31e840748a1312f63fec39c87c281d31e8441e80e90ffd20f64af80e98a5e03a45bd47a190861e84419883d108b2c3c2678b1690871e8441989a5107b1d2c849483389c620c626a89a28f4328944c48a7501d21a64178810d0d4e35b2265c69909950c4e400831289971a5c538426f98ae274a0d2c13f0305))) (q (q (ReplayFast.packedGroup 6 0x108c213910b1f7a4524857864301f6088c09980e320d6096c13e8fe705ba021c1a985b30bca162c7d3852886a713441fb86c506a513460fd8d950d9e360212dc1330c8603ec0718045215e41ac3ad86ef1fa609a434783f7044e1de4848825a844f36fc3618dc884470ffc21384250746080c32183630742442c7de90af05020a1c04b827b024e1be416e8ea7044642440db911884470ffc3ad84232292089c34782230426053e0a78a44843f0ffc8858fbd09a2028c098813301f6087a268c42d04060ffc1b1842507460e848578449088e42440db91190df23e84170442d812e011c09941c19b8a07046c343d18d7637e21e5c3d1090211d46f743bf877e1d24565436387fe10941d184270c86179c1ff8fbd0846060428b857507fe3ef42118181212210941d187dd040642bc1b183698d721b3c36286c91c7638e44158e3686c742440db8dd11cda1d4c730846b0ef1080e1018739201d096e0fd84d08407104c1b1824707fe45241b486ff0406096c50583cb0e6620e47b28aeb1401096e12d824707fe452458784cd162d096e10183690dfe096c41c873284b70d8c3c18f65085a3e1412d875b0fbe296a101c413048e42bc1b486ff13ae139c1ff8247229242bc51d8203109d139e8578827106a1cc451a4363a0a20d8c20989e686c7091c8579051142e0da437f836320a2091c1ff914909e2140a1b1c36909ce0d8c1ff86ff0e7210941d182dd05b61a5407385cf07f6384439b4503a0a2140c39c910b1489140e8288503052e2912281c36909ce0d8c1ff82db01ce1bfc4c844e7848e0ffc8a490af06d21bfc8288f9b084e1ce42738a450dfe13c6399903b156102862bd84a501421fc2273ca19141a3e1441388350e62285226dcef10d5e3bca26ac5b5048d0e1e102809305590da61c3840320660e841358368866b094c19a41538cc620744f0414f829e054c50244d19b2a363435f8d8a84a7094c0258f66899f1abc71d44bb95ba1cf458144b5896a37cc78181c719f512d625a8de90392339a25ac1cb03a632c200ac7290e5600542a444b187b60aec2f682b6847f0e0c11f44a5814204ca00eca25003a29d2250cdfd1a2a07046db449b893211d46844499892a122c2398cfc892b123c24687be88c31264879424b8a72092a222ce73199607246e6442b8a4a3fbc07744158b0a273a207ce6d1c5a3a2426090fe87f3439402c844a87ef372c66481c11b190fb66e681c11b1d0fa61f48e190c4238321f4c6250c4639721e8cdf508d637c21e7cc9b090232821e4c5031fd90efe3a4818b14610e660e98dc6870b1e2c1c281c1039e371a1c2ccc5038a32a21a5ca2114de2b8456f885915690ce627484f1030508f62e885730695067e2da8808830f061c1cc84d109b20ce20c3c23d0ae606841cc83570e1e061c85786a708c21a642688b13057e3cc423b819e847b0e641c2835705de1a6485786a71dda061c11e8461215e1a9c04f8ee508f6338211ec57304790e7626884d915bd0e160d6838487330e6409b81ad15b90aae2f382ab0bc108f611e858520850e6609b835705de42bc353842b1c750e1657481ad099a2b92167c6c71df108d62a582350b3506b64b380f901fa220c8b38357059e06b41bf808f026602b4347819705d638e4340867f161d0dfe1b584d109b22c1a1b5c36b15f50b3e4b380e711060d5c1cc835901ea10041678ba10e721a640b6837f17ca133441c8b0f16123d944c18aa31f2e41443ad872515990b3e1c2837f07f213345878a0114b61cec1674399910603d41ab838506ea0dfa1c2cb1f140e2c4c1e885cb0d362c2a1bfcb171406171c1e8869b160d0dd6268836b899a2bda1acc5d30df90d5e1ab90af099a2a021abd0af14f50c6e0ce8161229d0b9604e8ca9039a35d20e8c2e50c8e074c0e88c9285cb32bc6f581cf1aed080e51d867d146504e6449896106361a0417240938272080c1d282010df203fc04980891d6e010c6a1875b02972e1c59381c1173504e61c983ff074a107a07ac0f502960e6409c874c83bf392466481cd1b19052e20981390295014e1ed83bb0dda014c06a81de86a739b466884711cc1094636386bd0d9a3cfa0efc3a117f102560ef809483cb11ec01584a50c4627bc409876b0ed23fa47b68251131e079484a43518942010422543458e2a0f7c51f84050ba608042da82ff0c0a17f433886770e1643ac578880b07060daa123c4d5048d08b626a822c86731354582431b89aa265a18cc4d515890c4e26a8a2c85db135456d42e789aa271a172c4d512d90aa626a8992851f135454d426f8c0e3ea211ccc4f1ee508de2568503095108c63ed8e50845f39f472086c31d09089e0fd82208447362c23a8d868443362c3668d80843b025c37c4211838236520eecd95032737440e08cd082df0a5c7fa8f9282bb002400387c90221055e31390b680731c5c38c803881871354061414b89aa08ba080c5b7152d03265668ad704222b42002c0050ea21d0424a80c9160d00be038802e818f321452f40178a72005c0004005800a05e40638a07163e1d041f7884109cd031e26a800502f21d3c3a0814b018e2c845328101215e25640ab41018b8e0efc3a0815d081e05bc54440c789aa1d3c0c981dd14c6040406341dd8b8e0efc3a081a1215e256410e8a6d0d362b320c9c74f0b8e0efc3a0840f0326) (ReplayFast.packedGroup 6 0x2ec061827b04fa0d84123807303323f4413a8165215e439c257805901ae43942da804b02461a3c25885c10441059605d80c304f609f41b0824700e606647e890af04ea0aec02c882f024616d4759889304a238e20a2c20120d6258a061c27b04fa030c7e9812a820b11248b6844681873f4c09b80bb020a175406184150aa9030e1b0807303323f44082827301761754061826103120dcc37f814506aa1ed43db87831eca1f2c3ad90af0402178410385870b3a16d42d987b302ca0e34386860709761814309868b12ca19641074165840e07ec60f8a9e828b0d84563410581860d8403980bb04c206241b981650dfe15440f08105143626e475e878f0f261e0c41f87330e72177c84885b51582207c564410586e60d543da87b90f061e4c75e89ab0bc216d42d98a2f103e28a2061c36100e6066413a80bb04c206241b980c320d63f340d9816500321bfc0f0810513aa26a40a289e8820b29a41ca8b830209078618982e7063205162e78b632015030e1b0807303323f4405d85d5018605142ec82a8828b439c857895081870d84130818903c2087417680c30e82051210ed0e713f5078607a89fa833309ec05d827d06c201cc22d865f0cba04ac0b285d50aaa16142ea816f8bc2091a0b2c1b3028615542e8813681db04c4076414586320bb4112828e81773f0413e827b095a02ec1b0870f0c2a000205dc27d04f604aa05cc0cf015a05040cc409393a63e7c217408b8b5e1f9c0a8856109ca12dc3ae4053801a014a044c0b90775021614e917701760b6c7d08fa3078d01e61ff914907aa0a5c7cd8079056e09d40b782dc80f3421c01b8f9b07262a9c0c0829707aa070439c83ff2292080c03c8b41010a189c04483c5014612bc25485710fba190a044c3ff040645240e083d5154e3e6c1c99087006e060403c80850bee19e4027875b052e0eec306903f0282078433c804f03820e142ed85dd0a2101e67cd83930eb603548438037154e060414b83d5038242bc10183ff057216ec140827505ba0b6c2cc809301fe1be41dd8fcf028a01e2042c75b215e19e4344804f0e3220a43378d970c16049c3068079966a0e1201bc0790ad607042ed8739006e11a41e280891f360a5c1ea85b304060ffc55389ad0c8600340f080fb0fba0eec3b086410b3609a413e839a80f300dc23480891f360a5c1ea85b307fe4524857820300f2174427486410a46148419682e9170602142e283931f9901e62d981c10e7200dc23483c501120a5c1ea83ff229242bc101809502ca06dc5538079001a0eec3b081e1011619047d3852083c33e6c14b83d50cf60a0427f408b88d2022a0b2d0db0111022e3208348806f02241ff8fc301123e6c843829707aa16cc0e0873907fe45241018037078a022c2b584e90c82148c290832d064a3e9c40340378b6615d437e84150b1e16441dd80370a460c9443040378882110c3e880370a4902563ee82de811742bc0db87530ef236fc36386cd0d7a372c6e481e11b9902261ff9149215e080c044829f21ca022c0db80950aea059410e87530ef236fc36386cd1b9613146e44165935a059210ec1c10112025411185db053a0874156425b89fa1db210ec29d053e0ee41db821d0b6613b48464223812a15d4044813105a643940b182190d7a38cc23b8cbc843339a423b8cca819732a423b8dc4812b022c87283ff01120e8c14e81c1229242bc1018095026204cc07f82d101960b4c111816304b62a9c10c425b836e1d4c22287791b7a36fc3f08dc4844743948b9844301c5086620a90e5036e16cc39c846902c604ac7d387530a4a052422286af044502568728203215e022c1ff80890746107c051828702c618fc0db87530ef236fc3668dc881170ffc04483a3083e0a741d885b30aee105410c808b012908661d18219053a1a7c099412b8932125424d8cfa8113022453485b303820ffc8a4838702561a0c2bb84bd082a1494291858f0c6a3f541dd841d104104ae872808914d216cc1ff9149215e080c0db812b0032002c48084ed2232038c1d083090266107c051827b05ba3e8437b87768257439410190af036e1d6c0448a69070e0ffc8a481c10d1e16cc39c8aa704b6107432187dd0df2025c0998385008e15d41e2812b1f4e0eec185852884b742bc0db875b0d1e096c0ef809d098e0ddc15e8acc84b742bc0db875b0146025c37c82db05c209fc3d58fa108920d4c1e584d9077d089e04b8ea484471c3c3a980010f4629ac58f8a3b15ae0d1c208421f9d06065e35782ce825709a41a9875281570a4c895828881130ffc111808901fe30cc094408984460ffc8a4868f0112012410981968113088c099822307fe080c095812f0df204f455390af1f9a1d6c044914903821a3c39c80a3078a096c87283bb083a0c5c16e827f04ee02ac28b863f043d02ae1a9877101560efc11343538ef2089c6e543179d663e84808825f051504ae0b081710df204aa111c04304460594071801901f62a9c3d4817c84470ffc88b41c1884e0e4c0e0421f8426295a0e0c21f04060ffc1b184250746108c213910b1f7a452485782c102261d6c1118469014621942f38131026606dc2ba80fb0fba1a4c07184a9004a011413e868f19560fdc2638cb90382020c3b48f6d131e38a46bf83171c0d096e7ed8fdc84471d6c10f83ff084a080c8b083630746)) (q (ReplayFast.packedGroup 6 0x3c603a829707c61a143ba400f802a033c03a80ff001a03ec14b8165048e421c26a83e30e2a03c40c0815d0e86008c00790e90b3612cc33780ef04960ae2078c015019e01d407f80fb00c2091c84384d50e2a45442bd815f02661ff406a81450a3a18a42b38668802b033c03a80ff001a091c1f18079052e059426a858b0ba2176c3958729026602b41598229002a06d416a80f1028e058c0f4828882c70e5c14440f1836e078c144401587c60ea41808014819f01d407f80fb048e01e40b2806109aa0f8c2bb856b0aea058c0a286290cd217f432684b31f6a06dc06785db0e52039428c8166819f003403084d50e2a14242858261043501d6030824709aa1c5403a85770ad615d43fe81450c5219a42fe80cf00da1e542e980f9045604cc2598f8b0159033e26a8061028a18a412380750aea19a42fe8715019e003407885d301f208cc09984b3075202b4285911881e315d41b585770eb615ac06540cf848e01d42ba836b0aee1d6c2b580fd01971a9c10c80cb018b0f040c6843080eb018412384d507c61c5403a8013018a033c088807101e21cb439486790d0a176c02784b30266166c15881b50db613d402c80d681e313540308075018a033c0888071028a18a4458805d048e004c04c9087229203c40c286fb22ea1b4c36b866906e215ec0b3c395013903c60a2908701ae15ec2b8875b02fe079c00085690e3e0fc417786e081af083c1b540c5818a033e0678132818b01d40098099048e1354089805d022222c403880c501ae1d2c0cb83fd210a424c3a591390e1e1a9c00080f104b60da421040f1995237146ba8dcd00521aa206bc409018a0eb406b843b048e421c0bf823e81af091c26a8061028a18a438a86fb1b7645d436a84b30cd2166c23485db06d21a9c1a0840e818b135403083ad0752091c84383e3054617c439687290e72176c20481330ac602f41598289071643a419e840907ce0dcc1af838b0eb6031423480f101ae0fa40008d7f1aea09346be40f182a61d1c1988819099a0fcc51a40c586d6031426c874680270064009811080eb091c26a83e30e2a080444185d301f203f409985e5015a0354078807502ce0ea411582570e5a0acc2b1813f067a02741ca857b030d02760f6875b0486027212bc4d507c61c8c15c863704961eec12a86fa8497164c2598147066636ea0b3c201048e06d40a0819480eb0eac14c8f8a80c3018403a851502cd01860308130845b1f3c1494197848e1d2c213406180c2059e09984d507c61fda030c24709aa410c030816715e21bc4342815d21da07f431e83030f9d02e606a80b882cf091c030819709aa410c1f1816701aa02ea0cbc7c70265059e12384d52086018484383e30266033c3ad85e1037616442cb817d0e5a004c09e82b3056204440da82d50511018603081328177095c05cc81b0131018626a806107c61fdc06a8075048e17c40988415085602e437c822902c2059c1ca40b9826201841f1807501aa13541238415085606c4396868707f241dc23482b105661fdc06790430cf2013c2f8908702260a8c353811100e202e40b9800509960cbc387871f06963b0c7988d19099a08b205cc2470d4e05241b990870eb61f440da840906be1114265843104960f0203ac4d507c61cb433c804f0e52091c2ed8133019e1fdc283856280c313541f180610a2a1fdc09940618c6a091c84384d507c604cc06780d50fee165c224850d0de21ba415d807522a200140f785e702621d5405d85790e462e4c387871f01723a0c03082d9032d01d615d8395055204ac1388275057a02b403a80ec857b1634182835d00c109c61f1828d04e201dc1ad825c8577091c156c74b0bcd0186154812b051a01d4157806103690aa61f182830f9e1a143cc415582aa12bc1b5429d8e822892147c4d906d5072e0e181cb038e327a139c2731c721b3473b42738d8209ca13fc4cf1c7109ce3638e3684d31d6471b420f8c02083a130c4ed0a51045e1b58117101a0312116c813005617aa112ca510e962992111c2230d960f42111cde50d663782110c631093d0876228836a82a706fc0a9420f998211dc72941fb8ade26820f0c7051491068e0d1846b08ee33da0d1c4371e25067667184771dcd06668b58ce508ee3c02095c4ad02560daa0b2d0af048d0516254826906d504e61a4836a826f12d4239847719d1048e35a8e3a822f0f3c241848f1b6503b61c2875a81af32746498c970ff23292061c07304fa02ec13d80c3033a03b40998131015e008c483804702aa0e4c06b813681db02ec061819d034609ec13e836100e609840c4837301da008c08b88310246241c0238155062608b418c83fb1d7a0bf41a740ed84f604e44188123015e03b209cc0c30176045e2e883930555035e2e882aa8187091c05d827d04f6030c256854f022e098c1b0807301ae06cc00c906b028a12bc0cc8fd1026643940988fef01c60b5416886ab00f20e5208bc36100e6035c0d98fcd20d6091c05d827d04f6030c2578275203a016487285b50b6e3fbc4c585f90576045c0b2838d027217042b68db882cb066413d827d018602ec06b836100e606cc80e824700b216dc2fc8117095e41ac13a90e51316179c39c8fcd1f9e3f441b98395067a422c1cf83bd05c226744c486950925035e1b0827d018602ec0cc80731fa2059448380d682cb) (ReplayFast.packedGroup 6 0x14d469e806b821a1a9c03282c900d6355a01fc113007e09bc05285fa807f0e4c3878535209e181c8e1811317da0a4401f80a5018e112c86f81ac818f031c43f825e81bb091c1c984270e96032406e80010e1e181c6b086d3170641542d984e918b6193c0b9901f017e148a06ec2470122032437f809301ba0e4c29a85d1084e1d2c8728693189e1e1c12a863721521bd47a684ef1fba155206ec393084e1d2c29a90e50d26313c11c8fd1014a3d341998288818f1c3c11e85d10b6613a406390d10b75031e38784e921223f2c2d9823d0ba2166c06383a90756106c18d83d521a225f415c80b301ba0922063c70f0ba208f430383d51f2e107c82a8f6704a6076c0b091090a4e117419a4091818e091c1ff8393083e0e9c1d284270e723e6c3f991490192012c08980910292038421c870f0c1200043d18a6b05ee1ac452483dd141d03860b885b307fe174429a84e90b3603047ff80b70109024612380c707fe0e4c2138f9b0fe645247cb840b0192012c08981f103ea0624048809b01d629cc8aa812501c2084a092c73913b608945228a0f062a0fd2075cf672192186a063c24707fe0e4c3f98f9705ee3e6c21387390816276c11280c71489032610680958af6091a049c2f107e1012e025809305f20bc453a409380961f5c17882f71481012e123840722de012c3eb81a10e1e000417c871e809703ac04d840722de06840bd829b03c23e5c8a48393229a0e8c387809500021e8c064804b0aee1a4c092817905ee297c371860880971c3c000829b03ea012c0b8907105ee085c3588a5f0c12024c52240c98af63d340b882a70f82032452441e1880e45bc0d081e0809706b402584be83c3044c21c870f00021c7c17981e08553112c0d6429b822610e213ac5f308c5007e00f834d0a5509c60dd8e6284d3395c0948e6e84cb43cc3fe813084a339840f6819f04a239f2130ce4b1996071c6e6425d9e8a1ad47a542098786082212bccbf1c8e07246e040a98b6e02a4882843884a3444473641ad835a399473781a31cad08660f681871ca906b60d681cb0432394a0d6ce63035a3952126c5b30e5d020e2348082849711a421e423f88d2115a116c48706d508a6244836a843312141b5420f89920daa106c4e106d507f6241836a83db12041b541e9891a0daa0f3c56506d5074e23e836a83a311ec1b541cb88f20daa0e2c47706d506ee23a836a836b11cc1b541b388e20daa0d6c46f06d5068e236836a833f11ac1b5419d88a60daa0ccc49106d5065e247836a830f122c1b540b9817240ba0bfc345048d054e0a98690800b102c002417b8226006a081c4d50205059e315835082c706b4123415f833e091a0aec357048d051e3b28246826f1354875412d8c561dca094c47f06d5048e04c801302fd005e00b8b76823f1b7c2cd407d80fa0daa08bc4d306d503be12880ef09b503c62f483f881df1ad43608ef680ef197c03b85d11f89033e04b808d0045032e0fa81bb0eb5007600e81cb05c902ee3e684b3016e04a204ec3ed19950036006806181460dfa02fc2690d9a048a018c0ad0c71005605b812e801f1b3c35c8ed4801b091c26a8061001e003400a8a2a803b07441be81c50392326200ac00f048e10541238061001e13540aa8015001a0074154836b013a421c29086f100620e4c002839c806301843ad84d5001e003429081550c52091c00a801d055219a4326809d22220dac13e82830062410c02f87ef0195017e00782470e46179a00ec6e9166100560308247001e00c40f9875b002a027400684d502aa18a484383e3003a017c30285fd0cd2169c8b980d505c5017e0aa80bb0a421ba402f87cf0ca204dc1b540bb89d63aac3e780aa803b135457886f104aa07f4342852101561b6c1164015813a00c4006824709aa003c821806106e6065c0f9875b0176007457886f10a4213ac2618015224900763ad83730486405c367801d019e0bbc53340cf95221334547401d86f6007205dc5f503a6071c6ef4031801e027401881db0fe902760068075a1ca091a018c00d048e13540079043210e0f8c01081b720b61bc417f8255066d0036030800f02aa01d400688a30261003600784d500c20554314824700ea194433482bb20860f8c38a85d122a211742ef8031013a00340f586050d0a0aa4077820d1b75003600680ad036604b405d86f90b7210247c68594813b003c12384d50ba2177c03081550c5201d4328866908ba4544821908707c6060404e80ad02fe02ec096409d848e174426a871503d604f4302829b019d00c6007824709aa17442ef806102aa18a403a86510cd211748a890870e2a02740f58031060a181414d8181019f0aa45d3409d801e091c26a85d10bbe410c1f180ad04ba04b405d817b0e46047a03ac061001e129c28f836a801f003c09840158cbe194c0a2400f80c2091c84384d502260f8c151871500ea0b0403c80fb01fe00340678015001e1a94011809d045245442bd81330e1e0dac3fe8117028a18a4334863b0bfe17f432986d90df612cc002872d0346166c38f82b30286067465582fb0f621ebc7f48f6d061e099474b409d801e01d407f80fb048e01e40b28061004608a40788395048602740db85710a8e06641b540f180ea03fc07d8023002a033c00683e3052e135438a86ed05aa03c40f584b30afa166c27987cf16bd)))) (q (q (ReplayFast.packedGroup 6 0x9ec1288e6d0a2e14540e281bb19a239f4153821d02c22732153cb13167a28e20b0c21d146a0a9c18e8acf02c22aa2189d00f036d0c3e12b8223041e096c2be430b80f6065c25041ff8a3202546dd86930302408c38a84d5227a07fc147917b09660362184ce770376399a0d5c40503560faa126cedd03763b62116c265018d02e605a824d048208b406340158f9a00548b44031817200c2126c24d0169074e7758cdd03a63b8213acd0f1e72074c79440ed83ee03b2120c42d21d908b60c182b0807b0ab412d803c83b33f8c1208130836706cc68640a59e4e076c1168d0081370c24052809b03aa1124223827503b10c260ea80a501ba047e0ea82ed023d0c160ea82ad05550c0e31580f0823f0ab4158811f0c890bf625280af02610ae6156851a825304a472a819f1cc509360c1833e83b30bf427481d90499091e15c824685ff3eec12341f183e2091a11cc239048d097612e824685fb44a4123424d849a091a17dc611048d01de03b824685f3186c123407980f2091a082c105048d00de01b82468143028412341c18382091a17bc3c9048d0bce89c824684c7098c12340f181e2091a178c865048d0bb620a824685cf0d6412342ab8556091a0cac195048d0b9625e8246820304041234237846e091a152c2a5048d0b0e161824680b3016412342e3a122091a0bac175048d05ae0b5824685c329a412342dfa2ce091a16dd149048d0b664b3824685ab454412342d392c2091a168ccd5048d0b3e82c8246859b421c12342c9904a091a15ed0e7048d0aee8218246855b1744123428f8bb6091a146c56b048d09ee2bb824684e315d4123426d8ae2091a12dc5b3048d095e2e98246846b1d2c12342238bce091a107c5e5048d08362ee8246841716dc12341fb841e2b92094c1b50252394a0fbc09f03dd06960da81871cc9060e408800d0afd02ee33780ba82ef11840178130827338e43608e3681b3166c28581a481a3446c12340b5841a0a3c4cc403b895604e200bc413048e0ffc8a48ddb01a23e6c53483e1052e05dc0c1801703f600ec13d826d041602d42f786b70a662d2a01dc24702ee07ec50f8247221605dc5348ddb0e722d84165859901b21c3c84384390d2a006c2d183ff03f6060c00b80d10eb60a5c3928c1d146e30cc01d40d9848e421c00d85b703fe174406c859b078a15c40fb41fb848e060c00b910b0e720ffc5f382471bb603447cd83ff14d20f8414b827b04162ca42f74183848e421c29741199f820512049c6b51df50246049811901223b620b4c3fd1eba1d5a09ec67105b904660498091045a336a084c6170519041e0988133015e096207ac651067d037e40680071a7d02a62169048811309c4737403b86ce00ec2ab80de80fb0664771406b85120a440249158802f044c2db801702d21d6a00bc5b700fa005c2b885d1082606fc6ed8a690152044c07a81ff020e02240eb8ea11f9a0ffc039806a820f01f40df807b022613a40fb90d10faa072408c8fcd002217147aa85bb0469022603e80170ae216dc2e885e30836104c0df8ddb14d2010c1eb81ff071a41140c18339027a15642328088802f104c03e81bf1bb629a4021807b022603d421c8107002e15d41c68183203a0c9a00bc1bf036e044c387800104b60464057810900e2005a08ccd47023236fa083ca6900fa104c0df80f5036e075c2ba8ddb008607ec0c1807b02263a8419383ff020d07ee20981bf01ea06dc38781130872000474f825b07e20bc46df41f7815e04240d8851283af01ec12b81c7073102a608988331f5a07dc89e87cd01ea044c1eb842507fe04341fe83e7084e27fc2de872922a618bc054875b055a1a9c1b98149022607fc2ae8519129642d457187bb0b7e174421c8327050e07ec06281d7078107ee0fd825b04463802105c55304da008a0fbc74b09c507562b9824682a30e2c129811f06da19a208bc981022e2aa208fc2531f51022e387811e806715842d5815109ca171c0fb818d07f6156c88f84290f7a1e3c3c887010f061f9c3bf8763041614040ea853d0116188401981b304961d7c372425d8af61d6a0fdc88704b9047e0fd80008113022408f42b98b6e0ebc1d38175082d0ac6129866880ab015474d919a855300ac041429b884e043a00fc6490da2007a14ac06308b1024e0498ee084ef0e44002426f9982071472942699cb2067c73342538cce0dfa124c2490d8e1abc76f81fd19c10926124819f038a33ca124cf0f03fa33fa11ec06f051108e62bd88a3094d089614a8699059908663b9850f042f17cc18f80111fb9084e1098cc103da331a109c19703fa395a0f8c5b7023907860f0819f038a33e20f0cd0703fa3c520edcf1b1e22074467a40898112166a0d6c1ad19fe342c0d18cf2835b06b478c81d11e1d06b611681b31e4906861c1833a82f72cec1e980e282f3065c79d417182e23c740fe8d1082e304a40f48cf882c30e0c74e41259cc2067c73640eb9cc207b473e40e19c26137c09940dd843209a2063c0c71cae067c73240c783da06ec72940b1841a251a049ccdd03663b6a048c1d103463362025c60501622d5201fc2470192012c048839301ba00fc04985d1018e03843c38293051617cc32f809b014a1dbc15440e18226091c048804b0126031c87280e104ee01aa070c60f1f7e37540a240c78122012c06480930226) (q (ReplayFast.packedGroup 6 0x52c5f740478c9a0ac426a8059008e0034043801d0c9a0a1c15886a10d4e19d403589ad22e501ae216806b07b20f941da82d080d7094c169800d089a2bc41ca87a501f6425a023c64d001a021c00e82870562135425282fd05aa04c411c86a1008e1064071401d8c9a0ac426a80590c9a0ac4006808705a6007409b810305fe1bc433980a300d60a2403780a3055604cc03b81ae80df0f7c00684d5051e04cc0988245015e01bc079825880d70f7c09b800d06660c8c8a98106803b193415880a10eb6003404384d5000e0aec09c82850c5a09e412f806b003904e609c86a7081a0a2209cc64d01460ac209ac739044504b65a0827120ed049e07190071ff1032610580590191046e3358a5081bb1c3c2b780dd04e903262d290d48117032404540e9812a07540b79111042502c679b81c51a3d0276099812f05920b4404b80f9073e05d204cc099099a13744ce40999332135c583407986ea02c2018c0e9038a065c732402f99f2065c78f40178d921b140174013880a06ac1194011802202bc00b810d0132004c02e811111620b34093807100f200c414482b3013a06140be827b0ecd0276353828901da0bdc00382488063005c0868011015e22c409380790d3a044403882cd00ba004c04c83d505060e4c018817d01da0274136830301ad02763ad809d0d320fc203cc38d224900c63268618802f2a9c03c8011205e005c820401187aa00447d98297056e09e441582ca80230f5408680130f8a04cc0088285006103a666381bb1985029605280e9038a3452074c1bb0149038612b820e81b738cc0cf8e30815309340cf81ed1dc5015604a81d501b6076413d80a900aa027c13740db84f60254070809503aa08b206cc42d0895015604a819f03aa099404f81fd198500be77886cf045d00a63638138800f028c003802900571b1c65e4029812a001c13682710052089c01786c7005500be0988181059a456412f8823046d00ae01480950eb636040e68e2f050604e2014c0070052382430f802b026209b4089827f005e38cc02b80830ed63ee47f4824f0d02092c09c849d1c6100a63638006804b00ac35687970551001e0038e38800b044c24b8004800f00940518271012a00a40c084fb204604c400382a502220704074400781460094003874e80530974051813300520154012874f01d10156051826d012a001c0b182e102620fdc05781b70866038a014c0d501a6028c136809500aa058c014405584e2009434980a304da02540118db90b020bbc0ae802980420fda012c0a304da09c404a811305a6003412e8e390052454c0ef83f7072a0d8406c80250042059435380231cfe328c02a8d9c81b3028c098802922a604cc0578081801a038a014c09504e206040ff83d88047054c17a814e800f0b4c1388693012a1d6c13681631d0214cc00381df07ee107475b81b6800f04c40998bcb041a0a3c021904502da06345d68de301b21af42cc8dfe800b399c02b8029000e001404180070eb6008c24e826d02921dac3b48fe91eda04cc0988e391cb20fdc0ef8bcd04fa1af47128e7f131e166484a82c106821e5412b822b060e082c106817b05462e840c8839504aa3852011c1490f35001673380570052052400381bf012a129417e81ef0102129c098806d0ed618ac02380230efa113429880db026a066c27b870f1d5a056c0ac8e83006e0c3410380050e3d001e00381c51991001e0038e66820b10b469f4035825a032a003c00702c233241148e76800f001c01a8bcb1cb206941a1403598ea3134315811a80133dbc08a4007979606646798b45006a345c31a89c30892002400383430b3e0ae201acb45179600d4741854d0cb643bc0d68fdd000e041201ac6d1168a2f2c7f68cd3064213dc01a8ca306860ab40d641999cb206641a181a30a8e36641fb41999cb206640d18343055a31bc5e5879b035b086480141a3868606640d18c6f17960696156832104b613a42cd821708920024003859e83471d6c0b7c27b03aa0b1208bc44f1b5206d40b78287050a369c83a8e091b420cec6d5811682df368c0cf8da482530a3c07240dd81ba34140e58d1281bb07440cc8f2c814b3cbc0cb8d068113029409490f301ba0694052812921e6022406ec0a514b20372026c00d15e20132094c0a501ba01d426f40f581ea07a40da8d0681eb34440e28f2a814b0374216813301ea029469f812a81eb096c70940dd81ba03d409440a582de0ab4132407d80fa074a048c091017206b435880a480fb068c0e8807c8347336c0e58cde803b008400e41618ca20ac2052c0a503b6068c0d940e5844609ec13882e302c207ec16d83fd0e1e0394006830f06261d6c0e0826503f213f41288dc5043a0afa0fcc435150a28e45308aab15a61e3c0fc86e683f70b8c0b682e3044609ec138830f03f628d40fd82e3044609ec0b0875b04b6083c2df818d162e0fec153870f159e1c1412842a787020ff45548fbd0d46280a128c2e3044609ec138830f02c20c4c1328df7044609c40e281bb05c6088c13d8271061e058418984271bf60a1c65a41fb85c6088c13d8271061e05841898265043a07ec3ad818d1b8907ee1118271043a0b8c13d830f02c20c4c3ad826503f61c3c27e8a1f0e0a37da0fdd00f02c3088c171827102c22ba411182e304e207ec0b0c741044609ec18782650446) (ReplayFast.packedGroup 6 0xc40b282e70c0600bc087814509f234f40c091250e7d005612b82aa80170aec0078017000e00d415d800f0016004c00b8007002a006c01882e7030203843ad8019001a08d401983950486008c6c1401982c61d3a00bc0e10062095c10080170032002c18080610266038c00683db00761d3c2008c6502d63e2c5bf814d218a44cc2dd403b802e002c00c803100c204cc07180bb053210fa00bc00f00b200f4070874f001e016401a803b00361d6c01882e7001a005c07c836f0b12023c0bf813307a61cfc1fb86c70dc100ee0078059007a0384173825704021d3c38a81370b361bac27a4035807600d201ec01b05be414403381b88077003c00b80f901fa023c10d4035802a003c02c82e704ae0804013c68f0e2a009c2cd40338402095c38a859b003600c400782e70302050c05186e08063095c007820b057a027406680d30146091c09880fd06de047411d80bb000d00a602b800f022600a2017c00f093a0bdc14940299d36425200fc01b0eb5002680a8f6d0c96002200bd09d001f005c0018739078a0224106808d012e00a40078265067e150c858859b005e033c05b801e805f022400b800300520cfc2fe82650e720f14106800f03d5005e00b82130052357c09840298052005c36380da805300a41588183002e09a200fc0b3025d005e082842d048211247d080ee801f022400d82ad025201aa001c0030446028c0078017003e00d4072822121ba02a200fc6cf0005003e00d8033050e41c400740038446028c001400980124362001c003003e006c2a38064803f039426f81248013063c11f40038012000c0b080ea80130494001c01f0006002417184de8013006c0324003803e00ec017801f00820c44053914300d2000c143803d0062002201ec01f00824472004c03d1d7636d47658d6f1e6a3cbc0048ee8807b06ec01e40098012435a01ecf431ae23b347608db71dea0454325805a8007007c02080a700d200bc00182e302ce0a2a001c031003e0104053806922860c440178dd10006088c83a843900f2063c0c6803d1a8a36d46cf821d033a06ec07b8116807b070c7828f09009a3b22018c01f00820c4401e875b1a7e3664736843903ce02fa017c01f050200bc00f8285010d00be01d801f808e37440178049032e07b467c8661014a00c402a857d0a5a151468f8fd31fba335c844801f1a390156171845e809300bc0cb8661014a195c35a8d1a805f37440178d150092194c32686510c9e335c68d8d070162130429d834d00a9012601782b11a2900be017804902c20782024c04700621d6c6e88047106e0842017c1fd008e00c4017875b1b320c2a023c0f502e2011c024818703d23452024c0f502e2011c0bc8d10803b00740ab40479fbe0b8c06f40338e7203941b980330e720a6a019c75b00de0dcc39c84d5001a01ac051803302be011c07083730e72109c14e80490e8201ca023c101023a42a411e8130806701bc1b9800d09aa1c6c3ad8739084e04d4023874115da2bbc070829d00661dec4fa406f8e7203cc037407393ea2bb45288073079a30dc0738a228093046c0248379031627d457687451d7901ce4fa8aed14a2160c3c0878d1d7a062456a8a7505d60892037c73906e60a6a014c0c7085a43b4014830880cb03940354055a12a420c14a405185ae22c2026c0092129004e12b801280873dac7d5403f9b7e072471a4035806a024c77a40358d721b24779401b8062006c1678031013e04c404484a5006a04ac0aa8907007e032417e8080807f00c40448035013e0bf4098812b00e205541768223003602e41728075018201dc17c90d520320ba4026918a806b00c404f808905fa0bb4252801b006a096c167913b001a1a7a01ac03f0062027c044803503ee12940218131114616c201fc0310112006c161403580360c1401880fb0506094c044866507220e2c04f813100da030c25281b10312088c1b9811300361d3c387915304723f1413b8b410e3e3a0c10f8fa30df61b1c7048eef1dfa30ac6718ec703ca3b9a018c031012a094c02881e3006a09ec01f8d9b015500fe04a8035007d014613d8095006a00c4129805102a20754045405181b200fa018c095006a00c2024c741157900ee04f803b044500fe06b81610425006e00d803e806303a4018401b80aa006a01fc01b0077025405a401b803600d604f8098803700d43078049007600d400d83930fae0eca00dc051007e006c1c98f4d03e601cc0de4051806a006c1c481f30256119c7e08168807f00d400d80890f5610e403e803f01b900ee01a803b00363f04307403580a20e4c0379071006a0242028c65100360e4c02881f28037006c08f809907260282024caa700c9006e04d8393020e02140ea81f303ea03ec00d813b030a0124149408583aa07cc0d481a702060ab412d84e904ce08142cd80b3016e0a44156836507fe0212083c38f03aa3a7c03241038b0e0b52032c38f01f61b7408186a705b201946ab40b9a03e02e2081cc2f021902e612d827b01722bc40b982cf05da0e3c37982fb00823dd207dc0a1011103ce26a82f2817f06ec79d40878082029c03480be80df028404c403d89be0a3401e406b8afa0222023c0070af90076006808709aa1934158801d050e011c04a826d04e2001c3ad813702060bfc19683830dd60a3c8a98133026202bc071817b0016))) (q (q (ReplayFast.packedGroup 5 0x40078005000e005400b825d00f604c40018133015e044400987cd017a006c1ca81f10506006438f87a306d20fbc0c982088033189c0078665007209c433c804f051e08342cd8019015a009a00cc00f0cca189c09f84f30f9e08543ec866d1f5e0b7200bc07b0262000c09980af0222003c00d917316821d6c01b810b072a075a00ac013000e01ec0998131015e00140078015025605540388b410216042200ac07b02660014096800f04da05140bb805e802701ec0998005001e004c00a826d025a046200ac133001e04ac0aa89071f8218c40784013800e006c3ad801304fa075a009c01b0eb6001403d8133026202bc0018051000e003c089812d092e09f4005c00904c200b43548dc5038e3912003c07b026604c405780050006003c00d805d000e09b40db826b00f600140998007025a003c1368131015e000c02e81b1001605dc00e81448017000c00d81b70806008416e8fab074603440934007826204cc057800300ba06c40078223000e016403a80cb09aa2d04061815502ae010c347400785da088c0988133015e000c02e806d0362003c00d9173036e2d04101901905f100160058005000e1b1c738400b8016007c00981c9000e1b1c6e5401380c2001c3638cc88017018400f8005026604c40d8879b0d8e001e00780a3000a38d40988133197a007c01f81cf03623602002c273000a001c71c86bd1cfd002671886bd1cb5001e36384ce800b003c251800500563322002c00f094604c409980af00060144003849d000a00243638e30801304c409980af0006014408986c70c3a115470f4005801e128c0998131093a125c12e81130009001e0078497094604cc098849d04ba09b408980070016001672c8e251cce001401680631b1a020c0d887690012372a005c00f0036044c25c8e531c62388402b80251c1a01141418e430c6607346e1807f1b09001e66484b91981000e0b1800b09aa005410680030266006400980d50d1e002c00a820d000604cc00c8013008a04c400b81b1001e001c0d08015001e001c00c800b0b0e0804173816509aa08340018133026203e400b822b0362004c02280d5004628fc00d875b0652043c118402387460a84845804b1a9100660058015041a000c0988133002e06c411580fd01f2003c13684d50b0e006c018816505ce08040bd81b90282008c00383db00a60abc353810f0242313c00c40238e220ad200bc195080a006c00b8395001e0054136800b041a000c09880fd026613543ad803102ca0b9c353810f03ba1cfc19587fb030600667e883f11c820b1c7444017832a10140058015041a000c09880fd0266003c26a801b0eb6) (ReplayFast.packedGroup 3 0x1d413180ed09aa1cfc09190b70085000603d8131000203fc003800d002a01ec09888a3000a000407f88fd0266002c0968009005a006c3ad8013000e39a46e68e270052063c0b6400d80361d6c00180c50d7a36fa005c01b0eb6001400a807b0262000407f88fd000e00fc35e84448003005403d8005002600040988003026602bc088801d0806189c7d882dd053e1a32000c00500f604cc003800f002e09740968001000a01ec09880151146001c089800d0cda002a006c015000a189c344800d0d190006002801500f604c40098003026602bc08880110e1e0002008c6270006051c00883ff105a04f4262400186e6)) (q (ReplayFast.packedGroup 1 0x160038001000a003c41580a3198d001e3668003801e00040518cbc80030014001800f003601ec0988133000e004c00a862700020ab4136805905e2) (ReplayFast.packedGroup 0 0x26400280030002003c05186bd1995))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24110 : (runProg 6 (evenMask 217) (s24110,get4 s24110 0) p24110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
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
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h63 h80 h84 h88 h102 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s24110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),Z6412,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),Z7394,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z163,(R Z4154 u102 102),Z163,Z163⟩,⟨(R u84 Z1029 84),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u40 Z1830 40),Z6688,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u56 Z2750 56),(R (R Z7480 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z334,(R Z4557 u103 103),Z334,Z334⟩,⟨(R u93 Z1286 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,Z6852,Z2158,Z2158⟩,⟨(R u63 Z3011 63),Z7688,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z508,(R (R Z4835 u60 60) u124 124),Z508,Z508⟩,⟨Z1440,Z6146,Z1440,Z1440⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z745 u16 16),(R Z5259 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1654 u88 88),(R Z6472 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2530 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,(R Z4218 u102 102),Z185,Z185⟩,⟨Z1091,(R Z5618 u102 102),Z1091,Z1091⟩,⟨Z1860,Z6758,Z1860,Z1860⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7506 u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1341,(R (R Z5866 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2183,(R (R Z6886 u16 16) u80 80),Z2183,Z2183⟩,⟨(R Z3183 u61 61),Z7762,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z544,(R (R Z4891 u60 60) u124 124),Z544,Z544⟩,⟨(R u93 Z1485 93),(R Z6246 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R Z7227 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5428 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1752,Z6532,Z1752,Z1752⟩,⟨(R u49 Z2579 49),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z261,Z4370,Z261,Z261⟩,⟨Z1148,Z5665,Z1148,Z1148⟩,⟨(R u40 Z1983 40),(R (R Z6783 u16 16) u80 80),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u56 (R u40 Z2852 40) 56),Z7556,(R u56 (R u40 Z2852 40) 56),(R u56 (R u40 Z2852 40) 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4737,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,Z6006,Z1360,Z1360⟩,⟨Z2215,Z7030,Z2215,Z2215⟩,⟨(R u63 (R u56 Z3273 56) 63),Z7838,(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨Z567,(R (R Z5009 u60 60) u124 124),Z567,Z567⟩,⟨(R u29 Z1502 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4074,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,(R (R Z5496 u60 60) u124 124),Z936,Z936⟩,⟨(R Z1813 u103 103),Z6576,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,(R (R Z7452 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z297 u102 102),Z4444,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1198 u88 88),(R Z5719 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z6825 u88 88),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z2952,(R Z7653 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z489,Z4799,Z489,Z489⟩,⟨Z1394,Z6062,Z1394,Z1394⟩,⟨Z2246,Z7085,Z2246,Z2246⟩,Z3327⟩,⟨⟨Z600,Z5116,Z600,Z600⟩,⟨(R u93 Z1534 93),Z6350,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7337 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z692 u16 16),(R (R Z5184 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1604 u127 127),Z6424,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2517 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4162,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5584 u60 60) u124 124),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1834,Z6701,Z1834,Z1834⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R Z7485 u16 16) u80 80),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4580 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1299 93),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2165,Z6863,Z2165,Z2165⟩,⟨Z3041,Z7731,Z3041,Z3041⟩⟩,⟨⟨Z512,(R (R Z4856 u60 60) u124 124),Z512,Z512⟩,⟨Z1445,Z6178,Z1445,Z1445⟩,⟨(R u109 Z2317 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z750,Z5270,Z750,Z750⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6484 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z4246,Z194,Z194⟩,⟨Z1111,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1111,Z1111⟩,⟨(R Z1867 u104 104),(R (R Z6764 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7510 u88 88),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4656,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1346,(R (R Z5972 u16 16) u80 80),Z1346,Z1346⟩,⟨Z2187,(R (R Z6932 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3207,Z7780,Z3207,Z3207⟩⟩,⟨⟨Z548,Z4911,Z548,Z548⟩,⟨(R u93 Z1489 93),Z6258,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),(R Z7232 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4006,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R (R Z5451 u60 60) u124 124),Z883,Z883⟩,⟨(R Z1761 u102 102),Z6544,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2590 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z267,(R Z4386 u102 102),Z267,Z267⟩,⟨Z1158,Z5670,Z1158,Z1158⟩,⟨(R u40 Z2031 40),(R (R Z6788 u16 16) u80 80),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u56 (R u40 Z2857 40) 56),Z7587,(R u56 (R u40 Z2857 40) 56),(R u56 (R u40 Z2857 40) 56)⟩⟩,⟨⟨Z459,Z4744,Z459,Z459⟩,⟨Z1370,Z6016,Z1370,Z1370⟩,⟨Z2225,Z7054,Z2225,Z2225⟩,⟨(R u56 Z3284 56),Z7850,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z574,(R (R Z5018 u60 60) u124 124),Z574,Z574⟩,⟨(R u29 Z1506 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4092 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z962,(R Z5524 u103 103),Z962,Z962⟩,⟨Z1818,Z6596,Z1818,Z1818⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7457 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z308,Z4462,Z308,Z308⟩,⟨Z1204,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1204,Z1204⟩,⟨(R u109 Z2110 109),Z6832,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,(R Z7659 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z496,(R Z4804 u102 102),Z496,Z496⟩,⟨Z1408,Z6086,Z1408,Z1408⟩,⟨(R Z2266 u60 60),Z7091,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3351⟩,⟨⟨Z607,Z5128,Z607,Z607⟩,⟨(R u29 Z1554 29),Z6366,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7344,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z696,(R Z5227 u103 103),Z696,Z696⟩,⟨Z1628,Z6444,Z1628,Z1628⟩,⟨Z2522,(R (R Z7404 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4178 u60 60) u124 124),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z5600 u103 103),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1838,(R (R Z6733 u16 16) u80 80),Z1838,Z1838⟩,⟨(R Z2785 u102 102),(R Z7489 u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4604 u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1321,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1321,Z1321⟩,⟨Z2174,Z6868,Z2174,Z2174⟩,⟨(R Z3049 u124 124),Z7737,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z524,Z4862,Z524,Z524⟩,⟨(R u84 Z1453 84),Z6194,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2321 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z772 u80 80),(R Z5279 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6496,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4330,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,(R (R Z5650 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u45 Z1873 45),Z6770,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2844 56),Z7524,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4682 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1352,(R Z5982 u88 88),Z1352,Z1352⟩,⟨Z2193,(R (R Z6936 u16 16) u80 80),Z2193,Z2193⟩,⟨(R u63 (R Z3232 u61 61) 63),Z7792,(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩,⟨⟨Z555,(R Z4971 u103 103),Z555,Z555⟩,⟨(R u93 Z1493 93),Z6288,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z7248,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4020 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z907 u20 20),(R (R Z5461 u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1770,Z6556,Z1770,Z1770⟩,⟨(R u113 Z2604 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,(R (R Z4410 u60 60) u124 124),Z281,Z281⟩,⟨Z1186,(R (R Z5690 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u56 (R u40 Z2036 40) 56),(R (R Z6792 u16 16) u80 80),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u49 Z2895 49),Z7631,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z472,Z4758,Z472,Z472⟩,⟨Z1382,Z6030,Z1382,Z1382⟩,⟨Z2234,(R (R Z7073 u16 16) u80 80),Z2234,Z2234⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z581,(R (R Z5044 u60 60) u124 124),Z581,Z581⟩,⟨(R u29 Z1510 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),(R (R Z7306 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4112 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z971 84),(R Z5534 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1822,Z6638,Z1822,Z1822⟩,⟨(R u113 Z2714 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z320,(R (R Z4502 u60 60) u124 124),Z320,Z320⟩,⟨(R u56 Z1211 56),(R (R Z5744 u60 60) u124 124),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z2122 109),Z6842,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,(R Z7673 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z500,Z4815,Z500,Z500⟩,⟨Z1412,Z6106,Z1412,Z1412⟩,⟨Z2273,Z7162,Z2273,Z2273⟩,Z3359⟩,⟨⟨(R Z614 u80 80),Z5141,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1564 29),Z6386,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z7356,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),Z5245,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1632 u16 16),(R Z6458 u88 88),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2526 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z180,Z4202,Z180,Z180⟩,⟨(R u93 Z1076 93),Z5610,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,Z6753,Z1853,Z1853⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z7501 u88 88),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z359,(R Z4616 u102 102),Z359,Z359⟩,⟨Z1330,(R (R Z5840 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2178,Z6879,Z2178,Z2178⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7749,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z539,(R (R (R Z4873 u60 60) u102 102) u124 124),Z539,Z539⟩,⟨(R u29 Z1473 29),Z6232,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R Z7203 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5300 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1729,Z6512,Z1729,Z1729⟩,⟨(R u113 Z2558 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4350,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1143 u88 88),Z5656,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z1936 40),(R (R Z6779 u16 16) u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u56 (R u40 Z2848 40) 56),Z7537,(R u56 (R u40 Z2848 40) 56),(R u56 (R u40 Z2848 40) 56)⟩⟩,⟨⟨Z429,(R (R Z4722 u60 60) u124 124),Z429,Z429⟩,⟨Z1356,Z5992,Z1356,Z1356⟩,⟨Z2199,(R (R Z6943 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3264,Z7821,Z3264,Z3264⟩⟩,⟨⟨Z562,Z4992,Z562,Z562⟩,⟨(R u93 Z1497 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),Z7284,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4050,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z923 84),(R Z5474 u102 102),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1791,Z6564,Z1791,Z1791⟩,⟨(R u113 Z2614 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z290,Z4426,Z290,Z290⟩,⟨Z1194,(R Z5708 u102 102),Z1194,Z1194⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z6819 u88 88),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u113 Z2934 113),(R Z7643 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z481,Z4774,Z481,Z481⟩,⟨Z1386,(R (R Z6044 u16 16) u80 80),Z1386,Z1386⟩,⟨Z2238,(R (R Z7079 u16 16) u80 80),Z2238,Z2238⟩,Z3319⟩,⟨⟨Z593,(R Z5093 u102 102),Z593,Z593⟩,⟨(R u93 Z1530 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2458 u16 16),(R Z7320 u88 88),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3639⟩⟩,⟨⟨⟨Z139,Z4134,Z139,Z139⟩,⟨(R u84 Z1019 84),(R (R Z5548 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1826,Z6662,Z1826,Z1826⟩,⟨Z2734,(R (R Z7475 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z328,(R (R Z4544 u60 60) u124 124),Z328,Z328⟩,⟨(R u56 Z1221 56),(R Z5762 u103 103),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2144,Z6847,Z2144,Z2144⟩,⟨(R Z2995 u124 124),(R Z7683 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z504,Z4820,Z504,Z504⟩,⟨Z1419,(R Z6122 u88 88),Z1419,Z1419⟩,⟨Z2283,Z7181,Z2283,Z2283⟩,Z3385⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5150,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6402 u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2509 113),Z7384,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z6414,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z7395,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4156 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1030 84),(R (R Z5569 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u40 Z1831 40),Z6696,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2754,(R (R Z7481 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z340,(R Z4558 u103 103),Z340,Z340⟩,⟨(R u93 Z1287 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,Z6853,Z2159,Z2159⟩,⟨(R u63 Z3016 63),Z7698,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z509,(R Z4840 u102 102),Z509,Z509⟩,⟨(R u84 Z1441 84),Z6154,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2313 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z746 u16 16),Z5263,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1655 u80 80),(R Z6476 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2531 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4224 u103 103),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1095,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1095,Z1095⟩,⟨Z1864,Z6759,Z1864,Z1864⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7507 u88 88),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u40 Z369 40),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1342,Z5886,Z1342,Z1342⟩,⟨Z2184,Z6887,Z2184,Z2184⟩,⟨Z3195,Z7776,Z3195,Z3195⟩⟩,⟨⟨Z545,(R (R Z4895 u60 60) u124 124),Z545,Z545⟩,⟨(R u93 Z1486 93),(R Z6248 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R Z7228 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3963 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5434 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,Z6534,Z1753,Z1753⟩,⟨(R u49 Z2587 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z262,Z4374,Z262,Z262⟩,⟨Z1149,Z5666,Z1149,Z1149⟩,⟨(R u40 Z1984 40),(R (R Z6784 u16 16) u80 80),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u56 Z2853 56),Z7562,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4738,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,Z6008,Z1362,Z1362⟩,⟨Z2217,Z7039,Z2217,Z2217⟩,⟨(R u63 Z3274 63),Z7841,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z568,(R Z5013 u103 103),Z568,Z568⟩,⟨(R u29 Z1503 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7297 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4078,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z957 u20 20),(R (R Z5500 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1814 u103 103),Z6578,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7454 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z298 u102 102),Z4452,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1199 u88 88),(R Z5720 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 (R u40 Z2050 40) 56),(R Z6827 u88 88),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨Z2965,(R Z7654 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z491,Z4800,Z491,Z491⟩,⟨Z1395,Z6066,Z1395,Z1395⟩,⟨Z2249,Z7086,Z2249,Z2249⟩,Z3333⟩,⟨⟨Z601,Z5117,Z601,Z601⟩,⟨(R u93 Z1535 93),(R Z6356 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2484 u80 80),(R Z7338 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z693 u16 16),(R (R Z5190 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1606,Z6426,Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z172,Z4164,Z172,Z172⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5595 u60 60) u124 124),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u40 Z1835 40),Z6708,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2782 u120 120),(R (R Z7486 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4590 u102 102) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1304,(R (R (R Z5804 u60 60) u102 102) u124 124),Z1304,Z1304⟩,⟨Z2166,Z6864,Z2166,Z2166⟩,⟨(R (R Z3046 u124 124) u127 127),Z7734,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z518,Z4857,Z518,Z518⟩,⟨(R u84 Z1447 84),Z6182,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2318 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z767,Z5271,Z767,Z767⟩,⟨Z1659,(R Z6485 u88 88),Z1659,Z1659⟩,⟨(R u113 Z2551 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4314,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,(R (R Z5640 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1868,Z6766,Z1868,Z1868⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7511 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4662 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1347,Z5974,Z1347,Z1347⟩,⟨Z2188,(R (R Z6933 u16 16) u80 80),Z2188,Z2188⟩,⟨Z3208,Z7781,Z3208,Z3208⟩⟩,⟨⟨Z550,Z4927,Z550,Z550⟩,⟨(R u93 Z1490 93),Z6266,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R Z7235 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4013 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z904 u20 20),Z5452,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1762,Z6546,Z1762,Z1762⟩,⟨(R u49 Z2591 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z270,(R Z4390 u103 103),Z270,Z270⟩,⟨Z1167,(R Z5674 u102 102),Z1167,Z1167⟩,⟨(R u40 Z2032 40),(R (R Z6789 u16 16) u80 80),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u56 Z2858 56),Z7604,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z465,(R (R Z4748 u60 60) u124 124),Z465,Z465⟩,⟨Z1378,Z6020,Z1378,Z1378⟩,⟨Z2231,(R (R Z7068 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3306,Z7851,Z3306,Z3306⟩⟩,⟨⟨Z575,(R (R (R Z5026 u60 60) u102 102) u124 124),Z575,Z575⟩,⟨(R u29 Z1507 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7302 u16 16) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z967 84),Z5526,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u40 Z1819 40),Z6600,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2682 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z309,Z4470,Z309,Z309⟩,⟨(R u56 Z1205 56),Z5733,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z2115 109),Z6838,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,(R Z7667 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z497,Z4806,Z497,Z497⟩,⟨Z1409,Z6090,Z1409,Z1409⟩,⟨Z2269,Z7093,Z2269,Z2269⟩,Z3352⟩,⟨⟨Z611,(R Z5130 u103 103),Z611,Z611⟩,⟨(R u29 Z1555 29),Z6368,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z7346,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z714,(R (R Z5232 u60 60) u124 124),Z714,Z714⟩,⟨(R Z1629 u16 16),Z6448,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2523 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4180 u60 60) u124 124),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5601,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1847,Z6748,Z1847,Z1847⟩,⟨(R (R Z2786 u102 102) u120 120),Z7492,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z353,(R (R (R Z4611 u60 60) u102 102) u124 124),Z353,Z353⟩,⟨Z1322,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1322,Z1322⟩,⟨Z2175,Z6872,Z2175,Z2175⟩,⟨(R (R Z3050 u124 124) u127 127),Z7738,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z525,Z4863,Z525,Z525⟩,⟨(R u84 Z1456 84),Z6198,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2322 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z773 u80 80),(R (R (R Z5282 u60 60) u102 102) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6498,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4334 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,Z5653,Z1140,Z1140⟩,⟨(R (R Z1920 u102 102) u103 103),Z6772,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u56 Z2845 56),Z7525,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4684 u60 60) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1353,(R Z5984 u88 88),Z1353,Z1353⟩,⟨Z2194,(R (R Z6937 u16 16) u80 80),Z2194,Z2194⟩,⟨(R u63 (R Z3234 u61 61) 63),Z7794,(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨Z559,Z4980,Z559,Z559⟩,⟨(R u93 Z1494 93),Z6292,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z7251,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4032,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z908,Z5462,Z908,Z908⟩,⟨Z1773,Z6558,Z1773,Z1773⟩,⟨(R u113 Z2605 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z284,(R (R Z4412 u60 60) u124 124),Z284,Z284⟩,⟨Z1190,(R (R Z5695 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u40 Z2037 40),Z6801,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2921 113),Z7632,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z475,Z4761,Z475,Z475⟩,⟨Z1383,Z6034,Z1383,Z1383⟩,⟨Z2235,(R (R Z7075 u16 16) u80 80),Z2235,Z2235⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z585,(R (R Z5048 u60 60) u124 124),Z585,Z585⟩,⟨(R u93 Z1527 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),(R Z7308 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z988,Z5537,Z988,Z988⟩,⟨(R u40 Z1823 40),Z6652,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2719 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z321,(R (R Z4504 u60 60) u124 124),Z321,Z321⟩,⟨Z1215,Z5745,Z1215,Z1215⟩,⟨(R u109 Z2128 109),Z6843,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2992,(R Z7674 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z501,Z4816,Z501,Z501⟩,⟨Z1413,(R (R Z6110 u16 16) u80 80),Z1413,Z1413⟩,⟨Z2275,Z7172,Z2275,Z2275⟩,Z3366⟩,⟨⟨(R Z616 u80 80),Z5143,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1565 29),Z6390,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z7363,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z721 u80 80),Z5248,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1639,(R Z6460 u88 88),Z1639,Z1639⟩,⟨(R u49 Z2527 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4206,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1077 93),Z5612,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z6754,Z1854,Z1854⟩,⟨(R u56 Z2797 56),(R Z7502 u88 88),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4624 u103 103),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1335,(R (R Z5850 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2179,Z6880,Z2179,Z2179⟩,⟨Z3158,Z7750,Z3158,Z3158⟩⟩,⟨⟨Z541,(R Z4874 u102 102),Z541,Z541⟩,⟨(R u29 Z1474 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),Z7206,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5310 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,Z6518,Z1734,Z1734⟩,⟨Z2575,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z244,(R (R Z4358 u60 60) u124 124),Z244,Z244⟩,⟨(R Z1144 u88 88),Z5658,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z1937 40),(R (R Z6780 u16 16) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u56 Z2849 56),Z7538,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4724 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,Z5994,Z1357,Z1357⟩,⟨Z2209,(R (R Z6944 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u63 (R u56 Z3266 56) 63),Z7822,(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨Z563,(R (R Z4999 u60 60) u124 124),Z563,Z563⟩,⟨(R u93 Z1499 93),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4062,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z926,(R (R (R Z5478 u60 60) u102 102) u124 124),Z926,Z926⟩,⟨Z1799,Z6566,Z1799,Z1799⟩,⟨(R u113 Z2615 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z294,(R Z4434 u102 102),Z294,Z294⟩,⟨(R Z1195 u88 88),Z5712,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z6820 u88 88),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u113 Z2939 113),(R Z7645 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z483,(R Z4775 u102 102),Z483,Z483⟩,⟨Z1388,Z6046,Z1388,Z1388⟩,⟨Z2241,(R (R Z7080 u16 16) u80 80),Z2241,Z2241⟩,Z3320⟩,⟨⟨Z594,(R (R Z5099 u60 60) u124 124),Z594,Z594⟩,⟨(R u93 Z1531 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2467,Z7323,Z2467,Z2467⟩,Z3641⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,⟨(R u84 Z1023 84),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1827,Z6672,Z1827,Z1827⟩,⟨Z2743,(R (R Z7477 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z329,Z4546,Z329,Z329⟩,⟨(R Z1222 u20 20),(R (R (R Z5765 u60 60) u103 103) u124 124),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2150,Z6849,Z2150,Z2150⟩,⟨(R Z2996 u124 124),(R Z7684 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z505,(R (R Z4823 u60 60) u124 124),Z505,Z505⟩,⟨Z1425,Z6126,Z1425,Z1425⟩,⟨Z2286,Z7187,Z2286,Z2286⟩,Z3410⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5154 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6404 u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2510 113),Z7386,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5175 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z6416,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z7397,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4158 u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1031 84),(R (R Z5574 u60 60) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1832,Z6698,Z1832,Z1832⟩,⟨Z2769,(R (R Z7482 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z343,(R Z4560 u103 103),Z343,Z343⟩,⟨(R u93 Z1292 93),(R (R Z5791 u102 102) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,Z6854,Z2161,Z2161⟩,⟨(R u63 Z3018 63),Z7704,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z510,(R (R Z4846 u60 60) u124 124),Z510,Z510⟩,⟨Z1442,Z6156,Z1442,Z1442⟩,⟨(R u109 Z2314 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3454⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R Z747 u16 16),(R (R Z5265 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6478 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4242 u60 60) u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1107,(R Z5623 u102 102),Z1107,Z1107⟩,⟨(R Z1865 u104 104),Z6762,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7508 u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u40 Z372 40),(R Z4644 u103 103),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1343,Z5954,Z1343,Z1343⟩,⟨Z2185,(R (R Z6902 u16 16) u80 80),Z2185,Z2185⟩,⟨Z3198,Z7777,Z3198,Z3198⟩⟩,⟨⟨Z546,(R (R Z4901 u60 60) u124 124),Z546,Z546⟩,⟨(R u93 Z1487 93),Z6252,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),(R Z7229 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5440 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u102 102),Z6536,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2588 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z263,Z4378,Z263,Z263⟩,⟨Z1154,Z5667,Z1154,Z1154⟩,⟨(R u40 Z1987 40),(R (R Z6786 u16 16) u80 80),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u56 (R u40 Z2854 40) 56),(R Z7567 u88 88),(R u56 (R u40 Z2854 40) 56),(R u56 (R u40 Z2854 40) 56)⟩⟩,⟨⟨(R u65 Z452 65),Z4741,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1368,Z6012,Z1368,Z1368⟩,⟨Z2223,Z7052,Z2223,Z2223⟩,⟨(R u56 Z3279 56),Z7842,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z569,Z5014,Z569,Z569⟩,⟨(R u29 Z1504 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2393 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4086 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z959 u20 20),(R (R Z5506 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1815,Z6586,Z1815,Z1815⟩,⟨(R u84 Z2664 84),(R (R Z7455 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4458 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1200,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1200,Z1200⟩,⟨(R u45 Z2084 45),Z6829,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2968 u60 60),(R Z7656 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z492,Z4802,Z492,Z492⟩,⟨Z1406,Z6074,Z1406,Z1406⟩,⟨Z2251,Z7088,Z2251,Z2251⟩,Z3337⟩,⟨⟨Z605,(R Z5118 u102 102),Z605,Z605⟩,⟨(R u93 Z1536 93),Z6358,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7339 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z694 u16 16),Z5209,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1624,Z6434,Z1624,Z1624⟩,⟨(R u113 Z2519 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4170,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5596,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u40 Z1836 40),Z6712,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7487 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4596 u102 102),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1307,(R (R (R Z5808 u60 60) u102 102) u124 124),Z1307,Z1307⟩,⟨Z2170,Z6865,Z2170,Z2170⟩,⟨(R (R Z3047 u124 124) u127 127),Z7735,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z519,(R Z4859 u102 102),Z519,Z519⟩,⟨(R u84 Z1450 84),(R Z6186 u88 88),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2319 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z768,Z5272,Z768,Z768⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6488 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z7422 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z218,Z4318,Z218,Z218⟩,⟨Z1119,Z5641,Z1119,Z1119⟩,⟨(R Z1869 u104 104),(R Z6767 u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u56 Z2841 56),Z7513,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4664 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1349,Z5978,Z1349,Z1349⟩,⟨Z2189,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2189,Z2189⟩,⟨Z3209,Z7785,Z3209,Z3209⟩⟩,⟨⟨Z551,(R Z4957 u102 102),Z551,Z551⟩,⟨(R u93 Z1491 93),Z6276,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z7241,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4016 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z905 u20 20),Z5457,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1763 u102 102),Z6552,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2602 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z275,(R Z4392 u103 103),Z275,Z275⟩,⟨Z1170,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1170,Z1170⟩,⟨(R u56 (R u40 Z2033 40) 56),(R (R Z6790 u16 16) u80 80),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u56 (R u40 Z2859 40) 56),Z7622,(R u56 (R u40 Z2859 40) 56),(R u56 (R u40 Z2859 40) 56)⟩⟩,⟨⟨Z466,Z4753,Z466,Z466⟩,⟨Z1380,Z6024,Z1380,Z1380⟩,⟨Z2232,(R (R Z7069 u16 16) u80 80),Z2232,Z2232⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z579,(R (R (R Z5033 u60 60) u103 103) u124 124),Z579,Z579⟩,⟨(R u29 Z1508 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2397 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z968 84),(R (R Z5529 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1820,Z6630,Z1820,Z1820⟩,⟨(R u113 Z2708 113),(R (R Z7460 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z310,Z4472,Z310,Z310⟩,⟨Z1209,(R (R Z5735 u60 60) u124 124),Z1209,Z1209⟩,⟨(R u109 Z2116 109),Z6839,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2989,(R Z7669 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z498,Z4808,Z498,Z498⟩,⟨Z1410,Z6094,Z1410,Z1410⟩,⟨Z2270,(R Z7114 u88 88),Z2270,Z2270⟩,Z3355⟩,⟨⟨(R Z612 u80 80),(R (R Z5135 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1556 29),Z6374,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),Z7352,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z718 u80 80),(R Z5239 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1630 u16 16),(R Z6452 u88 88),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2524 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z178,Z4194,Z178,Z178⟩,⟨(R u29 Z1044 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,(R (R Z6749 u16 16) u80 80),Z1848,Z1848⟩,⟨Z2787,Z7495,Z2787,Z2787⟩⟩,⟨⟨Z356,(R (R (R Z4612 u60 60) u102 102) u124 124),Z356,Z356⟩,⟨Z1323,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1323,Z1323⟩,⟨Z2176,Z6873,Z2176,Z2176⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7740,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z530,(R (R Z4865 u60 60) u124 124),Z530,Z530⟩,⟨(R Z1462 u124 124),Z6210,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2323 109),(R (R Z7201 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z774 u80 80),(R (R (R Z5289 u60 60) u103 103) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6500,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4336 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1141,(R Z5654 u102 102),Z1141,Z1141⟩,⟨Z1930,Z6777,Z1930,Z1930⟩,⟨(R u56 (R u40 Z2846 40) 56),Z7532,(R u56 (R u40 Z2846 40) 56),(R u56 (R u40 Z2846 40) 56)⟩⟩,⟨⟨Z406,(R (R Z4698 u60 60) u124 124),Z406,Z406⟩,⟨Z1354,Z5988,Z1354,Z1354⟩,⟨Z2197,(R (R Z6939 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u63 (R Z3235 u61 61) 63),Z7795,(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨Z560,Z4981,Z560,Z560⟩,⟨(R u93 Z1495 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z7264,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4038 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z920 84),(R Z5464 u102 102),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1788,Z6560,Z1788,Z1788⟩,⟨(R u113 Z2612 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z285,Z4414,Z285,Z285⟩,⟨Z1191,(R (R Z5699 u60 60) u124 124),Z1191,Z1191⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6809,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u113 Z2927 113),(R Z7639 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z476,Z4770,Z476,Z476⟩,⟨Z1384,Z6038,Z1384,Z1384⟩,⟨Z2236,(R (R Z7077 u16 16) u80 80),Z2236,Z2236⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z587 u16 16),Z5063,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),Z7311,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1017 84),(R (R Z5539 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 Z1824 40),Z6656,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2720 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z323,(R Z4524 u103 103),Z323,Z323⟩,⟨(R u56 Z1216 56),(R (R Z5750 u60 60) u124 124),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2133,Z6844,Z2133,Z2133⟩,⟨(R Z2993 u124 124),(R Z7677 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z502,(R Z4817 u102 102),Z502,Z502⟩,⟨Z1414,Z6114,Z1414,Z1414⟩,⟨Z2279,(R (R Z7173 u16 16) u80 80),Z2279,Z2279⟩,Z3373⟩,⟨⟨(R Z617 u80 80),(R (R Z5145 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6398,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2507 113),Z7364,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z722,(R Z5249 u102 102),Z722,Z722⟩,⟨Z1645,(R Z6466 u88 88),Z1645,Z1645⟩,⟨(R u49 Z2528 49),(R (R Z7410 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4210,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1082 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z6755,Z1858,Z1858⟩,⟨Z2803,(R Z7503 u88 88),Z2803,Z2803⟩⟩,⟨⟨(R u40 Z363 40),(R Z4628 u103 103),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1336,(R (R Z5854 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2180,Z6882,Z2180,Z2180⟩,⟨(R Z3181 u61 61),Z7753,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z542,(R (R (R Z4880 u60 60) u103 103) u124 124),Z542,Z542⟩,⟨(R (R u29 Z1483 29) u61 61),Z6242,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2329,Z7222,Z2329,Z2329⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5423 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,Z6520,Z1735,Z1735⟩,⟨(R u49 Z2577 49),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,(R (R Z4360 u60 60) u124 124),Z247,Z247⟩,⟨(R Z1145 u88 88),(R (R Z5660 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z1940 40),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u56 (R u40 Z2850 40) 56),Z7546,(R u56 (R u40 Z2850 40) 56),(R u56 (R u40 Z2850 40) 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4733,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,Z5996,Z1358,Z1358⟩,⟨Z2211,(R Z6947 u88 88),Z2211,Z2211⟩,⟨(R u63 Z3268 63),Z7830,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z564,Z5005,Z564,Z564⟩,⟨Z1500,(R (R Z6310 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u109 Z2365 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4066,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z928,(R (R (R Z5485 u60 60) u103 103) u124 124),Z928,Z928⟩,⟨Z1800,Z6568,Z1800,Z1800⟩,⟨(R u113 Z2616 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4436 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1196 u88 88),(R (R Z5714 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 (R u40 Z2046 40) 56),(R Z6822 u88 88),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨Z2942,(R Z7646 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z486,Z4777,Z486,Z486⟩,⟨Z1392,Z6050,Z1392,Z1392⟩,⟨Z2242,Z7082,Z2242,Z2242⟩,Z3321⟩,⟨⟨Z595,(R Z5107 u103 103),Z595,Z595⟩,⟨(R u93 Z1532 93),(R (R Z6346 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,(R Z7332 u88 88),Z2473,Z2473⟩,Z3642⟩⟩,⟨⟨⟨Z159,Z4146,Z159,Z159⟩,⟨(R u84 Z1024 84),(R Z5560 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1828,Z6676,Z1828,Z1828⟩,⟨(R u56 Z2748 56),(R (R Z7478 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z331,(R Z4553 u102 102),Z331,Z331⟩,⟨(R u29 Z1255 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,Z6850,Z2151,Z2151⟩,⟨(R Z2998 u124 124),(R Z7685 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z506,(R Z4830 u103 103),Z506,Z506⟩,⟨(R (R Z1437 u20 20) u60 60),Z6130,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2292 u124 124),(R (R Z7188 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3413⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5158 u102 102),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1580 93),Z6408,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z7387,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z671,(R (R Z5180 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1593 93),Z6422,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4160 u103 103),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1035 84),(R (R Z5578 u60 60) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1833,Z6700,Z1833,Z1833⟩,⟨Z2778,(R (R Z7484 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z347,Z4568,Z347,Z347⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2164,Z6855,Z2164,Z2164⟩,⟨(R Z3023 u60 60),Z7730,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z511,(R Z4850 u102 102),Z511,Z511⟩,⟨(R u84 Z1444 84),(R (R Z6174 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2316 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z748 u16 16),(R Z5269 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6480 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z189,(R (R Z4244 u60 60) u124 124),Z189,Z189⟩,⟨Z1108,(R Z5627 u103 103),Z1108,Z1108⟩,⟨(R Z1866 u104 104),Z6763,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7509 u88 88),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z380,Z4654,Z380,Z380⟩,⟨Z1344,(R (R Z5970 u16 16) u80 80),Z1344,Z1344⟩,⟨Z2186,Z6907,Z2186,Z2186⟩,⟨Z3199,Z7778,Z3199,Z3199⟩⟩,⟨⟨Z547,Z4910,Z547,Z547⟩,⟨(R u93 Z1488 93),Z6254,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),(R Z7231 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3994,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5441,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u102 102),Z6542,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2589 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z265,Z4382,Z265,Z265⟩,⟨Z1155,(R (R Z5669 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1996,(R (R Z6787 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u56 (R u40 Z2856 40) 56),(R Z7576 u88 88),(R u56 (R u40 Z2856 40) 56),(R u56 (R u40 Z2856 40) 56)⟩⟩,⟨⟨Z455,(R Z4743 u103 103),Z455,Z455⟩,⟨Z1369,Z6014,Z1369,Z1369⟩,⟨Z2224,(R (R Z7053 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3280,Z7847,Z3280,Z3280⟩⟩,⟨⟨Z573,Z5016,Z573,Z573⟩,⟨(R u29 Z1505 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7300 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4088 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z960 u20 20),(R (R Z5518 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1817 u103 103),Z6588,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u84 Z2670 84),(R (R Z7456 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z300,(R (R Z4460 u60 60) u124 124),Z300,Z300⟩,⟨Z1203,(R Z5725 u103 103),Z1203,Z1203⟩,⟨(R u45 Z2090 45),Z6830,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2970 u60 60),(R Z7658 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z495,Z4803,Z495,Z495⟩,⟨Z1407,Z6078,Z1407,Z1407⟩,⟨Z2255,Z7089,Z2255,Z2255⟩,Z3339⟩,⟨⟨Z606,(R (R Z5124 u60 60) u124 124),Z606,Z606⟩,⟨Z1553,Z6362,Z1553,Z1553⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7341 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z695 u16 16),(R (R Z5219 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1627 u16 16),Z6436,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2521 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z174,Z4172,Z174,Z174⟩,⟨(R u84 Z1039 84),(R Z5599 u102 102),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u40 Z1837 40),(R (R Z6716 u16 16) u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R Z7488 u16 16) u80 80),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4602 u102 102),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1311,(R (R (R Z5814 u60 60) u102 102) u124 124),Z1311,Z1311⟩,⟨Z2171,Z6867,Z2171,Z2171⟩,⟨(R (R Z3048 u124 124) u127 127),Z7736,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z522,(R Z4860 u103 103),Z522,Z522⟩,⟨Z1451,(R Z6188 u88 88),Z1451,Z1451⟩,⟨(R u109 Z2320 109),(R (R Z7198 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),Z5275,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6494,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4326,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,(R (R Z5644 u60 60) u124 124),Z1127,Z1127⟩,⟨(R Z1870 u104 104),Z6768,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u56 (R u40 Z2843 40) 56),Z7522,(R u56 (R u40 Z2843 40) 56),(R u56 (R u40 Z2843 40) 56)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4668,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1350,Z5980,Z1350,Z1350⟩,⟨Z2191,(R (R Z6935 u16 16) u80 80),Z2191,Z2191⟩,⟨(R u63 Z3216 63),Z7786,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨Z554,Z4961,Z554,Z554⟩,⟨(R u93 Z1492 93),Z6280,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z7247,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3545⟩⟩,⟨⟨⟨Z88,(R Z4018 u103 103),Z88,Z88⟩,⟨(R Z906 u20 20),Z5459,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1765,Z6554,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z276,Z4402,Z276,Z276⟩,⟨Z1172,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1172,Z1172⟩,⟨(R u40 Z2034 40),(R (R Z6791 u16 16) u80 80),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u56 (R u40 Z2860 40) 56),Z7630,(R u56 (R u40 Z2860 40) 56),(R u56 (R u40 Z2860 40) 56)⟩⟩,⟨⟨Z471,Z4755,Z471,Z471⟩,⟨Z1381,Z6028,Z1381,Z1381⟩,⟨Z2233,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2233,Z2233⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z580,(R (R Z5039 u60 60) u124 124),Z580,Z580⟩,⟨(R u29 Z1509 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7305 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4110 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z970 84),(R Z5533 u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1821,Z6636,Z1821,Z1821⟩,⟨(R u113 Z2713 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z316,Z4476,Z316,Z316⟩,⟨(R u56 Z1210 56),(R (R Z5740 u60 60) u124 124),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z2121 109),Z6841,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,(R Z7671 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z499,Z4811,Z499,Z499⟩,⟨Z1411,Z6102,Z1411,Z1411⟩,⟨Z2272,Z7144,Z2272,Z2272⟩,Z3357⟩,⟨⟨(R Z613 u80 80),Z5138,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6378,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2497 49),Z7353,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),(R (R Z5244 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1631 u16 16),(R Z6456 u88 88),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2525 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4198,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1070 93),(R Z5608 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,Z6751,Z1852,Z1852⟩,⟨(R u63 (R u56 Z2795 56) 63),Z7499,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4614 u102 102),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1327,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1327,Z1327⟩,⟨Z2177,Z6875,Z2177,Z2177⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7748,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z531,(R Z4871 u102 102),Z531,Z531⟩,⟨(R u29 Z1468 29),Z6218,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z7202,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z830,(R (R Z5295 u60 60) u124 124),Z830,Z830⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6506,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4342,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),(R Z5655 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1931,Z6778,Z1931,Z1931⟩,⟨(R u56 Z2847 56),Z7533,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4700 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,Z5990,Z1355,Z1355⟩,⟨Z2198,(R (R Z6941 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7796,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z561,(R (R Z4988 u60 60) u124 124),Z561,Z561⟩,⟨(R u93 Z1496 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z7282,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4040 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z921 84),(R (R Z5470 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1789,Z6562,Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z287,Z4422,Z287,Z287⟩,⟨Z1193,(R (R Z5705 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u56 (R u40 Z2040 40) 56),Z6817,(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,⟨(R u113 Z2928 113),(R Z7641 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,Z4773,Z478,Z478⟩,⟨Z1385,(R (R Z6042 u16 16) u80 80),Z1385,Z1385⟩,⟨Z2237,(R (R Z7078 u16 16) u80 80),Z2237,Z2237⟩,Z3317⟩,⟨⟨(R Z588 u16 16),(R (R Z5070 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u40 Z2452 40),Z7314,(R u40 Z2452 40),(R u40 Z2452 40)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1018 84),(R Z5543 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u40 Z1825 40),Z6658,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2726 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z325,(R (R Z4542 u60 60) u124 124),Z325,Z325⟩,⟨(R u56 Z1217 56),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2136,Z6845,Z2136,Z2136⟩,⟨(R Z2994 u124 124),(R Z7678 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z503,(R Z4818 u103 103),Z503,Z503⟩,⟨Z1416,Z6118,Z1416,Z1416⟩,⟨Z2281,Z7177,Z2281,Z2281⟩,Z3384⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5148 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),Z6400,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z7368,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3857,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z724,(R (R Z5255 u60 60) u124 124),Z724,Z724⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6470 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4216,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1083 93),Z5615,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,Z6757,Z1859,Z1859⟩,⟨(R u63 Z2807 63),(R Z7505 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z365,(R (R (R Z4638 u60 60) u103 103) u124 124),Z365,Z365⟩,⟨Z1337,(R (R Z5860 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2182,Z6883,Z2182,Z2182⟩,⟨(R Z3182 u61 61),Z7758,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z543,(R (R Z4886 u60 60) u124 124),Z543,Z543⟩,⟨(R u93 Z1484 93),Z6244,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z7226,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5426,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,Z6528,Z1736,Z1736⟩,⟨(R u49 Z2578 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z255,Z4364,Z255,Z255⟩,⟨(R Z1147 u88 88),(R Z5664 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z1978 40),(R (R Z6782 u16 16) u80 80),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u56 Z2851 56),Z7553,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4736,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,Z6004,Z1359,Z1359⟩,⟨Z2212,Z6950,Z2212,Z2212⟩,⟨(R u63 (R u56 Z3272 56) 63),Z7833,(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨Z565,Z5007,Z565,Z565⟩,⟨(R u29 Z1501 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2382,Z2382⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4070,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z934,(R (R Z5491 u60 60) u124 124),Z934,Z934⟩,⟨(R Z1812 u103 103),Z6574,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4442,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1197 u88 88),(R (R Z5717 u102 102) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2048 40),(R Z6823 u88 88),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2946,(R Z7648 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z488,(R (R Z4781 u60 60) u124 124),Z488,Z488⟩,⟨Z1393,Z6058,Z1393,Z1393⟩,⟨Z2244,(R Z7083 u88 88),Z2244,Z2244⟩,Z3326⟩,⟨⟨Z599,(R (R Z5112 u60 60) u124 124),Z599,Z599⟩,⟨(R u93 Z1533 93),(R (R Z6348 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u104 104),(R Z7336 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3644⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4152,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1025 84),(R Z5561 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u40 Z1829 40),Z6680,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u56 Z2749 56),(R (R Z7479 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z332,(R Z4556 u102 102),Z332,Z332⟩,⟨(R u93 Z1281 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z6851,Z2156,Z2156⟩,⟨Z2999,(R Z7686 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z507,Z4831,Z507,Z507⟩,⟨(R (R Z1439 u20 20) u60 60),Z6134,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2293 u124 124),(R (R Z7189 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3434⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5160 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),Z6410,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z7388,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24110 ok24110)
